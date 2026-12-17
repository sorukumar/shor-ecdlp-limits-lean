/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import ShorECDLPLimits.Defs
import Mathlib

/-!
# Theorem 5 — Coherent outcome lower bound and ideal-run coupling

Formalizes `arXiv:2611.31585` Lemmas 1 and 2 (`lem:outcome` and `lem:coupling`, App. B.1–B.2):
1. Exact branch phase identity `γ_x · 1[good] = 1 - N_DO - 2 N_P + corr_x + rec_x` with
   `corr_x ≥ 0` and `corr_x = 0` when `N_DO + N_P ≤ 1`;
2. Coherent amplitude averaging + Jensen `E |Â|² ≥ |E Â|²` giving
   `Pr[no flag, o, u] ≥ (1/r) * max(g_0 * κ(o, u) - e_0, 0)²`, plus the exact `ZMod r` Parseval
   identity `∑_u |Â(u)|² = ∑_P |A(P)|²` for the root-sign last addition;
3. Explicit joint sub-probability coupling (`lem:coupling`) with exact ideal and real marginals
   and pointwise good-run law `P_I(o, u) K(o, u)` (total good-run probability `1 - Δ_0 = ∑_{o,u} P_I(o, u) K(o, u)`).
-/

namespace ShorECDLPLimits

open scoped BigOperators
open Finset

private theorem corrTerm_nonneg (nDO nP : ℕ) : 0 ≤ corrTerm nDO nP := by
  unfold corrTerm
  split_ifs with h2 h0
  · subst h0
    have hnP : 2 ≤ nP := by omega
    have hpow : (-1 : ℝ) ≤ (-1 : ℝ) ^ nP := by
      rcases Nat.even_or_odd nP with he | ho
      · rw [he.neg_one_pow]; norm_num
      · rw [ho.neg_one_pow]
    have hnPr : (2 : ℝ) ≤ (nP : ℝ) := by exact_mod_cast hnP
    linarith
  · have hsum : (2 : ℝ) ≤ (nDO : ℝ) + (nP : ℝ) := by exact_mod_cast h2
    have hnP0 : (0 : ℝ) ≤ (nP : ℝ) := Nat.cast_nonneg _
    linarith
  · exact le_rfl

private theorem corrTerm_eq_zero_of_le_one (nDO nP : ℕ) (h : nDO + nP ≤ 1) :
    corrTerm nDO nP = 0 := by
  unfold corrTerm
  have hnot : ¬(2 ≤ nDO + nP) := by omega
  simp [hnot]

private theorem branch_phase_identity (nDO nP : ℕ) (good recFlag : Bool) (γ : ℂ)
    (hγ : ‖γ‖ ≤ 1)
    (h0 : nDO = 0 → good = true ∧ γ = (-1 : ℂ) ^ nP)
    (hrec : 1 ≤ nDO → good = true → recFlag = true) :
    (if good then γ else 0) =
      ((1 - (nDO : ℝ) - 2 * (nP : ℝ) + corrTerm nDO nP : ℝ) : ℂ) + recTerm nDO good γ ∧
    ‖recTerm nDO good γ‖ ≤ (if recFlag then (1 : ℝ) else 0) := by
  constructor
  · unfold corrTerm recTerm
    by_cases h2 : 2 ≤ nDO + nP
    · by_cases hn0 : nDO = 0
      · subst hn0
        obtain ⟨hgood, hγeq⟩ := h0 rfl
        subst hgood; subst hγeq
        have hnot1 : ¬(1 ≤ 0) := by omega
        have h2' : 2 ≤ nP := by omega
        simp only [↓reduceIte, Nat.cast_zero, sub_zero, zero_add, h2', hnot1, false_and, add_zero]
        push_cast; ring
      · have h1 : 1 ≤ nDO := Nat.pos_of_ne_zero hn0
        simp only [h2, hn0, ↓reduceIte, h1, true_and, add_zero]
        have hcancel : (1 : ℝ) - (nDO : ℝ) - 2 * (nP : ℝ) + ((nDO : ℝ) + 2 * (nP : ℝ) - 1) = 0 := by
          ring
        rw [hcancel, Complex.ofReal_zero, zero_add]
    · have hle : nDO + nP ≤ 1 := by omega
      have hcases : (nDO = 0 ∧ nP = 0) ∨ (nDO = 0 ∧ nP = 1) ∨ (nDO = 1 ∧ nP = 0) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨hgood, hγeq⟩ := h0 rfl
        subst hgood; subst hγeq
        simp [h2]
      · obtain ⟨hgood, hγeq⟩ := h0 rfl
        subst hgood; subst hγeq
        have hnot1 : ¬(1 ≤ 0) := by omega
        simp only [h2, ↓reduceIte, Nat.cast_zero, Nat.cast_one, hnot1, false_and, add_zero, pow_one]
        push_cast; norm_num
      · simp only [h2, ↓reduceIte, Nat.cast_one, Nat.cast_zero, mul_zero, sub_self,
          add_zero, Complex.ofReal_zero, zero_add, le_refl, true_and]
  · unfold recTerm
    split_ifs with h1 h2
    · exact hγ
    · exfalso; exact h2 (hrec h1.1 h1.2)
    · simp
    · simp

private theorem complex_avg_jensen {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1) (A : Ω → ℂ) :
    ‖∑ ω, (w ω : ℂ) * A ω‖ ^ 2 ≤ ∑ ω, w ω * ‖A ω‖ ^ 2 := by
  have htri : ‖∑ ω, (w ω : ℂ) * A ω‖ ≤ ∑ ω, w ω * ‖A ω‖ := by
    calc ‖∑ ω, (w ω : ℂ) * A ω‖
        ≤ ∑ ω, ‖(w ω : ℂ) * A ω‖ := norm_sum_le _ _
      _ = ∑ ω, w ω * ‖A ω‖ := by
          apply Finset.sum_congr rfl; intro ω _
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw ω)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset Ω)
    (fun ω => Real.sqrt (w ω)) (fun ω => Real.sqrt (w ω) * ‖A ω‖)
  have hlhs : ∑ ω, Real.sqrt (w ω) * (Real.sqrt (w ω) * ‖A ω‖) = ∑ ω, w ω * ‖A ω‖ := by
    apply Finset.sum_congr rfl; intro ω _
    rw [← mul_assoc, Real.mul_self_sqrt (hw ω)]
  have hr1 : ∑ ω, (Real.sqrt (w ω)) ^ 2 = 1 := by
    rw [← hsum]; apply Finset.sum_congr rfl; intro ω _; exact Real.sq_sqrt (hw ω)
  have hr2 : ∑ ω, (Real.sqrt (w ω) * ‖A ω‖) ^ 2 = ∑ ω, w ω * ‖A ω‖ ^ 2 := by
    apply Finset.sum_congr rfl; intro ω _
    rw [mul_pow, Real.sq_sqrt (hw ω)]
  rw [hlhs, hr1, one_mul, hr2] at hcs
  have hsq : ‖∑ ω, (w ω : ℂ) * A ω‖ ^ 2 ≤ (∑ ω, w ω * ‖A ω‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  exact le_trans hsq hcs

private theorem coherent_outcome_lower_bound {Ω X : Type*} [Fintype Ω] [Fintype X]
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (a q idealPhase : X → ℂ) (qNorm r κ fDO fP : ℝ)
    (hqNorm : ∀ x, ‖q x‖ = qNorm) (hr : 0 < r) (hκ : 0 ≤ κ)
    (hphase : ∀ x, ‖idealPhase x‖ = 1 / Real.sqrt r)
    (hideal : ‖∑ x, a x * q x * idealPhase x‖ = κ / Real.sqrt r)
    (nDO nP : Ω → X → ℕ) (good recFlag wrong : Ω → X → Bool) (γ wrongTerm : Ω → X → ℂ)
    (hfDO : ∀ x, ∑ ω, w ω * (nDO ω x : ℝ) = fDO)
    (hfP : ∀ x, ∑ ω, w ω * (nP ω x : ℝ) = fP)
    (hgood : ∀ ω x, ‖γ ω x‖ ≤ 1 ∧
      (nDO ω x = 0 → good ω x = true ∧ γ ω x = (-1 : ℂ) ^ nP ω x) ∧
      (1 ≤ nDO ω x → good ω x = true → recFlag ω x = true))
    (hwrong : ∀ ω x, ‖wrongTerm ω x‖ ≤ if wrong ω x then 1 / Real.sqrt r else 0) :
    let g0 := 1 - fDO - 2 * fP
    let e0 := ∑ x, ‖a x‖ * qNorm *
      (∑ ω, w ω * (corrTerm (nDO ω x) (nP ω x) + (if recFlag ω x then 1 else 0) +
        (if wrong ω x then 1 else 0)))
    let Ahat : Ω → ℂ := fun ω =>
      ∑ x, a x * q x * ((if good ω x then γ ω x else 0) * idealPhase x + wrongTerm ω x)
    (1 / r) * (max (g0 * κ - e0) 0) ^ 2 ≤ ∑ ω, w ω * ‖Ahat ω‖ ^ 2 := by
  intro g0 e0 Ahat
  by_cases hpos : 0 ≤ g0 * κ - e0
  · rw [max_eq_left hpos]
    have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
    set AI : ℂ := ∑ x, a x * q x * idealPhase x
    set rem : ℂ := ∑ x, a x * q x *
      ((∑ ω, (w ω : ℂ) * (((corrTerm (nDO ω x) (nP ω x) : ℝ) : ℂ) +
        recTerm (nDO ω x) (good ω x) (γ ω x))) * idealPhase x +
        ∑ ω, (w ω : ℂ) * wrongTerm ω x)
    have havg_eq : ∑ ω, (w ω : ℂ) * Ahat ω = (g0 : ℂ) * AI + rem := by
      have hswap : ∑ ω, (w ω : ℂ) * Ahat ω =
          ∑ x, a x * q x * ((∑ ω, (w ω : ℂ) * (if good ω x then γ ω x else 0)) * idealPhase x +
            ∑ ω, (w ω : ℂ) * wrongTerm ω x) := by
        simp only [Ahat, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro x _
        rw [mul_add, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro ω _; ring
      rw [hswap]
      have hAI : (g0 : ℂ) * AI = ∑ x, a x * q x * ((g0 : ℂ) * idealPhase x) := by
        simp only [AI, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _; ring
      rw [hAI, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro x _
      have hbranch : ∑ ω, (w ω : ℂ) * (if good ω x then γ ω x else 0) =
          (g0 : ℂ) + ∑ ω, (w ω : ℂ) * (((corrTerm (nDO ω x) (nP ω x) : ℝ) : ℂ) +
            recTerm (nDO ω x) (good ω x) (γ ω x)) := by
        have hstep : ∀ ω, (w ω : ℂ) * (if good ω x then γ ω x else 0) =
            ((w ω * (1 - (nDO ω x : ℝ) - 2 * (nP ω x : ℝ)) : ℝ) : ℂ) +
            (w ω : ℂ) * (((corrTerm (nDO ω x) (nP ω x) : ℝ) : ℂ) +
              recTerm (nDO ω x) (good ω x) (γ ω x)) := by
          intro ω
          obtain ⟨h1, h2, h3⟩ := hgood ω x
          have hid := (branch_phase_identity (nDO ω x) (nP ω x) (good ω x) (recFlag ω x) (γ ω x)
            h1 h2 h3).1
          rw [hid]
          push_cast; ring
        simp_rw [hstep, Finset.sum_add_distrib]
        congr 1
        rw [← Complex.ofReal_sum]
        congr 1
        have hlin : ∑ ω, w ω * (1 - (nDO ω x : ℝ) - 2 * (nP ω x : ℝ)) =
            (∑ ω, w ω) - (∑ ω, w ω * (nDO ω x : ℝ)) - 2 * (∑ ω, w ω * (nP ω x : ℝ)) := by
          have : ∀ ω, w ω * (1 - (nDO ω x : ℝ) - 2 * (nP ω x : ℝ)) =
              w ω - w ω * (nDO ω x : ℝ) - 2 * (w ω * (nP ω x : ℝ)) := fun ω => by ring
          simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hlin, hsum, hfDO x, hfP x]
      rw [hbranch]; ring
    -- Bound ‖rem‖ ≤ e0 / √r
    have hrem : ‖rem‖ ≤ e0 / Real.sqrt r := by
      have h1 : ‖rem‖ ≤ ∑ x, ‖a x‖ * qNorm *
          ((1 / Real.sqrt r) *
            ∑ ω, w ω * (corrTerm (nDO ω x) (nP ω x) + (if recFlag ω x then (1 : ℝ) else 0) +
              (if wrong ω x then (1 : ℝ) else 0))) := by
        calc ‖rem‖
            ≤ ∑ x, ‖a x * q x *
                ((∑ ω, (w ω : ℂ) * (((corrTerm (nDO ω x) (nP ω x) : ℝ) : ℂ) +
                  recTerm (nDO ω x) (good ω x) (γ ω x))) * idealPhase x +
                  ∑ ω, (w ω : ℂ) * wrongTerm ω x)‖ := norm_sum_le _ _
          _ ≤ _ := by
              apply Finset.sum_le_sum; intro x _
              rw [norm_mul, norm_mul, hqNorm x]
              apply mul_le_mul_of_nonneg_left _ (by
                have hqn : 0 ≤ qNorm := hqNorm x ▸ norm_nonneg _
                exact mul_nonneg (norm_nonneg _) hqn)
              have hA : ‖(∑ ω, (w ω : ℂ) * (((corrTerm (nDO ω x) (nP ω x) : ℝ) : ℂ) +
                    recTerm (nDO ω x) (good ω x) (γ ω x))) * idealPhase x‖ ≤
                  (1 / Real.sqrt r) * ∑ ω, w ω * (corrTerm (nDO ω x) (nP ω x) +
                    (if recFlag ω x then (1 : ℝ) else 0)) := by
                rw [norm_mul, hphase x, mul_comm]
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                calc ‖∑ ω, (w ω : ℂ) * (((corrTerm (nDO ω x) (nP ω x) : ℝ) : ℂ) +
                        recTerm (nDO ω x) (good ω x) (γ ω x))‖
                    ≤ ∑ ω, ‖(w ω : ℂ) * (((corrTerm (nDO ω x) (nP ω x) : ℝ) : ℂ) +
                        recTerm (nDO ω x) (good ω x) (γ ω x))‖ := norm_sum_le _ _
                  _ ≤ ∑ ω, w ω * (corrTerm (nDO ω x) (nP ω x) +
                        (if recFlag ω x then (1 : ℝ) else 0)) := by
                      apply Finset.sum_le_sum; intro ω _
                      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw ω)]
                      apply mul_le_mul_of_nonneg_left _ (hw ω)
                      obtain ⟨h1, h2, h3⟩ := hgood ω x
                      have hrec_le := (branch_phase_identity (nDO ω x) (nP ω x) (good ω x)
                        (recFlag ω x) (γ ω x) h1 h2 h3).2
                      calc ‖((corrTerm (nDO ω x) (nP ω x) : ℝ) : ℂ) +
                              recTerm (nDO ω x) (good ω x) (γ ω x)‖
                          ≤ ‖((corrTerm (nDO ω x) (nP ω x) : ℝ) : ℂ)‖ +
                            ‖recTerm (nDO ω x) (good ω x) (γ ω x)‖ := norm_add_le _ _
                        _ ≤ corrTerm (nDO ω x) (nP ω x) + (if recFlag ω x then (1 : ℝ) else 0) := by
                            rw [Complex.norm_real, Real.norm_of_nonneg (corrTerm_nonneg _ _)]
                            linarith
              have hB : ‖∑ ω, (w ω : ℂ) * wrongTerm ω x‖ ≤
                  (1 / Real.sqrt r) * ∑ ω, w ω * (if wrong ω x then (1 : ℝ) else 0) := by
                calc ‖∑ ω, (w ω : ℂ) * wrongTerm ω x‖
                    ≤ ∑ ω, ‖(w ω : ℂ) * wrongTerm ω x‖ := norm_sum_le _ _
                  _ ≤ ∑ ω, w ω * (if wrong ω x then 1 / Real.sqrt r else 0) := by
                      apply Finset.sum_le_sum; intro ω _
                      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw ω)]
                      exact mul_le_mul_of_nonneg_left (hwrong ω x) (hw ω)
                  _ = (1 / Real.sqrt r) * ∑ ω, w ω * (if wrong ω x then (1 : ℝ) else 0) := by
                      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ω _
                      split_ifs <;> ring
              calc ‖(∑ ω, (w ω : ℂ) * (((corrTerm (nDO ω x) (nP ω x) : ℝ) : ℂ) +
                      recTerm (nDO ω x) (good ω x) (γ ω x))) * idealPhase x +
                    ∑ ω, (w ω : ℂ) * wrongTerm ω x‖
                  ≤ ‖(∑ ω, (w ω : ℂ) * (((corrTerm (nDO ω x) (nP ω x) : ℝ) : ℂ) +
                      recTerm (nDO ω x) (good ω x) (γ ω x))) * idealPhase x‖ +
                    ‖∑ ω, (w ω : ℂ) * wrongTerm ω x‖ := norm_add_le _ _
                _ ≤ (1 / Real.sqrt r) * ∑ ω, w ω * (corrTerm (nDO ω x) (nP ω x) +
                      (if recFlag ω x then (1 : ℝ) else 0)) +
                    (1 / Real.sqrt r) * ∑ ω, w ω * (if wrong ω x then (1 : ℝ) else 0) := by linarith
                _ = (1 / Real.sqrt r) * ∑ ω, w ω * (corrTerm (nDO ω x) (nP ω x) +
                      (if recFlag ω x then (1 : ℝ) else 0) + (if wrong ω x then (1 : ℝ) else 0)) := by
                    rw [← mul_add, ← Finset.sum_add_distrib]
                    congr 1; apply Finset.sum_congr rfl; intro ω _; ring
      have h2 : (∑ x, ‖a x‖ * qNorm *
          ((1 / Real.sqrt r) *
            ∑ ω, w ω * (corrTerm (nDO ω x) (nP ω x) + (if recFlag ω x then (1 : ℝ) else 0) +
              (if wrong ω x then (1 : ℝ) else 0)))) = e0 / Real.sqrt r := by
        simp only [e0, div_eq_mul_inv, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro x _; ring
      linarith
    -- Reverse triangle inequality
    have hnorm_ge : (g0 * κ - e0) / Real.sqrt r ≤ ‖∑ ω, (w ω : ℂ) * Ahat ω‖ := by
      rw [havg_eq]
      have hrev : ‖(g0 : ℂ) * AI‖ - ‖rem‖ ≤ ‖(g0 : ℂ) * AI + rem‖ := by
        have h1 := norm_add_le ((g0 : ℂ) * AI + rem) (-rem)
        rw [add_neg_cancel_right, norm_neg] at h1
        linarith
      have hAI_norm : ‖(g0 : ℂ) * AI‖ = |g0| * (κ / Real.sqrt r) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hideal]
      have hg0_le : g0 * (κ / Real.sqrt r) ≤ |g0| * (κ / Real.sqrt r) :=
        mul_le_mul_of_nonneg_right (le_abs_self g0) (by positivity)
      have hdiv_eq : (g0 * κ - e0) / Real.sqrt r = g0 * (κ / Real.sqrt r) - e0 / Real.sqrt r := by
        ring
      linarith
    have hsq : ((g0 * κ - e0) / Real.sqrt r) ^ 2 ≤ ‖∑ ω, (w ω : ℂ) * Ahat ω‖ ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hpos hsqrt_pos.le) hnorm_ge 2
    have hsq_eq : ((g0 * κ - e0) / Real.sqrt r) ^ 2 = (1 / r) * (g0 * κ - e0) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hr.le]; ring
    rw [hsq_eq] at hsq
    exact le_trans hsq (complex_avg_jensen w hw hsum Ahat)
  · push Not at hpos
    rw [max_eq_right hpos.le, zero_pow (by norm_num), mul_zero]
    exact Finset.sum_nonneg (fun ω _ => mul_nonneg (hw ω) (sq_nonneg _))

/-- Exact Parseval identity on `ZMod r` for the root-sign last addition (`arXiv:2611.31585` App. B.1 (vi)). -/
private theorem root_sign_parseval (r : ℕ) [NeZero r] (A : ZMod r → ℂ) :
    ∑ u : ZMod r, ‖charHat r A u‖ ^ 2 = ∑ P : ZMod r, ‖A P‖ ^ 2 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast NeZero.pos r
  have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne r
  -- Prove the complex-valued identity and take real parts
  suffices hC : (∑ u : ZMod r, ((‖charHat r A u‖ ^ 2 : ℝ) : ℂ)) =
      ∑ P : ZMod r, ((‖A P‖ ^ 2 : ℝ) : ℂ) by
    have hre := congrArg Complex.re hC
    simpa only [Complex.re_sum, Complex.ofReal_re] using hre
  have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
    intro z
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hnorm_sq]
  -- Expand charHat
  have hexp : ∀ u : ZMod r,
      charHat r A u * starRingEnd ℂ (charHat r A u) =
      ((1 / (r : ℝ) : ℝ) : ℂ) * ∑ P : ZMod r, ∑ Q : ZMod r,
        Complex.exp (2 * Real.pi * Complex.I * ((u.val : ℂ) * ((P.val : ℂ) - (Q.val : ℂ))) / (r : ℂ)) *
          (A P * starRingEnd ℂ (A Q)) := by
    intro u
    unfold charHat
    rw [map_mul, Complex.conj_ofReal, map_sum]
    have hcoeff : ((1 / Real.sqrt (r : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (r : ℝ) : ℝ) : ℂ) =
        ((1 / (r : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1
      rw [one_div_mul_one_div, Real.mul_self_sqrt hr_pos.le]
    have hmul : (((1 / Real.sqrt (r : ℝ) : ℝ) : ℂ) * ∑ P : ZMod r,
        Complex.exp (2 * Real.pi * Complex.I * ((u.val * P.val : ℕ) : ℂ) / (r : ℂ)) * A P) *
      (((1 / Real.sqrt (r : ℝ) : ℝ) : ℂ) * ∑ Q : ZMod r,
        starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((u.val * Q.val : ℕ) : ℂ) / (r : ℂ)) * A Q)) =
      ((1 / (r : ℝ) : ℝ) : ℂ) * ∑ P : ZMod r, ∑ Q : ZMod r,
        (Complex.exp (2 * Real.pi * Complex.I * ((u.val * P.val : ℕ) : ℂ) / (r : ℂ)) *
          starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((u.val * Q.val : ℕ) : ℂ) / (r : ℂ)))) *
          (A P * starRingEnd ℂ (A Q)) := by
      rw [← hcoeff]
      have hsum_prod : (∑ P : ZMod r,
          Complex.exp (2 * Real.pi * Complex.I * ((u.val * P.val : ℕ) : ℂ) / (r : ℂ)) * A P) *
        (∑ Q : ZMod r,
          starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((u.val * Q.val : ℕ) : ℂ) / (r : ℂ)) * A Q)) =
        ∑ P : ZMod r, ∑ Q : ZMod r,
          (Complex.exp (2 * Real.pi * Complex.I * ((u.val * P.val : ℕ) : ℂ) / (r : ℂ)) *
            starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((u.val * Q.val : ℕ) : ℂ) / (r : ℂ)))) *
            (A P * starRingEnd ℂ (A Q)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro P _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro Q _
        rw [map_mul]; ring
      rw [← hsum_prod]; ring
    rw [hmul]
    congr 1; apply Finset.sum_congr rfl; intro P _; apply Finset.sum_congr rfl; intro Q _
    congr 1
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Nat.cast_mul, map_natCast]
    ring
  simp_rw [hexp]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ P : ZMod r, ∑ u : ZMod r, ∑ Q : ZMod r,
      Complex.exp (2 * Real.pi * Complex.I * ((u.val : ℂ) * ((P.val : ℂ) - (Q.val : ℂ))) / (r : ℂ)) *
        (A P * starRingEnd ℂ (A Q)) =
      (r : ℂ) * (A P * starRingEnd ℂ (A P)) := by
    intro P
    rw [Finset.sum_comm]
    have hQ : ∀ Q : ZMod r,
        ∑ u : ZMod r,
          Complex.exp (2 * Real.pi * Complex.I * ((u.val : ℂ) * ((P.val : ℂ) - (Q.val : ℂ))) / (r : ℂ)) *
            (A P * starRingEnd ℂ (A Q)) =
        if Q = P then (r : ℂ) * (A P * starRingEnd ℂ (A P)) else 0 := by
      intro Q
      rw [← Finset.sum_mul]
      by_cases hQP : Q = P
      · subst hQP
        simp only [↓reduceIte, sub_self, mul_zero, zero_div, Complex.exp_zero,
          Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
      · simp only [hQP, ↓reduceIte]
        set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((P.val : ℂ) - (Q.val : ℂ)) / (r : ℂ))
        have hgeom : ∑ u : ZMod r,
            Complex.exp (2 * Real.pi * Complex.I * ((u.val : ℂ) * ((P.val : ℂ) - (Q.val : ℂ))) / (r : ℂ)) =
            ∑ k ∈ Finset.range r, ω ^ k := by
          apply Finset.sum_bij (fun (u : ZMod r) _ => u.val)
          · intro u _; exact Finset.mem_range.2 (ZMod.val_lt u)
          · intro u₁ _ u₂ _ h; exact ZMod.val_injective r h
          · intro k hk
            refine ⟨(k : ZMod r), mem_univ _, ?_⟩
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.1 hk)]
          · intro u _
            rw [← Complex.exp_nat_mul]
            congr 1; ring
        rw [hgeom]
        have hω_ne : ω ≠ 1 := by
          intro h1
          rw [Complex.exp_eq_one_iff] at h1
          obtain ⟨k, hk⟩ := h1
          have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
            simp [Real.pi_ne_zero, Complex.I_ne_zero]
          have hmul : ((P.val : ℂ) - (Q.val : ℂ)) / (r : ℂ) = (k : ℂ) := by
            have : (2 * Real.pi * Complex.I) * (((P.val : ℂ) - (Q.val : ℂ)) / (r : ℂ)) =
                (2 * Real.pi * Complex.I) * (k : ℂ) := by
              calc (2 * Real.pi * Complex.I) * (((P.val : ℂ) - (Q.val : ℂ)) / (r : ℂ))
                  = 2 * Real.pi * Complex.I * ((P.val : ℂ) - (Q.val : ℂ)) / (r : ℂ) := by ring
                _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
                _ = (2 * Real.pi * Complex.I) * (k : ℂ) := by ring
            exact mul_left_cancel₀ h2pi this
          have hdiff : (P.val : ℂ) - (Q.val : ℂ) = (k : ℂ) * (r : ℂ) := by
            have := congrArg (· * (r : ℂ)) hmul
            simpa [div_mul_cancel₀ _ hr_ne] using this
          have hdiffZ : ((P.val : ℤ) - (Q.val : ℤ)) = k * (r : ℤ) := by
            have hre := congrArg Complex.re hdiff
            simp only [Complex.sub_re, Complex.natCast_re, Complex.mul_re, Complex.intCast_re,
              Complex.intCast_im, Complex.natCast_im, mul_zero, sub_zero] at hre
            exact_mod_cast hre
          have hltP : (P.val : ℤ) < (r : ℤ) := by exact_mod_cast ZMod.val_lt P
          have hltQ : (Q.val : ℤ) < (r : ℤ) := by exact_mod_cast ZMod.val_lt Q
          have hnnP : (0 : ℤ) ≤ (P.val : ℤ) := Nat.cast_nonneg _
          have hnnQ : (0 : ℤ) ≤ (Q.val : ℤ) := Nat.cast_nonneg _
          have hk0 : k = 0 := by nlinarith
          rw [hk0, zero_mul] at hdiffZ
          have hPQval : P.val = Q.val := by omega
          exact hQP (ZMod.val_injective r hPQval).symm
        have hω_pow : ω ^ r = 1 := by
          rw [← Complex.exp_nat_mul]
          have hsimp : (r : ℂ) * (2 * Real.pi * Complex.I * ((P.val : ℂ) - (Q.val : ℂ)) / (r : ℂ)) =
              (((P.val : ℤ) - (Q.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
            push_cast
            field_simp [hr_ne]
          rw [hsimp, Complex.exp_int_mul_two_pi_mul_I]
        have hzero : ∑ k ∈ Finset.range r, ω ^ k = 0 := by
          have h := geom_sum_mul ω r
          rw [hω_pow, sub_self] at h
          exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hω_ne)
        rw [hzero, zero_mul]
    simp only [hQ, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
  simp_rw [hinner, ← Finset.mul_sum, ← mul_assoc]
  have hcancel : ((1 / (r : ℝ) : ℝ) : ℂ) * (r : ℂ) = 1 := by
    push_cast; field_simp [hr_ne]
  rw [hcancel, one_mul]

/-- Explicit ideal-run sub-probability coupling (`arXiv:2611.31585` Lemma 2, `lem:coupling`). -/
private theorem ideal_run_coupling {O U : Type*} [Fintype O] [Fintype U] [DecidableEq O]
    (P_I : O → U → ℝ) (hPI_nn : ∀ o u, 0 ≤ P_I o u) (hPI_sum : ∑ o, ∑ u, P_I o u = 1)
    (K : O → U → ℝ) (hK0 : ∀ o u, 0 ≤ K o u) (hK1 : ∀ o u, K o u ≤ 1)
    (P_real : Bool → O → ℝ) (hPr_nn : ∀ b o, 0 ≤ P_real b o)
    (hPr_sum : ∑ b, ∑ o, P_real b o = 1)
    (hbound : ∀ o, ∑ u, P_I o u * K o u ≤ P_real false o) :
    ∃ J : (O × U) → Bool → (Bool × O) → ℝ,
      (∀ x g y, 0 ≤ J x g y) ∧
      (∀ o' u, ∑ g : Bool, ∑ b : Bool, ∑ o : O, J (o', u) g (b, o) = P_I o' u) ∧
      (∀ b o, ∑ o' : O, ∑ u : U, ∑ g : Bool, J (o', u) g (b, o) = P_real b o) ∧
      (∀ o' u, ∑ b : Bool, ∑ o : O, J (o', u) true (b, o) = P_I o' u * K o' u) ∧
      (∀ o' u b o, J (o', u) true (b, o) ≠ 0 → b = false ∧ o = o') := by
  let M : O → ℝ := fun o => ∑ u, P_I o u * K o u
  let goodProb : ℝ := ∑ o, M o
  let res : Bool → O → ℝ := fun b o => P_real b o - (if b then 0 else M o)
  have hres_nn : ∀ b o, 0 ≤ res b o := by
    intro b o
    cases b
    · simp only [res, Bool.false_eq_true, ↓reduceIte]; linarith [hbound o]
    · simp only [res, ↓reduceIte, sub_zero]; exact hPr_nn true o
  have hres_sum : ∑ b : Bool, ∑ o : O, res b o = 1 - goodProb := by
    simp only [res, Finset.sum_sub_distrib, hPr_sum]
    rw [Fintype.sum_bool]
    simp [goodProb]
  have hgood_le : goodProb ≤ 1 := by
    have : 0 ≤ ∑ b : Bool, ∑ o : O, res b o :=
      Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun o _ => hres_nn b o))
    linarith
  have hbad_sum : ∑ o' : O, ∑ u : U, P_I o' u * (1 - K o' u) = 1 - goodProb := by
    have : ∀ o' u, P_I o' u * (1 - K o' u) = P_I o' u - P_I o' u * K o' u := fun o' u => by ring
    simp_rw [this, Finset.sum_sub_distrib, hPI_sum]
    rfl
  let J : (O × U) → Bool → (Bool × O) → ℝ := fun x g y =>
    if g then
      if y.1 = false ∧ y.2 = x.1 then P_I x.1 x.2 * K x.1 x.2 else 0
    else
      if goodProb = 1 then 0 else P_I x.1 x.2 * (1 - K x.1 x.2) * (res y.1 y.2 / (1 - goodProb))
  refine ⟨J, ?_, ?_, ?_, ?_, ?_⟩
  · -- Nonnegativity
    intro ⟨o', u⟩ g ⟨b, o⟩
    cases g
    · simp only [J, Bool.false_eq_true, ↓reduceIte]
      split_ifs with h1
      · exact le_rfl
      · have h1m : 0 < 1 - goodProb := sub_pos.2 (lt_of_le_of_ne hgood_le h1)
        exact mul_nonneg (mul_nonneg (hPI_nn o' u) (sub_nonneg.2 (hK1 o' u)))
          (div_nonneg (hres_nn b o) h1m.le)
    · simp only [J, ↓reduceIte]
      split_ifs
      · exact mul_nonneg (hPI_nn o' u) (hK0 o' u)
      · exact le_rfl
  · -- Ideal marginal
    intro o' u
    rw [Fintype.sum_bool]
    have htrue : ∑ b : Bool, ∑ o : O, J (o', u) true (b, o) = P_I o' u * K o' u := by
      rw [Fintype.sum_bool]
      simp [J]
    have hfalse : ∑ b : Bool, ∑ o : O, J (o', u) false (b, o) = P_I o' u * (1 - K o' u) := by
      by_cases h1 : goodProb = 1
      · have h0 : P_I o' u * (1 - K o' u) = 0 := by
          have hsum0 : ∑ o1 : O, ∑ u1 : U, P_I o1 u1 * (1 - K o1 u1) = 0 := by
            rw [hbad_sum, h1, sub_self]
          have h1' := (Finset.sum_eq_zero_iff_of_nonneg (fun o1 _ =>
            Finset.sum_nonneg (fun u1 _ => mul_nonneg (hPI_nn o1 u1) (sub_nonneg.2 (hK1 o1 u1))))).1
            hsum0 o' (mem_univ o')
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun u1 _ =>
            mul_nonneg (hPI_nn o' u1) (sub_nonneg.2 (hK1 o' u1)))).1 h1' u (mem_univ u)
        simp [J, h1, h0]
      · simp only [J, Bool.false_eq_true, ↓reduceIte, h1]
        have hfact : ∑ b : Bool, ∑ o : O,
            P_I o' u * (1 - K o' u) * (res b o / (1 - goodProb)) =
            P_I o' u * (1 - K o' u) * ((∑ b : Bool, ∑ o : O, res b o) / (1 - goodProb)) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_div]
        rw [hfact, hres_sum, div_self (sub_ne_zero.2 (Ne.symm h1)), mul_one]
    rw [htrue, hfalse]; ring
  · -- Real marginal
    intro b o
    have hsplit : ∑ o' : O, ∑ u : U, ∑ g : Bool, J (o', u) g (b, o) =
        (∑ o' : O, ∑ u : U, J (o', u) true (b, o)) +
        (∑ o' : O, ∑ u : U, J (o', u) false (b, o)) := by
      simp_rw [Fintype.sum_bool, Finset.sum_add_distrib]
    rw [hsplit]
    have htrue : ∑ o' : O, ∑ u : U, J (o', u) true (b, o) = if b then 0 else M o := by
      cases b
      · simp only [J, ↓reduceIte, true_and, Bool.false_eq_true]
        have hswap : ∑ o' : O, ∑ u : U, (if o = o' then P_I o' u * K o' u else 0) =
            ∑ o' : O, (if o' = o then M o' else 0) := by
          apply Finset.sum_congr rfl; intro o' _
          by_cases h : o' = o
          · subst h; simp [M]
          · have h' : o ≠ o' := Ne.symm h; simp [h, h']
        rw [hswap]
        simp only [Finset.sum_ite_eq', mem_univ, ↓reduceIte]
      · simp [J]
    have hfalse : ∑ o' : O, ∑ u : U, J (o', u) false (b, o) = res b o := by
      by_cases h1 : goodProb = 1
      · have h0 : res b o = 0 := by
          have hsum0 : ∑ b1 : Bool, ∑ o1 : O, res b1 o1 = 0 := by rw [hres_sum, h1, sub_self]
          have h1' := (Finset.sum_eq_zero_iff_of_nonneg (fun b1 _ =>
            Finset.sum_nonneg (fun o1 _ => hres_nn b1 o1))).1 hsum0 b (mem_univ b)
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun o1 _ => hres_nn b o1)).1 h1' o (mem_univ o)
        simp [J, h1, h0]
      · simp only [J, Bool.false_eq_true, ↓reduceIte, h1]
        have hfact : ∑ o' : O, ∑ u : U,
            P_I o' u * (1 - K o' u) * (res b o / (1 - goodProb)) =
            (∑ o' : O, ∑ u : U, P_I o' u * (1 - K o' u)) * (res b o / (1 - goodProb)) := by
          simp_rw [← Finset.sum_mul]
        rw [hfact, hbad_sum, mul_div_cancel₀ _ (sub_ne_zero.2 (Ne.symm h1))]
    rw [htrue, hfalse]
    simp only [res]; ring
  · -- Pointwise good-branch law: mass P_I(o', u) K(o', u) on every ideal pair
    intro o' u
    rw [Fintype.sum_bool]
    simp [J]
  · -- On good event, real run is unflagged with outcome o'
    intro o' u b o hne
    simp only [J, ↓reduceIte] at hne
    by_contra h
    exact hne (by simp [h])

@[expose] public section

/-- **Theorem 5.** Coherent outcome lower bound (`arXiv:2611.31585` Lemma 1, `lem:outcome`),
root-sign Parseval identity, and explicit ideal-run sub-probability coupling (`lem:coupling`). -/
theorem coherent_outcome_lower_bound_and_coupling_proof :
    -- (1) Exact branch phase identity and nonnegativity/vanishing of corrTerm
    (∀ nDO nP : ℕ, 0 ≤ corrTerm nDO nP ∧ (nDO + nP ≤ 1 → corrTerm nDO nP = 0)) ∧
    (∀ (nDO nP : ℕ) (good recFlag : Bool) (γ : ℂ), ‖γ‖ ≤ 1 →
        (nDO = 0 → good = true ∧ γ = (-1 : ℂ) ^ nP) →
        (1 ≤ nDO → good = true → recFlag = true) →
        (if good then γ else 0) =
          ((1 - (nDO : ℝ) - 2 * (nP : ℝ) + corrTerm nDO nP : ℝ) : ℂ) + recTerm nDO good γ ∧
        ‖recTerm nDO good γ‖ ≤ (if recFlag then (1 : ℝ) else 0)) ∧
    -- (2) Coherent averaging + Jensen lower bound (Lemma 1)
    (∀ {Ω X : Type} [Fintype Ω] [Fintype X] (w : Ω → ℝ),
        (∀ ω, 0 ≤ w ω) → ∑ ω, w ω = 1 →
        ∀ (a q idealPhase : X → ℂ) (qNorm r κ fDO fP : ℝ),
          (∀ x, ‖q x‖ = qNorm) → 0 < r → 0 ≤ κ →
          (∀ x, ‖idealPhase x‖ = 1 / Real.sqrt r) →
          ‖∑ x, a x * q x * idealPhase x‖ = κ / Real.sqrt r →
          ∀ (nDO nP : Ω → X → ℕ) (good recFlag wrong : Ω → X → Bool) (γ wrongTerm : Ω → X → ℂ),
            (∀ x, ∑ ω, w ω * (nDO ω x : ℝ) = fDO) →
            (∀ x, ∑ ω, w ω * (nP ω x : ℝ) = fP) →
            (∀ ω x, ‖γ ω x‖ ≤ 1 ∧
              (nDO ω x = 0 → good ω x = true ∧ γ ω x = (-1 : ℂ) ^ nP ω x) ∧
              (1 ≤ nDO ω x → good ω x = true → recFlag ω x = true)) →
            (∀ ω x, ‖wrongTerm ω x‖ ≤ if wrong ω x then 1 / Real.sqrt r else 0) →
            let g0 := 1 - fDO - 2 * fP
            let e0 := ∑ x, ‖a x‖ * qNorm *
              (∑ ω, w ω * (corrTerm (nDO ω x) (nP ω x) + (if recFlag ω x then 1 else 0) +
                (if wrong ω x then 1 else 0)))
            let Ahat : Ω → ℂ := fun ω =>
              ∑ x, a x * q x * ((if good ω x then γ ω x else 0) * idealPhase x + wrongTerm ω x)
            (1 / r) * (max (g0 * κ - e0) 0) ^ 2 ≤ ∑ ω, w ω * ‖Ahat ω‖ ^ 2) ∧
    -- (3) Root-sign last addition exact Parseval identity on ZMod r
    (∀ (r : ℕ) [NeZero r] (A : ZMod r → ℂ),
        ∑ u : ZMod r, ‖charHat r A u‖ ^ 2 = ∑ P : ZMod r, ‖A P‖ ^ 2) ∧
    -- (4) Ideal-run sub-probability coupling (Lemma 2, lem:coupling)
    (∀ {O U : Type} [Fintype O] [Fintype U] [DecidableEq O]
        (P_I : O → U → ℝ), (∀ o u, 0 ≤ P_I o u) → ∑ o, ∑ u, P_I o u = 1 →
        ∀ (K : O → U → ℝ), (∀ o u, 0 ≤ K o u) → (∀ o u, K o u ≤ 1) →
        ∀ (P_real : Bool → O → ℝ), (∀ b o, 0 ≤ P_real b o) → ∑ b, ∑ o, P_real b o = 1 →
        (∀ o, ∑ u, P_I o u * K o u ≤ P_real false o) →
        ∃ J : (O × U) → Bool → (Bool × O) → ℝ,
          (∀ x g y, 0 ≤ J x g y) ∧
          (∀ o' u, ∑ g : Bool, ∑ b : Bool, ∑ o : O, J (o', u) g (b, o) = P_I o' u) ∧
          (∀ b o, ∑ o' : O, ∑ u : U, ∑ g : Bool, J (o', u) g (b, o) = P_real b o) ∧
          (∀ o' u, ∑ b : Bool, ∑ o : O, J (o', u) true (b, o) = P_I o' u * K o' u) ∧
          (∀ o' u b o, J (o', u) true (b, o) ≠ 0 → b = false ∧ o = o')) := by
  refine ⟨fun nDO nP => ⟨corrTerm_nonneg nDO nP, corrTerm_eq_zero_of_le_one nDO nP⟩,
          fun nDO nP good recFlag γ hγ h0 hrec =>
            branch_phase_identity nDO nP good recFlag γ hγ h0 hrec,
          ?_,
          fun r _ A => root_sign_parseval r A,
          ?_⟩
  · intro Ω X _ _ w hw hsum a q idealPhase qNorm r κ fDO fP hqNorm hr hκ hphase hideal
      nDO nP good recFlag wrong γ wrongTerm hfDO hfP hgood hwrong
    exact coherent_outcome_lower_bound w hw hsum a q idealPhase qNorm r κ fDO fP hqNorm hr hκ
      hphase hideal nDO nP good recFlag wrong γ wrongTerm hfDO hfP hgood hwrong
  · intro O U _ _ _ P_I hPI_nn hPI_sum K hK0 hK1 P_real hPr_nn hPr_sum hbound
    exact ideal_run_coupling P_I hPI_nn hPI_sum K hK0 hK1 P_real hPr_nn hPr_sum hbound

end

end ShorECDLPLimits
