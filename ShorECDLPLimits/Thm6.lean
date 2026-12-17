/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import ShorECDLPLimits.Defs
import Mathlib

/-!
# Theorem 6 — Flagged-run decoder certification and harness dominance

Formalizes `arXiv:2611.31585` Theorem 3 and Appendix B.3–B.4:
1. Exact without-replacement miss-probability monotonicity in `M` (`missProb M₁ A (min tries M₁) ≤
   missProb M₂ A (min tries M₂)` for `A ≤ M₁ ≤ M₂`), yielding flagging monotonicity
   `decoderMiss need tries (b - 1) (R' - 1) ≤ decoderMiss need tries b R'`;
2. Exact binomial stochastic dominance (`p₁ ≤ p₂ ⇒ E_{Bin(k, p₂)}[g] ≤ E_{Bin(k, p₁)}[g]` for
   nonincreasing `g`) and multinomial worst-case dominance (`φ_LB ≤ φ ≤ Δ₀ ⇒
   multExp R φ (Δ₀ - φ) h ≤ multExp R φ_LB (Δ₀ - φ_LB) h`);
3. Theorem 3 multinomial decoder failure bound and harness dominance for arbitrary good-subset
   decoding count `D`.
-/

namespace ShorECDLPLimits

open scoped BigOperators
open Finset

private theorem choose_succ_mul_sub (n k : ℕ) (hk : k ≤ n) :
    (n + 1 - k) * Nat.choose (n + 1) k = (n + 1) * Nat.choose n k := by
  have h1 := Nat.choose_mul_succ_eq n k
  -- h1 : n.choose k * (n + 1) = (n + 1).choose k * (n + 1 - k)? Let's derive via factorial directly!
  have hfac1 : Nat.choose n k * (Nat.factorial k * Nat.factorial (n - k)) = Nat.factorial n := by
    rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hk
  have hfac2 : Nat.choose (n + 1) k * (Nat.factorial k * Nat.factorial (n + 1 - k)) =
      Nat.factorial (n + 1) := by
    rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial (Nat.le_succ_of_le hk)
  have hsub : n + 1 - k = (n - k) + 1 := by omega
  have hpos : 0 < Nat.factorial k * Nat.factorial (n - k) := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc (n + 1 - k) * Nat.choose (n + 1) k * (Nat.factorial k * Nat.factorial (n - k))
      = Nat.choose (n + 1) k * (Nat.factorial k * ((n - k + 1) * Nat.factorial (n - k))) := by
        rw [hsub]; ring
    _ = Nat.choose (n + 1) k * (Nat.factorial k * Nat.factorial (n + 1 - k)) := by
        rw [hsub, ← Nat.factorial_succ]
    _ = Nat.factorial (n + 1) := hfac2
    _ = (n + 1) * Nat.factorial n := Nat.factorial_succ n
    _ = (n + 1) * (Nat.choose n k * (Nat.factorial k * Nat.factorial (n - k))) := by rw [hfac1]
    _ = (n + 1) * Nat.choose n k * (Nat.factorial k * Nat.factorial (n - k)) := by ring

private theorem missProb_step_nat (M A T : ℕ) (hA : A ≤ M) (hT : T ≤ M) :
    Nat.choose (M - A) T * Nat.choose (M + 1) T ≤ Nat.choose (M + 1 - A) T * Nat.choose M T := by
  by_cases hMA : T ≤ M - A
  · have hpos : 0 < (M + 1 - T) * (M + 1 - A) := by
      have h1 : 0 < M + 1 - T := by omega
      have h2 : 0 < M + 1 - A := by omega
      exact Nat.mul_pos h1 h2
    apply Nat.le_of_mul_le_mul_left _ hpos
    have hc1 := choose_succ_mul_sub M T hT
    have hc2 := choose_succ_mul_sub (M - A) T hMA
    have hsub : M - A + 1 = M + 1 - A := by omega
    rw [hsub] at hc2
    have hL : (M + 1 - T) * (M + 1 - A) * (Nat.choose (M - A) T * Nat.choose (M + 1) T) =
        ((M + 1 - A - T) * (M + 1)) * (Nat.choose (M + 1 - A) T * Nat.choose M T) := by
      calc (M + 1 - T) * (M + 1 - A) * (Nat.choose (M - A) T * Nat.choose (M + 1) T)
          = ((M + 1 - A) * Nat.choose (M - A) T) * ((M + 1 - T) * Nat.choose (M + 1) T) := by ring
        _ = ((M + 1 - A - T) * Nat.choose (M + 1 - A) T) * ((M + 1) * Nat.choose M T) := by
            rw [← hc2, hc1]
        _ = ((M + 1 - A - T) * (M + 1)) * (Nat.choose (M + 1 - A) T * Nat.choose M T) := by ring
    rw [hL]
    apply Nat.mul_le_mul_right
    have hZ : (((M + 1 - A - T) * (M + 1) : ℕ) : ℤ) ≤ (((M + 1 - T) * (M + 1 - A) : ℕ) : ℤ) := by
      have h1 : ((M + 1 - A - T : ℕ) : ℤ) = (M : ℤ) + 1 - (A : ℤ) - (T : ℤ) := by omega
      have h2 : ((M + 1 - T : ℕ) : ℤ) = (M : ℤ) + 1 - (T : ℤ) := by omega
      have h3 : ((M + 1 - A : ℕ) : ℤ) = (M : ℤ) + 1 - (A : ℤ) := by omega
      rw [Nat.cast_mul, Nat.cast_mul, h1, h2, h3]
      push_cast
      nlinarith
    exact_mod_cast hZ
  · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
    exact Nat.zero_le _

private theorem missProb_mono_step (M A T : ℕ) (hA : A ≤ M) (hT : T ≤ M) :
    missProb M A T ≤ missProb (M + 1) A T := by
  unfold missProb
  have hp1 : (0 : ℝ) < (Nat.choose M T : ℝ) := by exact_mod_cast Nat.choose_pos hT
  have hp2 : (0 : ℝ) < (Nat.choose (M + 1) T : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_succ_of_le hT)
  rw [div_le_div_iff₀ hp1 hp2]
  exact_mod_cast missProb_step_nat M A T hA hT

private theorem missProb_mono_same_T (M₁ M₂ A T : ℕ) (hM : M₁ ≤ M₂) (hA : A ≤ M₁) (hT : T ≤ M₁) :
    missProb M₁ A T ≤ missProb M₂ A T := by
  induction M₂, hM using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    exact le_trans ih (missProb_mono_step m A T (le_trans hA hm) (le_trans hT hm))

/-- Exact monotonicity of `missProb M A (min tries M)` in `M` for fixed `A ≤ M₁ ≤ M₂`. -/
private theorem missProb_mono_M (M₁ M₂ A tries : ℕ) (hM : M₁ ≤ M₂) (hA : A ≤ M₁) :
    missProb M₁ A (min tries M₁) ≤ missProb M₂ A (min tries M₂) := by
  by_cases htr : M₁ ≤ tries
  · rw [min_eq_right htr]
    by_cases hA0 : A = 0
    · subst hA0
      unfold missProb
      simp only [Nat.sub_zero]
      have h1 : (0 : ℝ) < (Nat.choose M₁ M₁ : ℝ) := by exact_mod_cast Nat.choose_pos le_rfl
      have h2 : (0 : ℝ) < (Nat.choose M₂ (min tries M₂) : ℝ) := by
        exact_mod_cast Nat.choose_pos (Nat.min_le_right tries M₂)
      rw [div_self (ne_of_gt h1), div_self (ne_of_gt h2)]
    · have hlt : M₁ - A < M₁ := by omega
      unfold missProb
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_div]
      positivity
  · have htr1 : tries ≤ M₁ := by omega
    have htr2 : tries ≤ M₂ := le_trans htr1 hM
    rw [min_eq_left htr1, min_eq_left htr2]
    exact missProb_mono_same_T M₁ M₂ A tries hM hA htr1

/-- Flagging one bad run never increases the without-replacement miss probability. -/
private theorem decoderMiss_flag_mono (need tries b R' : ℕ) (hb1 : 1 ≤ b) (hbR : b ≤ R') :
    decoderMiss need tries (b - 1) (R' - 1) ≤ decoderMiss need tries b R' := by
  unfold decoderMiss
  have hsub : R' - 1 - (b - 1) = R' - b := by omega
  rw [hsub]
  apply missProb_mono_M
  · exact Nat.choose_le_choose need (Nat.sub_le R' 1)
  · exact Nat.choose_le_choose need (by omega)

/-- Binomial expectation recurrence on `range (k + 2)`. -/
private theorem binomExp_succ (k : ℕ) (p : ℝ) (g : ℕ → ℝ) :
    ∑ j ∈ range (k + 2), (Nat.choose (k + 1) j : ℝ) * p ^ j * (1 - p) ^ (k + 1 - j) * g j =
      p * (∑ j ∈ range (k + 1), (Nat.choose k j : ℝ) * p ^ j * (1 - p) ^ (k - j) * g (j + 1)) +
      (1 - p) * (∑ j ∈ range (k + 1), (Nat.choose k j : ℝ) * p ^ j * (1 - p) ^ (k - j) * g j) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
  have hsplit : ∀ j ∈ range (k + 1),
      (Nat.choose (k + 1) (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (k + 1 - (j + 1)) * g (j + 1) =
      p * ((Nat.choose k j : ℝ) * p ^ j * (1 - p) ^ (k - j) * g (j + 1)) +
      (1 - p) * ((Nat.choose k (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (k - (j + 1)) * g (j + 1)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Nat.choose_succ_succ, Nat.cast_add]
    have hsub1 : k + 1 - (j + 1) = k - j := by omega
    rw [hsub1]
    by_cases hjk : j = k
    · subst hjk
      simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.sub_self,
        pow_zero, mul_one, pow_succ]
      ring
    · have hpow : (1 - p) ^ (k - j) = (1 - p) * (1 - p) ^ (k - (j + 1)) := by
        rw [show k - j = (k - (j + 1)) + 1 by omega, pow_succ]; ring
      rw [hpow, pow_succ]
      ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have htail : (1 - p) * (∑ j ∈ range (k + 1), (Nat.choose k j : ℝ) * p ^ j * (1 - p) ^ (k - j) * g j) =
      (1 - p) * (∑ j ∈ range (k + 1), (Nat.choose k (j + 1) : ℝ) * p ^ (j + 1) *
        (1 - p) ^ (k - (j + 1)) * g (j + 1)) + (1 - p) ^ (k + 1) * g 0 := by
    rw [Finset.sum_range_succ' (fun j => (Nat.choose k j : ℝ) * p ^ j * (1 - p) ^ (k - j) * g j)]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
    rw [Finset.sum_range_succ (fun j => (Nat.choose k (j + 1) : ℝ) * p ^ (j + 1) *
      (1 - p) ^ (k - (j + 1)) * g (j + 1))]
    simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
    rw [mul_add, ← mul_assoc, ← pow_succ']
  linarith

/-- Binomial stochastic dominance: increasing `p` lowers `E_{Bin(k, p)}[g]` for nonincreasing `g`. -/
private theorem binomExp_anti (k : ℕ) (p₁ p₂ : ℝ) (hp1 : 0 ≤ p₁) (hp12 : p₁ ≤ p₂) (hp2 : p₂ ≤ 1)
    (g : ℕ → ℝ) (hg : ∀ j, j < k → g (j + 1) ≤ g j) :
    ∑ j ∈ range (k + 1), (Nat.choose k j : ℝ) * p₂ ^ j * (1 - p₂) ^ (k - j) * g j ≤
      ∑ j ∈ range (k + 1), (Nat.choose k j : ℝ) * p₁ ^ j * (1 - p₁) ^ (k - j) * g j := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    rw [binomExp_succ, binomExp_succ]
    have hstep1 : ∑ j ∈ range (k + 1), (Nat.choose k j : ℝ) * p₂ ^ j * (1 - p₂) ^ (k - j) * g (j + 1) ≤
        ∑ j ∈ range (k + 1), (Nat.choose k j : ℝ) * p₂ ^ j * (1 - p₂) ^ (k - j) * g j := by
      apply Finset.sum_le_sum; intro j hj
      rw [Finset.mem_range] at hj
      have hwt : 0 ≤ (Nat.choose k j : ℝ) * p₂ ^ j * (1 - p₂) ^ (k - j) := by
        have h1 : 0 ≤ p₂ := le_trans hp1 hp12
        have h2 : 0 ≤ 1 - p₂ := sub_nonneg.2 hp2
        positivity
      exact mul_le_mul_of_nonneg_left (hg j hj) hwt
    have ih1 := ih (fun j => g (j + 1)) (fun j hj => hg (j + 1) (by omega))
    have ih2 := ih g (fun j hj => hg j (by omega))
    have hmid :
        p₂ * (∑ j ∈ range (k + 1), (Nat.choose k j : ℝ) * p₂ ^ j * (1 - p₂) ^ (k - j) * g (j + 1)) +
        (1 - p₂) * (∑ j ∈ range (k + 1), (Nat.choose k j : ℝ) * p₂ ^ j * (1 - p₂) ^ (k - j) * g j) ≤
        p₁ * (∑ j ∈ range (k + 1), (Nat.choose k j : ℝ) * p₂ ^ j * (1 - p₂) ^ (k - j) * g (j + 1)) +
        (1 - p₁) * (∑ j ∈ range (k + 1), (Nat.choose k j : ℝ) * p₂ ^ j * (1 - p₂) ^ (k - j) * g j) := by
      nlinarith
    have h1p1 : 0 ≤ 1 - p₁ := by linarith
    nlinarith

/-- Reindexing multinomial expectation by total non-good runs `k = nF + nN` and conditional `Bin(k, φ/Δ₀)`. -/
private theorem multExp_eq_binom_nested (R : ℕ) (φ Δ₀ : ℝ) (hΔ : 0 < Δ₀) (h : ℕ → ℕ → ℝ) :
    multExp R φ (Δ₀ - φ) h =
      ∑ k ∈ range (R + 1), (Nat.choose R k : ℝ) * Δ₀ ^ k * (1 - Δ₀) ^ (R - k) *
        (∑ nF ∈ range (k + 1), (Nat.choose k nF : ℝ) *
          (φ / Δ₀) ^ nF * (1 - φ / Δ₀) ^ (k - nF) * h nF (k - nF)) := by
  unfold multExp multProb
  -- Express both double sums over the triangle `{(nF, nN) | nF + nN ≤ R}`
  let T := (range (R + 1)).sigma (fun nF => range (R + 1 - nF))
  let T' := (range (R + 1)).sigma (fun k => range (k + 1))
  have hLhs :
      (∑ nF ∈ range (R + 1), ∑ nN ∈ range (R + 1 - nF),
        (Nat.choose R nF * Nat.choose (R - nF) nN : ℝ) *
          φ ^ nF * (Δ₀ - φ) ^ nN * (1 - φ - (Δ₀ - φ)) ^ (R - nF - nN) * h nF nN) =
      ∑ p ∈ T, (Nat.choose R p.1 * Nat.choose (R - p.1) p.2 : ℝ) *
        φ ^ p.1 * (Δ₀ - φ) ^ p.2 * (1 - φ - (Δ₀ - φ)) ^ (R - p.1 - p.2) * h p.1 p.2 := by
    exact (Finset.sum_sigma (range (R + 1)) (fun nF => range (R + 1 - nF))
      (fun p => (Nat.choose R p.1 * Nat.choose (R - p.1) p.2 : ℝ) *
        φ ^ p.1 * (Δ₀ - φ) ^ p.2 * (1 - φ - (Δ₀ - φ)) ^ (R - p.1 - p.2) * h p.1 p.2)).symm
  rw [hLhs]
  have hRhs :
      (∑ k ∈ range (R + 1), (Nat.choose R k : ℝ) * Δ₀ ^ k * (1 - Δ₀) ^ (R - k) *
        (∑ nF ∈ range (k + 1), (Nat.choose k nF : ℝ) *
          (φ / Δ₀) ^ nF * (1 - φ / Δ₀) ^ (k - nF) * h nF (k - nF))) =
      ∑ p ∈ T', (Nat.choose R p.1 : ℝ) * Δ₀ ^ p.1 * (1 - Δ₀) ^ (R - p.1) *
        ((Nat.choose p.1 p.2 : ℝ) * (φ / Δ₀) ^ p.2 * (1 - φ / Δ₀) ^ (p.1 - p.2) * h p.2 (p.1 - p.2)) := by
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.mul_sum]
  rw [hRhs]
  apply Finset.sum_nbij' (fun p => ⟨p.1 + p.2, p.1⟩) (fun q => ⟨q.2, q.1 - q.2⟩)
  · intro p hp
    simp only [T, T', mem_sigma, mem_range] at hp ⊢
    omega
  · intro q hq
    simp only [T, T', mem_sigma, mem_range] at hq ⊢
    omega
  · rintro ⟨a, b⟩ hp
    simp only [T, mem_sigma, mem_range] at hp
    simp only [Sigma.mk.inj_iff, heq_eq_eq]
    exact ⟨trivial, by omega⟩
  · rintro ⟨a, b⟩ hq
    simp only [T', mem_sigma, mem_range] at hq
    simp only [Sigma.mk.inj_iff, heq_eq_eq]
    exact ⟨by omega, trivial⟩
  · intro p hp
    simp only [T, mem_sigma, mem_range] at hp
    dsimp only
    have hsub1 : p.1 + p.2 - p.1 = p.2 := by omega
    have hsub2 : R - p.1 - p.2 = R - (p.1 + p.2) := by omega
    rw [hsub1, hsub2]
    have hchoose : Nat.choose R p.1 * Nat.choose (R - p.1) p.2 =
        Nat.choose R (p.1 + p.2) * Nat.choose (p.1 + p.2) p.1 := by
      have h1 := Nat.choose_mul (n := R) (show p.1 ≤ p.1 + p.2 by omega)
      rw [hsub1] at h1
      simpa [mul_comm] using h1.symm
    have hchooseR : (Nat.choose R p.1 : ℝ) * (Nat.choose (R - p.1) p.2 : ℝ) =
        (Nat.choose R (p.1 + p.2) : ℝ) * (Nat.choose (p.1 + p.2) p.1 : ℝ) := by
      exact_mod_cast hchoose
    have hpow : Δ₀ ^ (p.1 + p.2) * ((φ / Δ₀) ^ p.1 * (1 - φ / Δ₀) ^ p.2) =
        φ ^ p.1 * (Δ₀ - φ) ^ p.2 := by
      have h1m : 1 - φ / Δ₀ = (Δ₀ - φ) / Δ₀ := by field_simp [ne_of_gt hΔ]
      rw [h1m, pow_add, div_pow, div_pow]
      field_simp [ne_of_gt hΔ]
    have h1Δ : 1 - φ - (Δ₀ - φ) = 1 - Δ₀ := by ring
    rw [h1Δ]
    calc (Nat.choose R p.1 * Nat.choose (R - p.1) p.2 : ℝ) *
            φ ^ p.1 * (Δ₀ - φ) ^ p.2 * (1 - Δ₀) ^ (R - (p.1 + p.2)) * h p.1 p.2
        = ((Nat.choose R p.1 : ℝ) * (Nat.choose (R - p.1) p.2 : ℝ)) *
            (φ ^ p.1 * (Δ₀ - φ) ^ p.2) * (1 - Δ₀) ^ (R - (p.1 + p.2)) * h p.1 p.2 := by ring
      _ = ((Nat.choose R (p.1 + p.2) : ℝ) * (Nat.choose (p.1 + p.2) p.1 : ℝ)) *
            (Δ₀ ^ (p.1 + p.2) * ((φ / Δ₀) ^ p.1 * (1 - φ / Δ₀) ^ p.2)) *
            (1 - Δ₀) ^ (R - (p.1 + p.2)) * h p.1 p.2 := by rw [hchooseR, hpow]
      _ = (Nat.choose R (p.1 + p.2) : ℝ) * Δ₀ ^ (p.1 + p.2) * (1 - Δ₀) ^ (R - (p.1 + p.2)) *
            ((Nat.choose (p.1 + p.2) p.1 : ℝ) * (φ / Δ₀) ^ p.1 *
              (1 - φ / Δ₀) ^ p.2 * h p.1 p.2) := by ring

/-- Multinomial stochastic dominance under flagging (`φ ≥ φ_LB`). -/
private theorem multExp_flag_dominance (R : ℕ) (φ_LB φ Δ₀ : ℝ)
    (h0 : 0 ≤ φ_LB) (hφ : φ_LB ≤ φ) (hΔ : φ ≤ Δ₀) (h1 : Δ₀ ≤ 1)
    (h : ℕ → ℕ → ℝ)
    (hanti : ∀ nF nN : ℕ, nF + nN ≤ R → 1 ≤ nN → h (nF + 1) (nN - 1) ≤ h nF nN) :
    multExp R φ (Δ₀ - φ) h ≤ multExp R φ_LB (Δ₀ - φ_LB) h := by
  by_cases hΔ0 : Δ₀ = 0
  · have hφ0 : φ = 0 := by linarith
    have hLB0 : φ_LB = 0 := by linarith
    subst hΔ0; subst hφ0; subst hLB0; exact le_rfl
  · have hΔpos : 0 < Δ₀ := lt_of_le_of_ne (by linarith) (Ne.symm hΔ0)
    rw [multExp_eq_binom_nested R φ Δ₀ hΔpos h, multExp_eq_binom_nested R φ_LB Δ₀ hΔpos h]
    apply Finset.sum_le_sum; intro k hk
    rw [Finset.mem_range] at hk
    have hwt : 0 ≤ (Nat.choose R k : ℝ) * Δ₀ ^ k * (1 - Δ₀) ^ (R - k) := by
      have h1Δ : 0 ≤ 1 - Δ₀ := sub_nonneg.2 h1
      positivity
    apply mul_le_mul_of_nonneg_left _ hwt
    apply binomExp_anti k (φ_LB / Δ₀) (φ / Δ₀)
      (div_nonneg h0 hΔpos.le)
      (div_le_div_of_nonneg_right hφ hΔpos.le)
      ((div_le_one hΔpos).2 hΔ)
      (fun nF => h nF (k - nF))
    intro j hj
    have hsub : k - (j + 1) = (k - j) - 1 := by omega
    rw [hsub]
    exact hanti j (k - j) (by omega) (by omega)

@[expose] public section

/-- **Theorem 6.** Flagged-run decoder certification and harness dominance (`arXiv:2611.31585`
Theorem 3 & App. B.3–B.4): exact without-replacement flagging monotonicity, multinomial worst-case
flagging dominance, Theorem 3 failure bound, and arbitrary good-subset count harness dominance. -/
theorem flagged_run_decoder_certification_proof :
    -- (1) Exact monotonicity of without-replacement miss probability in M (for fixed A ≤ M₁ ≤ M₂)
    (∀ M₁ M₂ A tries : ℕ, M₁ ≤ M₂ → A ≤ M₁ →
        missProb M₁ A (min tries M₁) ≤ missProb M₂ A (min tries M₂)) ∧
    -- (2) Flagging monotonicity: q(b - 1, R' - 1) ≤ q(b, R')
    (∀ need tries b R' : ℕ, 1 ≤ b → b ≤ R' →
        decoderMiss need tries (b - 1) (R' - 1) ≤ decoderMiss need tries b R') ∧
    -- (3) Theorem 3 multinomial bound & worst-case flagging dominance (φ ≥ φ_LB)
    (∀ (R need tries : ℕ) (φ_LB φ Δ₀ f_good P_fail : ℝ),
        0 ≤ φ_LB → φ_LB ≤ φ → φ ≤ Δ₀ → Δ₀ ≤ 1 →
        P_fail ≤ multExp R φ (Δ₀ - φ) (fun nF nN => decoderMiss need tries nN (R - nF)) + f_good →
        P_fail ≤ multExp R φ_LB (Δ₀ - φ_LB) (fun nF nN => decoderMiss need tries nN (R - nF)) + f_good) ∧
    -- (4) Harness dominance for arbitrary good-subset decoding count D (App. B.4)
    (∀ (R need tries : ℕ) (φ_LB φ Δ₀ : ℝ) (D : ℕ → ℕ),
        0 ≤ φ_LB → φ_LB ≤ φ → φ ≤ Δ₀ → Δ₀ ≤ 1 →
        (∀ k, k ≤ R → D k ≤ Nat.choose (R - k) need) →
        multExp R φ (Δ₀ - φ)
            (fun nF nN => missProb (Nat.choose (R - nF) need) (D (nF + nN))
              (min tries (Nat.choose (R - nF) need))) ≤
          multExp R φ_LB (Δ₀ - φ_LB)
            (fun nF nN => missProb (Nat.choose (R - nF) need) (D (nF + nN))
              (min tries (Nat.choose (R - nF) need)))) := by
  refine ⟨missProb_mono_M, decoderMiss_flag_mono, ?_, ?_⟩
  · intro R need tries φ_LB φ Δ₀ f_good P_fail h0 hφ hΔ h1 hP
    have hdom := multExp_flag_dominance R φ_LB φ Δ₀ h0 hφ hΔ h1
      (fun nF nN => decoderMiss need tries nN (R - nF))
      (fun nF nN hle hnN => by
        have hsub : R - (nF + 1) = (R - nF) - 1 := by omega
        rw [hsub]
        exact decoderMiss_flag_mono need tries nN (R - nF) hnN (by omega))
    linarith
  · intro R need tries φ_LB φ Δ₀ D h0 hφ hΔ h1 hD
    apply multExp_flag_dominance R φ_LB φ Δ₀ h0 hφ hΔ h1
    intro nF nN hle hnN
    have hsum_eq : (nF + 1) + (nN - 1) = nF + nN := by omega
    rw [hsum_eq]
    apply missProb_mono_M
    · exact Nat.choose_le_choose need (by omega)
    · exact le_trans (hD (nF + nN) hle) (Nat.choose_le_choose need (by omega))

end

end ShorECDLPLimits
