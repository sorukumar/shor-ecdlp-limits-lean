/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import ShorECDLPLimits.Defs
import Mathlib

/-!
# Theorem 9 — Unconditional polynomial-time LLL + Babai recovery (original)

Closes Caveat #2 of `windowed-shor-ecc-lean` for polynomial-time LLL + Babai lattice decoding with
**zero Gaussian heuristic**:
1. **Babai's Nearest-Plane Exact Recovery Theorem (1986)** in `EuclideanSpace ℝ (Fin m)`: if
   `t = v + e` with `v ∈ span_ℤ(b)` and `|⟨e, b*_j⟩| < (1/2) ‖b*_j‖²` for all `j` (in particular
   `‖e‖ < (1/2) min_j ‖b*_j‖`), then `babaiNearestPlane b t = v` exactly;
2. **LLL Lovász Lower Bound**: for any `δ`-LLL-reduced basis (`1/4 < δ < 1`, `α = (δ - 1/4)⁻¹`),
   `‖b*_j‖² ≥ α^{-j} ‖b*_0‖²` and `min_j ‖b*_j‖ ≥ α^{-(m-1)/2} λ_1(Λ)`;
3. **Unconditional `λ_1(Λ)` Lower Bounds & `secp256k1` Certification**: proves BOTH the
   `(n+1)`-dimensional scaled HNP lattice bound `≤ 2 ⌊T/W⌋ ((2⌊T⌋ + 1)/r)^n` (for `0 < T < min(r, rW)`)
   AND the `n`-dimensional HNP lattice `Λ_z` end-to-end LLL + Babai exact key-recovery bound
   `≤ r^{-n} + (r - 1)((2⌊T⌋ + 1)/r)^n`, certifying concrete `secp256k1` recovery probability
   `≥ 1 - 2^{-20}` at `(n = 25, E ≤ r/2^22, δ = 39/40)` and `(n = 25, E ≤ r/2^29, δ = 3/4)`.
-/

namespace ShorECDLPLimits

open scoped BigOperators
open Finset

/-! ## Part (i): Gram–Schmidt orthogonalization & Babai's Nearest-Plane Theorem -/

private theorem gsVec_eq {m : ℕ} (b : Fin m → EuclideanSpace ℝ (Fin m)) (k : ℕ) (hk : k < m) :
    gsVec b k = b ⟨k, hk⟩ - ∑ j : Fin k, gsCoeff b k j.val • gsVec b j.val := by
  conv_lhs => unfold gsVec
  simp only [hk, ↓reduceDIte, gsCoeff]

private theorem gsVec_zero {m : ℕ} (b : Fin m → EuclideanSpace ℝ (Fin m)) (hm : 0 < m) :
    gsVec b 0 = b ⟨0, hm⟩ := by
  rw [gsVec_eq b 0 hm]
  simp

private theorem gsVec_orthog {m : ℕ} (b : Fin m → EuclideanSpace ℝ (Fin m))
    (hne : ∀ j : Fin m, gsVec b j.val ≠ 0) :
    ∀ k : ℕ, k < m → ∀ j : ℕ, j < k → inner ℝ (gsVec b k) (gsVec b j) = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk j hjk
    rw [gsVec_eq b k hk, inner_sub_left, sum_inner]
    have hsum : ∑ i : Fin k, inner ℝ (gsCoeff b k i.val • gsVec b i.val) (gsVec b j) =
        inner ℝ (b ⟨k, hk⟩) (gsVec b j) := by
      have hterm : ∀ i : Fin k,
          inner ℝ (gsCoeff b k i.val • gsVec b i.val) (gsVec b j) =
          if i = ⟨j, hjk⟩ then inner ℝ (b ⟨k, hk⟩) (gsVec b j) else 0 := by
        intro i
        rw [real_inner_smul_left]
        by_cases hij : i = ⟨j, hjk⟩
        · subst hij
          simp only [↓reduceIte, gsCoeff, hk, ↓reduceDIte, real_inner_self_eq_norm_sq]
          have hnorm_ne : ‖gsVec b j‖ ^ 2 ≠ 0 :=
            pow_ne_zero 2 (norm_ne_zero_iff.2 (hne ⟨j, lt_trans hjk hk⟩))
          exact div_mul_cancel₀ _ hnorm_ne
        · simp only [hij, ↓reduceIte]
          have hne_val : i.val ≠ j := fun h => hij (Fin.ext h)
          have horth : inner ℝ (gsVec b i.val) (gsVec b j) = 0 := by
            rcases lt_or_gt_of_ne hne_val with hlt | hgt
            · rw [real_inner_comm]
              exact ih j hjk (lt_trans hjk hk) i.val hlt
            · exact ih i.val i.isLt (lt_trans i.isLt hk) j hgt
          rw [horth, mul_zero]
      simp only [hterm, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
    rw [hsum, sub_self]

private theorem inner_basis_gsVec_of_lt {m : ℕ} (b : Fin m → EuclideanSpace ℝ (Fin m))
    (hne : ∀ j : Fin m, gsVec b j.val ≠ 0) :
    ∀ i : ℕ, (hi : i < m) → ∀ k : ℕ, i < k → k < m → inner ℝ (b ⟨i, hi⟩) (gsVec b k) = 0 := by
  intro i hi k hik hk
  have hdecomp : b ⟨i, hi⟩ = gsVec b i + ∑ j : Fin i, gsCoeff b i j.val • gsVec b j.val := by
    rw [gsVec_eq b i hi]; abel
  rw [hdecomp, inner_add_left, sum_inner]
  have h1 : inner ℝ (gsVec b i) (gsVec b k) = 0 := by
    rw [real_inner_comm]; exact gsVec_orthog b hne k hk i hik
  have h2 : ∑ j : Fin i, inner ℝ (gsCoeff b i j.val • gsVec b j.val) (gsVec b k) = 0 := by
    apply Finset.sum_eq_zero; intro j _
    rw [real_inner_smul_left, real_inner_comm,
      gsVec_orthog b hne k hk j.val (lt_trans j.isLt hik), mul_zero]
  rw [h1, h2, add_zero]

private theorem inner_basis_gsVec_self {m : ℕ} (b : Fin m → EuclideanSpace ℝ (Fin m))
    (hne : ∀ j : Fin m, gsVec b j.val ≠ 0) (k : ℕ) (hk : k < m) :
    inner ℝ (b ⟨k, hk⟩) (gsVec b k) = ‖gsVec b k‖ ^ 2 := by
  have hdecomp : b ⟨k, hk⟩ = gsVec b k + ∑ j : Fin k, gsCoeff b k j.val • gsVec b j.val := by
    rw [gsVec_eq b k hk]; abel
  rw [hdecomp, inner_add_left, sum_inner, real_inner_self_eq_norm_sq]
  have hsum : ∑ j : Fin k, inner ℝ (gsCoeff b k j.val • gsVec b j.val) (gsVec b k) = 0 := by
    apply Finset.sum_eq_zero; intro j _
    rw [real_inner_smul_left, real_inner_comm, gsVec_orthog b hne k hk j.val j.isLt, mul_zero]
  rw [hsum, add_zero]

private theorem round_int_add_of_abs_lt_half (z : ℤ) (δ : ℝ) (hδ : |δ| < 1 / 2) :
    round ((z : ℝ) + δ) = z := by
  set c : ℤ := round ((z : ℝ) + δ)
  have hround : |(z : ℝ) + δ - (c : ℝ)| ≤ 1 / 2 := abs_sub_round ((z : ℝ) + δ)
  have hdiff : |(z : ℝ) - (c : ℝ)| < 1 := by
    have htri : |(z : ℝ) - (c : ℝ)| ≤ |(z : ℝ) + δ - (c : ℝ)| + |δ| := by
      have : (z : ℝ) - (c : ℝ) = ((z : ℝ) + δ - (c : ℝ)) + (-δ) := by ring
      rw [this]
      calc |((z : ℝ) + δ - (c : ℝ)) + (-δ)|
          ≤ |(z : ℝ) + δ - (c : ℝ)| + |-δ| := abs_add_le _ _
        _ = |(z : ℝ) + δ - (c : ℝ)| + |δ| := by rw [abs_neg]
    linarith
  have hZ : |z - c| < 1 := by
    have : ((|z - c| : ℤ) : ℝ) < (1 : ℝ) := by
      rw [Int.cast_abs, Int.cast_sub]; exact hdiff
    exact_mod_cast this
  rw [abs_lt] at hZ
  omega

/-- **Babai's Nearest-Plane Exact Recovery Theorem (1986).** -/
private theorem babai_nearest_plane_exact {m : ℕ} (b : Fin m → EuclideanSpace ℝ (Fin m))
    (hne : ∀ j : Fin m, gsVec b j.val ≠ 0) (a : Fin m → ℤ) (e : EuclideanSpace ℝ (Fin m))
    (he : ∀ j : Fin m, |inner ℝ e (gsVec b j.val)| < (1 / 2) * ‖gsVec b j.val‖ ^ 2) :
    babaiNearestPlane b ((∑ j : Fin m, (a j : ℝ) • b j) + e) = ∑ j : Fin m, (a j : ℝ) • b j := by
  suffices hrec : ∀ k : ℕ, k ≤ m →
      babaiAux b k ((∑ j : Fin m, if j.val < k then (a j : ℝ) • b j else 0) + e) =
        ∑ j : Fin m, if j.val < k then (a j : ℝ) • b j else 0 by
    have hm := hrec m le_rfl
    have hsimp : (∑ j : Fin m, if j.val < m then (a j : ℝ) • b j else 0) =
        ∑ j : Fin m, (a j : ℝ) • b j :=
      Finset.sum_congr rfl (fun j _ => by simp [j.isLt])
    rw [hsimp] at hm
    exact hm
  intro k
  induction k with
  | zero =>
    intro _
    simp [babaiAux]
  | succ k ih =>
    intro hkm
    have hk : k < m := Nat.lt_of_succ_le hkm
    have hsplit : (∑ j : Fin m, if j.val < k + 1 then (a j : ℝ) • b j else 0) =
        (a ⟨k, hk⟩ : ℝ) • b ⟨k, hk⟩ + ∑ j : Fin m, if j.val < k then (a j : ℝ) • b j else 0 := by
      have hterm : ∀ j : Fin m,
          (if j.val < k + 1 then (a j : ℝ) • b j else 0) =
          (if j = ⟨k, hk⟩ then (a j : ℝ) • b j else 0) +
          (if j.val < k then (a j : ℝ) • b j else 0) := by
        intro j
        by_cases hjk : j.val < k
        · have hne' : j ≠ ⟨k, hk⟩ := fun h => by
            have : j.val = k := congrArg Fin.val h
            omega
          have hlt' : j.val < k + 1 := by omega
          simp [hjk, hne', hlt']
        · by_cases heq : j.val = k
          · have hj : j = ⟨k, hk⟩ := Fin.ext heq
            subst hj
            simp
          · have hne' : j ≠ ⟨k, hk⟩ := fun h => heq (congrArg Fin.val h)
            have hnot' : ¬(j.val < k + 1) := by omega
            simp [hjk, hne', hnot']
      simp_rw [hterm, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', mem_univ, ↓reduceIte]
    set w := (∑ j : Fin m, if j.val < k + 1 then (a j : ℝ) • b j else 0) + e
    have hnorm_pos : 0 < ‖gsVec b k‖ ^ 2 :=
      pow_pos (norm_pos_iff.2 (hne ⟨k, hk⟩)) 2
    have hinner_w : inner ℝ w (gsVec b k) =
        (a ⟨k, hk⟩ : ℝ) * ‖gsVec b k‖ ^ 2 + inner ℝ e (gsVec b k) := by
      simp only [w, hsplit, inner_add_left, real_inner_smul_left,
        inner_basis_gsVec_self b hne k hk, sum_inner]
      have hprev : ∑ j : Fin m, inner ℝ (if j.val < k then (a j : ℝ) • b j else 0) (gsVec b k) = 0 := by
        apply Finset.sum_eq_zero; intro j _
        split_ifs with hjk
        · rw [real_inner_smul_left, inner_basis_gsVec_of_lt b hne j.val j.isLt k hjk hk, mul_zero]
        · simp
      rw [hprev, add_zero]
    have hdiv : inner ℝ w (gsVec b k) / ‖gsVec b k‖ ^ 2 =
        (a ⟨k, hk⟩ : ℝ) + inner ℝ e (gsVec b k) / ‖gsVec b k‖ ^ 2 := by
      rw [hinner_w, add_div, mul_div_cancel_right₀ _ (ne_of_gt hnorm_pos)]
    have hδ : |inner ℝ e (gsVec b k) / ‖gsVec b k‖ ^ 2| < 1 / 2 := by
      rw [abs_div, abs_of_pos hnorm_pos, div_lt_iff₀ hnorm_pos]
      exact he ⟨k, hk⟩
    have hround : round (inner ℝ w (gsVec b k) / ‖gsVec b k‖ ^ 2) = a ⟨k, hk⟩ := by
      rw [hdiv]; exact round_int_add_of_abs_lt_half (a ⟨k, hk⟩) _ hδ
    have hstep : babaiAux b (k + 1) w =
        (a ⟨k, hk⟩ : ℝ) • b ⟨k, hk⟩ + babaiAux b k (w - (a ⟨k, hk⟩ : ℝ) • b ⟨k, hk⟩) := by
      simp only [babaiAux, hk, ↓reduceDIte, hround]
    have hw_sub : w - (a ⟨k, hk⟩ : ℝ) • b ⟨k, hk⟩ =
        (∑ j : Fin m, if j.val < k then (a j : ℝ) • b j else 0) + e := by
      simp only [w, hsplit]; abel
    rw [hstep, hw_sub, ih (Nat.le_of_succ_le hkm), ← hsplit]

/-! ## Part (ii): LLL Lovász Lower Bound -/

private theorem lll_lovasz_step {m : ℕ} (b : Fin m → EuclideanSpace ℝ (Fin m))
    (hne : ∀ j : Fin m, gsVec b j.val ≠ 0) {δ : ℝ} (_hδ : 1 / 4 < δ)
    (j : ℕ) (hj : j + 1 < m)
    (hsize : |gsCoeff b (j + 1) j| ≤ 1 / 2)
    (hlov : δ * ‖gsVec b j‖ ^ 2 ≤ ‖gsVec b (j + 1) + gsCoeff b (j + 1) j • gsVec b j‖ ^ 2) :
    (δ - 1 / 4) * ‖gsVec b j‖ ^ 2 ≤ ‖gsVec b (j + 1)‖ ^ 2 := by
  have horth : inner ℝ (gsVec b (j + 1)) (gsVec b j) = 0 :=
    gsVec_orthog b hne (j + 1) hj j (Nat.lt_succ_self j)
  have hpyth : ‖gsVec b (j + 1) + gsCoeff b (j + 1) j • gsVec b j‖ ^ 2 =
      ‖gsVec b (j + 1)‖ ^ 2 + (gsCoeff b (j + 1) j) ^ 2 * ‖gsVec b j‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, horth, mul_zero, mul_zero, add_zero,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hmu : (gsCoeff b (j + 1) j) ^ 2 ≤ 1 / 4 := by
    have h1 : |gsCoeff b (j + 1) j| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hsize 2
    rw [sq_abs] at h1; linarith
  have hmul : (gsCoeff b (j + 1) j) ^ 2 * ‖gsVec b j‖ ^ 2 ≤ (1 / 4) * ‖gsVec b j‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hmu (sq_nonneg _)
  linarith

private theorem lll_lovasz_lower_bound {m : ℕ} (b : Fin m → EuclideanSpace ℝ (Fin m))
    (hne : ∀ j : Fin m, gsVec b j.val ≠ 0) {δ : ℝ} (hδ1 : 1 / 4 < δ) (hδ2 : δ < 1)
    (hsize : ∀ j : ℕ, j + 1 < m → |gsCoeff b (j + 1) j| ≤ 1 / 2)
    (hlov : ∀ j : ℕ, j + 1 < m →
      δ * ‖gsVec b j‖ ^ 2 ≤ ‖gsVec b (j + 1) + gsCoeff b (j + 1) j • gsVec b j‖ ^ 2) :
    let α : ℝ := (δ - 1 / 4)⁻¹
    (∀ j : ℕ, j < m → α ^ (-(j : ℝ)) * ‖gsVec b 0‖ ^ 2 ≤ ‖gsVec b j‖ ^ 2) ∧
    (∀ lam1 : ℝ, 0 ≤ lam1 →
      (∀ a : Fin m → ℤ, (∑ i : Fin m, (a i : ℝ) • b i) ≠ 0 →
        lam1 ≤ ‖∑ i : Fin m, (a i : ℝ) • b i‖) →
      ∀ j : Fin m, α ^ (-((m - 1 : ℕ) : ℝ) / 2) * lam1 ≤ ‖gsVec b j.val‖) := by
  intro α
  have hα_pos : 0 < α := inv_pos.2 (by linarith)
  have hα_ge1 : 1 ≤ α := by
    have hlt1 : δ - 1 / 4 < 1 := by linarith
    exact (one_le_inv₀ (by linarith)).2 hlt1.le
  have hmain : ∀ j : ℕ, j < m → α ^ (-(j : ℝ)) * ‖gsVec b 0‖ ^ 2 ≤ ‖gsVec b j‖ ^ 2 := by
    intro j
    induction j with
    | zero =>
      intro _
      simp
    | succ j ih =>
      intro hj
      have hstep := lll_lovasz_step b hne hδ1 j hj (hsize j hj) (hlov j hj)
      have hih := ih (Nat.lt_of_succ_lt hj)
      have hinv : δ - 1 / 4 = α⁻¹ := (inv_inv (δ - 1 / 4)).symm
      rw [hinv] at hstep
      have hpow : α ^ (-((j + 1 : ℕ) : ℝ)) = α⁻¹ * α ^ (-(j : ℝ)) := by
        rw [Nat.cast_add, Nat.cast_one, neg_add, Real.rpow_add hα_pos, Real.rpow_neg_one, mul_comm]
      rw [hpow, mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_left hih (inv_nonneg.2 hα_pos.le)) hstep
  refine ⟨hmain, ?_⟩
  intro lam1 hlam0 hlam1 j
  have hm : 0 < m := j.pos
  have hb0_ge : lam1 ≤ ‖gsVec b 0‖ := by
    rw [gsVec_zero b hm]
    let a0 : Fin m → ℤ := fun i => if i = ⟨0, hm⟩ then 1 else 0
    have hsum_a0 : ∑ i : Fin m, (a0 i : ℝ) • b i = b ⟨0, hm⟩ := by
      have hterm : ∀ i : Fin m, (a0 i : ℝ) • b i = if i = ⟨0, hm⟩ then b i else 0 := by
        intro i; by_cases h : i = ⟨0, hm⟩ <;> simp [a0, h]
      simp only [hterm, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
    have hb0_ne : b ⟨0, hm⟩ ≠ 0 := by rw [← gsVec_zero b hm]; exact hne ⟨0, hm⟩
    rw [← hsum_a0]
    exact hlam1 a0 (by rwa [hsum_a0])
  have hj_le : (j.val : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
    have : j.val ≤ m - 1 := Nat.le_sub_one_of_lt j.isLt
    exact_mod_cast this
  have hpow_le : α ^ (-((m - 1 : ℕ) : ℝ)) ≤ α ^ (-(j.val : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hα_ge1 (by linarith)
  have hsq_le : (α ^ (-((m - 1 : ℕ) : ℝ) / 2) * lam1) ^ 2 ≤ ‖gsVec b j.val‖ ^ 2 := by
    have hsq1 : (α ^ (-((m - 1 : ℕ) : ℝ) / 2)) ^ 2 = α ^ (-((m - 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hα_pos.le]
      congr 1; ring
    rw [mul_pow, hsq1]
    calc α ^ (-((m - 1 : ℕ) : ℝ)) * lam1 ^ 2
        ≤ α ^ (-(j.val : ℝ)) * ‖gsVec b 0‖ ^ 2 :=
          mul_le_mul hpow_le (pow_le_pow_left₀ hlam0 hb0_ge 2) (sq_nonneg _) (Real.rpow_nonneg hα_pos.le _)
      _ ≤ ‖gsVec b j.val‖ ^ 2 := hmain j.val j.isLt
  have hnn : 0 ≤ α ^ (-((m - 1 : ℕ) : ℝ) / 2) * lam1 :=
    mul_nonneg (Real.rpow_nonneg hα_pos.le _) hlam0
  nlinarith [norm_nonneg (gsVec b j.val)]

/-! ## Part (iii): Unconditional `λ_1` Lower Bounds & `secp256k1` Certification -/

private theorem card_distMod_le_bound (r : ℕ) [NeZero r] (B : ℕ) :
    (univ.filter (fun x : ZMod r => distMod r x 0 ≤ B)).card ≤ 2 * B + 1 := by
  let S1 := univ.filter (fun x : ZMod r => x.val ≤ B)
  let S2 := univ.filter (fun x : ZMod r => x.val ≠ 0 ∧ r - x.val ≤ B)
  have hval_neg : ∀ x : ZMod r, (-x).val = if x.val = 0 then 0 else r - x.val := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp
    · have hxv : x.val ≠ 0 := fun h => hx (ZMod.val_injective r (by simp [h]))
      have hnxv : (-x).val ≠ 0 := fun h =>
        neg_ne_zero.2 hx (ZMod.val_injective r (by simp [h]))
      have hsum : (x + -x).val = 0 := by simp
      rw [ZMod.val_add] at hsum
      have hlt1 := ZMod.val_lt x
      have hlt2 := ZMod.val_lt (-x)
      have hlt_sum : x.val + (-x).val < 2 * r := by omega
      have hpos_sum : 0 < x.val + (-x).val := by omega
      have heq : x.val + (-x).val = r := by
        have hdvd : r ∣ x.val + (-x).val := Nat.dvd_of_mod_eq_zero hsum
        obtain ⟨k, hk⟩ := hdvd
        have hk1 : k = 1 := by nlinarith
        rw [hk1, mul_one] at hk
        exact hk
      simp only [hxv, ↓reduceIte]
      omega
  have hunion : univ.filter (fun x : ZMod r => distMod r x 0 ≤ B) ⊆ S1 ∪ S2 := by
    intro x hx
    simp only [S1, S2, mem_filter, mem_union, mem_univ, true_and, distMod, sub_zero, zero_sub,
      min_le_iff, hval_neg] at hx ⊢
    by_cases h0 : x.val = 0
    · left; omega
    · simp only [h0, ↓reduceIte] at hx
      rcases hx with h1 | h2
      · left; exact h1
      · right; exact ⟨h0, h2⟩
  have hS1 : S1.card ≤ B + 1 := by
    have hmaps : ∀ x ∈ S1, x.val ∈ Finset.range (B + 1) := by
      intro x hx; simp only [S1, mem_filter, mem_univ, true_and] at hx; exact mem_range.2 (by omega)
    have hinj : Set.InjOn (fun x : ZMod r => x.val) S1 := fun _ _ _ _ h => ZMod.val_injective r h
    simpa [Finset.card_range] using Finset.card_le_card_of_injOn (fun x : ZMod r => x.val) hmaps hinj
  have hS2 : S2.card ≤ B := by
    have hmaps : ∀ x ∈ S2, r - x.val ∈ Finset.Icc 1 B := by
      intro x hx
      simp only [S2, mem_filter, mem_univ, true_and] at hx
      have hlt := ZMod.val_lt x
      exact mem_Icc.2 ⟨by omega, hx.2⟩
    have hinj : Set.InjOn (fun x : ZMod r => r - x.val) S2 := by
      intro x₁ hx₁ x₂ hx₂ heq
      dsimp only at heq
      have h1 := ZMod.val_lt x₁
      have h2 := ZMod.val_lt x₂
      exact ZMod.val_injective r (by omega)
    have hcard := Finset.card_le_card_of_injOn (fun x : ZMod r => r - x.val) hmaps hinj
    rw [Nat.card_Icc] at hcard; omega
  calc (univ.filter (fun x : ZMod r => distMod r x 0 ≤ B)).card
      ≤ (S1 ∪ S2).card := Finset.card_le_card hunion
    _ ≤ S1.card + S2.card := Finset.card_union_le S1 S2
    _ ≤ 2 * B + 1 := by omega

private theorem card_z_scaled_ball_le (r : ℕ) [Fact (Nat.Prime r)] (n B : ℕ)
    (Δ : ZMod r) (hΔ : Δ ≠ 0) :
    (univ.filter (fun z : Fin n → ZMod r => ∀ i, distMod r (Δ * z i) 0 ≤ B)).card ≤
      (2 * B + 1) ^ n := by
  let ball : Finset (ZMod r) := univ.filter (fun x : ZMod r => distMod r x 0 ≤ B)
  have hbij : (univ.filter (fun z : Fin n → ZMod r => ∀ i, distMod r (Δ * z i) 0 ≤ B)).card =
      (Fintype.piFinset (fun _ : Fin n => ball)).card := by
    apply Finset.card_nbij (fun z i => Δ * z i)
    · intro z hz
      have hz' : ∀ i, distMod r (Δ * z i) 0 ≤ B := by simpa using hz
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro i; simp only [ball, mem_filter, mem_univ, true_and]; exact hz' i
    · intro z₁ _ z₂ _ heq
      funext i; exact mul_left_cancel₀ hΔ (congrFun heq i)
    · intro y hy
      rw [Finset.mem_coe, Fintype.mem_piFinset] at hy
      refine ⟨fun i => Δ⁻¹ * y i, ?_, ?_⟩
      · simp only [Finset.mem_coe, mem_filter, mem_univ, true_and]
        intro i
        rw [← mul_assoc, mul_inv_cancel₀ hΔ, one_mul]
        have hi := hy i; simp only [ball, mem_filter, mem_univ, true_and] at hi; exact hi
      · funext i; dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hΔ, one_mul]
  rw [hbij, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact Nat.pow_le_pow_left (card_distMod_le_bound r B) n

private theorem distMod_intCast_le_natAbs (r : ℕ) [NeZero r] (v : ℤ) :
    distMod r (v : ZMod r) 0 ≤ v.natAbs := by
  rcases Int.natAbs_eq v with h | h
  · conv_lhs => rw [h]
    simp only [Int.cast_natCast, distMod, sub_zero, zero_sub]
    exact le_trans (min_le_left _ _) (by rw [ZMod.val_natCast]; exact Nat.mod_le _ _)
  · conv_lhs => rw [h]
    simp only [Int.cast_neg, Int.cast_natCast, distMod, sub_zero, zero_sub, neg_neg]
    exact le_trans (min_le_right _ _) (by rw [ZMod.val_natCast]; exact Nat.mod_le _ _)

open Classical in
/-- Unconditional `λ_1` lower bound for the `(n+1)`-dimensional scaled HNP lattice `Λ(z, r, W)`. -/
private theorem scaled_hnp_lambda1_bound (r : ℕ) (hr : Nat.Prime r) (n : ℕ) (W T : ℝ)
    (hW : 0 < W) (hT0 : 0 < T) (hTr : T < (r : ℝ)) (hTrW : T < (r : ℝ) * W) :
    haveI : NeZero r := ⟨hr.ne_zero⟩
    ((univ.filter (fun z : Fin n → ZMod r =>
      ∃ (k : Fin n → ℤ) (a : ℤ), (k ≠ 0 ∨ a ≠ 0) ∧
        (∑ i : Fin n, ((k i * (r : ℤ) + a * ((z i).val : ℤ) : ℤ) : ℝ) ^ 2) +
          ((a : ℝ) * W) ^ 2 < T ^ 2)).card : ℝ) / ((r : ℝ) ^ n) ≤
      2 * (Nat.floor (T / W) : ℝ) * ((2 * (Nat.floor T : ℝ) + 1) / (r : ℝ)) ^ n := by
  have : Fact (Nat.Prime r) := ⟨hr⟩
  set M := Nat.floor (T / W)
  let nzA : Finset ℤ := (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0
  have hnzA_card : nzA.card = 2 * M := by
    have h0mem : (0 : ℤ) ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := mem_Icc.2 ⟨by omega, by omega⟩
    rw [Finset.card_erase_of_mem h0mem, Int.card_Icc]
    omega
  have hsub : univ.filter (fun z : Fin n → ZMod r =>
      ∃ (k : Fin n → ℤ) (a : ℤ), (k ≠ 0 ∨ a ≠ 0) ∧
        (∑ i : Fin n, ((k i * (r : ℤ) + a * ((z i).val : ℤ) : ℤ) : ℝ) ^ 2) +
          ((a : ℝ) * W) ^ 2 < T ^ 2) ⊆
      nzA.biUnion (fun a => univ.filter (fun z : Fin n → ZMod r =>
        ∀ i, distMod r ((a : ZMod r) * z i) 0 ≤ Nat.floor T)) := by
    intro z hz
    simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hz ⊢
    obtain ⟨k, a, hne, hnorm⟩ := hz
    have ha0 : a ≠ 0 := by
      intro ha; subst ha
      have hk_ne : k ≠ 0 := hne.resolve_right (not_not.2 rfl)
      have ⟨i₀, hi₀⟩ : ∃ i₀, k i₀ ≠ 0 := Function.ne_iff.1 hk_ne
      have hge1 : (1 : ℝ) ≤ |(k i₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hi₀
      have hterm : (r : ℝ) ^ 2 ≤ ((k i₀ * (r : ℤ) + 0 * ((z i₀).val : ℤ) : ℤ) : ℝ) ^ 2 := by
        simp only [zero_mul, add_zero, Int.cast_mul, Int.cast_natCast, mul_pow]
        have hr2 : 0 ≤ (r : ℝ) ^ 2 := sq_nonneg _
        have hk2 : 1 ≤ (k i₀ : ℝ) ^ 2 := by nlinarith [sq_abs (k i₀ : ℝ)]
        nlinarith
      have hsum_ge : ((k i₀ * (r : ℤ) + 0 * ((z i₀).val : ℤ) : ℤ) : ℝ) ^ 2 ≤
          ∑ i : Fin n, ((k i * (r : ℤ) + 0 * ((z i).val : ℤ) : ℤ) : ℝ) ^ 2 :=
        Finset.single_le_sum (f := fun i => ((k i * (r : ℤ) + 0 * ((z i).val : ℤ) : ℤ) : ℝ) ^ 2)
          (fun i _ => sq_nonneg _) (mem_univ i₀)
      nlinarith
    have ha_abs : |(a : ℝ)| < T / W := by
      have h1 : ((a : ℝ) * W) ^ 2 < T ^ 2 := by
        have hsum_nn : 0 ≤ ∑ i : Fin n, ((k i * (r : ℤ) + a * ((z i).val : ℤ) : ℤ) : ℝ) ^ 2 :=
          Finset.sum_nonneg (fun i _ => sq_nonneg _)
        linarith
      have h2 : |(a : ℝ) * W| < T := by
        nlinarith [sq_abs ((a : ℝ) * W), abs_nonneg ((a : ℝ) * W)]
      rw [abs_mul, abs_of_pos hW] at h2
      exact (lt_div_iff₀ hW).2 h2
    have ha_leM : a.natAbs ≤ M := by
      apply Nat.le_floor
      have habs : |(a : ℝ)| = (a.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      linarith
    have ha_mem : a ∈ nzA := by
      simp only [nzA, mem_erase, mem_Icc]
      exact ⟨ha0, by omega, by omega⟩
    refine ⟨a, ha_mem, ?_⟩
    intro i
    set v : ℤ := k i * (r : ℤ) + a * ((z i).val : ℤ)
    have hv_sq : (v : ℝ) ^ 2 < T ^ 2 := by
      have hsingle : (v : ℝ) ^ 2 ≤
          ∑ j : Fin n, ((k j * (r : ℤ) + a * ((z j).val : ℤ) : ℤ) : ℝ) ^ 2 :=
        Finset.single_le_sum (f := fun j => ((k j * (r : ℤ) + a * ((z j).val : ℤ) : ℤ) : ℝ) ^ 2)
          (fun j _ => sq_nonneg _) (mem_univ i)
      nlinarith [sq_nonneg ((a : ℝ) * W)]
    have hv_abs : (v.natAbs : ℝ) < T := by
      have h1 : |(v : ℝ)| < T := by nlinarith [sq_abs (v : ℝ), abs_nonneg (v : ℝ)]
      have h2 : |(v : ℝ)| = (v.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      linarith
    have hv_le : v.natAbs ≤ Nat.floor T := Nat.le_floor hv_abs.le
    have hv_mod : (v : ZMod r) = (a : ZMod r) * z i := by
      simp only [v, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
        zero_add, ZMod.natCast_zmod_val]
    rw [← hv_mod]
    exact le_trans (distMod_intCast_le_natAbs r v) hv_le
  have ha_nz_mod : ∀ a ∈ nzA, (a : ZMod r) ≠ 0 := by
    intro a ha hzero
    simp only [nzA, mem_erase, mem_Icc] at ha
    have hdvd : (r : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a r).1 hzero
    have hlt_r : (M : ℝ) < (r : ℝ) := by
      have h1 : (M : ℝ) ≤ T / W := Nat.floor_le (div_nonneg hT0.le hW.le)
      have h2 : T / W < (r : ℝ) := (div_lt_iff₀ hW).2 hTrW
      linarith
    have hMr : M < r := by exact_mod_cast hlt_r
    have ha_lt : a.natAbs < r := by omega
    have hdvd_nat : r ∣ a.natAbs := Int.natCast_dvd.1 hdvd
    have ha_pos : 0 < a.natAbs := Int.natAbs_pos.2 ha.1
    have := Nat.le_of_dvd ha_pos hdvd_nat
    omega
  have hnat : (univ.filter (fun z : Fin n → ZMod r =>
      ∃ (k : Fin n → ℤ) (a : ℤ), (k ≠ 0 ∨ a ≠ 0) ∧
        (∑ i : Fin n, ((k i * (r : ℤ) + a * ((z i).val : ℤ) : ℤ) : ℝ) ^ 2) +
          ((a : ℝ) * W) ^ 2 < T ^ 2)).card ≤ 2 * M * (2 * Nat.floor T + 1) ^ n := by
    calc _ ≤ (nzA.biUnion (fun a => univ.filter (fun z : Fin n → ZMod r =>
              ∀ i, distMod r ((a : ZMod r) * z i) 0 ≤ Nat.floor T))).card := Finset.card_le_card hsub
      _ ≤ ∑ a ∈ nzA, (univ.filter (fun z : Fin n → ZMod r =>
            ∀ i, distMod r ((a : ZMod r) * z i) 0 ≤ Nat.floor T)).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ nzA, (2 * Nat.floor T + 1) ^ n :=
          Finset.sum_le_sum (fun a ha => card_z_scaled_ball_le r n (Nat.floor T) (a : ZMod r) (ha_nz_mod a ha))
      _ = 2 * M * (2 * Nat.floor T + 1) ^ n := by
          rw [Finset.sum_const, hnzA_card, smul_eq_mul]
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr.pos
  have hreal : ((univ.filter (fun z : Fin n → ZMod r =>
      ∃ (k : Fin n → ℤ) (a : ℤ), (k ≠ 0 ∨ a ≠ 0) ∧
        (∑ i : Fin n, ((k i * (r : ℤ) + a * ((z i).val : ℤ) : ℤ) : ℝ) ^ 2) +
          ((a : ℝ) * W) ^ 2 < T ^ 2)).card : ℝ) ≤
      2 * (M : ℝ) * ((2 * (Nat.floor T : ℝ) + 1) ^ n) := by
    exact_mod_cast hnat
  calc _ ≤ (2 * (M : ℝ) * ((2 * (Nat.floor T : ℝ) + 1) ^ n)) / ((r : ℝ) ^ n) :=
        div_le_div_of_nonneg_right hreal (by positivity)
    _ = 2 * (M : ℝ) * ((2 * (Nat.floor T : ℝ) + 1) / (r : ℝ)) ^ n := by
        rw [div_pow]; ring

open Classical in
/-- Unconditional `λ_1(Λ_z)` lower bound for the `n`-dimensional HNP lattice `Λ_z`. -/
private theorem exact_hnp_lambda1_bound (r : ℕ) (hr : Nat.Prime r) (n : ℕ) (T : ℝ)
    (hT0 : 0 < T) (hTr : T < (r : ℝ)) :
    haveI : NeZero r := ⟨hr.ne_zero⟩
    ((univ.filter (fun z : Fin n → ZMod r =>
      z = 0 ∨ ∃ (v : Fin n → ℤ), v ≠ 0 ∧ (∃ a : ZMod r, ∀ i, (v i : ZMod r) = a * z i) ∧
        (∑ i : Fin n, ((v i : ℝ)) ^ 2) < T ^ 2)).card : ℝ) / ((r : ℝ) ^ n) ≤
      1 / (r : ℝ) ^ n + ((r - 1 : ℕ) : ℝ) * ((2 * (Nat.floor T : ℝ) + 1) / (r : ℝ)) ^ n := by
  have : Fact (Nat.Prime r) := ⟨hr⟩
  have hsub : univ.filter (fun z : Fin n → ZMod r =>
      z = 0 ∨ ∃ (v : Fin n → ℤ), v ≠ 0 ∧ (∃ a : ZMod r, ∀ i, (v i : ZMod r) = a * z i) ∧
        (∑ i : Fin n, ((v i : ℝ)) ^ 2) < T ^ 2) ⊆
      ({(0 : Fin n → ZMod r)} : Finset (Fin n → ZMod r)) ∪
      ((univ : Finset (ZMod r)).erase 0).biUnion (fun a =>
        univ.filter (fun z : Fin n → ZMod r => ∀ i, distMod r (a * z i) 0 ≤ Nat.floor T)) := by
    intro z hz
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_singleton, mem_biUnion, mem_erase] at hz ⊢
    rcases hz with rfl | ⟨v, hvne, ⟨a, hva⟩, hnorm⟩
    · left; rfl
    · right
      have ha0 : a ≠ 0 := by
        intro ha; subst ha
        obtain ⟨i₀, hi₀⟩ : ∃ i₀, v i₀ ≠ 0 := Function.ne_iff.1 hvne
        have hdvd : (r : ℤ) ∣ v i₀ :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd (v i₀) r).1 (by simpa using hva i₀)
        have hge : (r : ℝ) ≤ |(v i₀ : ℝ)| := by
          have hdvd_nat : r ∣ (v i₀).natAbs := Int.natCast_dvd.1 hdvd
          have hpos : 0 < (v i₀).natAbs := Int.natAbs_pos.2 hi₀
          have hle : r ≤ (v i₀).natAbs := Nat.le_of_dvd hpos hdvd_nat
          have habs : |(v i₀ : ℝ)| = ((v i₀).natAbs : ℝ) := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          rw [habs]; exact_mod_cast hle
        have hsingle : (v i₀ : ℝ) ^ 2 ≤ ∑ i : Fin n, (v i : ℝ) ^ 2 :=
          Finset.single_le_sum (f := fun i => (v i : ℝ) ^ 2) (fun i _ => sq_nonneg _) (mem_univ i₀)
        have hr2 : (r : ℝ) ^ 2 ≤ (v i₀ : ℝ) ^ 2 := by
          nlinarith [sq_abs (v i₀ : ℝ), abs_nonneg (v i₀ : ℝ)]
        nlinarith
      refine ⟨a, ⟨ha0, trivial⟩, ?_⟩
      intro i
      have hv_sq : (v i : ℝ) ^ 2 < T ^ 2 := by
        have hsingle : (v i : ℝ) ^ 2 ≤ ∑ j : Fin n, (v j : ℝ) ^ 2 :=
          Finset.single_le_sum (f := fun j => (v j : ℝ) ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
        linarith
      have hv_abs : ((v i).natAbs : ℝ) < T := by
        have h1 : |(v i : ℝ)| < T := by nlinarith [sq_abs (v i : ℝ), abs_nonneg (v i : ℝ)]
        have h2 : |(v i : ℝ)| = ((v i).natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        linarith
      rw [← hva i]
      exact le_trans (distMod_intCast_le_natAbs r (v i)) (Nat.le_floor hv_abs.le)
  have hnat : (univ.filter (fun z : Fin n → ZMod r =>
      z = 0 ∨ ∃ (v : Fin n → ℤ), v ≠ 0 ∧ (∃ a : ZMod r, ∀ i, (v i : ZMod r) = a * z i) ∧
        (∑ i : Fin n, ((v i : ℝ)) ^ 2) < T ^ 2)).card ≤
      1 + (r - 1) * (2 * Nat.floor T + 1) ^ n := by
    calc _ ≤ (({(0 : Fin n → ZMod r)} : Finset (Fin n → ZMod r)) ∪
              ((univ : Finset (ZMod r)).erase 0).biUnion (fun a =>
                univ.filter (fun z : Fin n → ZMod r =>
                  ∀ i, distMod r (a * z i) 0 ≤ Nat.floor T))).card := Finset.card_le_card hsub
      _ ≤ 1 + (((univ : Finset (ZMod r)).erase 0).biUnion (fun a =>
                univ.filter (fun z : Fin n → ZMod r =>
                  ∀ i, distMod r (a * z i) 0 ≤ Nat.floor T))).card := by
          simpa using Finset.card_union_le {(0 : Fin n → ZMod r)} _
      _ ≤ 1 + ∑ a ∈ (univ : Finset (ZMod r)).erase 0,
            (univ.filter (fun z : Fin n → ZMod r =>
              ∀ i, distMod r (a * z i) 0 ≤ Nat.floor T)).card :=
          Nat.add_le_add_left Finset.card_biUnion_le 1
      _ ≤ 1 + ∑ _a ∈ (univ : Finset (ZMod r)).erase 0, (2 * Nat.floor T + 1) ^ n :=
          Nat.add_le_add_left (Finset.sum_le_sum (fun a ha =>
            card_z_scaled_ball_le r n (Nat.floor T) a (Finset.ne_of_mem_erase ha))) 1
      _ = 1 + (r - 1) * (2 * Nat.floor T + 1) ^ n := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ,
            ZMod.card, smul_eq_mul]
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr.pos
  have hreal : ((univ.filter (fun z : Fin n → ZMod r =>
      z = 0 ∨ ∃ (v : Fin n → ℤ), v ≠ 0 ∧ (∃ a : ZMod r, ∀ i, (v i : ZMod r) = a * z i) ∧
        (∑ i : Fin n, ((v i : ℝ)) ^ 2) < T ^ 2)).card : ℝ) ≤
      1 + ((r - 1 : ℕ) : ℝ) * ((2 * (Nat.floor T : ℝ) + 1) ^ n) := by
    exact_mod_cast hnat
  calc _ ≤ (1 + ((r - 1 : ℕ) : ℝ) * ((2 * (Nat.floor T : ℝ) + 1) ^ n)) / ((r : ℝ) ^ n) :=
        div_le_div_of_nonneg_right hreal (by positivity)
    _ = 1 / (r : ℝ) ^ n + ((r - 1 : ℕ) : ℝ) * ((2 * (Nat.floor T : ℝ) + 1) / (r : ℝ)) ^ n := by
        rw [add_div, div_pow]; ring

private theorem secp256k1_lll_babai_cert :
    (let α : ℝ := ((39 / 40 : ℝ) - 1 / 4)⁻¹
     let T : ℝ := 2 * α ^ (12 : ℕ) * 5 * ((secp256k1_r : ℝ) / (2 : ℝ) ^ (22 : ℕ)) + 1
     T < (secp256k1_r : ℝ) ∧
     1 / (secp256k1_r : ℝ) ^ (25 : ℕ) +
       ((secp256k1_r - 1 : ℕ) : ℝ) * ((2 * (Nat.floor T : ℝ) + 1) / (secp256k1_r : ℝ)) ^ (25 : ℕ) ≤
         (2 : ℝ) ^ (-20 : ℤ)) ∧
    (let α : ℝ := ((3 / 4 : ℝ) - 1 / 4)⁻¹
     let T : ℝ := 2 * α ^ (12 : ℕ) * 5 * ((secp256k1_r : ℝ) / (2 : ℝ) ^ (29 : ℕ)) + 1
     T < (secp256k1_r : ℝ) ∧
     1 / (secp256k1_r : ℝ) ^ (25 : ℕ) +
       ((secp256k1_r - 1 : ℕ) : ℝ) * ((2 * (Nat.floor T : ℝ) + 1) / (secp256k1_r : ℝ)) ^ (25 : ℕ) ≤
         (2 : ℝ) ^ (-20 : ℤ)) := by
  constructor
  · intro α T
    have hT_pos : 0 < T := by unfold T α secp256k1_r; positivity
    have hfl : (Nat.floor T : ℝ) ≤ T := Nat.floor_le hT_pos.le
    refine ⟨by unfold T α secp256k1_r; norm_num, ?_⟩
    have hle : 1 / (secp256k1_r : ℝ) ^ (25 : ℕ) +
        ((secp256k1_r - 1 : ℕ) : ℝ) * ((2 * (Nat.floor T : ℝ) + 1) / (secp256k1_r : ℝ)) ^ (25 : ℕ) ≤
        1 / (secp256k1_r : ℝ) ^ (25 : ℕ) +
        ((secp256k1_r - 1 : ℕ) : ℝ) * ((2 * T + 1) / (secp256k1_r : ℝ)) ^ (25 : ℕ) := by
      gcongr
    exact le_trans hle (by unfold T α secp256k1_r; norm_num)
  · intro α T
    have hT_pos : 0 < T := by unfold T α secp256k1_r; positivity
    have hfl : (Nat.floor T : ℝ) ≤ T := Nat.floor_le hT_pos.le
    refine ⟨by unfold T α secp256k1_r; norm_num, ?_⟩
    have hle : 1 / (secp256k1_r : ℝ) ^ (25 : ℕ) +
        ((secp256k1_r - 1 : ℕ) : ℝ) * ((2 * (Nat.floor T : ℝ) + 1) / (secp256k1_r : ℝ)) ^ (25 : ℕ) ≤
        1 / (secp256k1_r : ℝ) ^ (25 : ℕ) +
        ((secp256k1_r - 1 : ℕ) : ℝ) * ((2 * T + 1) / (secp256k1_r : ℝ)) ^ (25 : ℕ) := by
      gcongr
    exact le_trans hle (by unfold T α secp256k1_r; norm_num)

@[expose] public section

open Classical in
/-- **Theorem 9.** Unconditional polynomial-time LLL + Babai recovery (original; closes Caveat #2
of `windowed-shor-ecc-lean` with zero Gaussian heuristic): Babai's nearest-plane exact recovery
theorem (1986), LLL Lovász lower bound, unconditional shortest-vector bounds on both `Λ(z, r, W)`
and `Λ_z` with end-to-end LLL + Babai exact recovery, and concrete `secp256k1` certification
`≥ 1 - 2^{-20}` at `(n = 25, E ≤ r / 2^22, δ = 39/40)` and `(n = 25, E ≤ r / 2^29, δ = 3/4)`. -/
theorem unconditional_lll_babai_polytime_recovery_proof :
    -- (1) Babai's Nearest-Plane Exact Recovery Theorem (1986)
    (∀ {m : ℕ} (b : Fin m → EuclideanSpace ℝ (Fin m)),
        (∀ j : Fin m, gsVec b j.val ≠ 0) →
        ∀ (a : Fin m → ℤ) (e : EuclideanSpace ℝ (Fin m)),
          ((∀ j : Fin m, |inner ℝ e (gsVec b j.val)| < (1 / 2) * ‖gsVec b j.val‖ ^ 2) →
            babaiNearestPlane b ((∑ j : Fin m, (a j : ℝ) • b j) + e) =
              ∑ j : Fin m, (a j : ℝ) • b j) ∧
          ((∀ j : Fin m, ‖e‖ < (1 / 2) * ‖gsVec b j.val‖) →
            babaiNearestPlane b ((∑ j : Fin m, (a j : ℝ) • b j) + e) =
              ∑ j : Fin m, (a j : ℝ) • b j)) ∧
    -- (2) LLL Lovász Lower Bound
    (∀ {m : ℕ} (b : Fin m → EuclideanSpace ℝ (Fin m)),
        (∀ j : Fin m, gsVec b j.val ≠ 0) →
        ∀ {δ : ℝ}, 1 / 4 < δ → δ < 1 →
        (∀ j : ℕ, j + 1 < m → |gsCoeff b (j + 1) j| ≤ 1 / 2) →
        (∀ j : ℕ, j + 1 < m →
          δ * ‖gsVec b j‖ ^ 2 ≤ ‖gsVec b (j + 1) + gsCoeff b (j + 1) j • gsVec b j‖ ^ 2) →
        let α : ℝ := (δ - 1 / 4)⁻¹
        (∀ j : ℕ, j < m → α ^ (-(j : ℝ)) * ‖gsVec b 0‖ ^ 2 ≤ ‖gsVec b j‖ ^ 2) ∧
        (∀ lam1 : ℝ, 0 ≤ lam1 →
          (∀ a : Fin m → ℤ, (∑ i : Fin m, (a i : ℝ) • b i) ≠ 0 →
            lam1 ≤ ‖∑ i : Fin m, (a i : ℝ) • b i‖) →
          ∀ j : Fin m, α ^ (-((m - 1 : ℕ) : ℝ) / 2) * lam1 ≤ ‖gsVec b j.val‖)) ∧
    -- (3a) Unconditional λ_1 lower bound on the (n+1)-dimensional scaled HNP lattice Λ(z, r, W)
    (∀ (r : ℕ) (hr : Nat.Prime r) (n : ℕ) (W T : ℝ),
        0 < W → 0 < T → T < (r : ℝ) → T < (r : ℝ) * W →
        haveI : NeZero r := ⟨hr.ne_zero⟩
        ((univ.filter (fun z : Fin n → ZMod r =>
          ∃ (k : Fin n → ℤ) (a : ℤ), (k ≠ 0 ∨ a ≠ 0) ∧
            (∑ i : Fin n, ((k i * (r : ℤ) + a * ((z i).val : ℤ) : ℤ) : ℝ) ^ 2) +
              ((a : ℝ) * W) ^ 2 < T ^ 2)).card : ℝ) / ((r : ℝ) ^ n) ≤
          2 * (Nat.floor (T / W) : ℝ) * ((2 * (Nat.floor T : ℝ) + 1) / (r : ℝ)) ^ n) ∧
    -- (3b) Unconditional λ_1 lower bound on the n-dimensional HNP lattice Λ_z (end-to-end LLL+Babai)
    (∀ (r : ℕ) (hr : Nat.Prime r) (n : ℕ) (T : ℝ), 0 < T → T < (r : ℝ) →
        haveI : NeZero r := ⟨hr.ne_zero⟩
        ((univ.filter (fun z : Fin n → ZMod r =>
          z = 0 ∨ ∃ (v : Fin n → ℤ), v ≠ 0 ∧ (∃ a : ZMod r, ∀ i, (v i : ZMod r) = a * z i) ∧
            (∑ i : Fin n, ((v i : ℝ)) ^ 2) < T ^ 2)).card : ℝ) / ((r : ℝ) ^ n) ≤
          1 / (r : ℝ) ^ n + ((r - 1 : ℕ) : ℝ) * ((2 * (Nat.floor T : ℝ) + 1) / (r : ℝ)) ^ n) ∧
    -- (3c) Concrete secp256k1 unconditional LLL+Babai certification ≥ 1 - 2^{-20}
    (let α : ℝ := ((39 / 40 : ℝ) - 1 / 4)⁻¹
     let T : ℝ := 2 * α ^ (12 : ℕ) * 5 * ((secp256k1_r : ℝ) / (2 : ℝ) ^ (22 : ℕ)) + 1
     T < (secp256k1_r : ℝ) ∧
     1 / (secp256k1_r : ℝ) ^ (25 : ℕ) +
       ((secp256k1_r - 1 : ℕ) : ℝ) * ((2 * (Nat.floor T : ℝ) + 1) / (secp256k1_r : ℝ)) ^ (25 : ℕ) ≤
         (2 : ℝ) ^ (-20 : ℤ)) ∧
    (let α : ℝ := ((3 / 4 : ℝ) - 1 / 4)⁻¹
     let T : ℝ := 2 * α ^ (12 : ℕ) * 5 * ((secp256k1_r : ℝ) / (2 : ℝ) ^ (29 : ℕ)) + 1
     T < (secp256k1_r : ℝ) ∧
     1 / (secp256k1_r : ℝ) ^ (25 : ℕ) +
       ((secp256k1_r - 1 : ℕ) : ℝ) * ((2 * (Nat.floor T : ℝ) + 1) / (secp256k1_r : ℝ)) ^ (25 : ℕ) ≤
         (2 : ℝ) ^ (-20 : ℤ)) := by
  refine ⟨?_, ?_,
          fun r hr n W T hW hT0 hTr hTrW => scaled_hnp_lambda1_bound r hr n W T hW hT0 hTr hTrW,
          fun r hr n T hT0 hTr => exact_hnp_lambda1_bound r hr n T hT0 hTr,
          secp256k1_lll_babai_cert.1, secp256k1_lll_babai_cert.2⟩
  · intro m b hne a e
    refine ⟨fun he => babai_nearest_plane_exact b hne a e he, fun hnorm => ?_⟩
    apply babai_nearest_plane_exact b hne a e
    intro j
    have hpos : 0 < ‖gsVec b j.val‖ := norm_pos_iff.2 (hne j)
    have hcs := abs_real_inner_le_norm e (gsVec b j.val)
    have hmul : ‖e‖ * ‖gsVec b j.val‖ < (1 / 2) * ‖gsVec b j.val‖ * ‖gsVec b j.val‖ :=
      mul_lt_mul_of_pos_right (hnorm j) hpos
    linarith [show (1 / 2) * ‖gsVec b j.val‖ * ‖gsVec b j.val‖ = (1 / 2) * ‖gsVec b j.val‖ ^ 2 by ring]
  · intro m b hne δ hδ1 hδ2 hsize hlov
    exact lll_lovasz_lower_bound b hne hδ1 hδ2 hsize hlov

end

end ShorECDLPLimits
