/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import ShorECDLPLimits.Defs
import Mathlib

/-!
# Theorem 7 — Exact Weierstrass affine exception propagation (original)

Closes Caveat #3 of `windowed-shor-ecc-lean`: models the exact incomplete-Weierstrass affine
addition exception locus (`A = 0 ∨ B = 0 ∨ A = B ∨ A = -B`) over any finite additive abelian group
`G` of odd prime order `r > 2` under uniform random start `R_0 ∈ G` and uniform nonzero scalar
`c ∈ (ZMod r)ˣ`:
1. Exact single-addition exception cardinality `3` out of `r` (exact probability `3 / r`) for every
   `S_w ∈ G`, `T_w ≠ 0`, and `c ∈ (ZMod r)ˣ`;
2. Path-exception union bound `≤ 3 * L / r` across `L` additions;
3. Pure-state trace-distance bounds across all three regimes (conditioned good-branch `= √p`,
   orthogonal-garbage `≤ √(2p)`, and arbitrary adversarial error `≤ 2√p`), plus explicit
   `secp256k1` certification `< 2^{-122}` for all `L ≤ 32`.
-/

namespace ShorECDLPLimits

open scoped BigOperators
open Finset

private theorem addOrderOf_eq_prime {G : Type*} [AddCommGroup G] [Fintype G]
    {r : ℕ} (hcard : Fintype.card G = r) (hprime : Nat.Prime r) {x : G} (hx : x ≠ 0) :
    addOrderOf x = r := by
  have hdvd : addOrderOf x ∣ r := hcard ▸ addOrderOf_dvd_card (x := x)
  rcases hprime.eq_one_or_self_of_dvd _ hdvd with h1 | hr
  · exfalso
    have h1' : (1 : ℕ) • x = 0 := by rw [← h1]; exact addOrderOf_nsmul_eq_zero x
    exact hx (by simpa using h1')
  · exact hr

private theorem unit_smul_ne_zero {G : Type*} [AddCommGroup G] [Fintype G]
    {r : ℕ} (hcard : Fintype.card G = r) (hprime : Nat.Prime r)
    {T : G} (hT : T ≠ 0) (c : (ZMod r)ˣ) :
    (c : ZMod r).val • T ≠ 0 := by
  have : Fact (Nat.Prime r) := ⟨hprime⟩
  have hord : addOrderOf T = r := addOrderOf_eq_prime hcard hprime hT
  have hc_ne : (c : ZMod r) ≠ 0 := Units.ne_zero c
  have hval_pos : 0 < (c : ZMod r).val := by
    by_contra h0
    have hv0 : (c : ZMod r).val = 0 := by omega
    exact hc_ne (ZMod.val_injective r (by simp [hv0]))
  have hval_lt : (c : ZMod r).val < r := ZMod.val_lt (c : ZMod r)
  intro hzero
  have hdvd : addOrderOf T ∣ (c : ZMod r).val := addOrderOf_dvd_iff_nsmul_eq_zero.2 hzero
  rw [hord] at hdvd
  have := Nat.le_of_dvd hval_pos hdvd
  omega

private theorem triple_distinct_odd_prime {G : Type*} [AddCommGroup G] [Fintype G]
    {r : ℕ} (hcard : Fintype.card G = r) (hprime : Nat.Prime r) (hr2 : 2 < r)
    {B : G} (hB : B ≠ 0) :
    (0 : G) ≠ B ∧ (0 : G) ≠ -B ∧ B ≠ -B := by
  refine ⟨hB.symm, fun h => hB (neg_eq_zero.1 h.symm), ?_⟩
  intro heq
  have h2B : 2 • B = 0 := by
    rw [two_nsmul]; exact add_eq_zero_iff_eq_neg.2 heq
  have hord : addOrderOf B = r := addOrderOf_eq_prime hcard hprime hB
  have hdvd : r ∣ 2 := by
    rw [← hord]; exact addOrderOf_dvd_iff_nsmul_eq_zero.2 h2B
  have := Nat.le_of_dvd (by norm_num) hdvd
  omega

private theorem single_addition_exc_card {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {r : ℕ} (hcard : Fintype.card G = r) (hprime : Nat.Prime r) (hr2 : 2 < r)
    (S T : G) (hT : T ≠ 0) (c : (ZMod r)ˣ) :
    let B : G := (c : ZMod r).val • T
    B ≠ 0 ∧
    (univ.filter (fun R0 : G =>
      let A := R0 + (c : ZMod r).val • S
      A = 0 ∨ A = B ∨ A = -B)).card = 3 := by
  intro B
  have hB : B ≠ 0 := unit_smul_ne_zero hcard hprime hT c
  obtain ⟨h0B, h0nB, hBnB⟩ := triple_distinct_odd_prime hcard hprime hr2 hB
  refine ⟨hB, ?_⟩
  set s := (c : ZMod r).val • S
  have hset : univ.filter (fun R0 : G =>
      R0 + s = 0 ∨ R0 + s = B ∨ R0 + s = -B) = {-s, B - s, -B - s} := by
    ext R0
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro (h | h | h)
      · left; exact eq_neg_of_add_eq_zero_left h
      · right; left; exact eq_sub_of_add_eq h
      · right; right; exact eq_sub_of_add_eq h
    · rintro (rfl | rfl | rfl)
      · left; simp
      · right; left; simp
      · right; right; simp
  rw [hset]
  have hne1 : (-s : G) ≠ B - s := fun h => h0B (by
    have : 0 = B := by
      calc (0 : G) = -s + s := by abel
        _ = (B - s) + s := by rw [h]
        _ = B := by abel
    exact this)
  have hne2 : (-s : G) ≠ -B - s := fun h => h0nB (by
    have : 0 = -B := by
      calc (0 : G) = -s + s := by abel
        _ = (-B - s) + s := by rw [h]
        _ = -B := by abel
    exact this)
  have hne3 : (B - s : G) ≠ -B - s := fun h => hBnB (by
    calc B = (B - s) + s := by abel
      _ = (-B - s) + s := by rw [h]
      _ = -B := by abel)
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hne3]
  · simp [hne1, hne2]

private theorem path_exception_union_bound {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {r L : ℕ} (hcard : Fintype.card G = r) (hprime : Nat.Prime r) (hr2 : 2 < r)
    (S T : Fin L → G) (hT : ∀ w, T w ≠ 0) (c : (ZMod r)ˣ) :
    ((univ.filter (fun R0 : G => ∃ w : Fin L,
      let A := R0 + (c : ZMod r).val • S w
      let B := (c : ZMod r).val • T w
      A = 0 ∨ A = B ∨ A = -B)).card : ℝ) / (r : ℝ) ≤ 3 * (L : ℝ) / (r : ℝ) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  apply div_le_div_of_nonneg_right _ hrpos.le
  have hsub : univ.filter (fun R0 : G => ∃ w : Fin L,
      let A := R0 + (c : ZMod r).val • S w
      let B := (c : ZMod r).val • T w
      A = 0 ∨ A = B ∨ A = -B) ⊆
      (univ : Finset (Fin L)).biUnion (fun w => univ.filter (fun R0 : G =>
        let A := R0 + (c : ZMod r).val • S w
        let B := (c : ZMod r).val • T w
        A = 0 ∨ A = B ∨ A = -B)) := by
    intro R0 hR0
    simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hR0 ⊢
    exact hR0
  have hnat : (univ.filter (fun R0 : G => ∃ w : Fin L,
      let A := R0 + (c : ZMod r).val • S w
      let B := (c : ZMod r).val • T w
      A = 0 ∨ A = B ∨ A = -B)).card ≤ 3 * L := by
    calc _ ≤ ((univ : Finset (Fin L)).biUnion (fun w => univ.filter (fun R0 : G =>
              let A := R0 + (c : ZMod r).val • S w
              let B := (c : ZMod r).val • T w
              A = 0 ∨ A = B ∨ A = -B))).card := Finset.card_le_card hsub
      _ ≤ ∑ w : Fin L, (univ.filter (fun R0 : G =>
            let A := R0 + (c : ZMod r).val • S w
            let B := (c : ZMod r).val • T w
            A = 0 ∨ A = B ∨ A = -B)).card := Finset.card_biUnion_le
      _ = ∑ _w : Fin L, 3 := Finset.sum_congr rfl (fun w _ =>
            (single_addition_exc_card hcard hprime hr2 (S w) (T w) (hT w) c).2)
      _ = 3 * L := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  exact_mod_cast hnat

private theorem pure_trace_dist_conditioned {X : Type*} [Fintype X] [DecidableEq X]
    (ψ : X → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (E : Finset X)
    (hp_lt : ∑ x ∈ E, ‖ψ x‖ ^ 2 < 1) :
    let p := ∑ x ∈ E, ‖ψ x‖ ^ 2
    let ψ_good : X → ℂ := fun x => if x ∈ E then 0 else ((1 / Real.sqrt (1 - p) : ℝ) : ℂ) * ψ x
    pureTraceDist ψ ψ_good = Real.sqrt p := by
  intro p ψ_good
  have hp_nn : 0 ≤ p := Finset.sum_nonneg (fun x _ => sq_nonneg _)
  have h1p_pos : 0 < 1 - p := sub_pos.2 hp_lt
  have hcomp : ∑ x ∈ Eᶜ, ‖ψ x‖ ^ 2 = 1 - p := by
    have := Finset.sum_add_sum_compl E (fun x => ‖ψ x‖ ^ 2)
    linarith
  have hinner : ∑ x : X, starRingEnd ℂ (ψ x) * ψ_good x = ((Real.sqrt (1 - p) : ℝ) : ℂ) := by
    rw [← Finset.sum_add_sum_compl E]
    have hE0 : ∑ x ∈ E, starRingEnd ℂ (ψ x) * ψ_good x = 0 := by
      apply Finset.sum_eq_zero; intro x hx; simp [ψ_good, hx]
    have hEc : ∑ x ∈ Eᶜ, starRingEnd ℂ (ψ x) * ψ_good x =
        ((1 / Real.sqrt (1 - p) : ℝ) : ℂ) * (((1 - p : ℝ) : ℂ)) := by
      have hterm : ∀ x ∈ Eᶜ, starRingEnd ℂ (ψ x) * ψ_good x =
          ((1 / Real.sqrt (1 - p) : ℝ) : ℂ) * ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
        intro x hx
        have hnx : x ∉ E := Finset.mem_compl.1 hx
        simp only [ψ_good, hnx, ↓reduceIte]
        have hconj : starRingEnd ℂ (ψ x) * ψ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        calc starRingEnd ℂ (ψ x) * (((1 / Real.sqrt (1 - p) : ℝ) : ℂ) * ψ x)
            = ((1 / Real.sqrt (1 - p) : ℝ) : ℂ) * (starRingEnd ℂ (ψ x) * ψ x) := by ring
          _ = _ := by rw [hconj]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Complex.ofReal_sum, hcomp]
    rw [hE0, zero_add, hEc, ← Complex.ofReal_mul]
    congr 1
    have hsne : Real.sqrt (1 - p) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h1p_pos)
    calc (1 / Real.sqrt (1 - p)) * (1 - p)
        = (1 / Real.sqrt (1 - p)) * (Real.sqrt (1 - p) * Real.sqrt (1 - p)) := by
          rw [Real.mul_self_sqrt h1p_pos.le]
      _ = Real.sqrt (1 - p) := by field_simp [hsne]
  unfold pureTraceDist
  rw [hinner, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h1p_pos.le]
  ring_nf

private theorem pure_trace_dist_orthogonal {X : Type*} [Fintype X] [DecidableEq X]
    (ψ φ : X → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (E : Finset X)
    (hagree : ∀ x, x ∉ E → φ x = ψ x)
    (horth : ∑ x ∈ E, starRingEnd ℂ (ψ x) * φ x = 0) :
    pureTraceDist ψ φ ≤ Real.sqrt (2 * ∑ x ∈ E, ‖ψ x‖ ^ 2) := by
  set p := ∑ x ∈ E, ‖ψ x‖ ^ 2
  have hp_nn : 0 ≤ p := Finset.sum_nonneg (fun x _ => sq_nonneg _)
  have hcomp : ∑ x ∈ Eᶜ, ‖ψ x‖ ^ 2 = 1 - p := by
    have := Finset.sum_add_sum_compl E (fun x => ‖ψ x‖ ^ 2)
    linarith
  have hp_le1 : p ≤ 1 := by
    have : 0 ≤ ∑ x ∈ Eᶜ, ‖ψ x‖ ^ 2 := Finset.sum_nonneg (fun x _ => sq_nonneg _)
    linarith
  have hinner : ∑ x : X, starRingEnd ℂ (ψ x) * φ x = ((1 - p : ℝ) : ℂ) := by
    rw [← Finset.sum_add_sum_compl E, horth, zero_add]
    have hterm : ∀ x ∈ Eᶜ, starRingEnd ℂ (ψ x) * φ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      intro x hx
      rw [hagree x (Finset.mem_compl.1 hx), mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum, hcomp]
  unfold pureTraceDist
  rw [hinner, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 hp_le1)]
  apply Real.sqrt_le_sqrt
  nlinarith

private theorem pure_trace_dist_adversarial {X : Type*} [Fintype X] [DecidableEq X]
    (ψ φ : X → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (hφ : ∑ x, ‖φ x‖ ^ 2 = 1) (E : Finset X)
    (hagree : ∀ x, x ∉ E → φ x = ψ x) :
    pureTraceDist ψ φ ≤ 2 * Real.sqrt (∑ x ∈ E, ‖ψ x‖ ^ 2) := by
  set p := ∑ x ∈ E, ‖ψ x‖ ^ 2
  have hp_nn : 0 ≤ p := Finset.sum_nonneg (fun x _ => sq_nonneg _)
  have hcomp : ∑ x ∈ Eᶜ, ‖ψ x‖ ^ 2 = 1 - p := by
    have := Finset.sum_add_sum_compl E (fun x => ‖ψ x‖ ^ 2)
    linarith
  have hφE : ∑ x ∈ E, ‖φ x‖ ^ 2 = p := by
    have hφc : ∑ x ∈ Eᶜ, ‖φ x‖ ^ 2 = ∑ x ∈ Eᶜ, ‖ψ x‖ ^ 2 :=
      Finset.sum_congr rfl (fun x hx => by rw [hagree x (Finset.mem_compl.1 hx)])
    have := Finset.sum_add_sum_compl E (fun x => ‖φ x‖ ^ 2)
    linarith
  have h2sqrt : 2 * Real.sqrt p = Real.sqrt (4 * p) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
  rw [h2sqrt]
  unfold pureTraceDist
  apply Real.sqrt_le_sqrt
  by_cases hp_half : p ≤ 1 / 2
  · -- Bound |⟨ψ|_E, φ|_E⟩| ≤ p via Cauchy–Schwarz
    have hE_bound : ‖∑ x ∈ E, starRingEnd ℂ (ψ x) * φ x‖ ≤ p := by
      have htri : ‖∑ x ∈ E, starRingEnd ℂ (ψ x) * φ x‖ ≤ ∑ x ∈ E, ‖ψ x‖ * ‖φ x‖ := by
        calc ‖∑ x ∈ E, starRingEnd ℂ (ψ x) * φ x‖
            ≤ ∑ x ∈ E, ‖starRingEnd ℂ (ψ x) * φ x‖ := norm_sum_le _ _
          _ = ∑ x ∈ E, ‖ψ x‖ * ‖φ x‖ := by
              apply Finset.sum_congr rfl; intro x _
              rw [norm_mul, Complex.norm_conj]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq E (fun x => ‖ψ x‖) (fun x => ‖φ x‖)
      have hsq : (∑ x ∈ E, ‖ψ x‖ * ‖φ x‖) ^ 2 ≤ p ^ 2 := by
        calc (∑ x ∈ E, ‖ψ x‖ * ‖φ x‖) ^ 2
            ≤ (∑ x ∈ E, ‖ψ x‖ ^ 2) * (∑ x ∈ E, ‖φ x‖ ^ 2) := hcs
          _ = p ^ 2 := by rw [hφE, sq]
      have hle : ∑ x ∈ E, ‖ψ x‖ * ‖φ x‖ ≤ p := by
        nlinarith [Finset.sum_nonneg (fun x (_ : x ∈ E) => mul_nonneg (norm_nonneg (ψ x)) (norm_nonneg (φ x)))]
      exact le_trans htri hle
    have hEc : ∑ x ∈ Eᶜ, starRingEnd ℂ (ψ x) * φ x = ((1 - p : ℝ) : ℂ) := by
      have hterm : ∀ x ∈ Eᶜ, starRingEnd ℂ (ψ x) * φ x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
        intro x hx
        rw [hagree x (Finset.mem_compl.1 hx), mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum, hcomp]
    have hsplit : ∑ x : X, starRingEnd ℂ (ψ x) * φ x =
        ((1 - p : ℝ) : ℂ) + ∑ x ∈ E, starRingEnd ℂ (ψ x) * φ x := by
      rw [← Finset.sum_add_sum_compl E, hEc, add_comm]
    have hnorm_ge : 1 - 2 * p ≤ ‖∑ x : X, starRingEnd ℂ (ψ x) * φ x‖ := by
      rw [hsplit]
      have hrev := norm_add_le (((1 - p : ℝ) : ℂ) + ∑ x ∈ E, starRingEnd ℂ (ψ x) * φ x)
        (-(∑ x ∈ E, starRingEnd ℂ (ψ x) * φ x))
      rw [add_neg_cancel_right, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hrev
      linarith
    have hsq_ge : (1 - 2 * p) ^ 2 ≤ ‖∑ x : X, starRingEnd ℂ (ψ x) * φ x‖ ^ 2 :=
      pow_le_pow_left₀ (by linarith) hnorm_ge 2
    nlinarith
  · push Not at hp_half
    have : 0 ≤ ‖∑ x : X, starRingEnd ℂ (ψ x) * φ x‖ ^ 2 := sq_nonneg _
    linarith

private theorem secp256k1_exception_lt_pow_neg122 (L : ℕ) (hL : L ≤ 32) :
    Real.sqrt (3 * (L : ℝ) / (secp256k1_r : ℝ)) < (2 : ℝ) ^ (-122 : ℤ) ∧
    2 * Real.sqrt (3 * (L : ℝ) / (secp256k1_r : ℝ)) < (2 : ℝ) ^ (-122 : ℤ) := by
  have h2 : 2 * Real.sqrt (3 * (L : ℝ) / (secp256k1_r : ℝ)) < (2 : ℝ) ^ (-122 : ℤ) := by
    have hL' : (L : ℝ) ≤ 32 := by exact_mod_cast hL
    have hr_pos : (0 : ℝ) < (secp256k1_r : ℝ) := by unfold secp256k1_r; norm_num
    have hsq : 4 * (3 * (L : ℝ) / (secp256k1_r : ℝ)) < ((2 : ℝ) ^ (-122 : ℤ)) ^ 2 := by
      have hle : 4 * (3 * (L : ℝ) / (secp256k1_r : ℝ)) ≤ 4 * (3 * 32 / (secp256k1_r : ℝ)) := by
        gcongr
      have hnum : 4 * (3 * (32 : ℝ) / (secp256k1_r : ℝ)) < ((2 : ℝ) ^ (-122 : ℤ)) ^ 2 := by
        unfold secp256k1_r; norm_num
      linarith
    have hnn : 0 ≤ 3 * (L : ℝ) / (secp256k1_r : ℝ) := by positivity
    have hpow_eq : (2 * Real.sqrt (3 * (L : ℝ) / (secp256k1_r : ℝ))) ^ 2 =
        4 * (3 * (L : ℝ) / (secp256k1_r : ℝ)) := by
      rw [mul_pow, Real.sq_sqrt hnn]; norm_num
    nlinarith [Real.sqrt_nonneg (3 * (L : ℝ) / (secp256k1_r : ℝ)),
      show (0 : ℝ) < (2 : ℝ) ^ (-122 : ℤ) by positivity]
  exact ⟨by linarith [Real.sqrt_nonneg (3 * (L : ℝ) / (secp256k1_r : ℝ))], h2⟩

@[expose] public section

/-- **Theorem 7.** Exact Weierstrass affine exception propagation (original; closes Caveat #3 of
`windowed-shor-ecc-lean`): exact single-addition exception count `3` out of `r` (probability `3/r`)
for any odd prime-order group `G`, `L`-addition path union bound `≤ 3L/r`, pure-state trace-distance
bounds across conditioned/orthogonal/adversarial regimes, and `secp256k1` certification `< 2^{-122}`
for all `L ≤ 32`. -/
theorem exact_weierstrass_affine_exception_propagation_proof :
    -- (1) Exact single-addition exception cardinality 3 (probability 3/r) for every c ∈ (ZMod r)ˣ
    (∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {r : ℕ},
        Fintype.card G = r → Nat.Prime r → 2 < r →
        ∀ (S T : G), T ≠ 0 → ∀ c : (ZMod r)ˣ,
          let B : G := (c : ZMod r).val • T
          B ≠ 0 ∧
          (univ.filter (fun R0 : G =>
            let A := R0 + (c : ZMod r).val • S
            A = 0 ∨ A = B ∨ A = -B)).card = 3 ∧
          ((univ.filter (fun R0 : G =>
            let A := R0 + (c : ZMod r).val • S
            A = 0 ∨ A = B ∨ A = -B)).card : ℝ) / (r : ℝ) = 3 / (r : ℝ)) ∧
    -- (2) Path-exception union bound ≤ 3L/r across L additions
    (∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {r L : ℕ},
        Fintype.card G = r → Nat.Prime r → 2 < r →
        ∀ (S T : Fin L → G), (∀ w, T w ≠ 0) → ∀ c : (ZMod r)ˣ,
          ((univ.filter (fun R0 : G => ∃ w : Fin L,
            let A := R0 + (c : ZMod r).val • S w
            let B := (c : ZMod r).val • T w
            A = 0 ∨ A = B ∨ A = -B)).card : ℝ) / (r : ℝ) ≤ 3 * (L : ℝ) / (r : ℝ)) ∧
    -- (3) Pure-state trace-distance bounds (conditioned = √p, orthogonal ≤ √(2p), adversarial ≤ 2√p)
    (∀ {X : Type} [Fintype X] [DecidableEq X] (ψ : X → ℂ), ∑ x, ‖ψ x‖ ^ 2 = 1 →
        ∀ (E : Finset X),
          (let p := ∑ x ∈ E, ‖ψ x‖ ^ 2
           (p < 1 → pureTraceDist ψ (fun x => if x ∈ E then 0 else ((1 / Real.sqrt (1 - p) : ℝ) : ℂ) * ψ x) =
             Real.sqrt p) ∧
           (∀ φ : X → ℂ, (∀ x, x ∉ E → φ x = ψ x) → ∑ x ∈ E, starRingEnd ℂ (ψ x) * φ x = 0 →
             pureTraceDist ψ φ ≤ Real.sqrt (2 * p)) ∧
           (∀ φ : X → ℂ, ∑ x, ‖φ x‖ ^ 2 = 1 → (∀ x, x ∉ E → φ x = ψ x) →
             pureTraceDist ψ φ ≤ 2 * Real.sqrt p))) ∧
    -- (4) Concrete secp256k1 certification: < 2^{-122} for all L ≤ 32
    (∀ L : ℕ, L ≤ 32 →
        Real.sqrt (3 * (L : ℝ) / (secp256k1_r : ℝ)) < (2 : ℝ) ^ (-122 : ℤ) ∧
        2 * Real.sqrt (3 * (L : ℝ) / (secp256k1_r : ℝ)) < (2 : ℝ) ^ (-122 : ℤ)) := by
  refine ⟨?_, ?_, ?_, secp256k1_exception_lt_pow_neg122⟩
  · intro G _ _ _ r hcard hprime hr2 S T hT c
    obtain ⟨hB, hc3⟩ := single_addition_exc_card hcard hprime hr2 S T hT c
    refine ⟨hB, hc3, ?_⟩
    rw [hc3]; norm_num
  · intro G _ _ _ r L hcard hprime hr2 S T hT c
    exact path_exception_union_bound hcard hprime hr2 S T hT c
  · intro X _ _ ψ hψ E
    refine ⟨fun hlt => pure_trace_dist_conditioned ψ hψ E hlt,
            fun φ ha ho => pure_trace_dist_orthogonal ψ φ hψ E ha ho,
            fun φ hφ ha => pure_trace_dist_adversarial ψ φ hψ hφ E ha⟩

end

end ShorECDLPLimits
