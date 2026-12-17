/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import ShorECDLPLimits.Defs
import Mathlib

/-!
# Theorem 8 — Unconditional BDD/CVP unique recovery (original)

Closes Caveat #2 of `windowed-shor-ecc-lean` for exact CVP / enumeration with **zero Gaussian
heuristic**: for any prime `r`, secret `d ∈ ZMod r`, `n ≥ 1` uniform runs `z ∈ (ZMod r)^n`, and
symmetric modular error bound `E` (`4 * E < r`), the fraction of `z` admitting ANY false key
`d' ≠ d` with `distMod r (z_i * d') θ_i ≤ E` for all `i` is unconditionally at most
`(r - 1) * ((4 * E + 1) / r)^n`.
Certifies concrete `secp256k1` unique CVP recovery probability `≥ 1 - 2^{-20}` at
`(n = 19, E ≤ r / 2^17)`, `(n = 20, E ≤ r / 2^16)`, `(n = 28, E ≤ r / 2^12)`, and
`(n = 34, E ≤ r / 2^11)`.
-/

namespace ShorECDLPLimits

open scoped BigOperators
open Finset

private theorem distMod_symm (r : ℕ) (x y : ZMod r) : distMod r x y = distMod r y x := by
  unfold distMod; exact min_comm _ _

private theorem distMod_zero_eq (r : ℕ) (x : ZMod r) : distMod r x 0 = min x.val (-x).val := by
  unfold distMod; simp

private theorem distMod_neg (r : ℕ) (x : ZMod r) : distMod r (-x) 0 = distMod r x 0 := by
  rw [distMod_zero_eq, distMod_zero_eq, neg_neg, min_comm]

private theorem distMod_natCast_le (r : ℕ) [NeZero r] (k : ℕ) : distMod r (k : ZMod r) 0 ≤ k := by
  rw [distMod_zero_eq]
  exact le_trans (min_le_left _ _) (by rw [ZMod.val_natCast]; exact Nat.mod_le k r)

private theorem distMod_sub_eq_zero_dist (r : ℕ) (x y : ZMod r) :
    distMod r x y = distMod r (x - y) 0 := by
  unfold distMod
  rw [sub_zero, zero_sub, neg_sub]

private theorem distMod_triangle (r : ℕ) [NeZero r] (x y z : ZMod r) :
    distMod r x z ≤ distMod r x y + distMod r y z := by
  rw [distMod_sub_eq_zero_dist r x z, distMod_sub_eq_zero_dist r x y, distMod_sub_eq_zero_dist r y z]
  set a := x - y
  set b := y - z
  have hab : x - z = a + b := by ring
  rw [hab]
  have hrep : ∀ w : ZMod r, w = ((distMod r w 0 : ℕ) : ZMod r) ∨ w = -((distMod r w 0 : ℕ) : ZMod r) := by
    intro w
    rw [distMod_zero_eq]
    rcases min_choice w.val (-w).val with h | h <;> rw [h]
    · left; exact (ZMod.natCast_zmod_val w).symm
    · right; rw [ZMod.natCast_zmod_val, neg_neg]
  set u := distMod r a 0
  set v := distMod r b 0
  rcases hrep a with ha | ha <;> rcases hrep b with hb | hb
  · rw [ha, hb, ← Nat.cast_add]; exact distMod_natCast_le r (u + v)
  · rw [ha, hb]
    rcases le_total v u with hvu | huv
    · have hdiff : (u : ZMod r) + -(v : ZMod r) = ((u - v : ℕ) : ZMod r) := by
        rw [Nat.cast_sub hvu]; ring
      rw [hdiff]; exact le_trans (distMod_natCast_le r (u - v)) (by omega)
    · have hdiff : (u : ZMod r) + -(v : ZMod r) = -((v - u : ℕ) : ZMod r) := by
        rw [Nat.cast_sub huv]; ring
      rw [hdiff, distMod_neg]; exact le_trans (distMod_natCast_le r (v - u)) (by omega)
  · rw [ha, hb]
    rcases le_total u v with huv | hvu
    · have hdiff : -(u : ZMod r) + (v : ZMod r) = ((v - u : ℕ) : ZMod r) := by
        rw [Nat.cast_sub huv]; ring
      rw [hdiff]; exact le_trans (distMod_natCast_le r (v - u)) (by omega)
    · have hdiff : -(u : ZMod r) + (v : ZMod r) = -((u - v : ℕ) : ZMod r) := by
        rw [Nat.cast_sub hvu]; ring
      rw [hdiff, distMod_neg]; exact le_trans (distMod_natCast_le r (u - v)) (by omega)
  · rw [ha, hb, show -(u : ZMod r) + -(v : ZMod r) = -((u + v : ℕ) : ZMod r) by push_cast; ring,
      distMod_neg]
    exact distMod_natCast_le r (u + v)

/-- Exact cardinality `2 * B + 1` of the modular ball `{x : ZMod r | distMod r x 0 ≤ B}` when `2 * B < r`. -/
private theorem card_distMod_le (r : ℕ) [NeZero r] (B : ℕ) (hB : 2 * B < r) :
    (univ.filter (fun x : ZMod r => distMod r x 0 ≤ B)).card = 2 * B + 1 := by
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
  have hunion : univ.filter (fun x : ZMod r => distMod r x 0 ≤ B) = S1 ∪ S2 := by
    ext x
    simp only [S1, S2, mem_filter, mem_union, mem_univ, true_and, distMod_zero_eq, min_le_iff,
      hval_neg]
    by_cases h0 : x.val = 0
    · simp [h0]
    · simp [h0]
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    have hlt := ZMod.val_lt x
    omega
  have hS1 : S1.card = B + 1 := by
    have hbij : S1.card = (Finset.range (B + 1)).card := by
      apply Finset.card_nbij (fun x : ZMod r => x.val)
      · intro x hx
        have hx' : x.val ≤ B := by simpa [S1] using hx
        dsimp only
        rw [Finset.mem_coe]
        exact mem_range.2 (by omega)
      · intro x₁ _ x₂ _ h; exact ZMod.val_injective r h
      · intro k hk
        rw [Finset.mem_coe, mem_range] at hk
        refine ⟨(k : ZMod r), ?_, ?_⟩
        · have hklt : k < r := by omega
          have hval : ((k : ZMod r)).val = k := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hklt]
          simp only [S1, Finset.mem_coe, mem_filter, mem_univ, true_and, hval]
          omega
        · dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : k < r)]
    rw [hbij, Finset.card_range]
  have hS2 : S2.card = B := by
    have hbij : S2.card = (Finset.Icc (r - B) (r - 1)).card := by
      apply Finset.card_nbij (fun x : ZMod r => x.val)
      · intro x hx
        have hx' : x.val ≠ 0 ∧ r - x.val ≤ B := by simpa [S2] using hx
        have hlt := ZMod.val_lt x
        dsimp only
        rw [Finset.mem_coe]
        exact mem_Icc.2 ⟨by omega, by omega⟩
      · intro x₁ _ x₂ _ h; exact ZMod.val_injective r h
      · intro k hk
        rw [Finset.mem_coe, mem_Icc] at hk
        refine ⟨(k : ZMod r), ?_, ?_⟩
        · have hklt : k < r := by omega
          have hval : ((k : ZMod r)).val = k := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hklt]
          simp only [S2, Finset.mem_coe, mem_filter, mem_univ, true_and, hval]
          omega
        · dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : k < r)]
    rw [hbij, Nat.card_Icc]
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj, hS1, hS2]
  omega

/-- For any nonzero `Δ` in `ZMod r` (`r` prime), the number of `z ∈ (ZMod r)^n` with
`∀ i, distMod r (z i * Δ) 0 ≤ B` is `(2 * B + 1)^n`. -/
private theorem card_z_scaled_ball (r : ℕ) [Fact (Nat.Prime r)] (n B : ℕ) (hB : 2 * B < r)
    (Δ : ZMod r) (hΔ : Δ ≠ 0) :
    (univ.filter (fun z : Fin n → ZMod r => ∀ i, distMod r (z i * Δ) 0 ≤ B)).card =
      (2 * B + 1) ^ n := by
  let ball : Finset (ZMod r) := univ.filter (fun x : ZMod r => distMod r x 0 ≤ B)
  have hbij : (univ.filter (fun z : Fin n → ZMod r => ∀ i, distMod r (z i * Δ) 0 ≤ B)).card =
      (Fintype.piFinset (fun _ : Fin n => ball)).card := by
    apply Finset.card_nbij (fun z i => z i * Δ)
    · intro z hz
      have hz' : ∀ i, distMod r (z i * Δ) 0 ≤ B := by simpa using hz
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro i
      simp only [ball, mem_filter, mem_univ, true_and]
      exact hz' i
    · intro z₁ _ z₂ _ heq
      funext i
      have hi := congrFun heq i
      exact mul_right_cancel₀ hΔ hi
    · intro y hy
      rw [Finset.mem_coe, Fintype.mem_piFinset] at hy
      refine ⟨fun i => y i * Δ⁻¹, ?_, ?_⟩
      · simp only [Finset.mem_coe, mem_filter, mem_univ, true_and]
        intro i
        rw [mul_assoc, inv_mul_cancel₀ hΔ, mul_one]
        have hi := hy i
        simp only [ball, mem_filter, mem_univ, true_and] at hi
        exact hi
      · funext i; dsimp only
        rw [mul_assoc, inv_mul_cancel₀ hΔ, mul_one]
  rw [hbij, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    card_distMod_le r B hB]

private theorem unconditional_cvp_card_bound (r : ℕ) (hr : Nat.Prime r) (n E : ℕ) (hE : 4 * E < r) :
    haveI : Fact (Nat.Prime r) := ⟨hr⟩
    ((univ.filter (fun z : Fin n → ZMod r =>
      ∃ d d' : ZMod r, ∃ θ : Fin n → ZMod r, d' ≠ d ∧
        (∀ i, distMod r (z i * d) (θ i) ≤ E) ∧
        (∀ i, distMod r (z i * d') (θ i) ≤ E))).card : ℝ) / ((r : ℝ) ^ n) ≤
      ((r - 1 : ℕ) : ℝ) * (((4 * E + 1 : ℕ) : ℝ) / (r : ℝ)) ^ n := by
  have : Fact (Nat.Prime r) := ⟨hr⟩
  have hsub : univ.filter (fun z : Fin n → ZMod r =>
      ∃ d d' : ZMod r, ∃ θ : Fin n → ZMod r, d' ≠ d ∧
        (∀ i, distMod r (z i * d) (θ i) ≤ E) ∧
        (∀ i, distMod r (z i * d') (θ i) ≤ E)) ⊆
      ((univ : Finset (ZMod r)).erase 0).biUnion
        (fun Δ => univ.filter (fun z : Fin n → ZMod r => ∀ i, distMod r (z i * Δ) 0 ≤ 2 * E)) := by
    intro z hz
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_erase] at hz ⊢
    obtain ⟨d, d', θ, hne, hd, hd'⟩ := hz
    refine ⟨d' - d, ⟨sub_ne_zero.2 hne, trivial⟩, ?_⟩
    intro i
    have htri := distMod_triangle r (z i * d') (θ i) (z i * d)
    rw [distMod_symm r (θ i) (z i * d)] at htri
    have hmul : z i * (d' - d) = z i * d' - z i * d := by ring
    rw [hmul, ← distMod_sub_eq_zero_dist]
    have := hd i
    have := hd' i
    omega
  have hnat : (univ.filter (fun z : Fin n → ZMod r =>
      ∃ d d' : ZMod r, ∃ θ : Fin n → ZMod r, d' ≠ d ∧
        (∀ i, distMod r (z i * d) (θ i) ≤ E) ∧
        (∀ i, distMod r (z i * d') (θ i) ≤ E))).card ≤ (r - 1) * (4 * E + 1) ^ n := by
    calc _ ≤ (((univ : Finset (ZMod r)).erase 0).biUnion
              (fun Δ => univ.filter (fun z : Fin n → ZMod r =>
                ∀ i, distMod r (z i * Δ) 0 ≤ 2 * E))).card := Finset.card_le_card hsub
      _ ≤ ∑ Δ ∈ (univ : Finset (ZMod r)).erase 0,
            (univ.filter (fun z : Fin n → ZMod r => ∀ i, distMod r (z i * Δ) 0 ≤ 2 * E)).card :=
          Finset.card_biUnion_le
      _ = ∑ _Δ ∈ (univ : Finset (ZMod r)).erase 0, (4 * E + 1) ^ n := by
          apply Finset.sum_congr rfl; intro Δ hΔ
          have hcard := card_z_scaled_ball r n (2 * E) (by omega) Δ (Finset.ne_of_mem_erase hΔ)
          have h4 : 2 * (2 * E) + 1 = 4 * E + 1 := by omega
          rw [h4] at hcard; exact hcard
      _ = (r - 1) * (4 * E + 1) ^ n := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ,
            ZMod.card, smul_eq_mul]
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr.pos
  have hreal : ((univ.filter (fun z : Fin n → ZMod r =>
      ∃ d d' : ZMod r, ∃ θ : Fin n → ZMod r, d' ≠ d ∧
        (∀ i, distMod r (z i * d) (θ i) ≤ E) ∧
        (∀ i, distMod r (z i * d') (θ i) ≤ E))).card : ℝ) ≤
      ((r - 1 : ℕ) : ℝ) * ((4 * E + 1 : ℕ) : ℝ) ^ n := by
    exact_mod_cast hnat
  calc _ ≤ (((r - 1 : ℕ) : ℝ) * ((4 * E + 1 : ℕ) : ℝ) ^ n) / ((r : ℝ) ^ n) :=
        div_le_div_of_nonneg_right hreal (by positivity)
    _ = ((r - 1 : ℕ) : ℝ) * (((4 * E + 1 : ℕ) : ℝ) / (r : ℝ)) ^ n := by
        rw [div_pow]; ring

private theorem secp256k1_cvp_cert :
    (∀ E : ℕ, E ≤ secp256k1_r / 2 ^ 17 → 4 * E < secp256k1_r ∧
        ((secp256k1_r - 1 : ℕ) : ℝ) * (((4 * E + 1 : ℕ) : ℝ) / (secp256k1_r : ℝ)) ^ 19 ≤
          (2 : ℝ) ^ (-20 : ℤ)) ∧
    (∀ E : ℕ, E ≤ secp256k1_r / 2 ^ 16 → 4 * E < secp256k1_r ∧
        ((secp256k1_r - 1 : ℕ) : ℝ) * (((4 * E + 1 : ℕ) : ℝ) / (secp256k1_r : ℝ)) ^ 20 ≤
          (2 : ℝ) ^ (-20 : ℤ)) ∧
    (∀ E : ℕ, E ≤ secp256k1_r / 2 ^ 12 → 4 * E < secp256k1_r ∧
        ((secp256k1_r - 1 : ℕ) : ℝ) * (((4 * E + 1 : ℕ) : ℝ) / (secp256k1_r : ℝ)) ^ 28 ≤
          (2 : ℝ) ^ (-20 : ℤ)) ∧
    (∀ E : ℕ, E ≤ secp256k1_r / 2 ^ 11 → 4 * E < secp256k1_r ∧
        ((secp256k1_r - 1 : ℕ) : ℝ) * (((4 * E + 1 : ℕ) : ℝ) / (secp256k1_r : ℝ)) ^ 34 ≤
          (2 : ℝ) ^ (-20 : ℤ)) := by
  have hmono : ∀ (n E Emax : ℕ), E ≤ Emax →
      ((secp256k1_r - 1 : ℕ) : ℝ) * (((4 * E + 1 : ℕ) : ℝ) / (secp256k1_r : ℝ)) ^ n ≤
      ((secp256k1_r - 1 : ℕ) : ℝ) * (((4 * Emax + 1 : ℕ) : ℝ) / (secp256k1_r : ℝ)) ^ n := by
    intro n E Emax hE
    have hle : (4 * E + 1 : ℕ) ≤ 4 * Emax + 1 := by omega
    gcongr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E hE
    refine ⟨by unfold secp256k1_r at hE ⊢; omega, ?_⟩
    exact le_trans (hmono 19 E (secp256k1_r / 2 ^ 17) hE) (by unfold secp256k1_r; norm_num)
  · intro E hE
    refine ⟨by unfold secp256k1_r at hE ⊢; omega, ?_⟩
    exact le_trans (hmono 20 E (secp256k1_r / 2 ^ 16) hE) (by unfold secp256k1_r; norm_num)
  · intro E hE
    refine ⟨by unfold secp256k1_r at hE ⊢; omega, ?_⟩
    exact le_trans (hmono 28 E (secp256k1_r / 2 ^ 12) hE) (by unfold secp256k1_r; norm_num)
  · intro E hE
    refine ⟨by unfold secp256k1_r at hE ⊢; omega, ?_⟩
    exact le_trans (hmono 34 E (secp256k1_r / 2 ^ 11) hE) (by unfold secp256k1_r; norm_num)

@[expose] public section

/-- **Theorem 8.** Unconditional BDD/CVP unique recovery (original; closes Caveat #2 of
`windowed-shor-ecc-lean` for exact CVP / enumeration with zero Gaussian heuristic), together with
concrete `secp256k1` certifications `≥ 1 - 2^{-20}` at `(n=19, E≤r/2^17)`, `(n=20, E≤r/2^16)`,
`(n=28, E≤r/2^12)`, and `(n=34, E≤r/2^11)`. -/
theorem unconditional_bdd_cvp_unique_recovery_proof :
    (∀ (r : ℕ) (hr : Nat.Prime r) (n E : ℕ), 4 * E < r →
        haveI : NeZero r := ⟨hr.ne_zero⟩
        ((univ.filter (fun z : Fin n → ZMod r =>
          ∃ d d' : ZMod r, ∃ θ : Fin n → ZMod r, d' ≠ d ∧
            (∀ i, distMod r (z i * d) (θ i) ≤ E) ∧
            (∀ i, distMod r (z i * d') (θ i) ≤ E))).card : ℝ) / ((r : ℝ) ^ n) ≤
          ((r - 1 : ℕ) : ℝ) * (((4 * E + 1 : ℕ) : ℝ) / (r : ℝ)) ^ n) ∧
    (∀ E : ℕ, E ≤ secp256k1_r / 2 ^ 17 → 4 * E < secp256k1_r ∧
        ((secp256k1_r - 1 : ℕ) : ℝ) * (((4 * E + 1 : ℕ) : ℝ) / (secp256k1_r : ℝ)) ^ 19 ≤
          (2 : ℝ) ^ (-20 : ℤ)) ∧
    (∀ E : ℕ, E ≤ secp256k1_r / 2 ^ 16 → 4 * E < secp256k1_r ∧
        ((secp256k1_r - 1 : ℕ) : ℝ) * (((4 * E + 1 : ℕ) : ℝ) / (secp256k1_r : ℝ)) ^ 20 ≤
          (2 : ℝ) ^ (-20 : ℤ)) ∧
    (∀ E : ℕ, E ≤ secp256k1_r / 2 ^ 12 → 4 * E < secp256k1_r ∧
        ((secp256k1_r - 1 : ℕ) : ℝ) * (((4 * E + 1 : ℕ) : ℝ) / (secp256k1_r : ℝ)) ^ 28 ≤
          (2 : ℝ) ^ (-20 : ℤ)) ∧
    (∀ E : ℕ, E ≤ secp256k1_r / 2 ^ 11 → 4 * E < secp256k1_r ∧
        ((secp256k1_r - 1 : ℕ) : ℝ) * (((4 * E + 1 : ℕ) : ℝ) / (secp256k1_r : ℝ)) ^ 34 ≤
          (2 : ℝ) ^ (-20 : ℤ)) := by
  refine ⟨fun r hr n E hE => unconditional_cvp_card_bound r hr n E hE, secp256k1_cvp_cert⟩

end

end ShorECDLPLimits
