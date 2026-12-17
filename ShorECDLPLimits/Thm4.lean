/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import ShorECDLPLimits.Defs
import Mathlib

/-!
# Theorem 4 — Eisenstein unit-orbit and mixed-radix table sizes

Formalizes `arXiv:2611.31585` §5.2 and Appendix D:
1. Eisenstein integers `ℤ[ω]` (`ω² + ω + 1 = 0`) and their 6-element unit group `U = {±1, ±ω, ±ω²}`;
2. Exact orbit decomposition of `ℤ[ω] / (2^W)` (`W ≥ 1`, `4^W` elements): 1 fixed point `(0,0)`,
   1 orbit of size 3 (the nonzero multiples of `2^{W-1}`), and `(4^W - 4)/6` free orbits of size 6,
   giving exact orbit count `(4^W - 4)/6 + 2` (`10924` at `W = 8`, `43692` at `W = 9`);
3. Exact mixed-radix CRT isomorphism `ℤ[ω] / (q · 2^W) ≃ ZMod 7 × ℤ[ω]/(2^W)` for both primes
   `q = 3 + ω` (`ω ≡ 4 mod 7`) and `q = 2 - ω` (`ω ≡ 2 mod 7`) above `7 = (3 + ω)(2 - ω)`,
   free transitive `U`-action on `(ZMod 7)ˣ`, and exact orbit count `(7 * 4^W - 4)/6 + 2`
   (`19116` at `W = 7`).
-/

@[expose] public section

namespace ShorECDLPLimits

open scoped BigOperators
open Finset

/-! ## Basic Eisenstein unit group identities -/

theorem eisen_omega_poly :
    let ω : ℤ × ℤ := (0, 1)
    let ω2 := eisenMul ω ω
    (ω2.1 + ω.1 + 1, ω2.2 + ω.2 + 0) = (0, 0) := by
  decide

theorem eisen_split_seven :
    eisenMul (3, 1) (2, -1) = (7, 0) := by
  decide

theorem eisenUnit_injective : Function.Injective eisenUnit := by
  intro u v h
  fin_cases u <;> fin_cases v <;> simp_all [eisenUnit]

theorem eisenUnit_mul (u v : Fin 6) :
    eisenMul (eisenUnit u) (eisenUnit v) = eisenUnit (u + v) := by
  fin_cases u <;> fin_cases v <;> decide

theorem eisenActMod_zero (W : ℕ) (x : ZMod (2 ^ W) × ZMod (2 ^ W)) :
    eisenActMod W 0 x = x := by
  simp [eisenActMod, eisenUnit]

theorem eisenActMod_add (W : ℕ) (u v : Fin 6) (x : ZMod (2 ^ W) × ZMod (2 ^ W)) :
    eisenActMod W u (eisenActMod W v x) = eisenActMod W (u + v) x := by
  rcases x with ⟨a, b⟩
  have hmul := eisenUnit_mul u v
  unfold eisenActMod
  rw [← hmul]
  simp only [eisenMul, Int.cast_sub, Int.cast_add, Int.cast_mul]
  ext <;> ring

/-! ## Part (i): Orbits in `ℤ[ω] / (2^W)` -/

theorem two_mul_eq_zero_iff_pow2 (W : ℕ) (hW : 1 ≤ W) (a : ZMod (2 ^ W)) :
    2 * a = 0 ↔ a = 0 ∨ a = ((2 ^ (W - 1) : ℕ) : ZMod (2 ^ W)) := by
  have hpow : 2 ^ W = 2 * 2 ^ (W - 1) := by
    conv_lhs => rw [show W = (W - 1) + 1 by omega, pow_succ, mul_comm]
  constructor
  · intro h
    have hdvd : 2 ^ W ∣ 2 * a.val := by
      have hcast : ((2 * a.val : ℕ) : ZMod (2 ^ W)) = 0 := by
        push_cast; simpa [ZMod.natCast_zmod_val] using h
      exact (ZMod.natCast_eq_zero_iff _ _).1 hcast
    have hdvd' : 2 * 2 ^ (W - 1) ∣ 2 * a.val := by rwa [← hpow]
    have hdvd2 : 2 ^ (W - 1) ∣ a.val := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).1 hdvd'
    obtain ⟨k, hk⟩ := hdvd2
    have hlt : a.val < 2 * 2 ^ (W - 1) := hpow ▸ ZMod.val_lt a
    have hk_lt : k < 2 := by
      have hpos : 0 < 2 ^ (W - 1) := by positivity
      nlinarith
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · left
      have hv0 : a.val = 0 := by simpa using hk
      exact ZMod.val_injective (2 ^ W) (by simpa using hv0)
    · right
      have hv1 : a.val = 2 ^ (W - 1) := by simpa using hk
      have hval2 : (((2 ^ (W - 1) : ℕ) : ZMod (2 ^ W))).val = 2 ^ (W - 1) := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
        have : 0 < 2 ^ (W - 1) := by positivity
        omega
      exact ZMod.val_injective (2 ^ W) (hv1.trans hval2.symm)
  · rintro (rfl | rfl)
    · ring
    · have hcast : (2 : ZMod (2 ^ W)) * ((2 ^ (W - 1) : ℕ) : ZMod (2 ^ W)) =
          ((2 ^ W : ℕ) : ZMod (2 ^ W)) := by
        rw [hpow]; push_cast; ring
      rw [hcast, ZMod.natCast_self]

theorem three_mul_eq_zero_pow2 (W : ℕ) (a : ZMod (2 ^ W)) (h : 3 * a = 0) : a = 0 := by
  have hdvd : 2 ^ W ∣ 3 * a.val := by
    have hcast : ((3 * a.val : ℕ) : ZMod (2 ^ W)) = 0 := by
      push_cast; simpa [ZMod.natCast_zmod_val] using h
    exact (ZMod.natCast_eq_zero_iff _ _).1 hcast
  have hcop : Nat.Coprime (2 ^ W) 3 := (by decide : Nat.Coprime 2 3).pow_left W
  have hdvd_a : 2 ^ W ∣ a.val := hcop.dvd_of_dvd_mul_left hdvd
  have hv0 : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_a (ZMod.val_lt a)
  exact ZMod.val_injective (2 ^ W) (by simpa using hv0)

theorem half_ne_zero_pow2 (W : ℕ) (hW : 1 ≤ W) :
    ((2 ^ (W - 1) : ℕ) : ZMod (2 ^ W)) ≠ 0 := by
  intro h
  have hdvd : 2 ^ W ∣ 2 ^ (W - 1) := (ZMod.natCast_eq_zero_iff _ _).1 h
  have hlt : 2 ^ (W - 1) < 2 ^ W := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hpos : 0 < 2 ^ (W - 1) := by positivity
  have := Nat.le_of_dvd hpos hdvd
  omega

theorem eisenOrb2_eq_of_mem (W : ℕ) (x y : ZMod (2 ^ W) × ZMod (2 ^ W))
    (hy : y ∈ univ.image (fun u : Fin 6 => eisenActMod W u x)) :
    univ.image (fun u : Fin 6 => eisenActMod W u y) =
      univ.image (fun u : Fin 6 => eisenActMod W u x) := by
  simp only [mem_image, mem_univ, true_and] at hy
  obtain ⟨u₀, rfl⟩ := hy
  ext z
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u + u₀, (eisenActMod_add W u u₀ x).symm⟩
  · rintro ⟨u, rfl⟩
    refine ⟨u - u₀, ?_⟩
    rw [eisenActMod_add, sub_add_cancel]

theorem eisenOrb2_disjoint_or_eq (W : ℕ) (x y : ZMod (2 ^ W) × ZMod (2 ^ W)) :
    univ.image (fun u : Fin 6 => eisenActMod W u x) =
      univ.image (fun u : Fin 6 => eisenActMod W u y) ∨
    Disjoint (univ.image (fun u : Fin 6 => eisenActMod W u x))
      (univ.image (fun u : Fin 6 => eisenActMod W u y)) := by
  by_cases h : (univ.image (fun u : Fin 6 => eisenActMod W u x) ∩
      univ.image (fun u : Fin 6 => eisenActMod W u y)).Nonempty
  · left
    obtain ⟨z, hz⟩ := h
    rw [mem_inter] at hz
    have h1 := eisenOrb2_eq_of_mem W x z hz.1
    have h2 := eisenOrb2_eq_of_mem W y z hz.2
    exact h1.symm.trans h2
  · right
    rw [Finset.disjoint_iff_inter_eq_empty]
    exact Finset.not_nonempty_iff_eq_empty.1 h

theorem eisenOrb2_zero (W : ℕ) :
    univ.image (fun u : Fin 6 => eisenActMod W u (0, 0)) = {(0, 0)} := by
  ext z
  simp only [mem_image, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨u, rfl⟩
    fin_cases u <;> simp [eisenActMod, eisenUnit]
  · rintro rfl
    exact ⟨0, eisenActMod_zero W (0, 0)⟩

theorem eisenOrb2_half (W : ℕ) (hW : 1 ≤ W) :
    let h : ZMod (2 ^ W) := ((2 ^ (W - 1) : ℕ) : ZMod (2 ^ W))
    univ.image (fun u : Fin 6 => eisenActMod W u (h, 0)) = {(h, 0), (0, h), (h, h)} ∧
    ({(h, 0), (0, h), (h, h)} : Finset (ZMod (2 ^ W) × ZMod (2 ^ W))).card = 3 := by
  intro h
  have h2h : 2 * h = 0 := (two_mul_eq_zero_iff_pow2 W hW h).2 (Or.inr rfl)
  have hneg : -h = h := by
    have : h + h = 0 := by rw [← two_mul]; exact h2h
    exact eq_of_sub_eq_zero (by linear_combination -this)
  have hne : h ≠ 0 := half_ne_zero_pow2 W hW
  constructor
  · ext z
    simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨u, rfl⟩
      fin_cases u <;> simp only [eisenActMod, eisenUnit, Int.cast_zero, Int.cast_one, Int.cast_neg]
      · left; ext <;> ring
      · right; right; ext <;> ring
      · right; left; ext <;> ring
      · left; ext <;> simp [hneg]
      · right; right; ext <;> simp [hneg]
      · right; left; ext <;> simp [hneg]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by simp [eisenActMod, eisenUnit]⟩
      · exact ⟨2, by simp [eisenActMod, eisenUnit]⟩
      · exact ⟨1, by simp [eisenActMod, eisenUnit]⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [mem_singleton, Prod.mk.injEq, not_and]; intro h0; exact (hne h0.symm).elim
    · simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or]
      exact ⟨fun h1 => hne h1.1, fun h2 => hne h2.2.symm⟩

theorem eisenOrb2_free_card (W : ℕ) (_hW : 1 ≤ W) (x : ZMod (2 ^ W) × ZMod (2 ^ W))
    (hfree : ¬(2 * x.1 = 0 ∧ 2 * x.2 = 0)) :
    (univ.image (fun u : Fin 6 => eisenActMod W u x)).card = 6 := by
  rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro u v huv
  have hfix : eisenActMod W (u - v) x = x := by
    have h1 := congrArg (eisenActMod W (-v)) huv
    rw [eisenActMod_add, eisenActMod_add, neg_add_cancel, eisenActMod_zero] at h1
    simpa [sub_eq_add_neg, add_comm] using h1
  generalize hk : u - v = k at hfix
  rcases x with ⟨a, b⟩
  fin_cases k
  · exact sub_eq_zero.1 hk
  · exfalso
    simp only [eisenActMod, eisenUnit, Int.cast_one, one_mul, Prod.mk.injEq] at hfix
    have hb0 : b = 0 := by linear_combination -hfix.1
    have ha0 : a = 0 := by linear_combination hfix.2 + hb0
    exact hfree ⟨by simp [ha0], by simp [hb0]⟩
  · exfalso
    simp only [eisenActMod, eisenUnit, Int.cast_zero, Int.cast_one, zero_mul, one_mul,
      zero_sub, zero_add, Prod.mk.injEq] at hfix
    have h3b : 3 * b = 0 := by linear_combination -hfix.1 - hfix.2
    have hb0 : b = 0 := three_mul_eq_zero_pow2 W b h3b
    have ha0 : a = 0 := by linear_combination -hfix.1 - hb0
    exact hfree ⟨by simp [ha0], by simp [hb0]⟩
  · exfalso
    simp only [eisenActMod, eisenUnit, Int.cast_zero, Int.cast_neg, Int.cast_one,
      neg_mul, one_mul, zero_mul, sub_zero, add_zero, Prod.mk.injEq] at hfix
    have h2a : 2 * a = 0 := by linear_combination -hfix.1
    have h2b : 2 * b = 0 := by linear_combination -hfix.2
    exact hfree ⟨h2a, h2b⟩
  · exfalso
    simp only [eisenActMod, eisenUnit, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
      Prod.mk.injEq] at hfix
    have h3a : 3 * a = 0 := by linear_combination -hfix.1 - hfix.2
    have ha0 : a = 0 := three_mul_eq_zero_pow2 W a h3a
    have hb0 : b = 0 := by linear_combination -hfix.2 - ha0
    exact hfree ⟨by simp [ha0], by simp [hb0]⟩
  · exfalso
    simp only [eisenActMod, eisenUnit, Int.cast_zero, Int.cast_neg, Int.cast_one,
      zero_mul, neg_mul, one_mul, zero_sub, zero_add, neg_neg, Prod.mk.injEq] at hfix
    have ha0 : a = 0 := by linear_combination -hfix.2
    have hb0 : b = 0 := by linear_combination hfix.1 + ha0
    exact hfree ⟨by simp [ha0], by simp [hb0]⟩

theorem pow4_sub4_dvd6 (W : ℕ) (hW : 1 ≤ W) : 6 ∣ (4 ^ W - 4) := by
  have hmod : 4 ^ W % 6 = 4 := by
    induction W with
    | zero => omega
    | succ n ih =>
      rcases Nat.lt_or_ge n 1 with h | h
      · have hn0 : n = 0 := by omega
        subst hn0; decide
      · have := ih h
        rw [pow_succ]; omega
  have hge : 4 ≤ 4 ^ W := by
    calc 4 = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  have hdiv : 4 ^ W = 6 * (4 ^ W / 6) + 4 := by
    have h := Nat.div_add_mod (4 ^ W) 6
    omega
  refine ⟨4 ^ W / 6, ?_⟩
  omega

/-- Exact orbit count of `ℤ[ω] / (2^W)` under the 6-element unit group: `(4^W - 4)/6 + 2`. -/
theorem eisenOrbits2_card (W : ℕ) (hW : 1 ≤ W) :
    (eisenOrbits2 W).card = (4 ^ W - 4) / 6 + 2 := by
  set h : ZMod (2 ^ W) := ((2 ^ (W - 1) : ℕ) : ZMod (2 ^ W))
  set O0 : Finset (ZMod (2 ^ W) × ZMod (2 ^ W)) := {(0, 0)}
  set O3 : Finset (ZMod (2 ^ W) × ZMod (2 ^ W)) := {(h, 0), (0, h), (h, h)}
  have hO0_eq : univ.image (fun u : Fin 6 => eisenActMod W u (0, 0)) = O0 := eisenOrb2_zero W
  have hO3_eq : univ.image (fun u : Fin 6 => eisenActMod W u (h, 0)) = O3 := (eisenOrb2_half W hW).1
  have hO3_card : O3.card = 3 := (eisenOrb2_half W hW).2
  have hO0_mem : O0 ∈ eisenOrbits2 W := by
    rw [← hO0_eq]; exact mem_image_of_mem _ (mem_univ (0, 0))
  have hO3_mem : O3 ∈ eisenOrbits2 W := by
    rw [← hO3_eq]; exact mem_image_of_mem _ (mem_univ (h, 0))
  have hO0_ne_O3 : O0 ≠ O3 := by
    intro heq
    have h1 : O0.card = 1 := Finset.card_singleton _
    rw [heq] at h1
    omega
  -- Sum of orbit sizes equals total cardinality 4^W
  have hdisj : (eisenOrbits2 W : Set (Finset (ZMod (2 ^ W) × ZMod (2 ^ W)))).PairwiseDisjoint id := by
    intro A hA B hB hne
    simp only [Finset.mem_coe, eisenOrbits2, mem_image, mem_univ, true_and] at hA hB
    obtain ⟨x, rfl⟩ := hA
    obtain ⟨y, rfl⟩ := hB
    rcases eisenOrb2_disjoint_or_eq W x y with heq | hd
    · exact (hne heq).elim
    · exact hd
  have hbiUnion : (eisenOrbits2 W).biUnion id = univ := by
    ext x
    simp only [mem_biUnion, id_eq, mem_univ, iff_true]
    refine ⟨univ.image (fun u : Fin 6 => eisenActMod W u x),
      mem_image_of_mem _ (mem_univ x), ?_⟩
    exact mem_image.2 ⟨0, mem_univ 0, eisenActMod_zero W x⟩
  have hsum_card : ∑ O ∈ eisenOrbits2 W, O.card = 4 ^ W := by
    have h1 := Finset.card_biUnion hdisj
    rw [hbiUnion, Finset.card_univ, Fintype.card_prod, ZMod.card] at h1
    have hpow : 2 ^ W * 2 ^ W = 4 ^ W := by
      rw [← mul_pow]; norm_num
    rw [hpow] at h1
    exact h1.symm
  -- Every orbit other than O0 and O3 has card 6
  set rest := (eisenOrbits2 W).erase O0 |>.erase O3
  have hrest_card6 : ∀ O ∈ rest, O.card = 6 := by
    intro O hO
    simp only [rest, mem_erase, eisenOrbits2, mem_image, mem_univ, true_and] at hO
    obtain ⟨hne3, hne0, x, rfl⟩ := hO
    apply eisenOrb2_free_card W hW x
    rintro ⟨h2a, h2b⟩
    rw [two_mul_eq_zero_iff_pow2 W hW] at h2a h2b
    rcases h2a with ha0 | hah <;> rcases h2b with hb0 | hbh
    · apply hne0
      have hx : x = (0, 0) := Prod.ext ha0 hb0
      rw [hx, hO0_eq]
    · apply hne3
      have hx : x = (0, h) := Prod.ext ha0 hbh
      have hmem : (0, h) ∈ O3 := by simp [O3]
      rw [← hO3_eq] at hmem
      rw [hx]; exact (eisenOrb2_eq_of_mem W (h, 0) (0, h) hmem).trans hO3_eq
    · apply hne3
      have hx : x = (h, 0) := Prod.ext hah hb0
      rw [hx, hO3_eq]
    · apply hne3
      have hx : x = (h, h) := Prod.ext hah hbh
      have hmem : (h, h) ∈ O3 := by simp [O3]
      rw [← hO3_eq] at hmem
      rw [hx]; exact (eisenOrb2_eq_of_mem W (h, 0) (h, h) hmem).trans hO3_eq
  have hO3_mem' : O3 ∈ (eisenOrbits2 W).erase O0 := mem_erase.2 ⟨hO0_ne_O3.symm, hO3_mem⟩
  have hsplit : ∑ O ∈ eisenOrbits2 W, O.card = O0.card + O3.card + ∑ O ∈ rest, O.card := by
    rw [← Finset.add_sum_erase _ _ hO0_mem, ← Finset.add_sum_erase _ _ hO3_mem']
    ring
  have hsum_rest : ∑ O ∈ rest, O.card = rest.card * 6 := by
    rw [Finset.sum_congr rfl hrest_card6, Finset.sum_const, smul_eq_mul]
  have hcard_rest : rest.card + 2 = (eisenOrbits2 W).card := by
    have h1 : rest.card + 1 = ((eisenOrbits2 W).erase O0).card := Finset.card_erase_add_one hO3_mem'
    have h2 : ((eisenOrbits2 W).erase O0).card + 1 = (eisenOrbits2 W).card :=
      Finset.card_erase_add_one hO0_mem
    omega
  have hO0_card : O0.card = 1 := Finset.card_singleton _
  rw [hsplit, hO0_card, hO3_card, hsum_rest] at hsum_card
  obtain ⟨q, hq⟩ := pow4_sub4_dvd6 W hW
  have hge : 4 ≤ 4 ^ W := by
    calc 4 = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  have hpow_eq : 4 ^ W = 6 * q + 4 := by omega
  rw [hpow_eq] at hsum_card ⊢
  omega

/-! ## Part (ii): Mixed-radix `ℤ[ω] / (q · 2^W)` for `q = 3 + ω` and `q = 2 - ω` -/

theorem eisenUnit_mod7_free_trans (ω7 : ZMod 7) (hω : ω7 = 4 ∨ ω7 = 2) :
    (∀ u : Fin 6, ((eisenUnit u).1 : ZMod 7) + (eisenUnit u).2 * ω7 ≠ 0) ∧
    (∀ r : ZMod 7, r ≠ 0 → ∃! u : Fin 6,
      ((eisenUnit u).1 : ZMod 7) + (eisenUnit u).2 * ω7 = r) ∧
    (∀ u v : Fin 6,
      (((eisenUnit u).1 : ZMod 7) + (eisenUnit u).2 * ω7) *
        (((eisenUnit v).1 : ZMod 7) + (eisenUnit v).2 * ω7) =
      ((eisenUnit (u + v)).1 : ZMod 7) + (eisenUnit (u + v)).2 * ω7) := by
  have hcheck4 : ∀ r : ZMod 7, r ≠ 0 → ∃ u : Fin 6,
      (((eisenUnit u).1 : ZMod 7) + (eisenUnit u).2 * 4 = r) ∧
      ∀ v : Fin 6, ((eisenUnit v).1 : ZMod 7) + (eisenUnit v).2 * 4 = r → v = u := by decide
  have hcheck2 : ∀ r : ZMod 7, r ≠ 0 → ∃ u : Fin 6,
      (((eisenUnit u).1 : ZMod 7) + (eisenUnit u).2 * 2 = r) ∧
      ∀ v : Fin 6, ((eisenUnit v).1 : ZMod 7) + (eisenUnit v).2 * 2 = r → v = u := by decide
  rcases hω with rfl | rfl
  · exact ⟨by decide, fun r hr => hcheck4 r hr, by decide⟩
  · exact ⟨by decide, fun r hr => hcheck2 r hr, by decide⟩

theorem eisenActMixed_zero (W : ℕ) (ω7 : ZMod 7)
    (x : ZMod 7 × (ZMod (2 ^ W) × ZMod (2 ^ W))) :
    eisenActMixed W ω7 0 x = x := by
  rcases x with ⟨r, y⟩
  simp [eisenActMixed, eisenUnit, eisenActMod_zero]

theorem eisenActMixed_add (W : ℕ) (ω7 : ZMod 7) (hω : ω7 = 4 ∨ ω7 = 2) (u v : Fin 6)
    (x : ZMod 7 × (ZMod (2 ^ W) × ZMod (2 ^ W))) :
    eisenActMixed W ω7 u (eisenActMixed W ω7 v x) = eisenActMixed W ω7 (u + v) x := by
  rcases x with ⟨r, y⟩
  have hmul := (eisenUnit_mod7_free_trans ω7 hω).2.2 u v
  simp only [eisenActMixed, eisenActMod_add, ← mul_assoc, hmul]

theorem pow2_ne_zero_mod7 (W : ℕ) : ((2 ^ W : ℕ) : ZMod 7) ≠ 0 := by
  intro h
  have hdvd : 7 ∣ 2 ^ W := (ZMod.natCast_eq_zero_iff _ _).1 h
  have hcop : Nat.Coprime 7 (2 ^ W) := (by decide : Nat.Coprime 7 2).pow_right W
  have := Nat.Coprime.eq_one_of_dvd hcop hdvd
  omega

/-- Mixed-radix CRT surjection and exact kernel characterization for `q = 3 + ω` (`ω₇ = 4`)
and `q = 2 - ω` (`ω₇ = 2`). -/
theorem mixed_radix_crt_surj_and_ker (W : ℕ) (q : ℤ × ℤ) (ω7 : ZMod 7)
    (hq : (q = (3, 1) ∧ ω7 = 4) ∨ (q = (2, -1) ∧ ω7 = 2)) :
    let φ : ℤ × ℤ → ZMod 7 × (ZMod (2 ^ W) × ZMod (2 ^ W)) :=
      fun x => ((x.1 : ZMod 7) + (x.2 : ZMod 7) * ω7, ((x.1 : ZMod (2 ^ W)), (x.2 : ZMod (2 ^ W))))
    Function.Surjective φ ∧
    (∀ x : ℤ × ℤ, φ x = (0, (0, 0)) ↔
      ∃ y : ℤ × ℤ, x = eisenMul (eisenMul q ((2 ^ W : ℤ), 0)) y) ∧
    Fintype.card (ZMod 7 × (ZMod (2 ^ W) × ZMod (2 ^ W))) = 7 * 4 ^ W := by
  intro φ
  have h2ne : ((2 ^ W : ℕ) : ZMod 7) ≠ 0 := pow2_ne_zero_mod7 W
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨?_, ?_, ?_⟩
  · -- Surjectivity via explicit CRT preimage
    rintro ⟨r, ⟨a, b⟩⟩
    let k : ZMod 7 := (r - (a.val : ZMod 7) - (b.val : ZMod 7) * ω7) * ((2 ^ W : ℕ) : ZMod 7)⁻¹
    refine ⟨((a.val : ℤ) + (k.val : ℤ) * (2 ^ W : ℤ), (b.val : ℤ)), ?_⟩
    simp only [φ, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · dsimp only
      have hk : ((k.val : ℕ) : ZMod 7) = k := ZMod.natCast_zmod_val k
      have hpow7 : ((2 : ZMod 7) ^ W) = ((2 ^ W : ℕ) : ZMod 7) := by push_cast; rfl
      rw [show (k.val : ZMod 7) = k from hk, hpow7]
      have hinv : k * ((2 ^ W : ℕ) : ZMod 7) = r - (a.val : ZMod 7) - (b.val : ZMod 7) * ω7 := by
        simp only [k, mul_assoc, inv_mul_cancel₀ h2ne, mul_one]
      linear_combination hinv
    · dsimp only
      have hpow0 : (2 : ZMod (2 ^ W)) ^ W = 0 := by
        have h : ((2 ^ W : ℕ) : ZMod (2 ^ W)) = 0 := ZMod.natCast_self (2 ^ W)
        push_cast at h; exact h
      rw [hpow0, mul_zero, add_zero, ZMod.natCast_zmod_val]
    · exact ZMod.natCast_zmod_val b
  · -- Exact kernel characterization
    rintro ⟨a, b⟩
    constructor
    · intro h0
      simp only [φ, Prod.mk.injEq] at h0
      obtain ⟨hmod7, ha2, hb2⟩ := h0
      have ha_dvd : ((2 ^ W : ℕ) : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a (2 ^ W)).1 ha2
      have hb_dvd : ((2 ^ W : ℕ) : ℤ) ∣ b := (ZMod.intCast_zmod_eq_zero_iff_dvd b (2 ^ W)).1 hb2
      obtain ⟨a', rfl⟩ := ha_dvd
      obtain ⟨b', rfl⟩ := hb_dvd
      push_cast at hmod7
      have hfact : ((2 ^ W : ℕ) : ZMod 7) * ((a' : ZMod 7) + (b' : ZMod 7) * ω7) = 0 := by
        push_cast; linear_combination hmod7
      have h7 : (a' : ZMod 7) + (b' : ZMod 7) * ω7 = 0 :=
        (mul_eq_zero.1 hfact).resolve_left h2ne
      rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · -- q = (3, 1), ω7 = 4: 7 ∣ (a' + 4 b'), solve 3 y1 - y2 = a', y1 + 2 y2 = b'
        have hdvd7 : (7 : ℤ) ∣ a' + 4 * b' :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd (a' + 4 * b') 7).1 (by push_cast; linear_combination h7)
        obtain ⟨t, ht⟩ := hdvd7
        refine ⟨(2 * t - b', b' - t), ?_⟩
        simp only [eisenMul, Prod.mk.injEq]
        push_cast
        constructor
        · linear_combination (2 : ℤ) ^ W * ht
        · ring
      · -- q = (2, -1), ω7 = 2: 7 ∣ (a' + 2 b'), solve 2 y1 + y2 = a', 3 y2 - y1 = b'
        have hdvd7 : (7 : ℤ) ∣ a' + 2 * b' :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd (a' + 2 * b') 7).1 (by push_cast; linear_combination h7)
        obtain ⟨t, ht⟩ := hdvd7
        refine ⟨(3 * t - b', t), ?_⟩
        simp only [eisenMul, Prod.mk.injEq]
        push_cast
        constructor
        · linear_combination (2 : ℤ) ^ W * ht
        · ring
    · rintro ⟨⟨y1, y2⟩, hxy⟩
      simp only [eisenMul, Prod.mk.injEq] at hxy
      rcases hxy with ⟨rfl, rfl⟩
      have hpow0 : (2 : ZMod (2 ^ W)) ^ W = 0 := by
        have h : ((2 ^ W : ℕ) : ZMod (2 ^ W)) = 0 := ZMod.natCast_self (2 ^ W)
        push_cast at h; exact h
      have h70 : (7 : ZMod 7) = 0 := ZMod.natCast_self 7
      rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [φ, Prod.mk.injEq]
        refine ⟨?_, ?_, ?_⟩
        · push_cast
          linear_combination ((2 : ZMod 7) ^ W * ((y1 : ZMod 7) + (y2 : ZMod 7))) * h70
        · push_cast; rw [hpow0]; ring
        · push_cast; rw [hpow0]; ring
      · simp only [φ, Prod.mk.injEq]
        refine ⟨?_, ?_, ?_⟩
        · push_cast
          linear_combination ((2 : ZMod 7) ^ W * (y2 : ZMod 7)) * h70
        · push_cast; rw [hpow0]; ring
        · push_cast; rw [hpow0]; ring
  · rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card]
    have hpow : 2 ^ W * 2 ^ W = 4 ^ W := by rw [← mul_pow]; norm_num
    rw [hpow]

/-- Exact mixed-radix orbit count: `(7 * 4^W - 4)/6 + 2 = 4^W + (4^W - 4)/6 + 2`. -/
theorem eisenOrbitsMixed_card (W : ℕ) (hW : 1 ≤ W) (ω7 : ZMod 7) (hω : ω7 = 4 ∨ ω7 = 2) :
    (eisenOrbitsMixed W ω7).card = (7 * 4 ^ W - 4) / 6 + 2 := by
  have ⟨hunit_nz, hunit_uniq, _⟩ := eisenUnit_mod7_free_trans ω7 hω
  let orbM := fun x : ZMod 7 × (ZMod (2 ^ W) × ZMod (2 ^ W)) =>
    univ.image (fun u : Fin 6 => eisenActMixed W ω7 u x)
  let zeroOrbs : Finset (Finset (ZMod 7 × (ZMod (2 ^ W) × ZMod (2 ^ W)))) :=
    (eisenOrbits2 W).image (fun O => O.image (fun y => ((0 : ZMod 7), y)))
  let nzOrbs : Finset (Finset (ZMod 7 × (ZMod (2 ^ W) × ZMod (2 ^ W)))) :=
    univ.image (fun y : ZMod (2 ^ W) × ZMod (2 ^ W) => orbM (1, y))
  have hunion : eisenOrbitsMixed W ω7 = zeroOrbs ∪ nzOrbs := by
    ext O
    simp only [eisenOrbitsMixed, zeroOrbs, nzOrbs, orbM, mem_union, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨r, y⟩, rfl⟩
      by_cases hr : r = 0
      · subst hr
        left
        refine ⟨univ.image (fun u : Fin 6 => eisenActMod W u y),
          by simp [eisenOrbits2], ?_⟩
        ext ⟨r', y'⟩
        simp only [mem_image, mem_univ, true_and, eisenActMixed, mul_zero]
        constructor
        · rintro ⟨y1, ⟨u, rfl⟩, h⟩; exact ⟨u, h⟩
        · rintro ⟨u, h⟩; exact ⟨eisenActMod W u y, ⟨u, rfl⟩, h⟩
      · right
        obtain ⟨u₀, hu₀, _⟩ := hunit_uniq r hr
        refine ⟨eisenActMod W (-u₀) y, ?_⟩
        ext z
        simp only [mem_image, mem_univ, true_and]
        have hrel : eisenActMixed W ω7 u₀ (1, eisenActMod W (-u₀) y) = (r, y) := by
          simp only [eisenActMixed, mul_one, hu₀, eisenActMod_add, add_neg_cancel, eisenActMod_zero]
        constructor
        · rintro ⟨u, rfl⟩
          refine ⟨u - u₀, ?_⟩
          rw [← hrel, eisenActMixed_add W ω7 hω, sub_add_cancel]
        · rintro ⟨u, rfl⟩
          refine ⟨u + u₀, ?_⟩
          rw [← eisenActMixed_add W ω7 hω, hrel]
    · rintro (⟨O2, hO2, rfl⟩ | ⟨y, rfl⟩)
      · simp only [eisenOrbits2, mem_image, mem_univ, true_and] at hO2
        obtain ⟨y, rfl⟩ := hO2
        refine ⟨(0, y), ?_⟩
        ext ⟨r', y'⟩
        simp only [mem_image, mem_univ, true_and, eisenActMixed, mul_zero]
        constructor
        · rintro ⟨u, h⟩; exact ⟨eisenActMod W u y, ⟨u, rfl⟩, h⟩
        · rintro ⟨y1, ⟨u, rfl⟩, h⟩; exact ⟨u, h⟩
      · exact ⟨(1, y), rfl⟩
  have hdisj : Disjoint zeroOrbs nzOrbs := by
    rw [Finset.disjoint_left]
    intro O hO0 hOnz
    simp only [zeroOrbs, mem_image] at hO0
    simp only [nzOrbs, orbM, mem_image, mem_univ, true_and] at hOnz
    obtain ⟨O2, _, rfl⟩ := hO0
    obtain ⟨y, heq⟩ := hOnz
    have hmem : (1, y) ∈ O2.image (fun y => ((0 : ZMod 7), y)) := by
      rw [← heq]
      exact mem_image.2 ⟨0, mem_univ 0, eisenActMixed_zero W ω7 (1, y)⟩
    simp only [mem_image, Prod.mk.injEq] at hmem
    obtain ⟨_, _, h01, _⟩ := hmem
    exact (by decide : (0 : ZMod 7) ≠ 1) h01
  have hzero_card : zeroOrbs.card = (eisenOrbits2 W).card := by
    apply Finset.card_image_of_injective
    intro A B hAB
    dsimp only at hAB
    ext y
    have : ((0 : ZMod 7), y) ∈ A.image (fun y => ((0 : ZMod 7), y)) ↔
        ((0 : ZMod 7), y) ∈ B.image (fun y => ((0 : ZMod 7), y)) := by rw [hAB]
    simpa using this
  have hnz_card : nzOrbs.card = 4 ^ W := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_univ, Fintype.card_prod, ZMod.card, ← mul_pow]; norm_num
    · intro y₁ y₂ heq
      dsimp only at heq
      have hmem : (1, y₂) ∈ orbM (1, y₁) := by
        rw [heq]
        exact mem_image.2 ⟨0, mem_univ 0, eisenActMixed_zero W ω7 (1, y₂)⟩
      simp only [orbM, mem_image, mem_univ, true_and, eisenActMixed, mul_one, Prod.mk.injEq] at hmem
      obtain ⟨u, hu1, huy⟩ := hmem
      have hu0 : u = 0 := by
        obtain ⟨u1, _, hu1_uniq⟩ := hunit_uniq 1 (by decide)
        have hu' := hu1_uniq u hu1
        have h0' := hu1_uniq 0 (by simp [eisenUnit])
        exact hu'.trans h0'.symm
      subst hu0
      rw [eisenActMod_zero] at huy
      exact huy
  rw [hunion, Finset.card_union_of_disjoint hdisj, hzero_card, hnz_card, eisenOrbits2_card W hW]
  have hdvd := pow4_sub4_dvd6 W hW
  have hge : 4 ≤ 4 ^ W := by
    calc 4 = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  obtain ⟨q, hq⟩ := hdvd
  set x := 4 ^ W
  omega

/-- **Theorem 4.** Eisenstein unit-orbit and mixed-radix table cardinalities (`arXiv:2611.31585`
§5.2 & App. D), including exact counts `10924` (`W = 8`), `43692` (`W = 9`), and `19116` (`W = 7`). -/
theorem unit_orbit_and_mixed_radix_eisenstein_tables_proof :
    -- (1) Eisenstein polynomial ω² + ω + 1 = 0, splitting 7 = (3+ω)(2-ω), 6-element unit group
    (let ω : ℤ × ℤ := (0, 1)
     let ω2 := eisenMul ω ω
     (ω2.1 + ω.1 + 1, ω2.2 + ω.2) = (0, 0) ∧
     eisenMul (3, 1) (2, -1) = (7, 0) ∧
     Function.Injective eisenUnit ∧
     ∀ u v : Fin 6, eisenMul (eisenUnit u) (eisenUnit v) = eisenUnit (u + v)) ∧
    -- (2) Exact orbit count in ℤ[ω]/(2^W) for all W ≥ 1, plus W = 8 (10924) and W = 9 (43692)
    (∀ W : ℕ, 1 ≤ W → 6 ∣ (4 ^ W - 4) ∧ (eisenOrbits2 W).card = (4 ^ W - 4) / 6 + 2) ∧
    (eisenOrbits2 8).card = 10924 ∧
    (eisenOrbits2 9).card = 43692 ∧
    -- (3) Mixed-radix CRT isomorphism & exact orbit count for q = 3 + ω and q = 2 - ω, plus W = 7 (19116)
    (∀ W : ℕ, ∀ q : ℤ × ℤ, ∀ ω7 : ZMod 7, (q = (3, 1) ∧ ω7 = 4) ∨ (q = (2, -1) ∧ ω7 = 2) →
      let φ : ℤ × ℤ → ZMod 7 × (ZMod (2 ^ W) × ZMod (2 ^ W)) :=
        fun x => ((x.1 : ZMod 7) + (x.2 : ZMod 7) * ω7, ((x.1 : ZMod (2 ^ W)), (x.2 : ZMod (2 ^ W))))
      Function.Surjective φ ∧
      (∀ x : ℤ × ℤ, φ x = (0, (0, 0)) ↔
        ∃ y : ℤ × ℤ, x = eisenMul (eisenMul q ((2 ^ W : ℤ), 0)) y) ∧
      Fintype.card (ZMod 7 × (ZMod (2 ^ W) × ZMod (2 ^ W))) = 7 * 4 ^ W) ∧
    (∀ W : ℕ, 1 ≤ W → ∀ ω7 : ZMod 7, ω7 = 4 ∨ ω7 = 2 →
      (eisenOrbitsMixed W ω7).card = (7 * 4 ^ W - 4) / 6 + 2) ∧
    (eisenOrbitsMixed 7 4).card = 19116 ∧
    (eisenOrbitsMixed 7 2).card = 19116 := by
  refine ⟨⟨eisen_omega_poly, eisen_split_seven, eisenUnit_injective, eisenUnit_mul⟩,
          fun W hW => ⟨pow4_sub4_dvd6 W hW, eisenOrbits2_card W hW⟩,
          by rw [eisenOrbits2_card 8 (by norm_num)]; norm_num,
          by rw [eisenOrbits2_card 9 (by norm_num)]; norm_num,
          fun W q ω7 hq => mixed_radix_crt_surj_and_ker W q ω7 hq,
          fun W hW ω7 hω => eisenOrbitsMixed_card W hW ω7 hω,
          by rw [eisenOrbitsMixed_card 7 (by norm_num) 4 (Or.inl rfl)]; norm_num,
          by rw [eisenOrbitsMixed_card 7 (by norm_num) 2 (Or.inr rfl)]; norm_num⟩

end ShorECDLPLimits
