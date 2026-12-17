/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import ShorECDLPLimits.Defs
import Mathlib

/-!
# Theorem 2 — Multi-run Fano frontier and convex budget floor

Formalizes `arXiv:2611.31585` Corollary 1 and Appendix A.5:
1. Binary entropy bound `binEntropy p ≤ 1` and the multi-run list-decoding Fano inequality;
2. Convexity and monotonicity of `infoBits r v y = log₂(1 + (2^(16 + 16*y/v) - 1)/r)`;
3. Full polytope vertex extremality on `{0 ≤ y_i ≤ y_max, ∑ y_i ≤ V}`;
4. Concrete `secp256k1` budget-floor certification (`K = 2^80, P = 99/100, V = 30 B_0`):
   equal-run floor requires `D > 258.9` bits at `R = 55`, and the leftover + `2^40` zero-volume runs
   contribute strictly less than `2^{-70}` bits.
-/

namespace ShorECDLPLimits

open scoped BigOperators
open Finset

private theorem binEntropy_le_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : binEntropy p ≤ 1 := by
  unfold binEntropy
  by_cases h0 : p = 0
  · subst h0; simp
  by_cases h1 : p = 1
  · subst h1; simp
  have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
  have h1p_pos : 0 < 1 - p := sub_pos.2 (lt_of_le_of_ne hp1 h1)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hjensen := strictConcaveOn_log_Ioi.concaveOn.2
    (Set.mem_Ioi.2 (by positivity : 0 < 1 / p))
    (Set.mem_Ioi.2 (by positivity : 0 < 1 / (1 - p)))
    hp0 (sub_nonneg.2 hp1) (by ring)
  simp only [smul_eq_mul] at hjensen
  have hsum : p * (1 / p) + (1 - p) * (1 / (1 - p)) = 2 := by
    field_simp [ne_of_gt hp_pos, ne_of_gt h1p_pos]; ring
  rw [hsum] at hjensen
  have hl1 : Real.log (1 / p) = -Real.log p := by rw [one_div, Real.log_inv]
  have hl2 : Real.log (1 / (1 - p)) = -Real.log (1 - p) := by rw [one_div, Real.log_inv]
  rw [hl1, hl2] at hjensen
  have hdiv : -(p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2 ≤ 1 := by
    rw [div_le_one hlog2_pos]; linarith
  have hrew : -(p * Real.logb 2 p + (1 - p) * Real.logb 2 (1 - p)) =
      -(p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2 := by
    unfold Real.logb; ring
  rw [hrew]; exact hdiv

private theorem fano_hd1 (c : ℝ) (hc : 0 ≤ c) (x : ℝ) :
    HasDerivAt (fun x => Real.log (Real.exp x + c)) (Real.exp x / (Real.exp x + c)) x := by
  have hpos : 0 < Real.exp x + c := by positivity
  exact (by simpa using (Real.hasDerivAt_exp x).add_const c :
    HasDerivAt (fun x => Real.exp x + c) (Real.exp x) x).log (ne_of_gt hpos)

/-- Convexity of `D ↦ log(exp D + c)` for `c ≥ 0`. -/
theorem info_convex (c : ℝ) (hc : 0 ≤ c) :
    ConvexOn ℝ Set.univ (fun x : ℝ => Real.log (Real.exp x + c)) := by
  apply convexOn_of_deriv2_nonneg convex_univ
  · exact (Continuous.log (by continuity) (fun x => by positivity)).continuousOn
  · intro x _; exact (fano_hd1 c hc x).differentiableAt.differentiableWithinAt
  · intro x _
    have hdf : deriv (fun x => Real.log (Real.exp x + c)) = fun x => Real.exp x / (Real.exp x + c) := by
      funext y; exact (fano_hd1 c hc y).deriv
    rw [hdf]
    have hnum : HasDerivAt (fun x => Real.exp x) (Real.exp x) x := Real.hasDerivAt_exp x
    have hden : HasDerivAt (fun x => Real.exp x + c) (Real.exp x) x := by
      simpa using (Real.hasDerivAt_exp x).add_const c
    exact (hnum.div hden (by positivity)).differentiableAt.differentiableWithinAt
  · intro x _
    have hdf : deriv (fun x => Real.log (Real.exp x + c)) = fun x => Real.exp x / (Real.exp x + c) := by
      funext y; exact (fano_hd1 c hc y).deriv
    have hnum : HasDerivAt (fun x => Real.exp x) (Real.exp x) x := Real.hasDerivAt_exp x
    have hden : HasDerivAt (fun x => Real.exp x + c) (Real.exp x) x := by
      simpa using (Real.hasDerivAt_exp x).add_const c
    have hd2d : HasDerivAt (fun x => Real.exp x / (Real.exp x + c))
        (Real.exp x * c / (Real.exp x + c) ^ 2) x := by
      have := hnum.div hden (by positivity : Real.exp x + c ≠ 0)
      convert this using 1; field_simp; ring
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [hdf, hd2d.deriv]; positivity

theorem infoBits_eq (r v y : ℝ) (hr : 1 ≤ r) :
    infoBits r v y =
      (Real.log (Real.exp ((16 + 16 * y / v) * Real.log 2) + (r - 1)) - Real.log r) / Real.log 2 := by
  unfold infoBits Real.logb
  have hrpos : 0 < r := by linarith
  have h2pow : (2 : ℝ) ^ (16 + 16 * y / v) = Real.exp ((16 + 16 * y / v) * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  have harg : 1 + ((2 : ℝ) ^ (16 + 16 * y / v) - 1) / r =
      (Real.exp ((16 + 16 * y / v) * Real.log 2) + (r - 1)) / r := by
    rw [h2pow]; field_simp [ne_of_gt hrpos]; ring
  have hnum : 0 < Real.exp ((16 + 16 * y / v) * Real.log 2) + (r - 1) := by
    have : 0 ≤ r - 1 := by linarith
    positivity
  rw [harg, Real.log_div (ne_of_gt hnum) (ne_of_gt hrpos)]

/-- `infoBits r v` is convex on `ℝ` for `r ≥ 1, v > 0`. -/
theorem infoBits_convex (r v : ℝ) (hr : 1 ≤ r) (_hv : 0 < v) :
    ConvexOn ℝ Set.univ (infoBits r v) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  rw [infoBits_eq r v (a * x + b * y) hr, infoBits_eq r v x hr, infoBits_eq r v y hr]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hconv := (info_convex (r - 1) (by linarith)).2
    (Set.mem_univ ((16 + 16 * x / v) * Real.log 2))
    (Set.mem_univ ((16 + 16 * y / v) * Real.log 2)) ha hb hab
  simp only [smul_eq_mul] at hconv
  have haff : a * ((16 + 16 * x / v) * Real.log 2) + b * ((16 + 16 * y / v) * Real.log 2) =
      (16 + 16 * (a * x + b * y) / v) * Real.log 2 := by
    linear_combination (16 * Real.log 2) * hab
  rw [haff] at hconv
  have hnum : Real.log (Real.exp ((16 + 16 * (a * x + b * y) / v) * Real.log 2) + (r - 1)) - Real.log r
      ≤ a * (Real.log (Real.exp ((16 + 16 * x / v) * Real.log 2) + (r - 1)) - Real.log r) +
        b * (Real.log (Real.exp ((16 + 16 * y / v) * Real.log 2) + (r - 1)) - Real.log r) := by
    have hlr : (a + b) * Real.log r = Real.log r := by rw [hab, one_mul]
    linarith
  have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hlog2)
  linarith [show (a * (Real.log (Real.exp ((16 + 16 * x / v) * Real.log 2) + (r - 1)) - Real.log r) +
        b * (Real.log (Real.exp ((16 + 16 * y / v) * Real.log 2) + (r - 1)) - Real.log r)) / Real.log 2 =
      a * ((Real.log (Real.exp ((16 + 16 * x / v) * Real.log 2) + (r - 1)) - Real.log r) / Real.log 2) +
      b * ((Real.log (Real.exp ((16 + 16 * y / v) * Real.log 2) + (r - 1)) - Real.log r) / Real.log 2) by ring]

/-- `infoBits r v` is monotone nondecreasing on `ℝ` for `r ≥ 1, v > 0`. -/
theorem infoBits_monotone (r v : ℝ) (hr : 1 ≤ r) (hv : 0 < v) :
    Monotone (infoBits r v) := by
  intro x y hxy
  rw [infoBits_eq r v x hr, infoBits_eq r v y hr]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply div_le_div_of_nonneg_right _ (le_of_lt hlog2)
  apply sub_le_sub_right
  apply Real.log_le_log
  · have : 0 ≤ r - 1 := by linarith
    positivity
  · gcongr

/-- Four-point majorization for a convex function. -/
theorem convex_major4 {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (a b a' b' : ℝ)
    (h1 : a' ≤ a) (h2 : a ≤ b) (h3 : b ≤ b') (hsum : a + b = a' + b') :
    f a + f b ≤ f a' + f b' := by
  by_cases hab' : a' = b'
  · have ha : a = a' := by linarith
    have hb : b = b' := by linarith
    rw [ha, hb]
  · have hden : 0 < b' - a' := by
      have hlt : a' < b' := lt_of_le_of_ne (by linarith) hab'
      linarith
    set t := (b' - a) / (b' - a') with ht
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : 0 ≤ 1 - t := by rw [ht, sub_nonneg, div_le_one hden]; linarith
    have hxa : t * a' + (1 - t) * b' = a := by rw [ht]; field_simp; ring
    have hxb : (1 - t) * a' + t * b' = b := by rw [ht]; field_simp; nlinarith [hsum]
    have e1 := hf.2 (Set.mem_univ a') (Set.mem_univ b') ht0 ht1 (by ring)
    have e2 := hf.2 (Set.mem_univ a') (Set.mem_univ b') ht1 ht0 (by ring)
    simp only [smul_eq_mul] at e1 e2
    rw [hxa] at e1; rw [hxb] at e2
    linarith [e1, e2]

/-- Moving volume `δ` from a smaller run to a larger run never lowers the convex total. -/
theorem convex_major {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (a b δ : ℝ)
    (hab : a ≤ b) (hδ : 0 ≤ δ) : f a + f b ≤ f (a - δ) + f (b + δ) :=
  convex_major4 hf a b (a - δ) (b + δ) (by linarith) hab (by linarith) (by ring)

/-- Polytope vertex extremality (`arXiv:2611.31585` App. A.5). -/
theorem polytope_vertex_extremality {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (hmono : Monotone f)
    {R k : ℕ} {yMax V : ℝ} (hyMax : 0 < yMax)
    (hkV : (k : ℝ) * yMax ≤ V) (hVk : V < ((k + 1 : ℕ) : ℝ) * yMax) (hkR : k + 1 ≤ R)
    (y : Fin R → ℝ) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ yMax) (hsum : ∑ i, y i ≤ V) :
    ∑ i, f (y i) ≤ (k : ℝ) * f yMax + f (V - (k : ℝ) * yMax) + ((R - k - 1 : ℕ) : ℝ) * f 0 := by
  -- Strong induction on the number of strict interior coordinates `0 < y i < yMax`
  suffices hgen : ∀ m : ℕ, ∀ y : Fin R → ℝ,
      (univ.filter (fun i : Fin R => 0 < y i ∧ y i < yMax)).card = m →
      (∀ i, 0 ≤ y i ∧ y i ≤ yMax) → (∑ i, y i ≤ V) →
      ∑ i, f (y i) ≤ (k : ℝ) * f yMax + f (V - (k : ℝ) * yMax) + ((R - k - 1 : ℕ) : ℝ) * f 0 by
    exact hgen _ y rfl hy hsum
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro y hm hy hsum
    set S_int := univ.filter (fun i : Fin R => 0 < y i ∧ y i < yMax)
    by_cases h2 : 2 ≤ m
    · -- Pick two distinct interior coordinates
      have hcard : 1 < S_int.card := by omega
      obtain ⟨i₀, hi₀, j₀, hj₀, hne₀⟩ := Finset.one_lt_card.1 hcard
      -- Order them so y i ≤ y j
      obtain ⟨i, hi, j, hj, hne, hle⟩ :
          ∃ i ∈ S_int, ∃ j ∈ S_int, i ≠ j ∧ y i ≤ y j := by
        rcases le_total (y i₀) (y j₀) with h | h
        · exact ⟨i₀, hi₀, j₀, hj₀, hne₀, h⟩
        · exact ⟨j₀, hj₀, i₀, hi₀, hne₀.symm, h⟩
      simp only [S_int, mem_filter, mem_univ, true_and] at hi hj
      set δ := min (y i) (yMax - y j)
      have hδpos : 0 < δ := lt_min hi.1 (sub_pos.2 hj.2)
      have hδle1 : δ ≤ y i := min_le_left _ _
      have hδle2 : δ ≤ yMax - y j := min_le_right _ _
      let y' : Fin R → ℝ := fun t =>
        if t = i then y i - δ else if t = j then y j + δ else y t
      have hy' : ∀ t, 0 ≤ y' t ∧ y' t ≤ yMax := by
        intro t
        by_cases hti : t = i
        · subst hti; simp only [y', ↓reduceIte]; constructor <;> linarith [hi.2]
        · by_cases htj : t = j
          · subst htj; simp only [y', hti, ↓reduceIte]; constructor <;> linarith [hj.1]
          · simp only [y', hti, htj, ↓reduceIte]; exact hy t
      have hsum' : ∑ t, y' t = ∑ t, y t := by
        have hdiff : ∑ t, (y' t - y t) = 0 := by
          have hpair : ∑ t ∈ ({i, j} : Finset (Fin R)), (y' t - y t) = 0 := by
            rw [Finset.sum_pair hne]
            simp [y', hne.symm]
          rw [← hpair]
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro t _ ht
          have hti : t ≠ i := fun h => ht (by simp [h])
          have htj : t ≠ j := fun h => ht (by simp [h])
          simp [y', hti, htj]
        rw [Finset.sum_sub_distrib] at hdiff
        linarith
      have hfy' : ∑ t, f (y t) ≤ ∑ t, f (y' t) := by
        have hdiff : ∑ t, (f (y' t) - f (y t)) =
            (f (y i - δ) + f (y j + δ)) - (f (y i) + f (y j)) := by
          have hpair : ∑ t ∈ ({i, j} : Finset (Fin R)), (f (y' t) - f (y t)) =
              (f (y i - δ) + f (y j + δ)) - (f (y i) + f (y j)) := by
            rw [Finset.sum_pair hne]
            simp only [y', ↓reduceIte, hne.symm]
            ring
          rw [← hpair]
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro t _ ht
          have hti : t ≠ i := fun h => ht (by simp [h])
          have htj : t ≠ j := fun h => ht (by simp [h])
          simp [y', hti, htj]
        rw [Finset.sum_sub_distrib] at hdiff
        have hmaj := convex_major hf (y i) (y j) δ hle hδpos.le
        linarith
      -- Strictly fewer interior coordinates
      set S_int' := univ.filter (fun t : Fin R => 0 < y' t ∧ y' t < yMax)
      have hsub : S_int' ⊂ S_int := by
        rw [Finset.ssubset_iff_of_subset]
        · rcases min_choice (y i) (yMax - y j) with hmin | hmin
          · refine ⟨i, by simp [S_int, hi.1, hi.2], ?_⟩
            simp only [S_int', mem_filter, mem_univ, true_and, y', ↓reduceIte, not_and]
            intro hlt; exfalso; linarith
          · refine ⟨j, by simp [S_int, hj.1, hj.2], ?_⟩
            simp only [S_int', mem_filter, mem_univ, true_and, y', hne.symm, ↓reduceIte, not_and]
            intro _; linarith
        · intro t ht
          simp only [S_int', S_int, mem_filter, mem_univ, true_and] at ht ⊢
          by_cases hti : t = i
          · subst hti; exact hi
          · by_cases htj : t = j
            · subst htj; exact hj
            · simp only [y', hti, htj, ↓reduceIte] at ht; exact ht
      have hlt : S_int'.card < m := by rw [← hm]; exact Finset.card_lt_card hsub
      exact le_trans hfy' (ih S_int'.card hlt y' rfl hy' (hsum' ▸ hsum))
    · -- Base case: m ≤ 1 interior coordinate
      set S_top := univ.filter (fun i : Fin R => y i = yMax)
      set S_zero := univ.filter (fun i : Fin R => y i = 0)
      have hpart : ∀ i : Fin R, i ∈ S_top ∨ i ∈ S_int ∨ i ∈ S_zero := by
        intro i
        obtain ⟨h0, hM⟩ := hy i
        rcases eq_or_lt_of_le h0 with h0' | h0'
        · right; right; simp [S_zero, h0'.symm]
        · rcases eq_or_lt_of_le hM with hM' | hM'
          · left; simp [S_top, hM']
          · right; left; simp [S_int, h0', hM']
      have hd12 : Disjoint S_top S_int := Finset.disjoint_filter.2 (fun _ _ h1 h2 => ne_of_lt h2.2 h1)
      have hd13 : Disjoint S_top S_zero := Finset.disjoint_filter.2 (fun _ _ h1 h2 => by linarith)
      have hd23 : Disjoint S_int S_zero := Finset.disjoint_filter.2 (fun _ _ h1 h2 => by linarith [h1.1])
      have hunion : S_top ∪ (S_int ∪ S_zero) = univ := by
        ext i; simp only [mem_union, mem_univ, iff_true]; exact hpart i
      have hcard_sum : S_top.card + S_int.card + S_zero.card = R := by
        have h1 : (S_top ∪ (S_int ∪ S_zero)).card = R := by rw [hunion, Finset.card_univ, Fintype.card_fin]
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.2 ⟨hd12, hd13⟩),
            Finset.card_union_of_disjoint hd23] at h1
        omega
      have hsum_split : ∀ g : ℝ → ℝ,
          ∑ i, g (y i) = (S_top.card : ℝ) * g yMax + (∑ i ∈ S_int, g (y i)) + (S_zero.card : ℝ) * g 0 := by
        intro g
        rw [← hunion, Finset.sum_union (Finset.disjoint_union_right.2 ⟨hd12, hd13⟩),
            Finset.sum_union hd23]
        have htop : ∑ i ∈ S_top, g (y i) = (S_top.card : ℝ) * g yMax := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl (fun i hi => by simp only [S_top, mem_filter] at hi; rw [hi.2])
        have hzero : ∑ i ∈ S_zero, g (y i) = (S_zero.card : ℝ) * g 0 := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl (fun i hi => by simp only [S_zero, mem_filter] at hi; rw [hi.2])
        rw [htop, hzero]; ring
      have hrem_lo : 0 ≤ V - (k : ℝ) * yMax := by linarith
      have hrem_hi : V - (k : ℝ) * yMax ≤ yMax := by push_cast at hVk; linarith
      have hf0_rem : f 0 ≤ f (V - (k : ℝ) * yMax) := hmono hrem_lo
      have hfrem_top : f (V - (k : ℝ) * yMax) ≤ f yMax := hmono hrem_hi
      have hf0_top : f 0 ≤ f yMax := le_trans hf0_rem hfrem_top
      have hfy_split := hsum_split f
      have hy_split := hsum_split id
      simp only [id_eq, mul_zero, add_zero] at hy_split
      have ha_le : S_top.card ≤ k := by
        by_contra hgt
        push Not at hgt
        have h1 : ((k + 1 : ℕ) : ℝ) ≤ (S_top.card : ℝ) := by exact_mod_cast hgt
        have hint_nn : 0 ≤ ∑ i ∈ S_int, y i :=
          Finset.sum_nonneg (fun i _ => (hy i).1)
        have : ((k + 1 : ℕ) : ℝ) * yMax ≤ ∑ i, y i := by
          rw [hy_split]; nlinarith
        linarith
      rcases (show m = 0 ∨ m = 1 by omega) with hm0 | hm1
      · -- m = 0: S_int is empty
        have hSemp : S_int = ∅ := Finset.card_eq_zero.1 (by omega)
        rw [hSemp, Finset.sum_empty, add_zero] at hfy_split
        rw [hfy_split]
        have hR1 : (S_zero.card : ℝ) = ((k - S_top.card : ℕ) : ℝ) + 1 + ((R - k - 1 : ℕ) : ℝ) := by
          have : S_zero.card = (k - S_top.card) + 1 + (R - k - 1) := by omega
          exact_mod_cast this
        have hk_split : (k : ℝ) = (S_top.card : ℝ) + ((k - S_top.card : ℕ) : ℝ) := by
          have : k = S_top.card + (k - S_top.card) := by omega
          exact_mod_cast this
        have hnn : (0 : ℝ) ≤ ((k - S_top.card : ℕ) : ℝ) := Nat.cast_nonneg _
        have hmul : ((k - S_top.card : ℕ) : ℝ) * f 0 ≤ ((k - S_top.card : ℕ) : ℝ) * f yMax :=
          mul_le_mul_of_nonneg_left hf0_top hnn
        have hk_mul : (k : ℝ) * f yMax = (S_top.card : ℝ) * f yMax + ((k - S_top.card : ℕ) : ℝ) * f yMax := by
          rw [hk_split, add_mul]
        rw [hR1, hk_mul]
        simp only [add_mul, one_mul]
        linarith
      · -- m = 1: S_int = {i₀}
        obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.1 (by omega : S_int.card = 1)
        have hi₀_mem : i₀ ∈ S_int := by rw [hi₀]; simp
        simp only [S_int, mem_filter, mem_univ, true_and] at hi₀_mem
        rw [hi₀, Finset.sum_singleton] at hfy_split hy_split
        rw [hfy_split]
        rcases eq_or_lt_of_le ha_le with hak | halt
        · -- a = k: y i₀ ≤ V - k * yMax
          have hyle : y i₀ ≤ V - (k : ℝ) * yMax := by
            rw [hak] at hy_split; linarith
          have hfi₀ : f (y i₀) ≤ f (V - (k : ℝ) * yMax) := hmono hyle
          have hsz : (S_zero.card : ℝ) = ((R - k - 1 : ℕ) : ℝ) := by
            have : S_zero.card = R - k - 1 := by omega
            exact_mod_cast this
          rw [hak, hsz]; linarith
        · -- a < k: a + 1 ≤ k
          have hfi₀ : f (y i₀) ≤ f yMax := hmono hi₀_mem.2.le
          have hR1 : (S_zero.card : ℝ) =
              ((k - S_top.card - 1 : ℕ) : ℝ) + 1 + ((R - k - 1 : ℕ) : ℝ) := by
            have : S_zero.card = (k - S_top.card - 1) + 1 + (R - k - 1) := by omega
            exact_mod_cast this
          have hk_split : (k : ℝ) = (S_top.card : ℝ) + 1 + ((k - S_top.card - 1 : ℕ) : ℝ) := by
            have : k = S_top.card + 1 + (k - S_top.card - 1) := by omega
            exact_mod_cast this
          have hnn : (0 : ℝ) ≤ ((k - S_top.card - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          have hmul : ((k - S_top.card - 1 : ℕ) : ℝ) * f 0 ≤
              ((k - S_top.card - 1 : ℕ) : ℝ) * f yMax :=
            mul_le_mul_of_nonneg_left hf0_top hnn
          have hk_mul : (k : ℝ) * f yMax =
              (S_top.card : ℝ) * f yMax + f yMax + ((k - S_top.card - 1 : ℕ) : ℝ) * f yMax := by
            rw [hk_split]; ring
          rw [hR1, hk_mul]
          simp only [add_mul, one_mul]
          linarith

/-- `secp256k1` equal-run floor: at `R = 55`, `K = 2^80`, `P = 99/100`, `D = 258.9` is strictly insufficient. -/
theorem secp256k1_floor_D_gt_258_9 :
    (55 : ℝ) * infoBits (secp256k1_r : ℝ) 1 ((2589 / 10 - 16) / 16) + 1 <
      (99 / 100 : ℝ) * (Real.logb 2 (secp256k1_r : ℝ) - 80) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Step 1: logb 2 r > 255
  have hr_gt : (2 : ℝ) ^ (255 : ℕ) < (secp256k1_r : ℝ) := by
    unfold secp256k1_r; norm_num
  have hlogr : (255 : ℝ) < Real.logb 2 (secp256k1_r : ℝ) := by
    have h1 : Real.logb 2 ((2 : ℝ) ^ (255 : ℕ)) < Real.logb 2 (secp256k1_r : ℝ) :=
      Real.logb_lt_logb (by norm_num) (by positivity) hr_gt
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
    exact h1
  -- Step 2: 2^(29/10) < 747/100 (since 2^29 < (747/100)^10)
  have h2pow29 : (2 : ℝ) ^ (29 / 10 : ℝ) < 747 / 100 := by
    have h10 : ((2 : ℝ) ^ (29 / 10 : ℝ)) ^ (10 : ℕ) < (747 / 100 : ℝ) ^ (10 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hnn : 0 ≤ (2 : ℝ) ^ (29 / 10 : ℝ) := by positivity
    by_contra hle; push Not at hle
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 747 / 100) hle 10
    linarith
  -- Step 3: 1 + (2^(2589/10) - 1)/r < 17/2
  have harg_lt : 1 + ((2 : ℝ) ^ (2589 / 10 : ℝ) - 1) / (secp256k1_r : ℝ) < 17 / 2 := by
    have h2split : (2 : ℝ) ^ (2589 / 10 : ℝ) = (2 : ℝ) ^ (256 : ℕ) * (2 : ℝ) ^ (29 / 10 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num
    have hr_lo : (999 / 1000 : ℝ) * (2 : ℝ) ^ (256 : ℕ) < (secp256k1_r : ℝ) := by
      unfold secp256k1_r; norm_num
    have hr_pos : 0 < (secp256k1_r : ℝ) := by unfold secp256k1_r; norm_num
    rw [h2split]
    have hnum : (2 : ℝ) ^ (256 : ℕ) * (2 : ℝ) ^ (29 / 10 : ℝ) - 1 <
        (2 : ℝ) ^ (256 : ℕ) * (747 / 100) := by
      have : (2 : ℝ) ^ (256 : ℕ) * (2 : ℝ) ^ (29 / 10 : ℝ) < (2 : ℝ) ^ (256 : ℕ) * (747 / 100) :=
        mul_lt_mul_of_pos_left h2pow29 (by positivity)
      linarith
    have hdiv : ((2 : ℝ) ^ (256 : ℕ) * (2 : ℝ) ^ (29 / 10 : ℝ) - 1) / (secp256k1_r : ℝ) < 15 / 2 := by
      rw [div_lt_iff₀ hr_pos]
      have : (2 : ℝ) ^ (256 : ℕ) * (747 / 100) < (15 / 2) * ((999 / 1000 : ℝ) * (2 : ℝ) ^ (256 : ℕ)) := by
        have h2p : (0 : ℝ) < (2 : ℝ) ^ (256 : ℕ) := by positivity
        nlinarith
      nlinarith
    linarith
  -- Step 4: (17/2)^55 < 2^171, hence 55 * infoBits < 171 < 172.25 < 0.99 * (logb 2 r - 80) - 1
  have h17_55 : (17 / 2 : ℝ) ^ (55 : ℕ) < (2 : ℝ) ^ (171 : ℕ) := by norm_num
  have hinfo_lt : infoBits (secp256k1_r : ℝ) 1 ((2589 / 10 - 16) / 16) < Real.logb 2 (17 / 2) := by
    unfold infoBits
    have hsimp : 16 + 16 * ((2589 / 10 - 16) / 16) / 1 = (2589 / 10 : ℝ) := by norm_num
    rw [hsimp]
    apply Real.logb_lt_logb (by norm_num) _ harg_lt
    have hr_pos : 0 < (secp256k1_r : ℝ) := by unfold secp256k1_r; norm_num
    have h1lt : (1 : ℝ) < (2 : ℝ) ^ (2589 / 10 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
    positivity
  have h55_lt : (55 : ℝ) * Real.logb 2 (17 / 2) < 171 := by
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) h17_55
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    simpa using hlog
  nlinarith

/-- `secp256k1` leftover + `2^40` zero-volume runs contribute `< 2^{-70}` bits at `V = 30 B_0`. -/
theorem secp256k1_unequal_runs_lt_pow_neg70 :
    let yMax := (25898 / 100 - 16 : ℝ) / 16
    let V := (30 : ℝ) * (39255168 / 1392608)
    infoBits (secp256k1_r : ℝ) 1 (V - 55 * yMax) + (2 : ℝ) ^ (40 : ℕ) * infoBits (secp256k1_r : ℝ) 1 0 <
      (2 : ℝ) ^ (-70 : ℤ) := by
  intro yMax V
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have hexp : Real.exp (1 / 2) < 2 := by
      have h1 : Real.exp (1 : ℝ) < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    have hlog := Real.log_lt_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at hlog
  -- Helper: logb 2 (1 + x) ≤ 2 * x for x ≥ 0
  have hlogb_lin : ∀ x : ℝ, 0 ≤ x → Real.logb 2 (1 + x) ≤ 2 * x := by
    intro x hx
    unfold Real.logb
    have h1 : Real.log (1 + x) ≤ x := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)]
    calc Real.log (1 + x) / Real.log 2
        ≤ x / Real.log 2 := div_le_div_of_nonneg_right h1 (by linarith)
      _ ≤ x / (1 / 2) := by
          by_cases hx0 : x = 0
          · subst hx0; simp
          · exact div_le_div_of_nonneg_left hx (by norm_num) hlog2_gt.le
      _ = 2 * x := by ring
  have hr_lo : (2 : ℝ) ^ (255 : ℕ) < (secp256k1_r : ℝ) := by unfold secp256k1_r; norm_num
  have hr_pos : 0 < (secp256k1_r : ℝ) := by linarith [show (0 : ℝ) < (2 : ℝ) ^ (255 : ℕ) by positivity]
  -- Bound leftover run: D_rem = 16 + 16 * (V - 55 * yMax) < 183
  have hDrem_lt : 16 + 16 * (V - 55 * yMax) / 1 < (183 : ℝ) := by
    simp only [yMax, V]; norm_num
  have hterm1 : infoBits (secp256k1_r : ℝ) 1 (V - 55 * yMax) < (2 : ℝ) ^ (-71 : ℤ) := by
    unfold infoBits
    have hxnn : 0 ≤ ((2 : ℝ) ^ (16 + 16 * (V - 55 * yMax) / 1) - 1) / (secp256k1_r : ℝ) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (16 + 16 * (V - 55 * yMax) / 1) := by
        apply Real.one_le_rpow (by norm_num)
        simp only [yMax, V]; norm_num
      exact div_nonneg (by linarith) hr_pos.le
    have hlin := hlogb_lin _ hxnn
    have hpow : (2 : ℝ) ^ (16 + 16 * (V - 55 * yMax) / 1) < (2 : ℝ) ^ (183 : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hDrem_lt
    have h2x : 2 * (((2 : ℝ) ^ (16 + 16 * (V - 55 * yMax) / 1) - 1) / (secp256k1_r : ℝ)) <
        (2 : ℝ) ^ (-71 : ℤ) := by
      have hnum : (2 : ℝ) ^ (16 + 16 * (V - 55 * yMax) / 1) - 1 < (2 : ℝ) ^ (183 : ℕ) := by linarith
      have hdiv : ((2 : ℝ) ^ (16 + 16 * (V - 55 * yMax) / 1) - 1) / (secp256k1_r : ℝ) <
          (2 : ℝ) ^ (183 : ℕ) / (2 : ℝ) ^ (255 : ℕ) := by
        calc ((2 : ℝ) ^ (16 + 16 * (V - 55 * yMax) / 1) - 1) / (secp256k1_r : ℝ)
            < (2 : ℝ) ^ (183 : ℕ) / (secp256k1_r : ℝ) := div_lt_div_of_pos_right hnum hr_pos
          _ < (2 : ℝ) ^ (183 : ℕ) / (2 : ℝ) ^ (255 : ℕ) :=
              div_lt_div_of_pos_left (by positivity) (by positivity) hr_lo
      have hval : 2 * ((2 : ℝ) ^ (183 : ℕ) / (2 : ℝ) ^ (255 : ℕ)) = (2 : ℝ) ^ (-71 : ℤ) := by norm_num
      linarith
    exact lt_of_le_of_lt hlin h2x
  -- Bound 2^40 zero-volume runs
  have hterm2 : (2 : ℝ) ^ (40 : ℕ) * infoBits (secp256k1_r : ℝ) 1 0 < (2 : ℝ) ^ (-71 : ℤ) := by
    unfold infoBits
    have hsimp : (16 + 16 * (0 : ℝ) / 1 : ℝ) = (16 : ℕ) := by norm_num
    rw [hsimp, Real.rpow_natCast]
    have hlin := hlogb_lin (((2 : ℝ) ^ (16 : ℕ) - 1) / (secp256k1_r : ℝ)) (by positivity)
    have hdiv : ((2 : ℝ) ^ (16 : ℕ) - 1) / (secp256k1_r : ℝ) <
        (2 : ℝ) ^ (16 : ℕ) / (2 : ℝ) ^ (255 : ℕ) := by
      calc ((2 : ℝ) ^ (16 : ℕ) - 1) / (secp256k1_r : ℝ)
          < (2 : ℝ) ^ (16 : ℕ) / (secp256k1_r : ℝ) := div_lt_div_of_pos_right (by linarith) hr_pos
        _ < (2 : ℝ) ^ (16 : ℕ) / (2 : ℝ) ^ (255 : ℕ) :=
            div_lt_div_of_pos_left (by positivity) (by positivity) hr_lo
    have hnum : (2 : ℝ) ^ (40 : ℕ) * (2 * ((2 : ℝ) ^ (16 : ℕ) / (2 : ℝ) ^ (255 : ℕ))) <
        (2 : ℝ) ^ (-71 : ℤ) := by norm_num
    have hmul : (2 : ℝ) ^ (40 : ℕ) * Real.logb 2 (1 + ((2 : ℝ) ^ (16 : ℕ) - 1) / (secp256k1_r : ℝ)) ≤
        (2 : ℝ) ^ (40 : ℕ) * (2 * (((2 : ℝ) ^ (16 : ℕ) - 1) / (secp256k1_r : ℝ))) :=
      mul_le_mul_of_nonneg_left hlin (by positivity)
    have hmul2 : (2 : ℝ) ^ (40 : ℕ) * (2 * (((2 : ℝ) ^ (16 : ℕ) - 1) / (secp256k1_r : ℝ))) <
        (2 : ℝ) ^ (40 : ℕ) * (2 * ((2 : ℝ) ^ (16 : ℕ) / (2 : ℝ) ^ (255 : ℕ))) := by
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (40 : ℕ) by positivity]
    linarith
  have hsum2 : (2 : ℝ) ^ (-71 : ℤ) + (2 : ℝ) ^ (-71 : ℤ) = (2 : ℝ) ^ (-70 : ℤ) := by norm_num
  linarith

@[expose] public section

/-- **Theorem 2.** Multi-run list-decoding Fano frontier, convexity and polytope vertex extremality
of the per-run information budget (`arXiv:2611.31585` Cor 1 & App. A.5), and `secp256k1` budget floor. -/
theorem fano_multirun_and_convex_budget_frontier_proof :
    -- (1) Binary entropy ≤ 1 and list-decoding Fano inequality (Cor 1)
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 → binEntropy p ≤ 1) ∧
    (∀ (r K : ℝ) {R : ℕ} (Nc : Fin R → ℝ) (I Psucc : ℝ),
        0 ≤ Psucc → Psucc ≤ 1 →
        Real.logb 2 r - I ≤ binEntropy (1 - Psucc) + Psucc * Real.logb 2 K + (1 - Psucc) * Real.logb 2 r →
        I ≤ ∑ t, Real.logb 2 (1 + (Nc t - 1) / r) →
        0 < Real.logb 2 r - Real.logb 2 K →
        Psucc ≤ (∑ t, Real.logb 2 (1 + (Nc t - 1) / r) + 1) / (Real.logb 2 r - Real.logb 2 K)) ∧
    -- (2) Convexity, monotonicity, and polytope vertex extremality (App. A.5)
    (∀ r v : ℝ, 1 ≤ r → 0 < v → ConvexOn ℝ Set.univ (infoBits r v) ∧ Monotone (infoBits r v)) ∧
    (∀ {f : ℝ → ℝ}, ConvexOn ℝ Set.univ f → Monotone f →
        ∀ {R k : ℕ} {yMax V : ℝ}, 0 < yMax →
          (k : ℝ) * yMax ≤ V → V < ((k + 1 : ℕ) : ℝ) * yMax → k + 1 ≤ R →
          ∀ y : Fin R → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ yMax) → ∑ i, y i ≤ V →
            ∑ i, f (y i) ≤ (k : ℝ) * f yMax + f (V - (k : ℝ) * yMax) + ((R - k - 1 : ℕ) : ℝ) * f 0) ∧
    -- (3) secp256k1 budget floor certification (K = 2^80, P = 99/100, V = 30 B_0)
    ((55 : ℝ) * infoBits (secp256k1_r : ℝ) 1 ((2589 / 10 - 16) / 16) + 1 <
        (99 / 100 : ℝ) * (Real.logb 2 (secp256k1_r : ℝ) - 80)) ∧
    (let yMax := (25898 / 100 - 16 : ℝ) / 16
     let V := (30 : ℝ) * (39255168 / 1392608)
     infoBits (secp256k1_r : ℝ) 1 (V - 55 * yMax) + (2 : ℝ) ^ (40 : ℕ) * infoBits (secp256k1_r : ℝ) 1 0 <
       (2 : ℝ) ^ (-70 : ℤ)) := by
  refine ⟨binEntropy_le_one, ?_, fun r v hr hv => ⟨infoBits_convex r v hr hv, infoBits_monotone r v hr hv⟩,
          ?_, secp256k1_floor_D_gt_258_9, secp256k1_unequal_runs_lt_pow_neg70⟩
  · intro r K R Nc I Psucc hP0 hP1 hfano hI hd
    have hbin : binEntropy (1 - Psucc) ≤ 1 := binEntropy_le_one (1 - Psucc) (by linarith) (by linarith)
    have hchain : Psucc * (Real.logb 2 r - Real.logb 2 K) ≤
        (∑ t, Real.logb 2 (1 + (Nc t - 1) / r)) + 1 := by linarith
    rw [le_div_iff₀ hd]; exact hchain
  · intro f hf hm R k yMax V hyMax hkV hVk hkR y hy hsum
    exact polytope_vertex_extremality hf hm hyMax hkV hVk hkR y hy hsum

end

end ShorECDLPLimits
