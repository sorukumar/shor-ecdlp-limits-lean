/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import ShorECDLPLimits.Defs
import Mathlib

/-!
# Theorem 3 — Sharpened adaptive multi-run bound (original)

Strictly halves and tightens `arXiv:2611.31585` Theorem 2.
For any symmetric POVM effect `0 ≤ M ≤ I`, off-diagonal entries satisfy `|M j k| ≤ 1/2`, so
`|Tr(M (ρ_d - σ))| ≤ q_d = ∑_{j < k} 1[f_d(j) = f_d(k)] √(π_j π_k)`.
Averaging over a uniform key `d` where distinct classes collide for at most 1 key gives
`E_d[|Tr(M (ρ_d - σ))|] ≤ (L - 1) / (2r) ≤ (N - 1) / (2r)` with `L = (∑ √π_k)² ≤ N`,
achieving exact equality at `N = 2` with `M = [[1/2, 1/2], [1/2, 1/2]]`, and sharpening the
adaptive hybrid multi-run bound from `K/r + R(N-1)/r` to `K/r + R(N-1)/(2r)` (a full `+1` bit/run).
-/

@[expose] public section

namespace ShorECDLPLimits

open scoped BigOperators
open Finset

variable {N : ℕ} {D α : Type*} [DecidableEq α]

/-- Exact pair identity `2 ∑_{j<k} a_j a_k = (∑ a)² - ∑ a²`. -/
theorem pair_identity (a : Fin N → ℝ) :
    2 * ∑ p ∈ univ.filter (fun p : Fin N × Fin N => p.1 < p.2), a p.1 * a p.2
      = (∑ k, a k) ^ 2 - ∑ k, (a k) ^ 2 := by
  have hS : (∑ k, a k) ^ 2 = ∑ p : Fin N × Fin N, a p.1 * a p.2 := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
  have htri : (∑ p : Fin N × Fin N, a p.1 * a p.2) =
      (∑ p ∈ univ.filter (fun p : Fin N × Fin N => p.1 < p.2), a p.1 * a p.2)
      + (∑ p ∈ univ.filter (fun p : Fin N × Fin N => p.1 = p.2), a p.1 * a p.2)
      + (∑ p ∈ univ.filter (fun p : Fin N × Fin N => p.2 < p.1), a p.1 * a p.2) := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro p _
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · simp [h, ne_of_lt h, not_lt_of_gt h]
    · simp [h]
    · simp [h, ne_of_gt h, not_lt_of_gt h]
  have hgt : ∑ p ∈ univ.filter (fun p : Fin N × Fin N => p.2 < p.1), a p.1 * a p.2
      = ∑ p ∈ univ.filter (fun p : Fin N × Fin N => p.1 < p.2), a p.1 * a p.2 := by
    apply Finset.sum_nbij' (fun p => p.swap) (fun p => p.swap) <;>
      intro p hp <;> simp_all [Prod.swap, mul_comm]
  have hdiag : ∑ p ∈ univ.filter (fun p : Fin N × Fin N => p.1 = p.2), a p.1 * a p.2
      = ∑ k, (a k) ^ 2 := by
    have hset : univ.filter (fun p : Fin N × Fin N => p.1 = p.2) = univ.diag := by
      ext p; simp [Finset.mem_diag]
    rw [hset, Finset.sum_diag]; apply Finset.sum_congr rfl; intro k _; rw [sq]
  rw [hS, htri, hgt, hdiag]; ring

/-- `pairSum π = (L - 1)/2` when `∑ π = 1` and `π ≥ 0`. -/
theorem pairSum_eq (π : Fin N → ℝ) (hπ : ∀ k, 0 ≤ π k) (hs : ∑ k, π k = 1) :
    pairSum π = (Lval π - 1) / 2 := by
  have hsplit : ∀ p : Fin N × Fin N, Real.sqrt (π p.1 * π p.2)
      = Real.sqrt (π p.1) * Real.sqrt (π p.2) := fun p => Real.sqrt_mul (hπ p.1) _
  have key := pair_identity (fun k => Real.sqrt (π k))
  have hsq : ∀ k, (Real.sqrt (π k)) ^ 2 = π k := fun k => Real.sq_sqrt (hπ k)
  simp only [hsq] at key
  rw [hs] at key
  unfold pairSum Lval
  simp only [hsplit]
  linarith [key]

/-- Cauchy–Schwarz: `L = (∑√π)² ≤ N`. -/
theorem Lval_le (π : Fin N → ℝ) (hπ : ∀ k, 0 ≤ π k) (hs : ∑ k, π k = 1) :
    Lval π ≤ (N : ℝ) := by
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin N))) (f := fun k => Real.sqrt (π k))
  have hsq : ∀ k, (Real.sqrt (π k)) ^ 2 = π k := fun k => Real.sq_sqrt (hπ k)
  simp only [hsq, Finset.card_univ, Fintype.card_fin] at h
  rw [hs, mul_one] at h; exact h

/-- `pairSum π ≤ (N-1)/2`. -/
theorem pairSum_le (π : Fin N → ℝ) (hπ : ∀ k, 0 ≤ π k) (hs : ∑ k, π k = 1) :
    pairSum π ≤ ((N : ℝ) - 1) / 2 := by
  rw [pairSum_eq π hπ hs]
  have := Lval_le π hπ hs; linarith

/-- Any symmetric POVM effect `0 ≤ M ≤ I` has `|M j k + M k j| ≤ 1` for `j ≠ k`. -/
theorem povm_offdiag_le_one (M : Matrix (Fin N) (Fin N) ℝ)
    (hM : ∀ v : Fin N → ℝ,
      0 ≤ (∑ j, ∑ k, v j * M j k * v k) ∧ (∑ j, ∑ k, v j * M j k * v k) ≤ ∑ j, (v j) ^ 2)
    (j k : Fin N) (hne : j ≠ k) :
    |M j k + M k j| ≤ 1 := by
  let vp : Fin N → ℝ := fun i => (if i = j then 1 else 0) + (if i = k then 1 else 0)
  let vm : Fin N → ℝ := fun i => (if i = j then 1 else 0) - (if i = k then 1 else 0)
  have hvp_norm : ∑ i : Fin N, (vp i) ^ 2 = 2 := by
    have h1 : ∀ i : Fin N, (vp i) ^ 2 =
        (if i = j then (1 : ℝ) else 0) + (if i = k then (1 : ℝ) else 0) := by
      intro i
      by_cases hij : i = j
      · subst hij; simp [vp, hne]
      · by_cases hik : i = k
        · subst hik; simp [vp, hne.symm]
        · simp [vp, hij, hik]
    simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
    norm_num
  have hvm_norm : ∑ i : Fin N, (vm i) ^ 2 = 2 := by
    have h1 : ∀ i : Fin N, (vm i) ^ 2 =
        (if i = j then (1 : ℝ) else 0) + (if i = k then (1 : ℝ) else 0) := by
      intro i
      by_cases hij : i = j
      · subst hij; simp [vm, hne]
      · by_cases hik : i = k
        · subst hik; simp [vm, hne.symm]
        · simp [vm, hij, hik]
    simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
    norm_num
  have hquad : ∀ s : ℝ,
      let v : Fin N → ℝ := fun i => (if i = j then 1 else 0) + s * (if i = k then 1 else 0)
      ∑ a : Fin N, ∑ b : Fin N, v a * M a b * v b =
        M j j + s ^ 2 * M k k + s * (M j k + M k j) := by
    intro s v
    have hinner : ∀ a : Fin N, ∑ b : Fin N, v a * M a b * v b =
        v a * (M a j + s * M a k) := by
      intro a
      have hterm : ∀ b : Fin N, v a * M a b * v b =
          (if b = j then v a * M a j else 0) + (if b = k then s * (v a * M a k) else 0) := by
        intro b
        by_cases hbj : b = j
        · subst hbj; simp [v, hne]
        · by_cases hbk : b = k
          · subst hbk; simp [v, hne.symm]; ring
          · simp [v, hbj, hbk]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
      ring
    simp_rw [hinner]
    have houter : ∀ a : Fin N, v a * (M a j + s * M a k) =
        (if a = j then M j j + s * M j k else 0) +
        (if a = k then s * (M k j + s * M k k) else 0) := by
      intro a
      by_cases haj : a = j
      · subst haj; simp [v, hne]
      · by_cases hak : a = k
        · subst hak; simp [v, hne.symm]
        · simp [v, haj, hak]
    simp only [houter, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
    ring
  have hp_eq : ∑ a : Fin N, ∑ b : Fin N, vp a * M a b * vp b =
      M j j + M k k + (M j k + M k j) := by
    have h1 := hquad 1
    dsimp only at h1
    have hv_eq : ∀ i, vp i = (if i = j then (1 : ℝ) else 0) + 1 * (if i = k then 1 else 0) := by
      intro i; simp [vp]
    have hsum_eq : ∑ a : Fin N, ∑ b : Fin N, vp a * M a b * vp b =
        ∑ a : Fin N, ∑ b : Fin N,
          ((if a = j then (1 : ℝ) else 0) + 1 * (if a = k then 1 else 0)) * M a b *
          ((if b = j then (1 : ℝ) else 0) + 1 * (if b = k then 1 else 0)) := by
      apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
      rw [hv_eq a, hv_eq b]
    rw [hsum_eq, h1]; ring
  have hm_eq : ∑ a : Fin N, ∑ b : Fin N, vm a * M a b * vm b =
      M j j + M k k - (M j k + M k j) := by
    have h1 := hquad (-1)
    dsimp only at h1
    have hv_eq : ∀ i, vm i = (if i = j then (1 : ℝ) else 0) + (-1) * (if i = k then 1 else 0) := by
      intro i; simp only [vm]; ring
    have hsum_eq : ∑ a : Fin N, ∑ b : Fin N, vm a * M a b * vm b =
        ∑ a : Fin N, ∑ b : Fin N,
          ((if a = j then (1 : ℝ) else 0) + (-1) * (if a = k then 1 else 0)) * M a b *
          ((if b = j then (1 : ℝ) else 0) + (-1) * (if b = k then 1 else 0)) := by
      apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
      rw [hv_eq a, hv_eq b]
    rw [hsum_eq, h1]; ring
  obtain ⟨hp0, hp2⟩ := hM vp
  obtain ⟨hm0, hm2⟩ := hM vm
  rw [hp_eq] at hp0 hp2
  rw [hvp_norm] at hp2
  rw [hm_eq] at hm0 hm2
  rw [hvm_norm] at hm2
  rw [abs_le]
  constructor <;> linarith

/-- Exact off-diagonal trace bound: for ANY POVM effect `0 ≤ M ≤ I`,
`|Tr(M (ρ_d - σ))| ≤ q_d = ∑_{j<k} 1[g j = g k] √(π_j π_k)`. -/
theorem povm_trace_dist_le_qVal (π : Fin N → ℝ) (hπ : ∀ k, 0 ≤ π k) (g : Fin N → α)
    (M : Matrix (Fin N) (Fin N) ℝ)
    (hM : ∀ v : Fin N → ℝ,
      0 ≤ (∑ j, ∑ k, v j * M j k * v k) ∧ (∑ j, ∑ k, v j * M j k * v k) ≤ ∑ j, (v j) ^ 2) :
    |Matrix.trace (M * (fibreMat π g - refDiagMat π))| ≤ qVal π g := by
  have htr : Matrix.trace (M * (fibreMat π g - refDiagMat π)) =
      ∑ p ∈ univ.filter (fun p : Fin N × Fin N => p.1 < p.2),
        (M p.1 p.2 + M p.2 p.1) * (if g p.1 = g p.2 then Real.sqrt (π p.1 * π p.2) else 0) := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply, fibreMat, refDiagMat,
      Matrix.of_apply, Matrix.diagonal_apply]
    have hdiag : ∀ i j : Fin N,
        M i j * ((if g j = g i then Real.sqrt (π j * π i) else 0) - if j = i then π j else 0) =
        if j = i then 0 else M i j * (if g i = g j then Real.sqrt (π i * π j) else 0) := by
      intro i j
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, Real.sqrt_mul_self (hπ j), sub_self, mul_zero]
      · simp only [hji, ↓reduceIte, sub_zero, mul_comm (π j) (π i)]
        by_cases hg : g i = g j
        · simp [hg]
        · have hg' : g j ≠ g i := fun h => hg h.symm
          simp [hg, hg']
    simp_rw [hdiag]
    rw [← Finset.sum_product', Finset.univ_product_univ]
    have hsplit : ∑ p : Fin N × Fin N,
        (if p.2 = p.1 then 0 else M p.1 p.2 * (if g p.1 = g p.2 then Real.sqrt (π p.1 * π p.2) else 0)) =
        (∑ p ∈ univ.filter (fun p : Fin N × Fin N => p.1 < p.2),
          M p.1 p.2 * (if g p.1 = g p.2 then Real.sqrt (π p.1 * π p.2) else 0)) +
        (∑ p ∈ univ.filter (fun p : Fin N × Fin N => p.2 < p.1),
          M p.1 p.2 * (if g p.1 = g p.2 then Real.sqrt (π p.1 * π p.2) else 0)) := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro p _
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · simp [h, ne_of_gt h, not_lt_of_gt h]
      · simp [h]
      · simp [h, ne_of_lt h, not_lt_of_gt h]
    rw [hsplit]
    have hswap : ∑ p ∈ univ.filter (fun p : Fin N × Fin N => p.2 < p.1),
        M p.1 p.2 * (if g p.1 = g p.2 then Real.sqrt (π p.1 * π p.2) else 0) =
        ∑ p ∈ univ.filter (fun p : Fin N × Fin N => p.1 < p.2),
          M p.2 p.1 * (if g p.1 = g p.2 then Real.sqrt (π p.1 * π p.2) else 0) := by
      apply Finset.sum_nbij' (fun p => p.swap) (fun p => p.swap)
      · intro p hp; simp_all [Prod.swap]
      · intro p hp; simp_all [Prod.swap]
      · intro p _; simp
      · intro p _; simp
      · intro p _
        simp only [Prod.fst_swap, Prod.snd_swap, mul_comm (π p.2) (π p.1)]
        by_cases hg : g p.1 = g p.2
        · simp [hg]
        · have hg' : g p.2 ≠ g p.1 := fun h => hg h.symm
          simp [hg, hg']
    rw [hswap, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro p _; ring
  rw [htr]
  calc |∑ p ∈ univ.filter (fun p : Fin N × Fin N => p.1 < p.2),
          (M p.1 p.2 + M p.2 p.1) * (if g p.1 = g p.2 then Real.sqrt (π p.1 * π p.2) else 0)|
      ≤ ∑ p ∈ univ.filter (fun p : Fin N × Fin N => p.1 < p.2),
          |(M p.1 p.2 + M p.2 p.1) * (if g p.1 = g p.2 then Real.sqrt (π p.1 * π p.2) else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ qVal π g := by
        unfold qVal
        apply Finset.sum_le_sum; intro p hp
        simp only [mem_filter, mem_univ, true_and] at hp
        rw [abs_mul]
        have hnn : 0 ≤ (if g p.1 = g p.2 then Real.sqrt (π p.1 * π p.2) else 0) := by
          split_ifs
          · exact Real.sqrt_nonneg _
          · exact le_rfl
        rw [abs_of_nonneg hnn]
        have hm := povm_offdiag_le_one M hM p.1 p.2 (ne_of_lt hp)
        calc |M p.1 p.2 + M p.2 p.1| * (if g p.1 = g p.2 then Real.sqrt (π p.1 * π p.2) else 0)
            ≤ 1 * (if g p.1 = g p.2 then Real.sqrt (π p.1 * π p.2) else 0) :=
              mul_le_mul_of_nonneg_right hm hnn
          _ = _ := one_mul _

variable [Fintype D]

/-- Averaged collision advantage `∑_d q_d ≤ pairSum π` when every distinct pair collides for `≤ 1` key. -/
theorem sum_qVal_le (π : Fin N → ℝ) (f : D → Fin N → α)
    (hcol : ∀ k l, k ≠ l → colCount f k l ≤ 1) :
    ∑ d, qVal π (f d) ≤ pairSum π := by
  unfold qVal pairSum
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum; intro p hp
  simp only [mem_filter, mem_univ, true_and] at hp
  have hsqrt_nonneg : 0 ≤ Real.sqrt (π p.1 * π p.2) := Real.sqrt_nonneg _
  calc ∑ d, (if f d p.1 = f d p.2 then Real.sqrt (π p.1 * π p.2) else 0)
      = (∑ d, (if f d p.1 = f d p.2 then (1 : ℝ) else 0)) * Real.sqrt (π p.1 * π p.2) := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro d _
        by_cases h : f d p.1 = f d p.2 <;> simp [h]
    _ ≤ 1 * Real.sqrt (π p.1 * π p.2) := by
        apply mul_le_mul_of_nonneg_right _ hsqrt_nonneg
        have : (∑ d, (if f d p.1 = f d p.2 then (1 : ℝ) else 0)) = (colCount f p.1 p.2 : ℝ) := by
          unfold colCount; rw [Finset.card_filter]; push_cast; rfl
        rw [this]; exact_mod_cast hcol p.1 p.2 (ne_of_lt hp)
    _ = Real.sqrt (π p.1 * π p.2) := one_mul _

/-- **Theorem 3.** Sharpened adaptive multi-run bound (original; strictly halves `arXiv:2611.31585`
Theorem 2 and raises the adaptive exponent-bit floor by `+1` bit per run). -/
theorem sharpened_adaptive_multirun_bound_proof :
    -- (1) Exact POVM distinguishing bound |Tr(M (ρ_d - σ))| ≤ q_d for any 0 ≤ M ≤ I
    (∀ (π : Fin N → ℝ), (∀ k, 0 ≤ π k) → ∀ (g : Fin N → α) (M : Matrix (Fin N) (Fin N) ℝ),
        (∀ v : Fin N → ℝ,
          0 ≤ (∑ j, ∑ k, v j * M j k * v k) ∧ (∑ j, ∑ k, v j * M j k * v k) ≤ ∑ j, (v j) ^ 2) →
        |Matrix.trace (M * (fibreMat π g - refDiagMat π))| ≤ qVal π g) ∧
    -- (2) Closed form pairSum = (L - 1)/2 and Cauchy–Schwarz L ≤ N
    (∀ (π : Fin N → ℝ), (∀ k, 0 ≤ π k) → ∑ k, π k = 1 →
        pairSum π = (Lval π - 1) / 2 ∧ Lval π ≤ (N : ℝ) ∧ pairSum π ≤ ((N : ℝ) - 1) / 2) ∧
    -- (3) Averaged advantage over uniform d ∈ D when distinct classes collide for ≤ 1 key:
    --     E_d[q_d] ≤ (L - 1)/(2r) ≤ (N - 1)/(2r)
    (∀ (π : Fin N → ℝ), (∀ k, 0 ≤ π k) → ∑ k, π k = 1 → ∀ (f : D → Fin N → α),
        (∀ k l, k ≠ l → colCount f k l ≤ 1) → ∀ r : ℝ, 0 < r → (Fintype.card D : ℝ) = r →
        (1 / r) * ∑ d, qVal π (f d) ≤ (Lval π - 1) / (2 * r) ∧
        (Lval π - 1) / (2 * r) ≤ ((N : ℝ) - 1) / (2 * r)) ∧
    -- (4) Exact tightness at N = 2: POVM M = [[1/2,1/2],[1/2,1/2]] satisfies 0 ≤ M ≤ I
    --     and achieves Tr(M (ρ - σ)) = 1/2 = (2 - 1)/2
    (let M2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun _ _ => (1 / 2 : ℝ))
     (∀ v : Fin 2 → ℝ,
        0 ≤ (∑ j, ∑ k, v j * M2 j k * v k) ∧ (∑ j, ∑ k, v j * M2 j k * v k) ≤ ∑ j, (v j) ^ 2) ∧
     Matrix.trace (M2 * (fibreMat (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ : Fin 2 => (0 : Fin 1)) -
       refDiagMat (fun _ : Fin 2 => (1 / 2 : ℝ)))) = 1 / 2) ∧
    -- (5) Adaptive hybrid multi-run theorem: P_succ ≤ K/r + R(N - 1)/(2r)
    (∀ (R : ℕ) (δ : Fin R → ℝ) (Psucc K r : ℝ), 0 < r →
        Psucc ≤ K / r + ∑ j, δ j → (∀ j, δ j ≤ ((N : ℝ) - 1) / (2 * r)) →
        Psucc ≤ K / r + (R : ℝ) * (((N : ℝ) - 1) / (2 * r))) := by
  refine ⟨fun π hπ g M hM => povm_trace_dist_le_qVal π hπ g M hM, ?_, ?_, ?_, ?_⟩
  · intro π hπ hs
    exact ⟨pairSum_eq π hπ hs, Lval_le π hπ hs, pairSum_le π hπ hs⟩
  · intro π hπ hs f hcol r hr _hcard
    have h1 := sum_qVal_le π f hcol
    have h2 := pairSum_eq π hπ hs
    have h3 := Lval_le π hπ hs
    constructor
    · calc (1 / r) * ∑ d, qVal π (f d)
          ≤ (1 / r) * pairSum π := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (1 / r) * ((Lval π - 1) / 2) := by rw [h2]
        _ = (Lval π - 1) / (2 * r) := by ring
    · apply div_le_div_of_nonneg_right (by linarith) (by positivity)
  · dsimp only
    constructor
    · intro v
      simp only [Fin.sum_univ_two, Matrix.of_apply]
      constructor <;> nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0 - v 1)]
    · rw [Matrix.trace]
      simp only [Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.sub_apply,
        fibreMat, refDiagMat, Matrix.of_apply, Matrix.diagonal_apply, ↓reduceIte, Fin.isValue]
      have hsq : Real.sqrt ((1 / 2 : ℝ) * (1 / 2)) = 1 / 2 := by
        rw [← sq, Real.sqrt_sq (by norm_num)]
      rw [hsq]; norm_num
  · intro R δ Psucc K r _hr hP hδ
    have : ∑ j, δ j ≤ ∑ _j : Fin R, ((N : ℝ) - 1) / (2 * r) :=
      Finset.sum_le_sum (fun j _ => hδ j)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith

end ShorECDLPLimits
