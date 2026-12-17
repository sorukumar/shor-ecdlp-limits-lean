/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import ShorECDLPLimits.Defs
import Mathlib

/-!
# Theorem 1 — Collision-multiplicity / Holevo master bound

Formalizes `arXiv:2611.31585` Theorem 1 and Corollary 2 together with an original arbitrary-group
master bound covering prime fields, affine quotient groups `Γ`, and composite cyclic groups `ZMod M`.
Because the fibre density matrix `ρ_d` is block-rank-1 on fibres and `σ = diag(π)` is diagonal,
both the Rényi-2 matrix trace identity `Tr(ρ_d² σ⁻¹) = 1 + x_d` and the exact spectral closed form
`D(ρ_d ‖ σ) = ∑_F W_F log W_F - ∑_k π_k log π_k = ∑_k π_k log(W_{F(k)} / π_k)` hold elementarily,
so the full Holevo chain follows from Jensen's inequality for `Real.log`.
-/

@[expose] public section

namespace ShorECDLPLimits

open scoped BigOperators
open Finset

variable {N : ℕ} {D α : Type*} [DecidableEq α]

theorem nClass_cast (g : Fin N → α) (k : Fin N) :
    (nClass g k : ℝ) = ∑ l, (if g l = g k then (1 : ℝ) else 0) := by
  unfold nClass; rw [Finset.card_filter]; push_cast; simp

theorem fibreW_pos (π : Fin N → ℝ) (hπ : ∀ k, 0 < π k) (g : Fin N → α) (k : Fin N) :
    0 < fibreW π g k := by
  unfold fibreW; exact Finset.sum_pos (fun i _ => hπ i) ⟨k, by simp⟩

theorem one_le_nClass (g : Fin N → α) (k : Fin N) : 1 ≤ nClass g k := by
  unfold nClass; exact Finset.card_pos.2 ⟨k, by simp⟩

/-- Scalar Rényi-2 trace identity `∑_k π_k n_k(d) = 1 + x_d`. -/
theorem trace_identity (π : Fin N → ℝ) (hs : ∑ k, π k = 1) (g : Fin N → α) :
    ∑ k, π k * (nClass g k : ℝ) = 1 + xVal π g := by
  have h : ∑ k, π k * (nClass g k : ℝ) = ∑ k, (π k + π k * ((nClass g k : ℝ) - 1)) := by
    apply Finset.sum_congr rfl; intro k _; ring
  rw [h, Finset.sum_add_distrib, hs]; rfl

theorem sum_fibreW (π : Fin N → ℝ) (g : Fin N → α) :
    ∑ k, fibreW π g k = ∑ k, π k * (nClass g k : ℝ) := by
  unfold fibreW nClass
  simp only [Finset.sum_filter]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro l _
  simp only [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero]
  apply Finset.sum_congr rfl; intro k _
  by_cases h : g l = g k
  · simp [h]
  · have h' : g k ≠ g l := fun hh => h hh.symm
    simp [h, h']

/-- Exact matrix Rényi-2 trace identity `Tr(ρ_d² σ⁻¹) = 1 + x_d`. -/
theorem matrix_renyi2_trace_identity (π : Fin N → ℝ) (hπ : ∀ k, 0 < π k) (hs : ∑ k, π k = 1)
    (g : Fin N → α) :
    Matrix.trace (fibreMat π g * fibreMat π g * Matrix.diagonal (fun k => (π k)⁻¹)) =
      1 + xVal π g := by
  rw [← trace_identity π hs g, ← sum_fibreW π g]
  rw [Matrix.trace]
  apply Finset.sum_congr rfl; intro k _
  rw [Matrix.diag_apply, Matrix.mul_diagonal, Matrix.mul_apply]
  simp only [fibreMat, Matrix.of_apply]
  have hterm : ∀ l : Fin N,
      (if g k = g l then Real.sqrt (π k * π l) else 0) *
        (if g l = g k then Real.sqrt (π l * π k) else 0) =
      if g l = g k then π k * π l else 0 := by
    intro l
    by_cases h : g l = g k
    · simp only [h, ↓reduceIte, mul_comm (π l) (π k)]
      exact Real.mul_self_sqrt (mul_nonneg (hπ k).le (hπ l).le)
    · have h' : g k ≠ g l := fun hh => h hh.symm
      simp [h, h']
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  have hfact : ∑ l ∈ univ.filter (fun l => g l = g k), π k * π l = π k * fibreW π g k := by
    rw [← Finset.mul_sum]; rfl
  rw [hfact, mul_assoc, mul_comm (fibreW π g k), ← mul_assoc, mul_inv_cancel₀ (ne_of_gt (hπ k)),
    one_mul]

/-- Exact spectral von Neumann decomposition `D(ρ_d‖σ) = ∑_F W_F log W_F - ∑_k π_k log π_k`. -/
theorem relEnt_spectral_eq (π : Fin N → ℝ) (hπ : ∀ k, 0 < π k) (g : Fin N → α) :
    relEnt π g =
      (∑ y ∈ univ.image g,
        (∑ l ∈ univ.filter (fun l => g l = y), π l) *
          Real.log (∑ l ∈ univ.filter (fun l => g l = y), π l)) -
      ∑ k, π k * Real.log (π k) := by
  have hsplit : relEnt π g =
      (∑ k, π k * Real.log (fibreW π g k)) - ∑ k, π k * Real.log (π k) := by
    unfold relEnt
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _
    rw [Real.log_div (ne_of_gt (fibreW_pos π hπ g k)) (ne_of_gt (hπ k))]
    ring
  rw [hsplit]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := univ.image g)
    (fun k _ => Finset.mem_image_of_mem g (mem_univ k))]
  apply Finset.sum_congr rfl; intro y _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro k hk
  simp only [mem_filter, mem_univ, true_and] at hk
  unfold fibreW
  rw [hk]

theorem xVal_nonneg (π : Fin N → ℝ) (hπ : ∀ k, 0 ≤ π k) (g : Fin N → α) : 0 ≤ xVal π g := by
  unfold xVal; apply Finset.sum_nonneg; intro k _
  apply mul_nonneg (hπ k)
  have : (1 : ℝ) ≤ (nClass g k : ℝ) := by exact_mod_cast one_le_nClass g k
  linarith

theorem one_add_xVal_pos (π : Fin N → ℝ) (hπ : ∀ k, 0 ≤ π k) (g : Fin N → α) : 0 < 1 + xVal π g := by
  have := xVal_nonneg π hπ g; linarith

/-- Exact closed-form relative entropy `D(ρ_d‖σ) ≤ log(1 + x_d)` via Jensen. -/
theorem relEnt_le_log (π : Fin N → ℝ) (hπ : ∀ k, 0 < π k) (hs : ∑ k, π k = 1) (g : Fin N → α) :
    relEnt π g ≤ Real.log (1 + xVal π g) := by
  have hsum : ∑ k, fibreW π g k = 1 + xVal π g := by
    rw [sum_fibreW, trace_identity π hs g]
  have key := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := (univ : Finset (Fin N))) (w := π)
    (p := fun k => fibreW π g k / π k) (fun i _ => (hπ i).le) (by simpa using hs)
    (fun i _ => by simp only [Set.mem_Ioi]; exact div_pos (fibreW_pos π hπ g i) (hπ i))
  simp only [smul_eq_mul] at key
  have hrw : ∑ k, π k * (fibreW π g k / π k) = 1 + xVal π g := by
    rw [← hsum]; apply Finset.sum_congr rfl; intro k _
    rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt (hπ k))]
  rw [hrw] at key; exact key

variable [Fintype D]

/-- Exact averaging identity `∑_d x_d = ∑_k π_k ∑_{l≠k} c(l,k)`. -/
theorem sum_xVal_eq (π : Fin N → ℝ) (f : D → Fin N → α) :
    ∑ d, xVal π (f d) = ∑ k, π k * (∑ l ∈ univ.erase k, (colCount f l k : ℝ)) := by
  unfold xVal; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  rw [← Finset.mul_sum]; congr 1
  have h1 : ∀ d, ((nClass (f d) k : ℝ) - 1)
      = ∑ l ∈ univ.erase k, (if f d l = f d k then (1 : ℝ) else 0) := by
    intro d; rw [nClass_cast, ← Finset.sum_erase_add _ _ (mem_univ k)]; simp
  simp_rw [h1]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro l _
  unfold colCount; rw [Finset.card_filter]; push_cast
  apply Finset.sum_congr rfl; intro d _
  by_cases h : f d l = f d k <;> simp [h]

/-- Collision corollary: `∀ k ≠ l, c(k,l) ≤ B ⇒ ∑_d x_d ≤ (N-1) B`. -/
theorem sum_xVal_le (π : Fin N → ℝ) (hπ : ∀ k, 0 ≤ π k) (hs : ∑ k, π k = 1)
    (f : D → Fin N → α) (B : ℝ) (hB : ∀ k l, k ≠ l → (colCount f k l : ℝ) ≤ B) :
    ∑ d, xVal π (f d) ≤ ((N : ℝ) - 1) * B := by
  rw [sum_xVal_eq]
  calc ∑ k, π k * (∑ l ∈ univ.erase k, (colCount f l k : ℝ))
      ≤ ∑ k, π k * (((N : ℝ) - 1) * B) := by
        apply Finset.sum_le_sum; intro k _
        apply mul_le_mul_of_nonneg_left _ (hπ k)
        have hN : 1 ≤ N := k.pos
        calc ∑ l ∈ univ.erase k, (colCount f l k : ℝ)
            ≤ ∑ _l ∈ univ.erase k, B :=
              Finset.sum_le_sum (fun l hl => hB l k (Finset.ne_of_mem_erase hl))
          _ = ((univ.erase k).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((N : ℝ) - 1) * B := by
                rw [Finset.card_erase_of_mem (mem_univ k), Finset.card_univ, Fintype.card_fin,
                    Nat.cast_sub hN, Nat.cast_one]
    _ = ((N : ℝ) - 1) * B := by rw [← Finset.sum_mul, hs, one_mul]

/-- Jensen averaged over keys. -/
theorem avg_log_le (x : D → ℝ) (hx : ∀ d, 0 < 1 + x d) [Nonempty D] :
    (1 / (Fintype.card D : ℝ)) * ∑ d, Real.log (1 + x d)
      ≤ Real.log (1 + (1 / (Fintype.card D : ℝ)) * ∑ d, x d) := by
  have key := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := (univ : Finset D)) (w := fun _ => 1 / (Fintype.card D : ℝ)) (p := fun d => 1 + x d)
    (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp)
    (fun i _ => by simp only [Set.mem_Ioi]; exact hx i)
  simp only [smul_eq_mul] at key
  rw [← Finset.mul_sum] at key
  have hrw : ∑ d, (1 / (Fintype.card D : ℝ)) * (1 + x d)
      = 1 + (1 / (Fintype.card D : ℝ)) * ∑ d, x d := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  rw [hrw] at key; exact key

/-- Master Holevo chain: `∀ k ≠ l, c(k,l) ≤ B ⇒ E_d D(ρ_d‖σ) ≤ log(1 + (N-1) B / |D|)`. -/
theorem avg_relEnt_le_of_colCount (π : Fin N → ℝ) (hπ : ∀ k, 0 < π k) (hs : ∑ k, π k = 1)
    (f : D → Fin N → α) [Nonempty D] (B : ℝ)
    (hB : ∀ k l, k ≠ l → (colCount f k l : ℝ) ≤ B) :
    (1 / (Fintype.card D : ℝ)) * ∑ d, relEnt π (f d)
      ≤ Real.log (1 + ((N : ℝ) - 1) * B / (Fintype.card D : ℝ)) := by
  have h1 : (1 / (Fintype.card D : ℝ)) * ∑ d, relEnt π (f d)
      ≤ (1 / (Fintype.card D : ℝ)) * ∑ d, Real.log (1 + xVal π (f d)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum; intro d _; exact relEnt_le_log π hπ hs (f d)
  have h2 := avg_log_le (fun d => xVal π (f d)) (fun d => one_add_xVal_pos π (fun k => (hπ k).le) (f d))
  have h3 : 1 + (1 / (Fintype.card D : ℝ)) * ∑ d, xVal π (f d)
      ≤ 1 + ((N : ℝ) - 1) * B / (Fintype.card D : ℝ) := by
    have hsum := sum_xVal_le π (fun k => (hπ k).le) hs f B hB
    have hle : (1 / (Fintype.card D : ℝ)) * ∑ d, xVal π (f d)
        ≤ (1 / (Fintype.card D : ℝ)) * (((N : ℝ) - 1) * B) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have hrew : (1 / (Fintype.card D : ℝ)) * (((N : ℝ) - 1) * B) =
        ((N : ℝ) - 1) * B / (Fintype.card D : ℝ) := by ring
    linarith
  have hxnn : 0 ≤ ∑ d, xVal π (f d) :=
    Finset.sum_nonneg (fun d _ => xVal_nonneg π (fun k => (hπ k).le) (f d))
  have hpos : 0 < 1 + (1 / (Fintype.card D : ℝ)) * ∑ d, xVal π (f d) := by
    have : 0 ≤ (1 / (Fintype.card D : ℝ)) * ∑ d, xVal π (f d) := mul_nonneg (by positivity) hxnn
    linarith
  exact le_trans h1 (le_trans h2 (Real.log_le_log hpos h3))

/-- Affine collision ≤ 1 over a field: `arXiv:2611.31585` Thm 1 hypothesis `c(k,l) ≤ 1`. -/
theorem affine_colCount_le_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (u v : Fin N → F) (k l : Fin N) (hne : (u k, v k) ≠ (u l, v l)) :
    colCount (D := F) (fun d c => u c + v c * d) k l ≤ 1 := by
  unfold colCount
  apply Finset.card_le_one.2
  intro x hx y hy
  simp only [mem_filter, mem_univ, true_and] at hx hy
  have hx' : (v k - v l) * x = u l - u k := by linear_combination hx
  have hy' : (v k - v l) * y = u l - u k := by linear_combination hy
  by_cases hv : v k - v l = 0
  · exfalso; apply hne
    have hvk : v k = v l := sub_eq_zero.1 hv
    rw [hv, zero_mul] at hx'
    have huk : u k = u l := (sub_eq_zero.1 hx'.symm).symm
    rw [huk, hvk]
  · exact mul_left_cancel₀ hv (hx'.trans hy'.symm)

/-- Affine group quotient collision `≤ |Γ|`: `arXiv:2611.31585` Corollary 2. -/
theorem affine_quotient_colCount_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (u v : Fin N → F) (Γ : Finset (F × F)) (f : F → Fin N → α)
    (hf : ∀ d k l, f d k = f d l → ∃ γ ∈ Γ, γ.1 * (u k + v k * d) + γ.2 = u l + v l * d)
    (k l : Fin N) (hne : ∀ γ ∈ Γ, (γ.1 * u k + γ.2, γ.1 * v k) ≠ (u l, v l)) :
    colCount f k l ≤ Γ.card := by
  unfold colCount
  have hsub : univ.filter (fun d : F => f d k = f d l) ⊆
      Γ.biUnion (fun γ => univ.filter (fun d : F => γ.1 * (u k + v k * d) + γ.2 = u l + v l * d)) := by
    intro d hd
    simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hd ⊢
    exact hf d k l hd
  calc (univ.filter (fun d : F => f d k = f d l)).card
      ≤ (Γ.biUnion (fun γ => univ.filter (fun d : F => γ.1 * (u k + v k * d) + γ.2 = u l + v l * d))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ γ ∈ Γ, (univ.filter (fun d : F => γ.1 * (u k + v k * d) + γ.2 = u l + v l * d)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _γ ∈ Γ, 1 := by
        apply Finset.sum_le_sum; intro γ hγ
        apply Finset.card_le_one.2
        intro x hx y hy
        simp only [mem_filter, mem_univ, true_and] at hx hy
        have hx' : (γ.1 * v k - v l) * x = u l - (γ.1 * u k + γ.2) := by linear_combination hx
        have hy' : (γ.1 * v k - v l) * y = u l - (γ.1 * u k + γ.2) := by linear_combination hy
        by_cases hv : γ.1 * v k - v l = 0
        · exfalso; apply hne γ hγ
          have hvk : γ.1 * v k = v l := sub_eq_zero.1 hv
          rw [hv, zero_mul] at hx'
          have huk : γ.1 * u k + γ.2 = u l := (sub_eq_zero.1 hx'.symm).symm
          rw [huk, hvk]
        · exact mul_left_cancel₀ hv (hx'.trans hy'.symm)
    _ = Γ.card := by simp

/-- Composite cyclic group `ZMod M` collision bound `c(k, l) ≤ gcd((v k - v l).val, M)`. -/
theorem zmod_affine_colCount_le {M : ℕ} [NeZero M] (u v : Fin N → ZMod M) (k l : Fin N)
    (hneq : v k = v l → u k ≠ u l) :
    colCount (D := ZMod M) (fun d c => u c + v c * d) k l ≤ Nat.gcd (v k - v l).val M := by
  unfold colCount
  set S := univ.filter (fun d : ZMod M => u k + v k * d = u l + v l * d)
  by_cases hS : S.Nonempty
  · obtain ⟨d₀, hd₀⟩ := hS
    simp only [S, mem_filter, mem_univ, true_and] at hd₀
    have hMpos : 0 < M := NeZero.pos M
    set a : ZMod M := v k - v l
    have ha0 : a ≠ 0 := by
      intro h0
      have hveq : v k = v l := sub_eq_zero.1 h0
      apply hneq hveq
      rw [hveq] at hd₀
      exact add_right_cancel hd₀
    set g := Nat.gcd a.val M
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_right a.val hMpos
    set q := M / g
    have hqpos : 0 < q := Nat.div_pos (Nat.le_of_dvd hMpos (Nat.gcd_dvd_right _ _)) hgpos
    have hqg : q * g = M := Nat.div_mul_cancel (Nat.gcd_dvd_right a.val M)
    have hdiv : ∀ d ∈ S, q ∣ (d - d₀).val := by
      intro d hd
      simp only [S, mem_filter, mem_univ, true_and] at hd
      have hmul : a * (d - d₀) = 0 := by
        show (v k - v l) * (d - d₀) = 0
        linear_combination hd - hd₀
      have hmod : M ∣ a.val * (d - d₀).val := by
        have hcast : ((a.val * (d - d₀).val : ℕ) : ZMod M) = 0 := by
          push_cast; simpa [ZMod.natCast_zmod_val] using hmul
        exact (ZMod.natCast_eq_zero_iff _ M).1 hcast
      have hcop : Nat.Coprime (a.val / g) q := Nat.coprime_div_gcd_div_gcd hgpos
      have hdvd' : q ∣ (a.val / g) * (d - d₀).val := by
        have h1 : q * g ∣ ((a.val / g) * (d - d₀).val) * g := by
          have ha_eq : (a.val / g) * g = a.val := Nat.div_mul_cancel (Nat.gcd_dvd_left a.val M)
          rw [hqg]
          have hrew : ((a.val / g) * (d - d₀).val) * g = a.val * (d - d₀).val := by
            calc ((a.val / g) * (d - d₀).val) * g
                = ((a.val / g) * g) * (d - d₀).val := by ring
              _ = a.val * (d - d₀).val := by rw [ha_eq]
          rw [hrew]; exact hmod
        exact (Nat.mul_dvd_mul_iff_right hgpos).1 h1
      exact (Nat.Coprime.dvd_of_dvd_mul_left hcop.symm) hdvd'
    -- Injection from S into Finset.range g via d ↦ (d - d₀).val / q
    have hmaps : ∀ d ∈ S, (d - d₀).val / q ∈ Finset.range g := by
      intro d _
      rw [Finset.mem_range]
      have hlt : (d - d₀).val < M := ZMod.val_lt _
      have hlt' : (d - d₀).val < g * q := by rw [mul_comm, hqg]; exact hlt
      exact (Nat.div_lt_iff_lt_mul hqpos).2 hlt'
    have hinj : Set.InjOn (fun d : ZMod M => (d - d₀).val / q) S := by
      intro d₁ hd₁ d₂ hd₂ heq
      dsimp only at heq
      have h1 : (d₁ - d₀).val = ((d₁ - d₀).val / q) * q := (Nat.div_mul_cancel (hdiv d₁ hd₁)).symm
      have h2 : (d₂ - d₀).val = ((d₂ - d₀).val / q) * q := (Nat.div_mul_cancel (hdiv d₂ hd₂)).symm
      have hval : (d₁ - d₀).val = (d₂ - d₀).val := by rw [h1, h2, heq]
      have hsub : d₁ - d₀ = d₂ - d₀ := ZMod.val_injective M hval
      exact sub_left_inj.1 hsub
    have hcard := Finset.card_le_card_of_injOn (fun d : ZMod M => (d - d₀).val / q) hmaps hinj
    simpa [Finset.card_range] using hcard
  · rw [Finset.not_nonempty_iff_eq_empty.1 hS, Finset.card_empty]
    exact Nat.zero_le _

set_option maxHeartbeats 1000000 in
/-- **Theorem 1.** Collision-multiplicity / Holevo master bound (formalizing `arXiv:2611.31585`
Theorem 1 & Corollary 2 plus the original arbitrary-group and composite-modulus master). -/
theorem collision_multiplicity_holevo_master_proof
    (π : Fin N → ℝ) (hπ : ∀ k, 0 < π k) (hs : ∑ k, π k = 1) (f : D → Fin N → α) [Nonempty D] :
    -- (1) Exact matrix Rényi-2 trace identity Tr(ρ_d² σ⁻¹) = 1 + x_d
    (∀ d, Matrix.trace (fibreMat π (f d) * fibreMat π (f d) * Matrix.diagonal (fun k => (π k)⁻¹)) =
        1 + xVal π (f d)) ∧
    -- (2) Exact spectral relative entropy identity & Jensen bound D(ρ_d‖σ) ≤ log(1 + x_d)
    (∀ d, relEnt π (f d) =
        (∑ y ∈ univ.image (f d),
          (∑ l ∈ univ.filter (fun l => f d l = y), π l) *
            Real.log (∑ l ∈ univ.filter (fun l => f d l = y), π l)) -
        ∑ k, π k * Real.log (π k) ∧
        relEnt π (f d) ≤ Real.log (1 + xVal π (f d))) ∧
    -- (3) Arbitrary-group master Holevo bound: ∀ k ≠ l, c(k,l) ≤ B ⇒ E_d D(ρ_d‖σ) ≤ log(1 + (N-1)B/|D|)
    (∀ B : ℝ, (∀ k l, k ≠ l → (colCount f k l : ℝ) ≤ B) →
        (1 / (Fintype.card D : ℝ)) * ∑ d, relEnt π (f d)
          ≤ Real.log (1 + ((N : ℝ) - 1) * B / (Fintype.card D : ℝ))) ∧
    -- (4a) Prime field / arXiv:2611.31585 Thm 1: distinct affine classes ⇒ c(k,l) ≤ 1 & Holevo bound
    (∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (u v : Fin N → F),
        (∀ k l, k ≠ l → (u k, v k) ≠ (u l, v l)) →
        (∀ k l, k ≠ l → colCount (D := F) (fun d c => u c + v c * d) k l ≤ 1) ∧
        (1 / (Fintype.card F : ℝ)) * ∑ d : F, relEnt π (fun c => u c + v c * d)
          ≤ Real.log (1 + ((N : ℝ) - 1) / (Fintype.card F : ℝ))) ∧
    -- (4b) Affine quotient Γ / arXiv:2611.31585 Cor 2: c(k,l) ≤ |Γ| & Holevo bound
    (∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (u v : Fin N → F)
        (Γ : Finset (F × F)) (fq : F → Fin N → α),
        (∀ d k l, fq d k = fq d l → ∃ γ ∈ Γ, γ.1 * (u k + v k * d) + γ.2 = u l + v l * d) →
        (∀ k l, k ≠ l → ∀ γ ∈ Γ, (γ.1 * u k + γ.2, γ.1 * v k) ≠ (u l, v l)) →
        (∀ k l, k ≠ l → colCount fq k l ≤ Γ.card) ∧
        (1 / (Fintype.card F : ℝ)) * ∑ d : F, relEnt π (fq d)
          ≤ Real.log (1 + ((N : ℝ) - 1) * (Γ.card : ℝ) / (Fintype.card F : ℝ))) ∧
    -- (4c) Composite cyclic group ZMod M: c(k,l) ≤ g_max & Holevo bound
    (∀ (M : ℕ) [NeZero M] (u v : Fin N → ZMod M) (gmax : ℕ),
        (∀ k l, k ≠ l → (v k ≠ v l → Nat.gcd (v k - v l).val M ≤ gmax) ∧ (v k = v l → u k ≠ u l)) →
        (∀ k l, k ≠ l → colCount (D := ZMod M) (fun d c => u c + v c * d) k l ≤ gmax) ∧
        (1 / (M : ℝ)) * ∑ d : ZMod M, relEnt π (fun c => u c + v c * d)
          ≤ Real.log (1 + ((N : ℝ) - 1) * (gmax : ℝ) / (M : ℝ))) := by
  refine ⟨fun d => matrix_renyi2_trace_identity π hπ hs (f d),
          fun d => ⟨relEnt_spectral_eq π hπ (f d), relEnt_le_log π hπ hs (f d)⟩,
          fun B hB => avg_relEnt_le_of_colCount π hπ hs f B hB,
          ?_, ?_, ?_⟩
  · intro F _ _ _ u v hne
    have hcol : ∀ k l, k ≠ l → colCount (D := F) (fun d c => u c + v c * d) k l ≤ 1 :=
      fun k l hkl => affine_colCount_le_one u v k l (hne k l hkl)
    refine ⟨hcol, ?_⟩
    have hbound := avg_relEnt_le_of_colCount (D := F) π hπ hs (fun d c => u c + v c * d) 1
      (fun k l hkl => by exact_mod_cast hcol k l hkl)
    simpa only [mul_one] using hbound
  · intro F _ _ _ u v Γ fq hfq hne
    have hcol : ∀ k l, k ≠ l → colCount fq k l ≤ Γ.card :=
      fun k l hkl => affine_quotient_colCount_le u v Γ fq hfq k l (hne k l hkl)
    refine ⟨hcol, ?_⟩
    exact avg_relEnt_le_of_colCount (D := F) π hπ hs fq (Γ.card : ℝ)
      (fun k l hkl => by exact_mod_cast hcol k l hkl)
  · intro M _ u v gmax hcond
    have hcol : ∀ k l, k ≠ l → colCount (D := ZMod M) (fun d c => u c + v c * d) k l ≤ gmax := by
      intro k l hkl
      by_cases hv : v k = v l
      · -- equal slopes, distinct offsets: the two classes never collide
        have hu : u k ≠ u l := (hcond k l hkl).2 hv
        have h0 : colCount (D := ZMod M) (fun d c => u c + v c * d) k l = 0 := by
          unfold colCount
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro d _ hd
          simp only at hd
          rw [hv] at hd
          exact hu (add_right_cancel hd)
        omega
      · exact le_trans (zmod_affine_colCount_le u v k l (hcond k l hkl).2) ((hcond k l hkl).1 hv)
    refine ⟨hcol, ?_⟩
    have hbound := avg_relEnt_le_of_colCount (D := ZMod M) π hπ hs (fun d c => u c + v c * d)
      (gmax : ℝ) (fun k l hkl => by exact_mod_cast hcol k l hkl)
    simpa [ZMod.card] using hbound

end ShorECDLPLimits
