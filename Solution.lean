/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import ShorECDLPLimits.Defs
import ShorECDLPLimits.Thm1
import ShorECDLPLimits.Thm2
import ShorECDLPLimits.Thm3
import ShorECDLPLimits.Thm4
import ShorECDLPLimits.Thm5
import ShorECDLPLimits.Thm6
import ShorECDLPLimits.Thm7
import ShorECDLPLimits.Thm8
import ShorECDLPLimits.Thm9

/-!
# Complete Machine-Checked Proofs for `shor-ecdlp-limits-lean`

Exports all nine theorems from `Challenge.lean` with complete proofs containing no placeholders,
relying strictly on standard Lean/Mathlib foundations (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace ShorECDLPLimits

open scoped BigOperators
open Finset

/-- **Theorem 1.** Collision-multiplicity / Holevo master bound (`arXiv:2611.31585` Thm 1, Cor 2 + arbitrary-group master). -/
theorem collision_multiplicity_holevo_master {N : ℕ} {D α : Type*} [DecidableEq α] [Fintype D]
    (π : Fin N → ℝ) (hπ : ∀ k, 0 < π k) (hs : ∑ k, π k = 1) (f : D → Fin N → α) [Nonempty D] :
    (∀ d, Matrix.trace (fibreMat π (f d) * fibreMat π (f d) * Matrix.diagonal (fun k => (π k)⁻¹)) = 1 + xVal π (f d)) ∧
    (∀ d, relEnt π (f d) = (∑ y ∈ univ.image (f d),
        (∑ l ∈ univ.filter (fun l => f d l = y), π l) * Real.log (∑ l ∈ univ.filter (fun l => f d l = y), π l)) -
        ∑ k, π k * Real.log (π k) ∧ relEnt π (f d) ≤ Real.log (1 + xVal π (f d))) ∧
    (∀ B : ℝ, (∀ k l, k ≠ l → (colCount f k l : ℝ) ≤ B) →
        (1 / (Fintype.card D : ℝ)) * ∑ d, relEnt π (f d) ≤ Real.log (1 + ((N : ℝ) - 1) * B / (Fintype.card D : ℝ))) ∧
    (∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (u v : Fin N → F),
        (∀ k l, k ≠ l → (u k, v k) ≠ (u l, v l)) →
        (∀ k l, k ≠ l → colCount (D := F) (fun d c => u c + v c * d) k l ≤ 1) ∧
        (1 / (Fintype.card F : ℝ)) * ∑ d : F, relEnt π (fun c => u c + v c * d)
          ≤ Real.log (1 + ((N : ℝ) - 1) / (Fintype.card F : ℝ))) ∧
    (∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] (u v : Fin N → F) (Γ : Finset (F × F)) (fq : F → Fin N → α),
        (∀ d k l, fq d k = fq d l → ∃ γ ∈ Γ, γ.1 * (u k + v k * d) + γ.2 = u l + v l * d) →
        (∀ k l, k ≠ l → ∀ γ ∈ Γ, (γ.1 * u k + γ.2, γ.1 * v k) ≠ (u l, v l)) →
        (∀ k l, k ≠ l → colCount fq k l ≤ Γ.card) ∧
        (1 / (Fintype.card F : ℝ)) * ∑ d : F, relEnt π (fq d)
          ≤ Real.log (1 + ((N : ℝ) - 1) * (Γ.card : ℝ) / (Fintype.card F : ℝ))) ∧
    (∀ (M : ℕ) [NeZero M] (u v : Fin N → ZMod M) (gmax : ℕ),
        (∀ k l, k ≠ l → (v k ≠ v l → Nat.gcd (v k - v l).val M ≤ gmax) ∧ (v k = v l → u k ≠ u l)) →
        (∀ k l, k ≠ l → colCount (D := ZMod M) (fun d c => u c + v c * d) k l ≤ gmax) ∧
        (1 / (M : ℝ)) * ∑ d : ZMod M, relEnt π (fun c => u c + v c * d)
          ≤ Real.log (1 + ((N : ℝ) - 1) * (gmax : ℝ) / (M : ℝ))) :=
  collision_multiplicity_holevo_master_proof π hπ hs f

/-- **Theorem 2.** Multi-run list-decoding Fano frontier, polytope vertex extremality (`arXiv:2611.31585` Cor 1, App. A.5), & `secp256k1` floor. -/
theorem fano_multirun_and_convex_budget_frontier :
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 → binEntropy p ≤ 1) ∧
    (∀ (r K : ℝ) {R : ℕ} (Nc : Fin R → ℝ) (I Psucc : ℝ), 0 ≤ Psucc → Psucc ≤ 1 →
        Real.logb 2 r - I ≤ binEntropy (1 - Psucc) + Psucc * Real.logb 2 K + (1 - Psucc) * Real.logb 2 r →
        I ≤ ∑ t, Real.logb 2 (1 + (Nc t - 1) / r) → 0 < Real.logb 2 r - Real.logb 2 K →
        Psucc ≤ (∑ t, Real.logb 2 (1 + (Nc t - 1) / r) + 1) / (Real.logb 2 r - Real.logb 2 K)) ∧
    (∀ r v : ℝ, 1 ≤ r → 0 < v → ConvexOn ℝ Set.univ (infoBits r v) ∧ Monotone (infoBits r v)) ∧
    (∀ {f : ℝ → ℝ}, ConvexOn ℝ Set.univ f → Monotone f →
        ∀ {R k : ℕ} {yMax V : ℝ}, 0 < yMax → (k : ℝ) * yMax ≤ V → V < ((k + 1 : ℕ) : ℝ) * yMax → k + 1 ≤ R →
          ∀ y : Fin R → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ yMax) → ∑ i, y i ≤ V →
            ∑ i, f (y i) ≤ (k : ℝ) * f yMax + f (V - (k : ℝ) * yMax) + ((R - k - 1 : ℕ) : ℝ) * f 0) ∧
    ((55 : ℝ) * infoBits (secp256k1_r : ℝ) 1 ((2589 / 10 - 16) / 16) + 1 <
        (99 / 100 : ℝ) * (Real.logb 2 (secp256k1_r : ℝ) - 80)) ∧
    (let yMax := (25898 / 100 - 16 : ℝ) / 16; let V := (30 : ℝ) * (39255168 / 1392608)
     infoBits (secp256k1_r : ℝ) 1 (V - 55 * yMax) + (2 : ℝ) ^ (40 : ℕ) * infoBits (secp256k1_r : ℝ) 1 0 < (2 : ℝ) ^ (-70 : ℤ)) :=
  fano_multirun_and_convex_budget_frontier_proof

/-- **Theorem 3.** Sharpened adaptive multi-run bound (original; strictly halves `arXiv:2611.31585` Thm 2). -/
theorem sharpened_adaptive_multirun_bound {N : ℕ} {D α : Type*} [DecidableEq α] [Fintype D] :
    (∀ (π : Fin N → ℝ), (∀ k, 0 ≤ π k) → ∀ (g : Fin N → α) (M : Matrix (Fin N) (Fin N) ℝ),
        (∀ v : Fin N → ℝ, 0 ≤ (∑ j, ∑ k, v j * M j k * v k) ∧ (∑ j, ∑ k, v j * M j k * v k) ≤ ∑ j, (v j) ^ 2) →
        |Matrix.trace (M * (fibreMat π g - refDiagMat π))| ≤ qVal π g) ∧
    (∀ (π : Fin N → ℝ), (∀ k, 0 ≤ π k) → ∑ k, π k = 1 →
        pairSum π = (Lval π - 1) / 2 ∧ Lval π ≤ (N : ℝ) ∧ pairSum π ≤ ((N : ℝ) - 1) / 2) ∧
    (∀ (π : Fin N → ℝ), (∀ k, 0 ≤ π k) → ∑ k, π k = 1 → ∀ (f : D → Fin N → α),
        (∀ k l, k ≠ l → colCount f k l ≤ 1) → ∀ r : ℝ, 0 < r → (Fintype.card D : ℝ) = r →
        (1 / r) * ∑ d, qVal π (f d) ≤ (Lval π - 1) / (2 * r) ∧ (Lval π - 1) / (2 * r) ≤ ((N : ℝ) - 1) / (2 * r)) ∧
    (let M2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun _ _ => (1 / 2 : ℝ))
     (∀ v : Fin 2 → ℝ, 0 ≤ (∑ j, ∑ k, v j * M2 j k * v k) ∧ (∑ j, ∑ k, v j * M2 j k * v k) ≤ ∑ j, (v j) ^ 2) ∧
     Matrix.trace (M2 * (fibreMat (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ : Fin 2 => (0 : Fin 1)) -
       refDiagMat (fun _ : Fin 2 => (1 / 2 : ℝ)))) = 1 / 2) ∧
    (∀ (R : ℕ) (δ : Fin R → ℝ) (Psucc K r : ℝ), 0 < r →
        Psucc ≤ K / r + ∑ j, δ j → (∀ j, δ j ≤ ((N : ℝ) - 1) / (2 * r)) →
        Psucc ≤ K / r + (R : ℝ) * (((N : ℝ) - 1) / (2 * r))) :=
  sharpened_adaptive_multirun_bound_proof

/-- **Theorem 4.** Eisenstein unit-orbit and mixed-radix table cardinalities (`arXiv:2611.31585` §5.2 & App. D). -/
theorem unit_orbit_and_mixed_radix_eisenstein_tables :
    (let ω : ℤ × ℤ := (0, 1); let ω2 := eisenMul ω ω
     (ω2.1 + ω.1 + 1, ω2.2 + ω.2) = (0, 0) ∧ eisenMul (3, 1) (2, -1) = (7, 0) ∧
     Function.Injective eisenUnit ∧ ∀ u v : Fin 6, eisenMul (eisenUnit u) (eisenUnit v) = eisenUnit (u + v)) ∧
    (∀ W : ℕ, 1 ≤ W → 6 ∣ (4 ^ W - 4) ∧ (eisenOrbits2 W).card = (4 ^ W - 4) / 6 + 2) ∧
    (eisenOrbits2 8).card = 10924 ∧ (eisenOrbits2 9).card = 43692 ∧
    (∀ W : ℕ, ∀ q : ℤ × ℤ, ∀ ω7 : ZMod 7, (q = (3, 1) ∧ ω7 = 4) ∨ (q = (2, -1) ∧ ω7 = 2) →
      let φ : ℤ × ℤ → ZMod 7 × (ZMod (2 ^ W) × ZMod (2 ^ W)) :=
        fun x => ((x.1 : ZMod 7) + (x.2 : ZMod 7) * ω7, ((x.1 : ZMod (2 ^ W)), (x.2 : ZMod (2 ^ W))))
      Function.Surjective φ ∧
      (∀ x : ℤ × ℤ, φ x = (0, (0, 0)) ↔ ∃ y : ℤ × ℤ, x = eisenMul (eisenMul q ((2 ^ W : ℤ), 0)) y) ∧
      Fintype.card (ZMod 7 × (ZMod (2 ^ W) × ZMod (2 ^ W))) = 7 * 4 ^ W) ∧
    (∀ W : ℕ, 1 ≤ W → ∀ ω7 : ZMod 7, ω7 = 4 ∨ ω7 = 2 → (eisenOrbitsMixed W ω7).card = (7 * 4 ^ W - 4) / 6 + 2) ∧
    (eisenOrbitsMixed 7 4).card = 19116 ∧ (eisenOrbitsMixed 7 2).card = 19116 :=
  unit_orbit_and_mixed_radix_eisenstein_tables_proof

/-- **Theorem 5.** Coherent outcome lower bound, root-sign Parseval, & ideal-run coupling (`arXiv:2611.31585` Lemmas 1–2). -/
theorem coherent_outcome_lower_bound_and_coupling :
    (∀ nDO nP : ℕ, 0 ≤ corrTerm nDO nP ∧ (nDO + nP ≤ 1 → corrTerm nDO nP = 0)) ∧
    (∀ (nDO nP : ℕ) (good recFlag : Bool) (γ : ℂ), ‖γ‖ ≤ 1 →
        (nDO = 0 → good = true ∧ γ = (-1 : ℂ) ^ nP) → (1 ≤ nDO → good = true → recFlag = true) →
        (if good then γ else 0) = ((1 - (nDO : ℝ) - 2 * (nP : ℝ) + corrTerm nDO nP : ℝ) : ℂ) + recTerm nDO good γ ∧
        ‖recTerm nDO good γ‖ ≤ (if recFlag then (1 : ℝ) else 0)) ∧
    (∀ {Ω X : Type} [Fintype Ω] [Fintype X] (w : Ω → ℝ), (∀ ω, 0 ≤ w ω) → ∑ ω, w ω = 1 →
        ∀ (a q idealPhase : X → ℂ) (qNorm r κ fDO fP : ℝ), (∀ x, ‖q x‖ = qNorm) → 0 < r → 0 ≤ κ →
          (∀ x, ‖idealPhase x‖ = 1 / Real.sqrt r) → ‖∑ x, a x * q x * idealPhase x‖ = κ / Real.sqrt r →
          ∀ (nDO nP : Ω → X → ℕ) (good recFlag wrong : Ω → X → Bool) (γ wrongTerm : Ω → X → ℂ),
            (∀ x, ∑ ω, w ω * (nDO ω x : ℝ) = fDO) → (∀ x, ∑ ω, w ω * (nP ω x : ℝ) = fP) →
            (∀ ω x, ‖γ ω x‖ ≤ 1 ∧ (nDO ω x = 0 → good ω x = true ∧ γ ω x = (-1 : ℂ) ^ nP ω x) ∧
              (1 ≤ nDO ω x → good ω x = true → recFlag ω x = true)) →
            (∀ ω x, ‖wrongTerm ω x‖ ≤ if wrong ω x then 1 / Real.sqrt r else 0) →
            let g0 := 1 - fDO - 2 * fP
            let e0 := ∑ x, ‖a x‖ * qNorm * (∑ ω, w ω * (corrTerm (nDO ω x) (nP ω x) +
              (if recFlag ω x then 1 else 0) + (if wrong ω x then 1 else 0)))
            let Ahat : Ω → ℂ := fun ω => ∑ x, a x * q x * ((if good ω x then γ ω x else 0) * idealPhase x + wrongTerm ω x)
            (1 / r) * (max (g0 * κ - e0) 0) ^ 2 ≤ ∑ ω, w ω * ‖Ahat ω‖ ^ 2) ∧
    (∀ (r : ℕ) [NeZero r] (A : ZMod r → ℂ), ∑ u : ZMod r, ‖charHat r A u‖ ^ 2 = ∑ P : ZMod r, ‖A P‖ ^ 2) ∧
    (∀ {O U : Type} [Fintype O] [Fintype U] [DecidableEq O]
        (P_I : O → U → ℝ), (∀ o u, 0 ≤ P_I o u) → ∑ o, ∑ u, P_I o u = 1 →
        ∀ (K : O → U → ℝ), (∀ o u, 0 ≤ K o u) → (∀ o u, K o u ≤ 1) →
        ∀ (P_real : Bool → O → ℝ), (∀ b o, 0 ≤ P_real b o) → ∑ b, ∑ o, P_real b o = 1 →
        (∀ o, ∑ u, P_I o u * K o u ≤ P_real false o) →
        ∃ J : (O × U) → Bool → (Bool × O) → ℝ, (∀ x g y, 0 ≤ J x g y) ∧
          (∀ o' u, ∑ g : Bool, ∑ b : Bool, ∑ o : O, J (o', u) g (b, o) = P_I o' u) ∧
          (∀ b o, ∑ o' : O, ∑ u : U, ∑ g : Bool, J (o', u) g (b, o) = P_real b o) ∧
          (∀ o' u, ∑ b : Bool, ∑ o : O, J (o', u) true (b, o) = P_I o' u * K o' u) ∧
          (∀ o' u b o, J (o', u) true (b, o) ≠ 0 → b = false ∧ o = o')) :=
  coherent_outcome_lower_bound_and_coupling_proof

/-- **Theorem 6.** Flagged-run decoder certification and harness dominance (`arXiv:2611.31585` Thm 3 & App. B.3–B.4). -/
theorem flagged_run_decoder_certification :
    (∀ M₁ M₂ A tries : ℕ, M₁ ≤ M₂ → A ≤ M₁ → missProb M₁ A (min tries M₁) ≤ missProb M₂ A (min tries M₂)) ∧
    (∀ need tries b R' : ℕ, 1 ≤ b → b ≤ R' → decoderMiss need tries (b - 1) (R' - 1) ≤ decoderMiss need tries b R') ∧
    (∀ (R need tries : ℕ) (φ_LB φ Δ₀ f_good P_fail : ℝ), 0 ≤ φ_LB → φ_LB ≤ φ → φ ≤ Δ₀ → Δ₀ ≤ 1 →
        P_fail ≤ multExp R φ (Δ₀ - φ) (fun nF nN => decoderMiss need tries nN (R - nF)) + f_good →
        P_fail ≤ multExp R φ_LB (Δ₀ - φ_LB) (fun nF nN => decoderMiss need tries nN (R - nF)) + f_good) ∧
    (∀ (R need tries : ℕ) (φ_LB φ Δ₀ : ℝ) (D : ℕ → ℕ), 0 ≤ φ_LB → φ_LB ≤ φ → φ ≤ Δ₀ → Δ₀ ≤ 1 →
        (∀ k, k ≤ R → D k ≤ Nat.choose (R - k) need) →
        multExp R φ (Δ₀ - φ) (fun nF nN => missProb (Nat.choose (R - nF) need) (D (nF + nN)) (min tries (Nat.choose (R - nF) need))) ≤
        multExp R φ_LB (Δ₀ - φ_LB) (fun nF nN => missProb (Nat.choose (R - nF) need) (D (nF + nN)) (min tries (Nat.choose (R - nF) need)))) :=
  flagged_run_decoder_certification_proof

/-- **Theorem 7.** Exact Weierstrass affine exception propagation (original; closes Caveat #3 of `windowed-shor-ecc-lean`). -/
theorem exact_weierstrass_affine_exception_propagation :
    (∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {r : ℕ}, Fintype.card G = r → Nat.Prime r → 2 < r →
        ∀ (S T : G), T ≠ 0 → ∀ c : (ZMod r)ˣ, let B : G := (c : ZMod r).val • T
          B ≠ 0 ∧ (univ.filter (fun R0 : G => let A := R0 + (c : ZMod r).val • S; A = 0 ∨ A = B ∨ A = -B)).card = 3 ∧
          ((univ.filter (fun R0 : G => let A := R0 + (c : ZMod r).val • S; A = 0 ∨ A = B ∨ A = -B)).card : ℝ) / (r : ℝ) = 3 / (r : ℝ)) ∧
    (∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {r L : ℕ}, Fintype.card G = r → Nat.Prime r → 2 < r →
        ∀ (S T : Fin L → G), (∀ w, T w ≠ 0) → ∀ c : (ZMod r)ˣ,
          ((univ.filter (fun R0 : G => ∃ w : Fin L, let A := R0 + (c : ZMod r).val • S w; let B := (c : ZMod r).val • T w
            A = 0 ∨ A = B ∨ A = -B)).card : ℝ) / (r : ℝ) ≤ 3 * (L : ℝ) / (r : ℝ)) ∧
    (∀ {X : Type} [Fintype X] [DecidableEq X] (ψ : X → ℂ), ∑ x, ‖ψ x‖ ^ 2 = 1 → ∀ (E : Finset X),
        (let p := ∑ x ∈ E, ‖ψ x‖ ^ 2
         (p < 1 → pureTraceDist ψ (fun x => if x ∈ E then 0 else ((1 / Real.sqrt (1 - p) : ℝ) : ℂ) * ψ x) = Real.sqrt p) ∧
         (∀ φ : X → ℂ, (∀ x, x ∉ E → φ x = ψ x) → ∑ x ∈ E, starRingEnd ℂ (ψ x) * φ x = 0 → pureTraceDist ψ φ ≤ Real.sqrt (2 * p)) ∧
         (∀ φ : X → ℂ, ∑ x, ‖φ x‖ ^ 2 = 1 → (∀ x, x ∉ E → φ x = ψ x) → pureTraceDist ψ φ ≤ 2 * Real.sqrt p))) ∧
    (∀ L : ℕ, L ≤ 32 → Real.sqrt (3 * (L : ℝ) / (secp256k1_r : ℝ)) < (2 : ℝ) ^ (-122 : ℤ) ∧
        2 * Real.sqrt (3 * (L : ℝ) / (secp256k1_r : ℝ)) < (2 : ℝ) ^ (-122 : ℤ)) :=
  exact_weierstrass_affine_exception_propagation_proof

/-- **Theorem 8.** Unconditional BDD/CVP unique recovery (original; closes Caveat #2 for exact CVP / enumeration). -/
theorem unconditional_bdd_cvp_unique_recovery :
    (∀ (r : ℕ) (hr : Nat.Prime r) (n E : ℕ), 4 * E < r → haveI : NeZero r := ⟨hr.ne_zero⟩
        ((univ.filter (fun z : Fin n → ZMod r => ∃ d d' : ZMod r, ∃ θ : Fin n → ZMod r, d' ≠ d ∧
            (∀ i, distMod r (z i * d) (θ i) ≤ E) ∧ (∀ i, distMod r (z i * d') (θ i) ≤ E))).card : ℝ) / ((r : ℝ) ^ n) ≤
          ((r - 1 : ℕ) : ℝ) * (((4 * E + 1 : ℕ) : ℝ) / (r : ℝ)) ^ n) ∧
    (∀ E : ℕ, E ≤ secp256k1_r / 2 ^ 17 → 4 * E < secp256k1_r ∧
        ((secp256k1_r - 1 : ℕ) : ℝ) * (((4 * E + 1 : ℕ) : ℝ) / (secp256k1_r : ℝ)) ^ 19 ≤ (2 : ℝ) ^ (-20 : ℤ)) ∧
    (∀ E : ℕ, E ≤ secp256k1_r / 2 ^ 16 → 4 * E < secp256k1_r ∧
        ((secp256k1_r - 1 : ℕ) : ℝ) * (((4 * E + 1 : ℕ) : ℝ) / (secp256k1_r : ℝ)) ^ 20 ≤ (2 : ℝ) ^ (-20 : ℤ)) ∧
    (∀ E : ℕ, E ≤ secp256k1_r / 2 ^ 12 → 4 * E < secp256k1_r ∧
        ((secp256k1_r - 1 : ℕ) : ℝ) * (((4 * E + 1 : ℕ) : ℝ) / (secp256k1_r : ℝ)) ^ 28 ≤ (2 : ℝ) ^ (-20 : ℤ)) ∧
    (∀ E : ℕ, E ≤ secp256k1_r / 2 ^ 11 → 4 * E < secp256k1_r ∧
        ((secp256k1_r - 1 : ℕ) : ℝ) * (((4 * E + 1 : ℕ) : ℝ) / (secp256k1_r : ℝ)) ^ 34 ≤ (2 : ℝ) ^ (-20 : ℤ)) :=
  unconditional_bdd_cvp_unique_recovery_proof

open Classical in
/-- **Theorem 9.** Unconditional polynomial-time LLL + Babai recovery (original; closes Caveat #2 for polytime LLL+Babai). -/
theorem unconditional_lll_babai_polytime_recovery :
    (∀ {m : ℕ} (b : Fin m → EuclideanSpace ℝ (Fin m)), (∀ j : Fin m, gsVec b j.val ≠ 0) →
        ∀ (a : Fin m → ℤ) (e : EuclideanSpace ℝ (Fin m)),
          ((∀ j : Fin m, |inner ℝ e (gsVec b j.val)| < (1 / 2) * ‖gsVec b j.val‖ ^ 2) →
            babaiNearestPlane b ((∑ j : Fin m, (a j : ℝ) • b j) + e) = ∑ j : Fin m, (a j : ℝ) • b j) ∧
          ((∀ j : Fin m, ‖e‖ < (1 / 2) * ‖gsVec b j.val‖) →
            babaiNearestPlane b ((∑ j : Fin m, (a j : ℝ) • b j) + e) = ∑ j : Fin m, (a j : ℝ) • b j)) ∧
    (∀ {m : ℕ} (b : Fin m → EuclideanSpace ℝ (Fin m)), (∀ j : Fin m, gsVec b j.val ≠ 0) →
        ∀ {δ : ℝ}, 1 / 4 < δ → δ < 1 → (∀ j : ℕ, j + 1 < m → |gsCoeff b (j + 1) j| ≤ 1 / 2) →
        (∀ j : ℕ, j + 1 < m → δ * ‖gsVec b j‖ ^ 2 ≤ ‖gsVec b (j + 1) + gsCoeff b (j + 1) j • gsVec b j‖ ^ 2) →
        let α : ℝ := (δ - 1 / 4)⁻¹
        (∀ j : ℕ, j < m → α ^ (-(j : ℝ)) * ‖gsVec b 0‖ ^ 2 ≤ ‖gsVec b j‖ ^ 2) ∧
        (∀ lam1 : ℝ, 0 ≤ lam1 → (∀ a : Fin m → ℤ, (∑ i : Fin m, (a i : ℝ) • b i) ≠ 0 → lam1 ≤ ‖∑ i : Fin m, (a i : ℝ) • b i‖) →
          ∀ j : Fin m, α ^ (-((m - 1 : ℕ) : ℝ) / 2) * lam1 ≤ ‖gsVec b j.val‖)) ∧
    (∀ (r : ℕ) (hr : Nat.Prime r) (n : ℕ) (W T : ℝ), 0 < W → 0 < T → T < (r : ℝ) → T < (r : ℝ) * W →
        haveI : NeZero r := ⟨hr.ne_zero⟩
        ((univ.filter (fun z : Fin n → ZMod r => ∃ (k : Fin n → ℤ) (a : ℤ), (k ≠ 0 ∨ a ≠ 0) ∧
            (∑ i : Fin n, ((k i * (r : ℤ) + a * ((z i).val : ℤ) : ℤ) : ℝ) ^ 2) + ((a : ℝ) * W) ^ 2 < T ^ 2)).card : ℝ) / ((r : ℝ) ^ n) ≤
          2 * (Nat.floor (T / W) : ℝ) * ((2 * (Nat.floor T : ℝ) + 1) / (r : ℝ)) ^ n) ∧
    (∀ (r : ℕ) (hr : Nat.Prime r) (n : ℕ) (T : ℝ), 0 < T → T < (r : ℝ) → haveI : NeZero r := ⟨hr.ne_zero⟩
        ((univ.filter (fun z : Fin n → ZMod r => z = 0 ∨ ∃ (v : Fin n → ℤ), v ≠ 0 ∧ (∃ a : ZMod r, ∀ i, (v i : ZMod r) = a * z i) ∧
            (∑ i : Fin n, ((v i : ℝ)) ^ 2) < T ^ 2)).card : ℝ) / ((r : ℝ) ^ n) ≤
          1 / (r : ℝ) ^ n + ((r - 1 : ℕ) : ℝ) * ((2 * (Nat.floor T : ℝ) + 1) / (r : ℝ)) ^ n) ∧
    (let α : ℝ := ((39 / 40 : ℝ) - 1 / 4)⁻¹; let T : ℝ := 2 * α ^ (12 : ℕ) * 5 * ((secp256k1_r : ℝ) / (2 : ℝ) ^ (22 : ℕ)) + 1
     T < (secp256k1_r : ℝ) ∧ 1 / (secp256k1_r : ℝ) ^ (25 : ℕ) +
       ((secp256k1_r - 1 : ℕ) : ℝ) * ((2 * (Nat.floor T : ℝ) + 1) / (secp256k1_r : ℝ)) ^ (25 : ℕ) ≤ (2 : ℝ) ^ (-20 : ℤ)) ∧
    (let α : ℝ := ((3 / 4 : ℝ) - 1 / 4)⁻¹; let T : ℝ := 2 * α ^ (12 : ℕ) * 5 * ((secp256k1_r : ℝ) / (2 : ℝ) ^ (29 : ℕ)) + 1
     T < (secp256k1_r : ℝ) ∧ 1 / (secp256k1_r : ℝ) ^ (25 : ℕ) +
       ((secp256k1_r - 1 : ℕ) : ℝ) * ((2 * (Nat.floor T : ℝ) + 1) / (secp256k1_r : ℝ)) ^ (25 : ℕ) ≤ (2 : ℝ) ^ (-20 : ℤ)) :=
  unconditional_lll_babai_polytime_recovery_proof

end ShorECDLPLimits
