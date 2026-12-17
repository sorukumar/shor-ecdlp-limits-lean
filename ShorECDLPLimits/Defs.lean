/-
Copyright 2026 Saurabh Kumar.
Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Core Definitions (shared with `Challenge.lean`)

Exact mirror of all definitions used in the nine theorem statements of `Challenge.lean`.
Every definition here is textually identical to the copy inside `Challenge.lean`, so the two
modules elaborate the theorem signatures to definitionally identical terms.
-/

@[expose] public section

namespace ShorECDLPLimits

open scoped BigOperators
open Finset

/-- Order of the `secp256k1` elliptic curve group. -/
def secp256k1_r : ℕ := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

/-! ## Theorem 1 — collision multiplicity / Holevo master -/

def nClass {N : ℕ} {α : Type*} [DecidableEq α] (g : Fin N → α) (k : Fin N) : ℕ :=
  (univ.filter (fun l => g l = g k)).card

noncomputable def xVal {N : ℕ} {α : Type*} [DecidableEq α] (π : Fin N → ℝ) (g : Fin N → α) : ℝ :=
  ∑ k, π k * ((nClass g k : ℝ) - 1)

noncomputable def fibreW {N : ℕ} {α : Type*} [DecidableEq α] (π : Fin N → ℝ) (g : Fin N → α)
    (k : Fin N) : ℝ := ∑ l ∈ univ.filter (fun l => g l = g k), π l

noncomputable def relEnt {N : ℕ} {α : Type*} [DecidableEq α] (π : Fin N → ℝ) (g : Fin N → α) : ℝ :=
  ∑ k, π k * Real.log (fibreW π g k / π k)

def colCount {N : ℕ} {D α : Type*} [Fintype D] [DecidableEq α] (f : D → Fin N → α) (k l : Fin N) : ℕ :=
  (univ.filter (fun d => f d k = f d l)).card

noncomputable def fibreMat {N : ℕ} {α : Type*} [DecidableEq α] (π : Fin N → ℝ) (g : Fin N → α) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => if g i = g j then Real.sqrt (π i * π j) else 0

noncomputable def refDiagMat {N : ℕ} (π : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal π

/-! ## Theorem 2 — Fano frontier & convex budget -/

noncomputable def binEntropy (p : ℝ) : ℝ :=
  -(p * Real.logb 2 p + (1 - p) * Real.logb 2 (1 - p))

noncomputable def infoBits (r v y : ℝ) : ℝ :=
  Real.logb 2 (1 + ((2 : ℝ) ^ (16 + 16 * y / v) - 1) / r)

/-! ## Theorem 3 — sharpened adaptive multi-run bound -/

noncomputable def qVal {N : ℕ} {α : Type*} [DecidableEq α] (π : Fin N → ℝ) (g : Fin N → α) : ℝ :=
  ∑ p ∈ univ.filter (fun p : Fin N × Fin N => p.1 < p.2),
    (if g p.1 = g p.2 then Real.sqrt (π p.1 * π p.2) else 0)

noncomputable def pairSum {N : ℕ} (π : Fin N → ℝ) : ℝ :=
  ∑ p ∈ univ.filter (fun p : Fin N × Fin N => p.1 < p.2), Real.sqrt (π p.1 * π p.2)

noncomputable def Lval {N : ℕ} (π : Fin N → ℝ) : ℝ := (∑ k, Real.sqrt (π k)) ^ 2

/-! ## Theorem 4 — Eisenstein unit-orbit & mixed-radix tables -/

def eisenMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eisenUnit : Fin 6 → ℤ × ℤ
  | ⟨0, _⟩ => (1, 0) | ⟨1, _⟩ => (1, 1) | ⟨2, _⟩ => (0, 1)
  | ⟨3, _⟩ => (-1, 0) | ⟨4, _⟩ => (-1, -1) | ⟨5, _⟩ => (0, -1)

def eisenActMod (W : ℕ) (u : Fin 6) (x : ZMod (2 ^ W) × ZMod (2 ^ W)) :
    ZMod (2 ^ W) × ZMod (2 ^ W) :=
  let e := eisenUnit u
  ((e.1 : ZMod (2 ^ W)) * x.1 - (e.2 : ZMod (2 ^ W)) * x.2,
   (e.1 : ZMod (2 ^ W)) * x.2 + (e.2 : ZMod (2 ^ W)) * x.1 - (e.2 : ZMod (2 ^ W)) * x.2)

def eisenOrbits2 (W : ℕ) : Finset (Finset (ZMod (2 ^ W) × ZMod (2 ^ W))) :=
  univ.image (fun x => univ.image (fun u => eisenActMod W u x))

def eisenActMixed (W : ℕ) (ω7 : ZMod 7) (u : Fin 6)
    (x : ZMod 7 × (ZMod (2 ^ W) × ZMod (2 ^ W))) :
    ZMod 7 × (ZMod (2 ^ W) × ZMod (2 ^ W)) :=
  let e := eisenUnit u
  (((e.1 : ZMod 7) + (e.2 : ZMod 7) * ω7) * x.1, eisenActMod W u x.2)

def eisenOrbitsMixed (W : ℕ) (ω7 : ZMod 7) :
    Finset (Finset (ZMod 7 × (ZMod (2 ^ W) × ZMod (2 ^ W)))) :=
  univ.image (fun x => univ.image (fun u => eisenActMixed W ω7 u x))

/-! ## Theorem 5 — coherent outcome lower bound & coupling -/

def corrTerm (nDO nP : ℕ) : ℝ :=
  if 2 ≤ nDO + nP then
    (nDO : ℝ) + 2 * (nP : ℝ) - 1 + (if nDO = 0 then (-1 : ℝ) ^ nP else 0)
  else 0

def recTerm (nDO : ℕ) (good : Bool) (γ : ℂ) : ℂ :=
  if 1 ≤ nDO ∧ good then γ else 0

noncomputable def charHat (r : ℕ) [NeZero r] (A : ZMod r → ℂ) (u : ZMod r) : ℂ :=
  ((1 / Real.sqrt (r : ℝ) : ℝ) : ℂ) *
    ∑ P : ZMod r, Complex.exp (2 * Real.pi * Complex.I * ((u.val * P.val : ℕ) : ℂ) / (r : ℂ)) * A P

/-! ## Theorem 6 — flagged-run decoder certification -/

noncomputable def missProb (M A T : ℕ) : ℝ :=
  (Nat.choose (M - A) T : ℝ) / (Nat.choose M T : ℝ)

noncomputable def decoderMiss (need tries b R' : ℕ) : ℝ :=
  missProb (Nat.choose R' need) (Nat.choose (R' - b) need) (min tries (Nat.choose R' need))

noncomputable def multProb (R nF nN : ℕ) (pF pN : ℝ) : ℝ :=
  (Nat.choose R nF * Nat.choose (R - nF) nN : ℝ) *
    pF ^ nF * pN ^ nN * (1 - pF - pN) ^ (R - nF - nN)

noncomputable def multExp (R : ℕ) (pF pN : ℝ) (h : ℕ → ℕ → ℝ) : ℝ :=
  ∑ nF ∈ range (R + 1), ∑ nN ∈ range (R + 1 - nF), multProb R nF nN pF pN * h nF nN

/-! ## Theorem 7 — exact Weierstrass affine exception propagation -/

noncomputable def pureTraceDist {X : Type*} [Fintype X] (ψ φ : X → ℂ) : ℝ :=
  Real.sqrt (1 - ‖∑ x : X, starRingEnd ℂ (ψ x) * φ x‖ ^ 2)

/-! ## Theorem 8 — unconditional BDD/CVP unique recovery -/

def distMod (r : ℕ) (x y : ZMod r) : ℕ := min (x - y).val (y - x).val

/-! ## Theorem 9 — unconditional LLL + Babai polytime recovery -/

noncomputable def gsVec {m : ℕ} (b : Fin m → EuclideanSpace ℝ (Fin m)) :
    ℕ → EuclideanSpace ℝ (Fin m)
  | k =>
    if hk : k < m then
      b ⟨k, hk⟩ - ∑ j : Fin k,
        (inner ℝ (b ⟨k, hk⟩) (gsVec b j.val) / ‖gsVec b j.val‖ ^ 2) • gsVec b j.val
    else 0

noncomputable def gsCoeff {m : ℕ} (b : Fin m → EuclideanSpace ℝ (Fin m)) (k j : ℕ) : ℝ :=
  if hk : k < m then inner ℝ (b ⟨k, hk⟩) (gsVec b j) / ‖gsVec b j‖ ^ 2 else 0

noncomputable def babaiAux {m : ℕ} (b : Fin m → EuclideanSpace ℝ (Fin m)) :
    ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)
  | 0, _ => 0
  | k + 1, w =>
    if hk : k < m then
      let c : ℤ := round (inner ℝ w (gsVec b k) / ‖gsVec b k‖ ^ 2)
      (c : ℝ) • b ⟨k, hk⟩ + babaiAux b k (w - (c : ℝ) • b ⟨k, hk⟩)
    else babaiAux b k w

noncomputable def babaiNearestPlane {m : ℕ} (b : Fin m → EuclideanSpace ℝ (Fin m))
    (t : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  babaiAux b m t

end ShorECDLPLimits
