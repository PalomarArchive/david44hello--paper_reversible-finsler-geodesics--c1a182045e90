-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Rank-two differential-operator Hochschild trace and minimal cobar linear lower bounds over `𝔽₂`

This standalone formalization extends the algebraic calculation in Lemma 6.3(2)
of *Reversible Finsler Metrics Guarantee Infinitely Many Closed Geodesics on
Projective Spaces and Exotic Spheres*.

For every integer `q ≥ 2` and every `lam ∈ 𝔽₂`, consider the free associative
graded `𝔽₂`-algebra `CobarAlg = 𝔽₂⟨a, z, t⟩` with generator degrees
`|a| = 1`, `|z| = q - 1`, `|t| = q + 1`. The theorem establishes:
1. Existence, uniqueness (among `𝔽₂`-derivations with the specified generator
   values), degree-`-1` homogeneity, and `d ∘ d = 0` of the `𝔽₂`-derivation `d`
   defined on generators by `d a = 0`, `d z = 0`, and
   `d t = [a, z] + lam • a^q`.
2. Commutative-projection obstruction at `lam = 1`: every `𝔽₂`-algebra
   homomorphism `φ : CobarAlg → R` into a commutative `𝔽₂`-algebra `R`
   vanishing on `im d` satisfies `φ a ^ q = 0`; whenever `R` is reduced,
   `φ a = 0` and `φ` collapses the entire degree-`n` `{a, z}`-subspace
   `azDegSubmodule q n` into a subspace of dimension at most `1`
   (`span {(φ z) ^ (n / (q - 1))}`) in every degree `n`.
3. Noncommutative rank-two differential-operator Hochschild trace at `lam = 1`:
   the explicit `2 × 2` representation `rankTwoRep q` over `B = 𝔽₂[x², y]`
   modeling `a ↦ x`, `z ↦ y + x^q (d/dx)`, `t ↦ 0` annihilates `im d`
   identically on `CobarAlg`; its matrix trace `rankTwoTrace q` vanishes on
   `hochschildB0 d = im d ⊔ span [CobarAlg, CobarAlg]` (the subspace of
   internal boundaries and commutators, i.e., the bar-length-zero projection of
   total Hochschild boundaries), and for every odd `j ≥ 1` and `i ≥ 0` with
   `i + q` odd, `rankTwoTrace q (a^i z^j)` has exact `y`-degree `j - 1` and
   coefficient `1` at `(x²)^((i + q - 1) / 2) y^(j - 1)`.
4. Unbounded linear lower bounds in `CobarAlg ⧸ hochschildB0 d` for all `q ≥ 2`
   and both `lam ∈ 𝔽₂`: for every `m ≥ 1`, letting `N := ⌊2m / (q - 1)⌋ + 1`
   (integer division), the `⌊N / 2⌋` odd indices `1 ≤ j ≤ ⌊2m / (q - 1)⌋`
   (empty when `2m < q - 1`) give `d`-cycles `a^(2m - (q - 1) j) z^j` in
   `azDegSubmodule q (2m)` that are linearly independent over `𝔽₂` modulo
   `hochschildB0 d` (and at `lam = 0`, all `N` indices `0 ≤ j ≤ ⌊2m / (q - 1)⌋`
   are linearly independent modulo `hochschildB0 d`), growing without bound as
   `m → ∞`.

The higher-bar-length Hochschild complex, Adams' cobar quasi-isomorphism to
chains on based loops, the identification with free-loop homology, Finsler
Morse theory, and manifold geodesic conclusions remain outside this comparison.
-/

@[expose] public section

namespace CobarTrace

universe u

/-- Base polynomial ring `B = 𝔽₂[x², y]`, with `X 0` representing `x²` and
`X 1` representing `y`. -/
abbrev BasePoly := MvPolynomial (Fin 2) (ZMod 2)

/-- Free associative `𝔽₂`-algebra `𝔽₂⟨a, z, t⟩` on three generators. -/
abbrev CobarAlg := FreeAlgebra (ZMod 2) (Fin 3)

/-- Generator `a` (degree `1`). -/
def genA : CobarAlg := FreeAlgebra.ι (ZMod 2) 0

/-- Generator `z` (degree `q - 1`). -/
def genZ : CobarAlg := FreeAlgebra.ι (ZMod 2) 1

/-- Generator `t` (degree `q + 1`). -/
def genT : CobarAlg := FreeAlgebra.ι (ZMod 2) 2

/-- Characteristic-two commutator `[x, y] = x * y + y * x`. -/
def commutator2 {A : Type*} [Ring A] (x y : A) : A :=
  x * y + y * x

/-- Subspace of internal boundaries and commutators `im(d) + span([A, A])` over
`𝔽₂` (the bar-length-zero projection of total Hochschild boundaries). -/
def hochschildB0 {A : Type*} [Ring A] [Algebra (ZMod 2) A]
    (d : A →ₗ[ZMod 2] A) : Submodule (ZMod 2) A :=
  LinearMap.range d ⊔ Submodule.span (ZMod 2) { z : A | ∃ x y : A, z = commutator2 x y }

/-- Generator weight for `CobarAlg`: `|a| = 1`, `|z| = q - 1`, `|t| = q + 1`. -/
def genDeg (q : ℕ) (i : Fin 3) : ℕ :=
  ![1, q - 1, q + 1] i

/-- Total weight of a word in `Fin 3`. -/
def wordDeg (q : ℕ) (w : List (Fin 3)) : ℕ :=
  (w.map (genDeg q)).sum

/-- Evaluation of a word in `Fin 3` inside `CobarAlg`. -/
def evalWord : List (Fin 3) → CobarAlg
  | [] => 1
  | i :: ws => FreeAlgebra.ι (ZMod 2) i * evalWord ws

/-- Degree-`n` homogeneous `𝔽₂`-subspace of `CobarAlg`. -/
def degSubmodule (q n : ℕ) : Submodule (ZMod 2) CobarAlg :=
  Submodule.span (ZMod 2) { x | ∃ w : List (Fin 3), wordDeg q w = n ∧ x = evalWord w }

/-- Degree-`n` homogeneous `𝔽₂`-subspace of the `{a, z}`-subalgebra of `CobarAlg`. -/
def azDegSubmodule (q n : ℕ) : Submodule (ZMod 2) CobarAlg :=
  Submodule.span (ZMod 2)
    { x | ∃ w : List (Fin 3), (∀ i ∈ w, i ≠ 2) ∧ wordDeg q w = n ∧ x = evalWord w }

/-- `2 × 2` matrix of multiplication by `x` on the free `B`-basis `{1, x}` of `𝔽₂[x, y]`. -/
noncomputable def matA : Matrix (Fin 2) (Fin 2) BasePoly :=
  ![![0, MvPolynomial.X 0], ![1, 0]]

/-- `2 × 2` matrix of the characteristic-two differential operator `x^q (d/dx)`
on the free `B`-basis `{1, x}` for arbitrary `q : ℕ` (`x^q = (x²)^(q/2) · x`
when `q` is odd, and `x^q = (x²)^(q/2) · 1` when `q` is even). -/
noncomputable def matDq (q : ℕ) : Matrix (Fin 2) (Fin 2) BasePoly :=
  if q % 2 = 1 then
    ![![0, 0], ![0, (MvPolynomial.X 0) ^ (q / 2)]]
  else
    ![![0, (MvPolynomial.X 0) ^ (q / 2)], ![0, 0]]

/-- `2 × 2` matrix of `ϱ_q(z) = y + x^q (d/dx)` over `B = 𝔽₂[x², y]`. -/
noncomputable def matZ (q : ℕ) : Matrix (Fin 2) (Fin 2) BasePoly :=
  (MvPolynomial.X (1 : Fin 2) : BasePoly) • (1 : Matrix (Fin 2) (Fin 2) BasePoly) + matDq q

/-- Rank-two `𝔽₂`-algebra representation `ϱ_q : CobarAlg → M₂(𝔽₂[x², y])`. -/
noncomputable def rankTwoRep (q : ℕ) : CobarAlg →ₐ[ZMod 2] Matrix (Fin 2) (Fin 2) BasePoly :=
  FreeAlgebra.lift (ZMod 2) ![matA, matZ q, 0]

/-- Rank-two differential-operator Hochschild trace `tr_B ∘ ϱ_q : CobarAlg → 𝔽₂[x², y]`. -/
noncomputable def rankTwoTrace (q : ℕ) (w : CobarAlg) : BasePoly :=
  Matrix.trace (rankTwoRep q w)

/-- Minimal cobar DGA structure, commutative-projection obstruction at `lam = 1`,
rank-two differential-operator Hochschild trace at `lam = 1`, and unbounded
linear lower bounds in `CobarAlg ⧸ hochschildB0 d` for every `q ≥ 2` and every
`lam : ZMod 2`. -/
theorem rank_two_hochschild_trace_growth
    (q : ℕ) (hq : 2 ≤ q) (lam : ZMod 2) :
    ∃ d : CobarAlg →ₗ[ZMod 2] CobarAlg,
      (∀ d' : CobarAlg →ₗ[ZMod 2] CobarAlg,
        (∀ x y : CobarAlg, d' (x * y) = d' x * y + x * d' y) →
        d' genA = 0 → d' genZ = 0 →
        d' genT = commutator2 genA genZ + lam • genA ^ q → d' = d) ∧
      (∀ x y : CobarAlg, d (x * y) = d x * y + x * d y) ∧
      d genA = 0 ∧ d genZ = 0 ∧ d genT = commutator2 genA genZ + lam • genA ^ q ∧
      (∀ x : CobarAlg, d (d x) = 0) ∧
      (∀ x ∈ degSubmodule q 0, d x = 0) ∧
      (∀ n : ℕ, ∀ x ∈ degSubmodule q (n + 1), d x ∈ degSubmodule q n) ∧
      (lam = 1 →
        ∀ (R : Type u) [CommRing R] [Algebra (ZMod 2) R] (φ : CobarAlg →ₐ[ZMod 2] R),
          (∀ x : CobarAlg, φ (d x) = 0) →
          φ genA ^ q = 0 ∧
          (IsReduced R →
            φ genA = 0 ∧
            ∀ n : ℕ, ∀ x ∈ azDegSubmodule q n,
              φ x ∈ Submodule.span (ZMod 2) {(φ genZ) ^ (n / (q - 1))})) ∧
      (lam = 1 →
        (∀ x : CobarAlg, rankTwoRep q (d x) = 0) ∧
        (∀ z ∈ hochschildB0 d, rankTwoTrace q z = 0) ∧
        (∀ i j : ℕ, j % 2 = 1 → (i + q) % 2 = 1 →
          let P := rankTwoTrace q (genA ^ i * genZ ^ j)
          P.coeff
            (Finsupp.single (0 : Fin 2) ((i + q - 1) / 2) +
             Finsupp.single (1 : Fin 2) (j - 1)) = 1 ∧
          (∀ e : Fin 2 →₀ ℕ, j ≤ e 1 → P.coeff e = 0) ∧
          MvPolynomial.degreeOf (1 : Fin 2) P = j - 1)) ∧
      (∀ m : ℕ, 1 ≤ m →
        let S := (Finset.range (2 * m / (q - 1) + 1)).filter (fun j => j % 2 = 1)
        S.card = (2 * m / (q - 1) + 1) / 2 ∧
        (∀ j ∈ S,
          genA ^ (2 * m - (q - 1) * j) * genZ ^ j ∈ azDegSubmodule q (2 * m) ∧
          d (genA ^ (2 * m - (q - 1) * j) * genZ ^ j) = 0) ∧
        LinearIndependent (ZMod 2) (fun j : S =>
          (Submodule.Quotient.mk (genA ^ (2 * m - (q - 1) * j.1) * genZ ^ j.1) :
            CobarAlg ⧸ hochschildB0 d))) ∧
      (lam = 0 → ∀ m : ℕ, 1 ≤ m →
        let N := 2 * m / (q - 1) + 1
        (∀ j : Fin N,
          genA ^ (2 * m - (q - 1) * j.1) * genZ ^ j.1 ∈ azDegSubmodule q (2 * m) ∧
          d (genA ^ (2 * m - (q - 1) * j.1) * genZ ^ j.1) = 0) ∧
        LinearIndependent (ZMod 2) (fun j : Fin N =>
          (Submodule.Quotient.mk (genA ^ (2 * m - (q - 1) * j.1) * genZ ^ j.1) :
            CobarAlg ⧸ hochschildB0 d))) ∧
      (∀ K : ℕ, ∃ m : ℕ, 1 ≤ m ∧ K ≤ (2 * m / (q - 1) + 1) / 2) := by
  sorry

end CobarTrace
