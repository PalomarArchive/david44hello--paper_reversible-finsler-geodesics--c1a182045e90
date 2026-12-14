-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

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

end CobarTrace
end

namespace CobarTrace

universe u

section Helpers

private lemma add_self_zmod2 {R : Type*} [AddCommGroup R] [Module (ZMod 2) R] (x : R) :
    x + x = 0 := by
  calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = ((1 : ZMod 2) + 1) • x := (add_smul 1 1 x).symm
    _ = (0 : ZMod 2) • x := by rw [show (1 : ZMod 2) + 1 = 0 by decide]
    _ = 0 := zero_smul _ _

private lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma odd_natCast_basePoly (j : ℕ) (hj : j % 2 = 1) : (j : BasePoly) = 1 := by
  have h1 : (j : ZMod 2) = 1 := by
    rw [← ZMod.natCast_mod, hj]; simp
  calc (j : BasePoly) = MvPolynomial.C (j : ZMod 2) := by simp
    _ = MvPolynomial.C 1 := by rw [h1]
    _ = 1 := map_one _

/-! ### Part 1: Dual-numbers construction of the graded DGA derivation `d` -/

private structure DualAlg (A : Type*) where
  val : A
  der : A

@[ext]
private lemma DualAlg.ext {A : Type*} {x y : DualAlg A} (h1 : x.val = y.val)
    (h2 : x.der = y.der) : x = y := by
  cases x; cases y; simp only at h1 h2; subst h1; subst h2; rfl

private instance {A : Type*} [Ring A] : Zero (DualAlg A) := ⟨⟨0, 0⟩⟩
private instance {A : Type*} [Ring A] : One (DualAlg A) := ⟨⟨1, 0⟩⟩
private instance {A : Type*} [Ring A] : Add (DualAlg A) := ⟨fun x y => ⟨x.val + y.val, x.der + y.der⟩⟩
private instance {A : Type*} [Ring A] : Neg (DualAlg A) := ⟨fun x => ⟨-x.val, -x.der⟩⟩
private instance {A : Type*} [Ring A] : Sub (DualAlg A) := ⟨fun x y => ⟨x.val - y.val, x.der - y.der⟩⟩
private instance {A : Type*} [Ring A] : Mul (DualAlg A) :=
  ⟨fun x y => ⟨x.val * y.val, x.der * y.val + x.val * y.der⟩⟩
private instance {A : Type*} [Ring A] [Algebra (ZMod 2) A] : SMul (ZMod 2) (DualAlg A) :=
  ⟨fun c x => ⟨c • x.val, c • x.der⟩⟩

private instance {A : Type*} [Ring A] : Ring (DualAlg A) where
  add_assoc a b c := by apply DualAlg.ext <;> exact add_assoc _ _ _
  zero_add a := by apply DualAlg.ext <;> exact zero_add _
  add_zero a := by apply DualAlg.ext <;> exact add_zero _
  add_comm a b := by apply DualAlg.ext <;> exact add_comm _ _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply DualAlg.ext <;> exact neg_add_cancel _
  sub_eq_add_neg a b := by apply DualAlg.ext <;> exact sub_eq_add_neg _ _
  left_distrib a b c := by
    apply DualAlg.ext
    · exact left_distrib a.val b.val c.val
    · change a.der * (b.val + c.val) + a.val * (b.der + c.der) =
        (a.der * b.val + a.val * b.der) + (a.der * c.val + a.val * c.der)
      rw [left_distrib, left_distrib]
      abel
  right_distrib a b c := by
    apply DualAlg.ext
    · exact right_distrib a.val b.val c.val
    · change (a.der + b.der) * c.val + (a.val + b.val) * c.der =
        (a.der * c.val + a.val * c.der) + (b.der * c.val + b.val * c.der)
      rw [right_distrib, right_distrib]
      abel
  zero_mul a := by
    apply DualAlg.ext
    · exact zero_mul a.val
    · change 0 * a.val + 0 * a.der = 0
      simp
  mul_zero a := by
    apply DualAlg.ext
    · exact mul_zero a.val
    · change a.der * 0 + a.val * 0 = 0
      simp
  mul_assoc a b c := by
    apply DualAlg.ext
    · exact mul_assoc a.val b.val c.val
    · change (a.der * b.val + a.val * b.der) * c.val + (a.val * b.val) * c.der =
        a.der * (b.val * c.val) + a.val * (b.der * c.val + b.val * c.der)
      rw [right_distrib, left_distrib, mul_assoc, mul_assoc, mul_assoc, add_assoc]
  one_mul a := by
    apply DualAlg.ext
    · exact one_mul a.val
    · change 0 * a.val + 1 * a.der = a.der
      simp
  mul_one a := by
    apply DualAlg.ext
    · exact mul_one a.val
    · change a.der * 1 + a.val * 0 = a.der
      simp

private instance {A : Type*} [Ring A] [Algebra (ZMod 2) A] : Algebra (ZMod 2) (DualAlg A) where
  algebraMap :=
    { toFun := fun c => ⟨algebraMap (ZMod 2) A c, 0⟩
      map_one' := by apply DualAlg.ext; exact map_one _; rfl
      map_mul' := fun c1 c2 => by
        apply DualAlg.ext
        · change algebraMap (ZMod 2) A (c1 * c2) =
            algebraMap (ZMod 2) A c1 * algebraMap (ZMod 2) A c2
          exact map_mul _ _ _
        · change (0 : A) = 0 * _ + _ * 0
          simp
      map_zero' := by apply DualAlg.ext; exact map_zero _; rfl
      map_add' := fun c1 c2 => by
        apply DualAlg.ext
        · change algebraMap (ZMod 2) A (c1 + c2) =
            algebraMap (ZMod 2) A c1 + algebraMap (ZMod 2) A c2
          exact map_add _ _ _
        · change (0 : A) = 0 + 0
          simp }
  smul := (· • ·)
  commutes' := fun c x => by
    apply DualAlg.ext
    · exact Algebra.commutes c x.val
    · change 0 * x.val + algebraMap (ZMod 2) A c * x.der =
        x.der * algebraMap (ZMod 2) A c + x.val * 0
      rw [zero_mul, mul_zero, zero_add, add_zero]
      exact Algebra.commutes c x.der
  smul_def' := fun c x => by
    apply DualAlg.ext
    · exact Algebra.smul_def c x.val
    · change c • x.der = 0 * x.val + algebraMap (ZMod 2) A c * x.der
      rw [zero_mul, zero_add]
      exact Algebra.smul_def c x.der

private noncomputable def cobarLift (q : ℕ) (lam : ZMod 2) :
    CobarAlg →ₐ[ZMod 2] DualAlg CobarAlg :=
  FreeAlgebra.lift (ZMod 2)
    ![⟨genA, 0⟩, ⟨genZ, 0⟩, ⟨genT, commutator2 genA genZ + lam • genA ^ q⟩]

private lemma cobarLift_val (q : ℕ) (lam : ZMod 2) (x : CobarAlg) :
    (cobarLift q lam x).val = x := by
  induction x using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes]
    rfl
  | grade1 i =>
    fin_cases i <;> simp [cobarLift, genA, genZ, genT]
  | mul x y ihx ihy =>
    rw [map_mul]
    change (cobarLift q lam x).val * (cobarLift q lam y).val = x * y
    rw [ihx, ihy]
  | add x y ihx ihy =>
    rw [map_add]
    change (cobarLift q lam x).val + (cobarLift q lam y).val = x + y
    rw [ihx, ihy]

private noncomputable def cobarDiff (q : ℕ) (lam : ZMod 2) : CobarAlg →ₗ[ZMod 2] CobarAlg where
  toFun := fun x => (cobarLift q lam x).der
  map_add' := fun x y => by rw [map_add]; rfl
  map_smul' := fun c x => by rw [map_smul]; rfl

private lemma cobarDiff_leibniz (q : ℕ) (lam : ZMod 2) (x y : CobarAlg) :
    cobarDiff q lam (x * y) = cobarDiff q lam x * y + x * cobarDiff q lam y := by
  change (cobarLift q lam (x * y)).der = _
  rw [map_mul]
  change (cobarLift q lam x).der * (cobarLift q lam y).val +
    (cobarLift q lam x).val * (cobarLift q lam y).der = _
  rw [cobarLift_val, cobarLift_val]
  rfl

private lemma cobarDiff_genA (q : ℕ) (lam : ZMod 2) : cobarDiff q lam genA = 0 := by
  simp [cobarDiff, cobarLift, genA]

private lemma cobarDiff_genZ (q : ℕ) (lam : ZMod 2) : cobarDiff q lam genZ = 0 := by
  simp [cobarDiff, cobarLift, genZ]

private lemma cobarDiff_genT (q : ℕ) (lam : ZMod 2) :
    cobarDiff q lam genT = commutator2 genA genZ + lam • genA ^ q := by
  simp [cobarDiff, cobarLift, genT]

private lemma deriv_one_zero (d : CobarAlg →ₗ[ZMod 2] CobarAlg)
    (hleib : ∀ x y, d (x * y) = d x * y + x * d y) : d 1 = 0 := by
  have h := hleib 1 1
  rw [mul_one, mul_one, one_mul] at h
  have : d 1 + d 1 = d 1 + 0 := by rw [← h, add_zero]
  exact add_left_cancel this

private lemma deriv_pow_zero (d : CobarAlg →ₗ[ZMod 2] CobarAlg)
    (hleib : ∀ x y, d (x * y) = d x * y + x * d y)
    {x : CobarAlg} (hx : d x = 0) : ∀ k : ℕ, d (x ^ k) = 0 := by
  intro k
  induction k with
  | zero => simpa using deriv_one_zero d hleib
  | succ k ih => rw [pow_succ, hleib, ih, hx, zero_mul, mul_zero, add_zero]

private lemma cobarDiff_unique (q : ℕ) (lam : ZMod 2)
    (d' : CobarAlg →ₗ[ZMod 2] CobarAlg)
    (hleib : ∀ x y, d' (x * y) = d' x * y + x * d' y)
    (hA : d' genA = 0) (hZ : d' genZ = 0)
    (hT : d' genT = commutator2 genA genZ + lam • genA ^ q) :
    d' = cobarDiff q lam := by
  apply LinearMap.ext
  intro x
  induction x using FreeAlgebra.induction with
  | grade0 c =>
    have h1 : algebraMap (ZMod 2) CobarAlg c = c • (1 : CobarAlg) := by
      rw [Algebra.smul_def, mul_one]
    rw [h1, map_smul, map_smul, deriv_one_zero d' hleib,
      deriv_one_zero (cobarDiff q lam) (cobarDiff_leibniz q lam), smul_zero]
  | grade1 i =>
    fin_cases i
    · change d' genA = cobarDiff q lam genA; rw [hA, cobarDiff_genA]
    · change d' genZ = cobarDiff q lam genZ; rw [hZ, cobarDiff_genZ]
    · change d' genT = cobarDiff q lam genT; rw [hT, cobarDiff_genT]
  | mul x y ihx ihy =>
    rw [hleib, cobarDiff_leibniz, ihx, ihy]
  | add x y ihx ihy =>
    rw [map_add, map_add, ihx, ihy]

private lemma cobarDiff_comp_self (q : ℕ) (lam : ZMod 2) (x : CobarAlg) :
    cobarDiff q lam (cobarDiff q lam x) = 0 := by
  have hleib := cobarDiff_leibniz q lam
  induction x using FreeAlgebra.induction with
  | grade0 c =>
    have h1 : algebraMap (ZMod 2) CobarAlg c = c • (1 : CobarAlg) := by
      rw [Algebra.smul_def, mul_one]
    rw [h1, map_smul, deriv_one_zero _ hleib, smul_zero, map_zero]
  | grade1 i =>
    fin_cases i
    · change cobarDiff q lam (cobarDiff q lam genA) = 0
      rw [cobarDiff_genA, map_zero]
    · change cobarDiff q lam (cobarDiff q lam genZ) = 0
      rw [cobarDiff_genZ, map_zero]
    · change cobarDiff q lam (cobarDiff q lam genT) = 0
      rw [cobarDiff_genT, map_add, map_smul]
      have hcomm : cobarDiff q lam (commutator2 genA genZ) = 0 := by
        unfold commutator2
        rw [map_add, hleib, hleib, cobarDiff_genA, cobarDiff_genZ]
        simp
      rw [hcomm, deriv_pow_zero _ hleib (cobarDiff_genA q lam), smul_zero, add_zero]
  | mul x y ihx ihy =>
    rw [hleib, map_add, hleib, hleib, ihx, ihy]
    have hmid : cobarDiff q lam x * cobarDiff q lam y + cobarDiff q lam x * cobarDiff q lam y = 0 :=
      add_self_zmod2 _
    calc 0 * y + cobarDiff q lam x * cobarDiff q lam y +
          (cobarDiff q lam x * cobarDiff q lam y + x * 0)
        = (cobarDiff q lam x * cobarDiff q lam y + cobarDiff q lam x * cobarDiff q lam y) := by
          simp
      _ = 0 := hmid
  | add x y ihx ihy =>
    rw [map_add, map_add, ihx, ihy, add_zero]

/-! ### Part 1b: Grading compatibility -/

private lemma wordDeg_append (q : ℕ) (w1 w2 : List (Fin 3)) :
    wordDeg q (w1 ++ w2) = wordDeg q w1 + wordDeg q w2 := by
  simp [wordDeg, List.map_append, List.sum_append]

private lemma evalWord_append (w1 w2 : List (Fin 3)) :
    evalWord (w1 ++ w2) = evalWord w1 * evalWord w2 := by
  induction w1 with
  | nil => simp [evalWord]
  | cons i ws ih => simp [evalWord, ih, mul_assoc]

private lemma evalWord_replicate (i : Fin 3) (k : ℕ) :
    evalWord (List.replicate k i) = (FreeAlgebra.ι (ZMod 2) i) ^ k := by
  induction k with
  | zero => simp [evalWord]
  | succ k ih =>
    rw [List.replicate_succ, evalWord, ih, pow_succ']

private lemma wordDeg_replicate (q : ℕ) (i : Fin 3) (k : ℕ) :
    wordDeg q (List.replicate k i) = k * genDeg q i := by
  simp [wordDeg, List.map_replicate, List.sum_replicate]

private lemma genDeg_pos (q : ℕ) (hq : 2 ≤ q) (i : Fin 3) : 1 ≤ genDeg q i := by
  fin_cases i <;> (simp [genDeg]; try omega)

private lemma degSubmodule_mul (q : ℕ) {n1 n2 : ℕ} {x y : CobarAlg}
    (hx : x ∈ degSubmodule q n1) (hy : y ∈ degSubmodule q n2) :
    x * y ∈ degSubmodule q (n1 + n2) := by
  induction hx using Submodule.span_induction with
  | mem x hx_mem =>
    rcases hx_mem with ⟨w1, hw1, rfl⟩
    induction hy using Submodule.span_induction with
    | mem y hy_mem =>
      rcases hy_mem with ⟨w2, hw2, rfl⟩
      rw [← evalWord_append]
      exact Submodule.subset_span ⟨w1 ++ w2, by rw [wordDeg_append, hw1, hw2], rfl⟩
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y1 y2 _ _ ihy1 ihy2 => rw [mul_add]; exact Submodule.add_mem _ ihy1 ihy2
    | smul c y _ ihy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ihy
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x1 x2 _ _ ihx1 ihx2 => rw [add_mul]; exact Submodule.add_mem _ ihx1 ihx2
  | smul c x _ ihx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ihx

private lemma pow_mem_azDegSubmodule (q : ℕ) (i j : ℕ) :
    genA ^ i * genZ ^ j ∈ azDegSubmodule q (i + (q - 1) * j) := by
  let w : List (Fin 3) := List.replicate i 0 ++ List.replicate j 1
  refine Submodule.subset_span ⟨w, ?_, ?_, ?_⟩
  · intro x hx
    rw [List.mem_append] at hx
    rcases hx with h0 | h1
    · rw [List.eq_of_mem_replicate h0]; decide
    · rw [List.eq_of_mem_replicate h1]; decide
  · dsimp only [w]
    rw [wordDeg_append, wordDeg_replicate, wordDeg_replicate]
    simp [genDeg, mul_comm]
  · dsimp only [w]
    rw [evalWord_append, evalWord_replicate, evalWord_replicate]
    rfl

private lemma cobarDiff_deg0 (q : ℕ) (hq : 2 ≤ q) (lam : ZMod 2)
    {x : CobarAlg} (hx : x ∈ degSubmodule q 0) :
    cobarDiff q lam x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx_mem =>
    rcases hx_mem with ⟨w, hw, rfl⟩
    cases w with
    | nil => exact deriv_one_zero _ (cobarDiff_leibniz q lam)
    | cons i ws =>
      exfalso
      have hpos := genDeg_pos q hq i
      simp only [wordDeg, List.map_cons, List.sum_cons] at hw
      omega
  | zero => exact map_zero _
  | add x1 x2 _ _ ih1 ih2 => rw [map_add, ih1, ih2, add_zero]
  | smul c x _ ih => rw [map_smul, ih, smul_zero]

private lemma cobarDiff_evalWord_mem (q : ℕ) (hq : 2 ≤ q) (lam : ZMod 2) :
    ∀ (w : List (Fin 3)) (n : ℕ), wordDeg q w = n + 1 →
      cobarDiff q lam (evalWord w) ∈ degSubmodule q n
  | [], _, h => by simp [wordDeg] at h
  | i :: ws, n, h => by
    have hdeg_sum : genDeg q i + wordDeg q ws = n + 1 := by
      simpa [wordDeg, List.map_cons, List.sum_cons] using h
    have hi_pos : 1 ≤ genDeg q i := genDeg_pos q hq i
    have hws_mem : evalWord ws ∈ degSubmodule q (wordDeg q ws) :=
      Submodule.subset_span ⟨ws, rfl, rfl⟩
    have hi_mem : FreeAlgebra.ι (ZMod 2) i ∈ degSubmodule q (genDeg q i) :=
      Submodule.subset_span ⟨[i], by simp [wordDeg], by simp [evalWord]⟩
    rw [evalWord, cobarDiff_leibniz]
    refine Submodule.add_mem _ ?_ ?_
    · -- d (ι i) * evalWord ws ∈ degSubmodule q n
      have hdi_mem : cobarDiff q lam (FreeAlgebra.ι (ZMod 2) i) ∈ degSubmodule q (genDeg q i - 1) := by
        fin_cases i
        · change cobarDiff q lam genA ∈ _
          rw [cobarDiff_genA]; exact Submodule.zero_mem _
        · change cobarDiff q lam genZ ∈ _
          rw [cobarDiff_genZ]; exact Submodule.zero_mem _
        · change cobarDiff q lam genT ∈ degSubmodule q (q + 1 - 1)
          rw [cobarDiff_genT]
          have hq1 : q + 1 - 1 = q := by omega
          rw [hq1]
          have haz : genA * genZ ∈ degSubmodule q q := by
            have h1 : genA ∈ degSubmodule q 1 :=
              Submodule.subset_span ⟨[0], by simp [wordDeg, genDeg], by simp [evalWord, genA]⟩
            have h2 : genZ ∈ degSubmodule q (q - 1) :=
              Submodule.subset_span ⟨[1], by simp [wordDeg, genDeg], by simp [evalWord, genZ]⟩
            have hsum : 1 + (q - 1) = q := by omega
            simpa [hsum] using degSubmodule_mul q h1 h2
          have hza : genZ * genA ∈ degSubmodule q q := by
            have h1 : genA ∈ degSubmodule q 1 :=
              Submodule.subset_span ⟨[0], by simp [wordDeg, genDeg], by simp [evalWord, genA]⟩
            have h2 : genZ ∈ degSubmodule q (q - 1) :=
              Submodule.subset_span ⟨[1], by simp [wordDeg, genDeg], by simp [evalWord, genZ]⟩
            have hsum : (q - 1) + 1 = q := by omega
            simpa [hsum] using degSubmodule_mul q h2 h1
          have haq : genA ^ q ∈ degSubmodule q q := by
            refine Submodule.subset_span ⟨List.replicate q 0, ?_, ?_⟩
            · rw [wordDeg_replicate]; simp [genDeg]
            · rw [evalWord_replicate]; rfl
          exact Submodule.add_mem _ (Submodule.add_mem _ haz hza) (Submodule.smul_mem _ lam haq)
      have hsum : (genDeg q i - 1) + wordDeg q ws = n := by omega
      simpa [hsum] using degSubmodule_mul q hdi_mem hws_mem
    · -- ι i * d (evalWord ws) ∈ degSubmodule q n
      cases hws : wordDeg q ws with
      | zero =>
        have hdz : cobarDiff q lam (evalWord ws) = 0 :=
          cobarDiff_deg0 q hq lam (hws ▸ hws_mem)
        rw [hdz, mul_zero]; exact Submodule.zero_mem _
      | succ m =>
        have hdws : cobarDiff q lam (evalWord ws) ∈ degSubmodule q m :=
          cobarDiff_evalWord_mem q hq lam ws m hws
        have hsum : genDeg q i + m = n := by omega
        simpa [hsum] using degSubmodule_mul q hi_mem hdws

private lemma cobarDiff_deg_succ (q : ℕ) (hq : 2 ≤ q) (lam : ZMod 2) (n : ℕ)
    {x : CobarAlg} (hx : x ∈ degSubmodule q (n + 1)) :
    cobarDiff q lam x ∈ degSubmodule q n := by
  induction hx using Submodule.span_induction with
  | mem x hx_mem =>
    rcases hx_mem with ⟨w, hw, rfl⟩
    exact cobarDiff_evalWord_mem q hq lam w n hw
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x1 x2 _ _ ih1 ih2 => rw [map_add]; exact Submodule.add_mem _ ih1 ih2
  | smul c x _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih

/-! ### Part 2: Commutative-projection obstruction at `lam = 1` -/

private lemma comm_proj_obstruction (q : ℕ) (hq : 2 ≤ q)
    (R : Type u) [CommRing R] [Algebra (ZMod 2) R]
    (φ : CobarAlg →ₐ[ZMod 2] R) (hφd : ∀ x : CobarAlg, φ (cobarDiff q 1 x) = 0) :
    φ genA ^ q = 0 ∧
    (IsReduced R →
      φ genA = 0 ∧
      ∀ n : ℕ, ∀ x ∈ azDegSubmodule q n,
        φ x ∈ Submodule.span (ZMod 2) {(φ genZ) ^ (n / (q - 1))}) := by
  have hAq : φ genA ^ q = 0 := by
    have ht := hφd genT
    rw [cobarDiff_genT, one_smul, commutator2, map_add, map_add, map_mul, map_mul, map_pow,
      mul_comm (φ genZ) (φ genA), add_self_zmod2, zero_add] at ht
    exact ht
  refine ⟨hAq, fun hred => ?_⟩
  have hA0 : φ genA = 0 := by
    have hnil : IsNilpotent (φ genA) := ⟨q, hAq⟩
    exact isNilpotent_iff_eq_zero.mp hnil
  refine ⟨hA0, fun n x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem x hx_mem =>
    rcases hx_mem with ⟨w, hno2, hwdeg, rfl⟩
    by_cases hhas0 : (0 : Fin 3) ∈ w
    · have hzero : φ (evalWord w) = 0 := by
        clear hwdeg hno2
        induction w with
        | nil => simp at hhas0
        | cons i ws ih =>
          rw [evalWord, map_mul]
          rcases List.mem_cons.mp hhas0 with rfl | htail
          · change φ genA * φ (evalWord ws) = 0
            rw [hA0, zero_mul]
          · rw [ih htail, mul_zero]
      rw [hzero]
      exact Submodule.zero_mem _
    · have hall1 : ∀ i ∈ w, i = 1 := by
        intro i hi
        have hi2 : i ≠ 2 := hno2 i hi
        have hi0 : i ≠ 0 := fun h => hhas0 (h ▸ hi)
        fin_cases i
        · exact absurd rfl hi0
        · rfl
        · exact absurd rfl hi2
      have hweq : w = List.replicate w.length 1 := List.eq_replicate_iff.mpr ⟨rfl, hall1⟩
      have hlen_mul : w.length * (q - 1) = n := by
        have h1 := hwdeg
        rw [hweq, wordDeg_replicate] at h1
        simpa [genDeg] using h1
      have hlen : w.length = n / (q - 1) := by
        rw [← hlen_mul, Nat.mul_div_cancel _ (by omega)]
      have hval : φ (evalWord w) = (φ genZ) ^ (n / (q - 1)) := by
        rw [hweq, evalWord_replicate, map_pow, hlen]
        rfl
      rw [hval]
      exact Submodule.subset_span (Set.mem_singleton _)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x1 x2 _ _ ih1 ih2 => rw [map_add]; exact Submodule.add_mem _ ih1 ih2
  | smul c x _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih

/-! ### Part 3: Generalized rank-two differential-operator Hochschild trace (`q ≥ 2`, `lam = 1`) -/

private lemma matA_sq :
    matA * matA = (MvPolynomial.X (0 : Fin 2) : BasePoly) • (1 : Matrix (Fin 2) (Fin 2) BasePoly) := by
  apply Matrix.ext; intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [matA]

private lemma matA_pow_even (r : ℕ) :
    matA ^ (2 * r) =
      ((MvPolynomial.X (0 : Fin 2) : BasePoly) ^ r) • (1 : Matrix (Fin 2) (Fin 2) BasePoly) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) = 2 * r + 2 by omega, pow_add, ih, pow_two, matA_sq,
      smul_mul_assoc, mul_smul_comm, Matrix.one_mul, smul_smul, pow_succ]

private lemma matA_pow_odd (r : ℕ) :
    matA ^ (2 * r + 1) = ((MvPolynomial.X (0 : Fin 2) : BasePoly) ^ r) • matA := by
  rw [pow_succ, matA_pow_even, smul_mul_assoc, Matrix.one_mul]

private lemma matZ_apply (q : ℕ) (i j : Fin 2) :
    matZ q i j = (if i = j then (MvPolynomial.X (1 : Fin 2) : BasePoly) else 0) + matDq q i j := by
  simp [matZ, Matrix.one_apply]

private noncomputable def matZ_odd_closed (k j : ℕ) : Matrix (Fin 2) (Fin 2) BasePoly :=
  Matrix.of ![![(MvPolynomial.X (1 : Fin 2) : BasePoly) ^ j, 0],
    ![0, (MvPolynomial.X (1 : Fin 2) + (MvPolynomial.X (0 : Fin 2) : BasePoly) ^ k) ^ j]]

private lemma matZ_odd_pow (q : ℕ) (hqodd : q % 2 = 1) (j : ℕ) :
    matZ q ^ j = matZ_odd_closed (q / 2) j := by
  induction j with
  | zero =>
    apply Matrix.ext; intro i l
    fin_cases i <;> fin_cases l <;> simp [matZ_odd_closed]
  | succ j ih =>
    rw [pow_succ, ih]
    apply Matrix.ext; intro i l
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases l <;>
      simp [matZ_odd_closed, matZ_apply, matDq, hqodd, pow_succ]

private noncomputable def matZ_even_closed (k j : ℕ) : Matrix (Fin 2) (Fin 2) BasePoly :=
  Matrix.of ![![(MvPolynomial.X (1 : Fin 2) : BasePoly) ^ j,
      (j : BasePoly) * (MvPolynomial.X (1 : Fin 2) : BasePoly) ^ (j - 1) *
        (MvPolynomial.X (0 : Fin 2) : BasePoly) ^ k],
    ![0, (MvPolynomial.X (1 : Fin 2) : BasePoly) ^ j]]

private lemma matZ_even_pow (q : ℕ) (hqeven : q % 2 = 0) (j : ℕ) (hj : 1 ≤ j) :
    matZ q ^ j = matZ_even_closed (q / 2) j := by
  have hnotodd : ¬ (q % 2 = 1) := by omega
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      apply Matrix.ext; intro i l
      fin_cases i <;> fin_cases l <;> simp [matZ_even_closed, matZ_apply, matDq, hnotodd]
    | succ j' =>
      have ih' := ih (by omega)
      rw [pow_succ, ih']
      apply Matrix.ext; intro i l
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases l
      · simp [matZ_even_closed, matZ_apply, matDq, hnotodd, pow_succ]
      · simp [matZ_even_closed, matZ_apply, matDq, hnotodd,
          show (j' + 1 + 1 : ℕ) - 1 = j' + 1 by omega,
          show (j' + 1 : ℕ) - 1 = j' by omega, pow_succ]
        ring
      · simp [matZ_even_closed, matZ_apply, matDq, hnotodd]
      · simp [matZ_even_closed, matZ_apply, matDq, hnotodd, pow_succ]

private lemma rankTwoRep_rel_zero (q : ℕ) :
    rankTwoRep q (commutator2 genA genZ + genA ^ q) = 0 := by
  have hrepA : rankTwoRep q genA = matA := by simp [rankTwoRep, genA]
  have hrepZ : rankTwoRep q genZ = matZ q := by simp [rankTwoRep, genZ]
  unfold commutator2
  rw [map_add, map_add, map_mul, map_mul, map_pow, hrepA, hrepZ]
  have htwo : (2 : BasePoly) = 0 := by
    rw [show (2 : BasePoly) = 1 + 1 by ring]; exact add_self_zmod2 1
  by_cases hodd : q % 2 = 1
  · have hqeq : q = 2 * (q / 2) + 1 := by omega
    have hAq : matA ^ q = ((MvPolynomial.X (0 : Fin 2) : BasePoly) ^ (q / 2)) • matA := by
      conv_lhs => rw [hqeq]
      exact matA_pow_odd (q / 2)
    rw [hAq]
    apply Matrix.ext; intro i j
    simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;>
      simp [matA, matZ_apply, matDq, hodd] <;> ring_nf <;> simp [htwo]
  · have hqeq : q = 2 * (q / 2) := by omega
    have hAq : matA ^ q =
        ((MvPolynomial.X (0 : Fin 2) : BasePoly) ^ (q / 2)) •
          (1 : Matrix (Fin 2) (Fin 2) BasePoly) := by
      conv_lhs => rw [hqeq]
      exact matA_pow_even (q / 2)
    rw [hAq]
    apply Matrix.ext; intro i j
    simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;>
      simp [matA, matZ_apply, matDq, hodd] <;> ring_nf <;> simp [htwo]

private lemma rankTwoRep_cobarDiff_zero (q : ℕ) (x : CobarAlg) :
    rankTwoRep q (cobarDiff q 1 x) = 0 := by
  have hleib := cobarDiff_leibniz q 1
  induction x using FreeAlgebra.induction with
  | grade0 c =>
    have h1 : algebraMap (ZMod 2) CobarAlg c = c • (1 : CobarAlg) := by
      rw [Algebra.smul_def, mul_one]
    rw [h1, map_smul, deriv_one_zero _ hleib, smul_zero, map_zero]
  | grade1 i =>
    fin_cases i
    · change rankTwoRep q (cobarDiff q 1 genA) = 0
      rw [cobarDiff_genA, map_zero]
    · change rankTwoRep q (cobarDiff q 1 genZ) = 0
      rw [cobarDiff_genZ, map_zero]
    · change rankTwoRep q (cobarDiff q 1 genT) = 0
      rw [cobarDiff_genT, one_smul]
      exact rankTwoRep_rel_zero q
  | mul x y ihx ihy =>
    rw [hleib, map_add, map_mul, map_mul, ihx, ihy, zero_mul, mul_zero, add_zero]
  | add x y ihx ihy =>
    rw [map_add, map_add, ihx, ihy, add_zero]

private noncomputable def rankTwoTraceLin (q : ℕ) : CobarAlg →ₗ[ZMod 2] BasePoly where
  toFun := rankTwoTrace q
  map_add' := fun x y => by simp [rankTwoTrace, map_add]
  map_smul' := fun c x => by simp [rankTwoTrace, map_smul]

private lemma rankTwoTrace_commutator (q : ℕ) (u v : CobarAlg) :
    rankTwoTrace q (commutator2 u v) = 0 := by
  unfold rankTwoTrace commutator2
  rw [map_add, map_mul, map_mul, Matrix.trace_add, Matrix.trace_mul_comm]
  exact add_self_zmod2 _

private lemma rankTwoTrace_hochschildB0_zero (q : ℕ) {z : CobarAlg}
    (hz : z ∈ hochschildB0 (cobarDiff q 1)) :
    rankTwoTrace q z = 0 := by
  have hle : hochschildB0 (cobarDiff q 1) ≤ LinearMap.ker (rankTwoTraceLin q) := by
    unfold hochschildB0
    refine sup_le ?_ ?_
    · rintro _ ⟨a, rfl⟩
      change rankTwoTrace q (cobarDiff q 1 a) = 0
      unfold rankTwoTrace
      rw [rankTwoRep_cobarDiff_zero q a, Matrix.trace_zero]
    · rw [Submodule.span_le]
      rintro _ ⟨x, y, rfl⟩
      exact rankTwoTrace_commutator q x y
  exact hle hz

private lemma monomial_pow_eq (a b : ℕ) :
    (MvPolynomial.X (0 : Fin 2) : BasePoly) ^ a * (MvPolynomial.X (1 : Fin 2) : BasePoly) ^ b =
      MvPolynomial.monomial
        (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b) (1 : ZMod 2) := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one]

private lemma trace_odd_q_formula (q : ℕ) (hq : 2 ≤ q) (hqodd : q % 2 = 1)
    (i j : ℕ) (hj : j % 2 = 1) (hiq : (i + q) % 2 = 1) :
    let P := rankTwoTrace q (genA ^ i * genZ ^ j)
    P.coeff
      (Finsupp.single (0 : Fin 2) ((i + q - 1) / 2) +
       Finsupp.single (1 : Fin 2) (j - 1)) = 1 ∧
    (∀ e : Fin 2 →₀ ℕ, j ≤ e 1 → P.coeff e = 0) := by
  dsimp only
  set r : ℕ := i / 2
  set k : ℕ := q / 2
  have hk_pos : 1 ≤ k := by omega
  have hi_eq : i = 2 * r := by omega
  have hrk : (i + q - 1) / 2 = r + k := by omega
  have hP_eq : rankTwoTrace q (genA ^ i * genZ ^ j) =
      ∑ s ∈ Finset.range j,
        ((j.choose (s + 1) : ZMod 2)) •
          MvPolynomial.monomial
            (Finsupp.single (0 : Fin 2) (r + k * (s + 1)) +
             Finsupp.single (1 : Fin 2) (j - (s + 1))) (1 : ZMod 2) := by
    unfold rankTwoTrace
    have hrepA : rankTwoRep q genA = matA := by simp [rankTwoRep, genA]
    have hrepZ : rankTwoRep q genZ = matZ q := by simp [rankTwoRep, genZ]
    rw [map_mul, map_pow, map_pow, hrepA, hrepZ, hi_eq, matA_pow_even r,
      matZ_odd_pow q hqodd j, smul_mul_assoc, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    have htr : Matrix.trace (matZ_odd_closed k j) =
        (MvPolynomial.X 1 : BasePoly) ^ j +
          (MvPolynomial.X 1 + (MvPolynomial.X 0 : BasePoly) ^ k) ^ j := by
      simp [matZ_odd_closed, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    rw [htr]
    have hbin : (MvPolynomial.X (1 : Fin 2) + (MvPolynomial.X (0 : Fin 2) : BasePoly) ^ k) ^ j =
        ∑ s ∈ Finset.range (j + 1),
          ((MvPolynomial.X 0 : BasePoly) ^ k) ^ s * (MvPolynomial.X 1 : BasePoly) ^ (j - s) *
            (j.choose s : BasePoly) := by
      rw [add_comm, add_pow]
    rw [hbin, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    have hcancel : (MvPolynomial.X (1 : Fin 2) : BasePoly) ^ j +
        ((∑ s ∈ Finset.range j,
            ((MvPolynomial.X 0 : BasePoly) ^ k) ^ (s + 1) *
              (MvPolynomial.X 1 : BasePoly) ^ (j - (s + 1)) *
              (j.choose (s + 1) : BasePoly)) +
          (MvPolynomial.X 1 : BasePoly) ^ j) =
        ∑ s ∈ Finset.range j,
          ((MvPolynomial.X 0 : BasePoly) ^ k) ^ (s + 1) *
            (MvPolynomial.X 1 : BasePoly) ^ (j - (s + 1)) *
            (j.choose (s + 1) : BasePoly) := by
      have h0 : (MvPolynomial.X (1 : Fin 2) : BasePoly) ^ j +
          (MvPolynomial.X 1 : BasePoly) ^ j = 0 := add_self_zmod2 _
      calc _ = ((MvPolynomial.X 1 : BasePoly) ^ j + (MvPolynomial.X 1 : BasePoly) ^ j) +
            ∑ s ∈ Finset.range j,
              ((MvPolynomial.X 0 : BasePoly) ^ k) ^ (s + 1) *
                (MvPolynomial.X 1 : BasePoly) ^ (j - (s + 1)) *
                (j.choose (s + 1) : BasePoly) := by ring
        _ = _ := by rw [h0, zero_add]
    rw [hcancel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hmul : (MvPolynomial.X (0 : Fin 2) : BasePoly) ^ r *
        (((MvPolynomial.X 0 : BasePoly) ^ k) ^ (s + 1) *
          (MvPolynomial.X 1 : BasePoly) ^ (j - (s + 1)) *
          (j.choose (s + 1) : BasePoly)) =
        (j.choose (s + 1) : BasePoly) *
          ((MvPolynomial.X 0 : BasePoly) ^ (r + k * (s + 1)) *
           (MvPolynomial.X 1 : BasePoly) ^ (j - (s + 1))) := by
      rw [← pow_mul, pow_add]; ring
    rw [hmul, monomial_pow_eq, ← map_natCast MvPolynomial.C, MvPolynomial.C_mul']
  rw [hP_eq, hrk]
  refine ⟨?_, ?_⟩
  · rw [MvPolynomial.coeff_sum]
    have h0mem : 0 ∈ Finset.range j := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single 0]
    · simp only [Nat.choose_one_right, zero_add, mul_one, MvPolynomial.coeff_smul,
        MvPolynomial.coeff_monomial, ↓reduceIte, smul_eq_mul]
      rw [← ZMod.natCast_mod, hj]; simp
    · intro s hs hs0
      simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
      have hne : Finsupp.single (0 : Fin 2) (r + k * (s + 1)) +
            Finsupp.single (1 : Fin 2) (j - (s + 1)) ≠
          Finsupp.single (0 : Fin 2) (r + k) + Finsupp.single (1 : Fin 2) (j - 1) := by
        intro heq
        have h0 := congrFun (congrArg DFunLike.coe heq) (0 : Fin 2)
        have h10 : ¬ ((1 : Fin 2) = 0) := by decide
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_apply,
          h10, ↓reduceIte, add_zero] at h0
        have : k * (s + 1) = k * 1 := by omega
        have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) this
        omega
      simp only [hne, ↓reduceIte, mul_zero]
    · intro h; exact absurd h0mem h
  · intro e he
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun s hs => ?_
    simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
    have hne : Finsupp.single (0 : Fin 2) (r + k * (s + 1)) +
          Finsupp.single (1 : Fin 2) (j - (s + 1)) ≠ e := by
      intro heq
      have h1 := congrFun (congrArg DFunLike.coe heq) (1 : Fin 2)
      have h01 : ¬ ((0 : Fin 2) = 1) := by decide
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_apply,
        h01, ↓reduceIte, zero_add] at h1
      omega
    simp only [hne, ↓reduceIte, mul_zero]

private lemma trace_even_q_formula (q : ℕ) (hq : 2 ≤ q) (hqeven : q % 2 = 0)
    (i j : ℕ) (hj : j % 2 = 1) (hiq : (i + q) % 2 = 1) :
    let P := rankTwoTrace q (genA ^ i * genZ ^ j)
    P.coeff
      (Finsupp.single (0 : Fin 2) ((i + q - 1) / 2) +
       Finsupp.single (1 : Fin 2) (j - 1)) = 1 ∧
    (∀ e : Fin 2 →₀ ℕ, j ≤ e 1 → P.coeff e = 0) := by
  dsimp only
  set r : ℕ := i / 2
  set k : ℕ := q / 2
  have hi_eq : i = 2 * r + 1 := by omega
  have hrk : (i + q - 1) / 2 = r + k := by omega
  have hP_eq : rankTwoTrace q (genA ^ i * genZ ^ j) =
      MvPolynomial.monomial
        (Finsupp.single (0 : Fin 2) (r + k) + Finsupp.single (1 : Fin 2) (j - 1)) (1 : ZMod 2) := by
    unfold rankTwoTrace
    have hrepA : rankTwoRep q genA = matA := by simp [rankTwoRep, genA]
    have hrepZ : rankTwoRep q genZ = matZ q := by simp [rankTwoRep, genZ]
    rw [map_mul, map_pow, map_pow, hrepA, hrepZ, hi_eq, matA_pow_odd r,
      matZ_even_pow q hqeven j (by omega), smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
    have htr : Matrix.trace (matA * matZ_even_closed k j) =
        (MvPolynomial.X (0 : Fin 2) : BasePoly) ^ k *
          (MvPolynomial.X (1 : Fin 2) : BasePoly) ^ (j - 1) := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply]
      simp [matA, matZ_even_closed, odd_natCast_basePoly j hj]
      ring
    rw [htr, ← mul_assoc, ← pow_add, monomial_pow_eq]
  rw [hP_eq, hrk]
  refine ⟨by rw [MvPolynomial.coeff_monomial]; simp, ?_⟩
  intro e he
  rw [MvPolynomial.coeff_monomial]
  have hne : Finsupp.single (0 : Fin 2) (r + k) + Finsupp.single (1 : Fin 2) (j - 1) ≠ e := by
    intro heq
    have h1 := congrFun (congrArg DFunLike.coe heq) (1 : Fin 2)
    have h01 : ¬ ((0 : Fin 2) = 1) := by decide
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_apply,
      h01, ↓reduceIte, zero_add] at h1
    omega
  simp only [hne, ↓reduceIte]

private lemma degreeOf_eq_of_lead {P : BasePoly} {e : Fin 2 →₀ ℕ} {j : ℕ}
    (he1 : e 1 = j - 1) (hcoeff : P.coeff e = 1)
    (hvan : ∀ d : Fin 2 →₀ ℕ, j ≤ d 1 → P.coeff d = 0) :
    MvPolynomial.degreeOf (1 : Fin 2) P = j - 1 := by
  apply le_antisymm
  · rw [MvPolynomial.degreeOf_le_iff]
    intro d hd
    by_contra hgt
    have hjle : j ≤ d 1 := by omega
    exact (MvPolynomial.mem_support_iff.mp hd) (hvan d hjle)
  · have he_supp : e ∈ P.support := by
      rw [MvPolynomial.mem_support_iff, hcoeff]; decide
    rw [← he1]
    exact MvPolynomial.le_degreeOf_of_mem_support (1 : Fin 2) he_supp

private lemma rankTwoTrace_leading (q : ℕ) (hq : 2 ≤ q) (i j : ℕ)
    (hj : j % 2 = 1) (hiq : (i + q) % 2 = 1) :
    let P := rankTwoTrace q (genA ^ i * genZ ^ j)
    P.coeff
      (Finsupp.single (0 : Fin 2) ((i + q - 1) / 2) +
       Finsupp.single (1 : Fin 2) (j - 1)) = 1 ∧
    (∀ e : Fin 2 →₀ ℕ, j ≤ e 1 → P.coeff e = 0) ∧
    MvPolynomial.degreeOf (1 : Fin 2) P = j - 1 := by
  dsimp only
  have hcore : (rankTwoTrace q (genA ^ i * genZ ^ j)).coeff
        (Finsupp.single (0 : Fin 2) ((i + q - 1) / 2) +
         Finsupp.single (1 : Fin 2) (j - 1)) = 1 ∧
      (∀ e : Fin 2 →₀ ℕ, j ≤ e 1 → (rankTwoTrace q (genA ^ i * genZ ^ j)).coeff e = 0) := by
    by_cases hodd : q % 2 = 1
    · exact trace_odd_q_formula q hq hodd i j hj hiq
    · exact trace_even_q_formula q hq (by omega) i j hj hiq
  refine ⟨hcore.1, hcore.2, ?_⟩
  exact degreeOf_eq_of_lead
    (by simp [Finsupp.add_apply, Finsupp.single_eq_same])
    hcore.1 hcore.2

private lemma card_odd_range (N : ℕ) :
    ((Finset.range N).filter (fun j => j % 2 = 1)).card = N / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hodd : N % 2 = 1
    · have hnot : N ∉ (Finset.range N).filter (fun j => j % 2 = 1) := by simp
      simp only [hodd, ↓reduceIte]
      rw [Finset.card_insert_of_notMem hnot, ih]; omega
    · simp only [hodd, ↓reduceIte, ih]; omega

/-! ### Part 4: Quotient linear independence for `lam = 1` and `lam = 0` -/

private lemma linind_quot_lam1 (q : ℕ) (hq : 2 ≤ q) (m : ℕ) :
    let S := (Finset.range (2 * m / (q - 1) + 1)).filter (fun j => j % 2 = 1)
    LinearIndependent (ZMod 2) (fun j : S =>
      (Submodule.Quotient.mk (genA ^ (2 * m - (q - 1) * j.1) * genZ ^ j.1) :
        CobarAlg ⧸ hochschildB0 (cobarDiff q 1))) := by
  dsimp only
  set S := (Finset.range (2 * m / (q - 1) + 1)).filter (fun j => j % 2 = 1)
  have hle : hochschildB0 (cobarDiff q 1) ≤ LinearMap.ker (rankTwoTraceLin q) := by
    intro z hz
    exact rankTwoTrace_hochschildB0_zero q hz
  let trBar : (CobarAlg ⧸ hochschildB0 (cobarDiff q 1)) →ₗ[ZMod 2] BasePoly :=
    Submodule.liftQ (hochschildB0 (cobarDiff q 1)) (rankTwoTraceLin q) hle
  apply LinearIndependent.of_comp trBar
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hnot0
  push Not at hnot0
  let T : Finset S := Finset.univ.filter (fun s => c s ≠ 0)
  have hTne : T.Nonempty := by
    rcases hnot0 with ⟨s, hs⟩
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
  rcases Finset.exists_max_image T (fun s => s.1) hTne with ⟨sMax, hsMaxT, hsMax_ge⟩
  have hcMax : c sMax ≠ 0 := (Finset.mem_filter.mp hsMaxT).2
  have hsMax_props : ∀ s : S, s.1 % 2 = 1 ∧ ((2 * m - (q - 1) * s.1) + q) % 2 = 1 := by
    intro s
    have hs_mem := Finset.mem_filter.mp s.2
    have hs_lt : s.1 < 2 * m / (q - 1) + 1 := Finset.mem_range.mp hs_mem.1
    have hmul_le : (q - 1) * s.1 ≤ 2 * m := by
      have h1 : s.1 ≤ 2 * m / (q - 1) := by omega
      calc (q - 1) * s.1 ≤ (q - 1) * (2 * m / (q - 1)) := Nat.mul_le_mul_left _ h1
        _ ≤ 2 * m := Nat.mul_div_le (2 * m) (q - 1)
    have hs_odd : s.1 % 2 = 1 := hs_mem.2
    refine ⟨hs_odd, ?_⟩
    have hsum : (2 * m - (q - 1) * s.1) + q + (q - 1) * s.1 = 2 * m + q := by omega
    have hparity : (q - 1) * s.1 % 2 = (q - 1) % 2 := by
      rw [Nat.mul_mod, hs_odd, mul_one, Nat.mod_mod]
    omega
  have hsMax_odd : sMax.1 % 2 = 1 := (hsMax_props sMax).1
  have hiMax_odd : ((2 * m - (q - 1) * sMax.1) + q) % 2 = 1 := (hsMax_props sMax).2
  let eMax : Fin 2 →₀ ℕ :=
    Finsupp.single (0 : Fin 2) (((2 * m - (q - 1) * sMax.1) + q - 1) / 2) +
    Finsupp.single (1 : Fin 2) (sMax.1 - 1)
  have heMax1 : eMax 1 = sMax.1 - 1 := by
    simp [eMax, Finsupp.add_apply, Finsupp.single_eq_same]
  have hcoeff0 := congrArg (fun p : BasePoly => p.coeff eMax) hc
  have hzero : (0 : BasePoly).coeff eMax = 0 := rfl
  rw [hzero, MvPolynomial.coeff_sum] at hcoeff0
  simp only [Function.comp_apply] at hcoeff0
  have hsum_eq : ∑ s : S, (c s • trBar (Submodule.Quotient.mk
      (genA ^ (2 * m - (q - 1) * s.1) * genZ ^ s.1))).coeff eMax = c sMax := by
    rw [Finset.sum_eq_single sMax]
    · change (c sMax • rankTwoTrace q
        (genA ^ (2 * m - (q - 1) * sMax.1) * genZ ^ sMax.1)).coeff eMax = c sMax
      rw [MvPolynomial.coeff_smul, smul_eq_mul,
        (rankTwoTrace_leading q hq (2 * m - (q - 1) * sMax.1) sMax.1 hsMax_odd hiMax_odd).1,
        mul_one]
    · intro s _ hs_ne
      by_cases hcs : c s = 0
      · simp [hcs]
      · have hsT : s ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hcs⟩
        have hs_le : s.1 ≤ sMax.1 := hsMax_ge s hsT
        have hs_lt : s.1 < sMax.1 := lt_of_le_of_ne hs_le (fun h => hs_ne (Subtype.ext h))
        have hs_odd : s.1 % 2 = 1 := (hsMax_props s).1
        have hi_odd : ((2 * m - (q - 1) * s.1) + q) % 2 = 1 := (hsMax_props s).2
        have hle_e : s.1 ≤ eMax 1 := by omega
        change (c s • rankTwoTrace q
          (genA ^ (2 * m - (q - 1) * s.1) * genZ ^ s.1)).coeff eMax = 0
        rw [MvPolynomial.coeff_smul, smul_eq_mul,
          (rankTwoTrace_leading q hq (2 * m - (q - 1) * s.1) s.1 hs_odd hi_odd).2.1 eMax hle_e,
          mul_zero]
    · intro h; exact absurd (Finset.mem_univ sMax) h
  rw [hsum_eq] at hcoeff0
  exact hcMax hcoeff0

private noncomputable def polyProj0 : CobarAlg →ₐ[ZMod 2] BasePoly :=
  FreeAlgebra.lift (ZMod 2) ![MvPolynomial.X 0, MvPolynomial.X 1, 0]

private lemma polyProj0_cobarDiff0 (q : ℕ) (x : CobarAlg) :
    polyProj0 (cobarDiff q 0 x) = 0 := by
  have hleib := cobarDiff_leibniz q 0
  induction x using FreeAlgebra.induction with
  | grade0 c =>
    have h1 : algebraMap (ZMod 2) CobarAlg c = c • (1 : CobarAlg) := by
      rw [Algebra.smul_def, mul_one]
    rw [h1, map_smul, deriv_one_zero _ hleib, smul_zero, map_zero]
  | grade1 i =>
    fin_cases i
    · change polyProj0 (cobarDiff q 0 genA) = 0; rw [cobarDiff_genA, map_zero]
    · change polyProj0 (cobarDiff q 0 genZ) = 0; rw [cobarDiff_genZ, map_zero]
    · change polyProj0 (cobarDiff q 0 genT) = 0
      rw [cobarDiff_genT, zero_smul, add_zero, commutator2, map_add, map_mul, map_mul,
        mul_comm (polyProj0 genZ) (polyProj0 genA)]
      exact add_self_zmod2 _
  | mul x y ihx ihy =>
    rw [hleib, map_add, map_mul, map_mul, ihx, ihy, zero_mul, mul_zero, add_zero]
  | add x y ihx ihy =>
    rw [map_add, map_add, ihx, ihy, add_zero]

private lemma linind_quot_lam0_full (q : ℕ) (m : ℕ) :
    let N := 2 * m / (q - 1) + 1
    LinearIndependent (ZMod 2) (fun j : Fin N =>
      (Submodule.Quotient.mk (genA ^ (2 * m - (q - 1) * j.1) * genZ ^ j.1) :
        CobarAlg ⧸ hochschildB0 (cobarDiff q 0))) := by
  dsimp only
  set N := 2 * m / (q - 1) + 1
  have hle : hochschildB0 (cobarDiff q 0) ≤ LinearMap.ker polyProj0.toLinearMap := by
    unfold hochschildB0
    refine sup_le ?_ ?_
    · rintro _ ⟨a, rfl⟩
      exact polyProj0_cobarDiff0 q a
    · rw [Submodule.span_le]
      rintro _ ⟨x, y, rfl⟩
      change polyProj0 (x * y + y * x) = 0
      rw [map_add, map_mul, map_mul, mul_comm (polyProj0 y) (polyProj0 x)]
      exact add_self_zmod2 _
  let φBar : (CobarAlg ⧸ hochschildB0 (cobarDiff q 0)) →ₗ[ZMod 2] BasePoly :=
    Submodule.liftQ (hochschildB0 (cobarDiff q 0)) polyProj0.toLinearMap hle
  apply LinearIndependent.of_comp φBar
  rw [Fintype.linearIndependent_iff]
  intro c hc r
  let expOf : Fin N → (Fin 2 →₀ ℕ) :=
    fun s => Finsupp.single (0 : Fin 2) (2 * m - (q - 1) * s.1) + Finsupp.single (1 : Fin 2) s.1
  have hexp_inj : Function.Injective expOf := by
    intro s1 s2 heq
    have h1 := congrFun (congrArg DFunLike.coe heq) (1 : Fin 2)
    have h01 : ¬ ((0 : Fin 2) = 1) := by decide
    simp only [expOf, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_apply,
      h01, ↓reduceIte, zero_add] at h1
    exact Fin.ext h1
  have hφ_word : ∀ s : Fin N,
      φBar (Submodule.Quotient.mk (genA ^ (2 * m - (q - 1) * s.1) * genZ ^ s.1)) =
        MvPolynomial.monomial (expOf s) (1 : ZMod 2) := by
    intro s
    change polyProj0 (genA ^ (2 * m - (q - 1) * s.1) * genZ ^ s.1) = _
    have hA : polyProj0 genA = MvPolynomial.X 0 := by simp [polyProj0, genA]
    have hZ : polyProj0 genZ = MvPolynomial.X 1 := by simp [polyProj0, genZ]
    rw [map_mul, map_pow, map_pow, hA, hZ, monomial_pow_eq]
  have hcoeff := congrArg (fun p : BasePoly => p.coeff (expOf r)) hc
  have hzero : (0 : BasePoly).coeff (expOf r) = 0 := rfl
  rw [hzero, MvPolynomial.coeff_sum] at hcoeff
  simp only [Function.comp_apply] at hcoeff
  have hsum_eval : ∑ s : Fin N, (c s • φBar (Submodule.Quotient.mk
      (genA ^ (2 * m - (q - 1) * s.1) * genZ ^ s.1))).coeff (expOf r) = c r := by
    rw [Finset.sum_eq_single r]
    · rw [hφ_word r, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]; simp
    · intro s _ hs
      rw [hφ_word s, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
      have hne : expOf s ≠ expOf r := fun h => hs (hexp_inj h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ r) h
  rw [hsum_eval] at hcoeff
  exact hcoeff

private lemma azCycle_of_lt (q : ℕ) (lam : ZMod 2) (m j : ℕ)
    (hj : j < 2 * m / (q - 1) + 1) :
    genA ^ (2 * m - (q - 1) * j) * genZ ^ j ∈ azDegSubmodule q (2 * m) ∧
    cobarDiff q lam (genA ^ (2 * m - (q - 1) * j) * genZ ^ j) = 0 := by
  have hmul_le : (q - 1) * j ≤ 2 * m := by
    have h1 : j ≤ 2 * m / (q - 1) := by omega
    calc (q - 1) * j ≤ (q - 1) * (2 * m / (q - 1)) := Nat.mul_le_mul_left _ h1
      _ ≤ 2 * m := Nat.mul_div_le (2 * m) (q - 1)
  have hsum : (2 * m - (q - 1) * j) + (q - 1) * j = 2 * m := by omega
  refine ⟨?_, ?_⟩
  · have hmem := pow_mem_azDegSubmodule q (2 * m - (q - 1) * j) j
    rw [hsum] at hmem
    exact hmem
  · rw [cobarDiff_leibniz,
      deriv_pow_zero _ (cobarDiff_leibniz q lam) (cobarDiff_genA q lam),
      deriv_pow_zero _ (cobarDiff_leibniz q lam) (cobarDiff_genZ q lam),
      zero_mul, mul_zero, add_zero]

private lemma linind_quot_any_lam (q : ℕ) (hq : 2 ≤ q) (lam : ZMod 2) (m : ℕ) :
    let S := (Finset.range (2 * m / (q - 1) + 1)).filter (fun j => j % 2 = 1)
    LinearIndependent (ZMod 2) (fun j : S =>
      (Submodule.Quotient.mk (genA ^ (2 * m - (q - 1) * j.1) * genZ ^ j.1) :
        CobarAlg ⧸ hochschildB0 (cobarDiff q lam))) := by
  rcases zmod2_cases lam with rfl | rfl
  · dsimp only
    set S := (Finset.range (2 * m / (q - 1) + 1)).filter (fun j => j % 2 = 1)
    let incl : S → Fin (2 * m / (q - 1) + 1) :=
      fun s => ⟨s.1, Finset.mem_range.mp (Finset.mem_filter.mp s.2).1⟩
    have hincl : Function.Injective incl := fun s1 s2 h => Subtype.ext (congrArg Fin.val h)
    exact (linind_quot_lam0_full q m).comp incl hincl
  · exact linind_quot_lam1 q hq m

private lemma unbounded_odd_count (q : ℕ) (hq : 2 ≤ q) (K : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ K ≤ (2 * m / (q - 1) + 1) / 2 := by
  refine ⟨max 1 (K * (q - 1)), le_max_left _ _, ?_⟩
  have hq1 : 0 < q - 1 := by omega
  have hge : K * (q - 1) ≤ max 1 (K * (q - 1)) := le_max_right _ _
  have hmul : 2 * K * (q - 1) ≤ 2 * max 1 (K * (q - 1)) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left 2 hge
  have hdiv : 2 * K ≤ 2 * max 1 (K * (q - 1)) / (q - 1) :=
    (Nat.le_div_iff_mul_le hq1).mpr hmul
  omega

end Helpers

end CobarTrace

@[expose] public section

namespace CobarTrace

universe u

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
  refine ⟨cobarDiff q lam, cobarDiff_unique q lam, cobarDiff_leibniz q lam,
    cobarDiff_genA q lam, cobarDiff_genZ q lam, cobarDiff_genT q lam,
    cobarDiff_comp_self q lam, fun x hx => cobarDiff_deg0 q hq lam hx,
    fun n x hx => cobarDiff_deg_succ q hq lam n hx, ?_, ?_, ?_, ?_,
    unbounded_odd_count q hq⟩
  · rintro rfl R _ _ φ hφd
    exact comm_proj_obstruction q hq R φ hφd
  · rintro rfl
    exact ⟨rankTwoRep_cobarDiff_zero q,
      fun z hz => rankTwoTrace_hochschildB0_zero q hz,
      rankTwoTrace_leading q hq⟩
  · intro m _
    exact ⟨card_odd_range _,
      fun j hj => azCycle_of_lt q lam m j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1),
      linind_quot_any_lam q hq lam m⟩
  · rintro rfl m _
    exact ⟨fun j => azCycle_of_lt q 0 m j.1 j.2, linind_quot_lam0_full q m⟩

end CobarTrace
