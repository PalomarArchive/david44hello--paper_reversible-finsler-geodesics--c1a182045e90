-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

namespace ReversibleFinsler

/-!
# Core Definitions for Reversible Finsler Closed Geodesics

Shared data structures, algebraic models, and predicates for the formalization of
*Reversible Finsler Metrics Guarantee Infinitely Many Closed Geodesics on Projective
Spaces and Exotic Spheres*.
-/

/-! ## Section 2 & Appendix A: Reparametrization, Arclength, and Shortening/Filling -/

/-- Reparametrization speed factor `a_{δ, s}(v) = (1 - s) + s * (v + δ) / (L + δ)`
from Lemma 3.1. -/
noncomputable def reparamFactor (δ s L v : ℝ) : ℝ :=
  (1 - s) + s * (v + δ) / (L + δ)

/-- Arclength homotopy factor `(1 - u) + u * (v / L)` from Lemma A.1. -/
noncomputable def arclengthFactor (u L v : ℝ) : ℝ :=
  (1 - u) + u * (v / L)

/-- Abstract filtered chain-filling system modeling the inductive shortening-and-filling
assembly of Proposition 2.3 (Lemmas A.4 and A.5). -/
structure FilteredFillingSystem (Z : Type*) where
  /-- `NullAt a z` expresses that the finite cycle `z` lies below level `a` and is
  globally null-homologous. -/
  NullAt : ℝ → Z → Prop
  /-- `BoundsAt b z` expresses that `z` bounds a finite chain below level `b`. -/
  BoundsAt : ℝ → Z → Prop
  /-- Sublevel monotonicity for cycles. -/
  null_mono : ∀ {a b : ℝ} {z : Z}, a ≤ b → NullAt a z → NullAt b z
  /-- Sublevel monotonicity for bounding chains. -/
  bounds_mono : ∀ {a b : ℝ} {z : Z}, a ≤ b → BoundsAt a z → BoundsAt b z
  /-- Threshold level `a_j` above which star-coloring shortening reduces level by `1`. -/
  a_j : ℝ
  /-- Overhead `H_j` during one shortening step. -/
  H_j : ℝ
  /-- Fixed-level filling height `R` for cycles below `a_j + 1`. -/
  R : ℝ
  a_j_pos : 0 < a_j
  H_j_nonneg : 0 ≤ H_j
  R_nonneg : 0 ≤ R
  /-- One-step shortening by `1` with overhead `H_j` for `a ≥ a_j` (Lemma A.4). -/
  step_shorten : ∀ {a : ℝ} {z : Z}, a_j ≤ a → NullAt a z →
    ∃ z' : Z, NullAt (a - 1) z' ∧
      ∀ {B : ℝ}, BoundsAt B z' → BoundsAt (max (a + H_j) B) z
  /-- Fixed-level filling at `b_j = a_j + 1` (Lemma A.5). -/
  fixed_fill : ∀ {z : Z}, NullAt (a_j + 1) z → BoundsAt R z

/-! ## Section 4: Finite-Even-Polygon Energy, `K = C₂ × C₂` Symmetry, and Collar Rescaling -/

/-- Discrete Finsler polygon energy `f_N(x) = N * ∑_{j ∈ ℤ/Nℤ} d(x_j, x_{j+1})^2`
from Section 4.1. -/
def polyEnergy {X : Type*} (N : ℕ) [NeZero N] (d : X → X → ℝ) (x : ZMod N → X) : ℝ :=
  (N : ℝ) * ∑ j : ZMod N, (d (x j) (x (j + 1))) ^ 2

/-- Reflection action `ρ(x)_j = x_{-j}` on `N`-vertex polygons. -/
def polyRho {X : Type*} (N : ℕ) (x : ZMod N → X) : ZMod N → X :=
  fun j => x (-j)

/-- Half-period shift action `τ(x)_j = x_{j + m}` on even `(2m)`-vertex polygons. -/
def polyTau {X : Type*} (m : ℕ) (x : ZMod (2 * m) → X) : ZMod (2 * m) → X :=
  fun j => x (j + (m : ZMod (2 * m)))

/-- Nondegenerate-edge stratum `Pol_N^∘`: all consecutive vertices are distinct. -/
def polyNondegen {X : Type*} (N : ℕ) (x : ZMod N → X) : Prop :=
  ∀ j : ZMod N, x j ≠ x (j + 1)

/-- `k`-fold cyclic repetition map `Pol_m → Pol_{k*m}` from Eq. (5). -/
def polyRepeat {X : Type*} (k m : ℕ) (y : ZMod m → X) : ZMod (k * m) → X :=
  fun j => y (ZMod.castHom (dvd_mul_left m k) (ZMod m) j)

/-- The finite symmetry group `K = ⟨ρ, τ⟩ ≅ C₂ × C₂`. -/
abbrev KleinFour := Fin 2 × Fin 2

/-- Group law on `K = C₂ × C₂` (coordinatewise addition modulo 2). -/
def kleinMul (g h : KleinFour) : KleinFour :=
  (g.1 + h.1, g.2 + h.2)

/-- Average of a scalar function over `K = C₂ × C₂` (Lemmas 4.3 and 4.8). -/
noncomputable def kleinAvg {X : Type*} (act : KleinFour → X → X) (g : X → ℝ) (x : X) : ℝ :=
  (1 / 4 : ℝ) * ∑ k : KleinFour, g (act k x)

/-- Explicit trajectory-rescaling collar map `(z, t) ↦ (z, (t₂(z) / t₁(z)) * t)`
from Lemma 4.8. -/
noncomputable def collarRescale {S : Type*} (t₁ t₂ : S → ℝ) : S × ℝ → S × ℝ :=
  fun p => (p.1, (t₂ p.1 / t₁ p.1) * p.2)

/-! ## Sections 3 & 4: Uniform Death, Spectral Resonance, and Maximal-Interval Obstruction -/

/-- Abstract filtered homology diagram modeling sublevel persistence `H_j(X_a) → H_j(X_b)`
and `H_j(X_a) → H_j(Λ)` for Proposition 3.3. -/
structure FilteredPersistence (H : ℝ → Type*) (HInf : Type*) where
  mapSub : ∀ {a b : ℝ}, a ≤ b → H a → H b
  mapInf : ∀ a : ℝ, H a → HInf
  zeroSub : ∀ a : ℝ, H a
  zeroInf : HInf
  mapSub_comp : ∀ {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (x : H a),
    mapSub hbc (mapSub hab x) = mapSub (hab.trans hbc) x
  mapInf_comp : ∀ {a b : ℝ} (hab : a ≤ b) (x : H a),
    mapInf b (mapSub hab x) = mapInf a x
  mapSub_zero : ∀ {a b : ℝ} (hab : a ≤ b), mapSub hab (zeroSub a) = zeroSub b
  mapInf_zero : ∀ a : ℝ, mapInf a (zeroSub a) = zeroInf

/-- Uniform Death `UD(D)` on a filtered persistence diagram (Proposition 3.3(1),
Theorem 4.9(1)). -/
def HasUniformDeath {H : ℝ → Type*} {HInf : Type*}
    (P : FilteredPersistence H HInf) (D : ℝ) : Prop :=
  ∀ (a : ℝ) (x : H a), 0 < a → P.mapInf a x = P.zeroInf →
    ∃ hD : a ≤ a + D, P.mapSub hD x = P.zeroSub (a + D)

/-- Spectral Resonance `SR(χ, C)` at degree `j` on a filtered persistence diagram
(Proposition 3.3(2), Theorem 4.9(2)). -/
def HasSpectralResonanceAt {H : ℝ → Type*} {HInf : Type*}
    (P : FilteredPersistence H HInf) (χ C : ℝ) (j : ℕ) : Prop :=
  (∀ (a : ℝ) (x : H a), 0 < a → a < χ * (j : ℝ) - C → P.mapInf a x = P.zeroInf) ∧
  (∀ (a : ℝ) (y : HInf), 0 < a → χ * (j : ℝ) + C < a → ∃ x : H a, P.mapInf a x = y)

/-- Abstract conditional obstruction data modeling the maximal-interval halving and
first-appearance cut contradiction of Theorem 4.9: under a finite-prime assumption,
regular cuts are stable under halving, transient dimension `T` is bounded above and
locally constant on regular neighborhoods with `T(x/2) ≤ T(x)`, equality `T(x) = T(x/2)`
forces `h`-injectivity at `x`, and every positive open interval `(a, b)` has some
positive dyadic dilation `(2^k a, 2^k b)` containing a bad regular cut violating
`h`-injectivity. -/
structure FinitePrimeObstructionData (Γ : Type*) where
  PrimeGeodesics : Set Γ
  diagramOfFinite : PrimeGeodesics.Finite →
    ∃ (Regular : Set ℝ) (T : ℝ → ℕ) (T_max : ℕ) (hInjectiveAt : ℝ → Prop),
      Regular.Nonempty ∧
      (∀ x ∈ Regular, 0 < x) ∧
      (∀ x ∈ Regular, x / 2 ∈ Regular) ∧
      (∀ x ∈ Regular, T x ≤ T_max) ∧
      (∀ x ∈ Regular, T (x / 2) ≤ T x) ∧
      (∀ x ∈ Regular, ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Regular, |y - x| < δ → T y = T x) ∧
      (∀ x ∈ Regular, T x = T (x / 2) → hInjectiveAt x) ∧
      (∀ a b : ℝ, 0 < a → a < b →
        ∃ (k : ℕ) (x : ℝ), 1 ≤ k ∧ x ∈ Regular ∧
          (2 : ℝ) ^ k * a < x ∧ x < (2 : ℝ) ^ k * b ∧ ¬ hInjectiveAt x)

/-! ## Sections 5 & 6.1: Compact Rank-One Symmetric Spaces and Finite-Cover Descent -/

/-- Simply connected compact rank-one symmetric spaces (CROSSes). -/
inductive CROSSModel : Type
  | sphere (n : ℕ)
  | cp (m : ℕ)
  | hp (m : ℕ)
  | op2
  deriving DecidableEq

/-- Valid dimension parameter predicate for simply connected CROSSes (`dim ≥ 2`). -/
def CROSSModel.valid : CROSSModel → Prop
  | .sphere n => 2 ≤ n
  | .cp m => 1 ≤ m
  | .hp m => 1 ≤ m
  | .op2 => True

/-- Dimension of a simply connected CROSS. -/
def CROSSModel.dim : CROSSModel → ℕ
  | .sphere n => n
  | .cp m => 2 * m
  | .hp m => 4 * m
  | .op2 => 16

/-- Finite-cover geodesic projection system (Proposition 6.1): every lifted prime geodesic
image is uniquely determined by its projected base image together with a starting lift
in a finite fiber of cardinality at most `s`. -/
structure CoverGeodesicSystem (Up Down : Type*) where
  proj : Up → Down
  s : ℕ
  Fiber : Down → Type*
  fiberFinite : ∀ c : Down, Finite (Fiber c)
  fiberCardLe : ∀ c : Down, Nat.card (Fiber c) ≤ s
  liftStart : ∀ γ : Up, Fiber (proj γ)
  liftStart_injective_on_fiber : ∀ {γ₁ γ₂ : Up} (h : proj γ₁ = proj γ₂),
    h ▸ liftStart γ₁ = liftStart γ₂ → γ₁ = γ₂

/-- Abstract conditional assembly context representing the logical routing of
Theorem 1 across forward/reverse mod-two equivalences, standard CROSSes, homotopy
equivalences, mod-two cohomology models, and finite covers. -/
structure Theorem1Context (Manifold : Type*) where
  IsSimplyConnected : Manifold → Prop
  HasMod2EquivTo : Manifold → CROSSModel → Prop
  HasMod2EquivFrom : CROSSModel → Manifold → Prop
  IsCROSS : Manifold → CROSSModel → Prop
  IsHomotopyEquivToCROSS : Manifold → CROSSModel → Prop
  HasMod2CohomRingOf : Manifold → CROSSModel → Prop
  IsFiniteCover : Manifold → Manifold → Prop
  HasInfinitelyManyGeodesics : Manifold → Prop
  forward_transfer : ∀ {M : Manifold} {P : CROSSModel},
    P.valid → IsSimplyConnected M → HasMod2EquivTo M P → HasInfinitelyManyGeodesics M
  reverse_transfer : ∀ {M : Manifold} {P : CROSSModel},
    P.valid → IsSimplyConnected M → HasMod2EquivFrom P M → HasInfinitelyManyGeodesics M
  cross_self : ∀ {M : Manifold} {P : CROSSModel}, IsCROSS M P → HasMod2EquivTo M P
  homotopy_realize : ∀ {M : Manifold} {P : CROSSModel},
    IsHomotopyEquivToCROSS M P → HasMod2EquivTo M P
  sphere_realize : ∀ {M : Manifold} {n : ℕ},
    2 ≤ n → IsSimplyConnected M → HasMod2CohomRingOf M (.sphere n) →
    HasMod2EquivTo M (.sphere n)
  cp_realize : ∀ {M : Manifold} {m : ℕ},
    1 ≤ m → IsSimplyConnected M → HasMod2CohomRingOf M (.cp m) →
    HasMod2EquivTo M (.cp m)
  hp2_realize : ∀ {M : Manifold},
    IsSimplyConnected M → HasMod2CohomRingOf M (.hp 2) → HasMod2EquivFrom (.hp 2) M
  op2_realize : ∀ {M : Manifold},
    IsSimplyConnected M → HasMod2CohomRingOf M .op2 → HasMod2EquivFrom .op2 M
  cover_descent : ∀ {M N : Manifold},
    IsFiniteCover M N → HasInfinitelyManyGeodesics M → HasInfinitelyManyGeodesics N

/-! ## Section 6.2: Minimal Cobar Hochschild Descent and Rank-Two Differential-Operator Trace -/

/-- Characteristic-two commutator `[x, y] = x * y + y * x`. -/
def commutator2 {A : Type*} [Ring A] (x y : A) : A :=
  x * y + y * x

/-- Bar-length-zero Hochschild boundary submodule `im(∂) + span([A, A])` over `𝔽₂`. -/
def hochschildB0 {A : Type*} [Ring A] [Algebra (ZMod 2) A]
    (d : A →ₗ[ZMod 2] A) : Submodule (ZMod 2) A :=
  LinearMap.range d ⊔ Submodule.span (ZMod 2) { z : A | ∃ x y : A, z = commutator2 x y }

/-- Base polynomial ring `B = 𝔽₂[x², y]`, with `X 0` representing `x²` and `X 1`
representing `y` (Lemma 6.3(2)). -/
abbrev BasePoly := MvPolynomial (Fin 2) (ZMod 2)

/-- `2 × 2` matrix of multiplication by `x` on the free `B`-basis `{1, x}` of `𝔽₂[x, y]`. -/
noncomputable def matA : Matrix (Fin 2) (Fin 2) BasePoly :=
  ![![0, MvPolynomial.X 0], ![1, 0]]

/-- `2 × 2` matrix of the characteristic-two differential operator `x^q (d/dx)` on `{1, x}`
for `q = 3` (`x^3 d/dx: x ↦ x² · x`) and `q = 4` (`x^4 d/dx: x ↦ (x²)² · 1`). -/
noncomputable def matDq (q : ℕ) : Matrix (Fin 2) (Fin 2) BasePoly :=
  if q = 3 then
    ![![0, 0], ![0, MvPolynomial.X 0]]
  else
    ![![0, (MvPolynomial.X 0) ^ 2], ![0, 0]]

/-- `2 × 2` matrix of `ϱ(z) = y + x^q (d/dx)` over `B = 𝔽₂[x², y]`. -/
noncomputable def matZ (q : ℕ) : Matrix (Fin 2) (Fin 2) BasePoly :=
  (MvPolynomial.X (1 : Fin 2) : BasePoly) • (1 : Matrix (Fin 2) (Fin 2) BasePoly) + matDq q

/-- Free `𝔽₂`-algebra generator `a` (index `0`), `z` (index `1`), `t` (index `2`). -/
def cobarA : FreeAlgebra (ZMod 2) (Fin 3) := FreeAlgebra.ι (ZMod 2) 0
def cobarZ : FreeAlgebra (ZMod 2) (Fin 3) := FreeAlgebra.ι (ZMod 2) 1
def cobarT : FreeAlgebra (ZMod 2) (Fin 3) := FreeAlgebra.ι (ZMod 2) 2

/-- Explicit `𝔽₂`-algebra representation `ϱ : FreeAlgebra 𝔽₂ (Fin 3) → Matrix 2×2 B`
from Lemma 6.3(2). -/
noncomputable def rankTwoRep (q : ℕ) :
    FreeAlgebra (ZMod 2) (Fin 3) →ₐ[ZMod 2] Matrix (Fin 2) (Fin 2) BasePoly :=
  FreeAlgebra.lift (ZMod 2) ![matA, matZ q, 0]

/-- Rank-two differential-operator Hochschild trace `tr_B ∘ ϱ` from Lemma 6.3(2). -/
noncomputable def rankTwoTrace (q : ℕ) (w : FreeAlgebra (ZMod 2) (Fin 3)) : BasePoly :=
  Matrix.trace (rankTwoRep q w)

/-! ## Sections 6.3 & 6.4: Dim-7 Cobar Collapse, Page-Subquotient CJY Squarings, and Dim 2–7 Routing -/

/-- Ceiling half `⌈j/2⌉ = (j + 1) / 2` governing the dim-7 cobar support line `p = ⌈j/2⌉`. -/
def ceilHalf (j : ℕ) : ℕ :=
  (j + 1) / 2

/-- Supplied page-by-page second-quadrant algebra data over `𝔽₂` with column-zero
kernel transitions `toNext r : Page r → Page (r + 1)` supported in `-7 ≤ p ≤ 0`
with `E_r^{-6, *} = 0` (`H^6(M; 𝔽₂) = 0`). -/
structure Dim7CJYData where
  /-- Commutative `𝔽₂`-algebra of page `r` (`r ≥ 2`). -/
  Page : ℕ → Type
  [commRing : ∀ r, CommRing (Page r)]
  [algebraF2 : ∀ r, Algebra (ZMod 2) (Page r)]
  /-- Bigrading submodules `E_r^{p, q}` on page `r`. -/
  bideg : ∀ r, ℤ → ℕ → Submodule (ZMod 2) (Page r)
  one_mem_bideg : ∀ r, (1 : Page r) ∈ bideg r 0 0
  mul_mem_bideg : ∀ r {p₁ p₂ : ℤ} {q₁ q₂ : ℕ} {x y : Page r},
    x ∈ bideg r p₁ q₁ → y ∈ bideg r p₂ q₂ → x * y ∈ bideg r (p₁ + p₂) (q₁ + q₂)
  /-- Support `-7 ≤ p ≤ 0` with `E_r^{-6, *} = 0`. -/
  support_p : ∀ r {p : ℤ} {q : ℕ} {x : Page r},
    x ∈ bideg r p q → (0 < p ∨ p < -7 ∨ p = -6) → x = 0
  /-- Page-`r` differential `d r`, an `𝔽₂`-linear derivation of bidegree `(-r, r - 1)`. -/
  d : ∀ r, Page r →ₗ[ZMod 2] Page r
  d_bideg : ∀ r {p : ℤ} {q : ℕ} {x : Page r},
    2 ≤ r → x ∈ bideg r p q → d r x ∈ bideg r (p - (r : ℤ)) (q + r - 1)
  d_leibniz : ∀ r (x y : Page r),
    2 ≤ r → d r (x * y) = x * d r y + d r x * y
  /-- Page-to-page homology subquotient map `ker(d_r) → Page (r + 1)`. -/
  toNext : ∀ r, Page r → Page (r + 1)
  toNext_add : ∀ r {x y : Page r}, d r x = 0 → d r y = 0 →
    toNext r (x + y) = toNext r x + toNext r y
  toNext_smul : ∀ r (c : ZMod 2) {x : Page r}, d r x = 0 →
    toNext r (c • x) = c • toNext r x
  toNext_mul : ∀ r {x y : Page r}, 2 ≤ r → d r x = 0 → d r y = 0 →
    toNext r (x * y) = toNext r x * toNext r y
  toNext_bideg : ∀ r {p : ℤ} {q : ℕ} {x : Page r},
    d r x = 0 → x ∈ bideg r p q → toNext r x ∈ bideg (r + 1) p q
  /-- Exact homology subquotient condition: `toNext r x = 0 ↔ x ∈ im(d_r)` on `ker(d_r)`. -/
  toNext_eq_zero_iff : ∀ r {x : Page r},
    d r x = 0 → (toNext r x = 0 ↔ ∃ y : Page r, d r y = x)
  /-- Zero incoming boundaries in column `p = 0` (`E_r^{p, *} = 0` for `p > 0`). -/
  no_incoming_col0 : ∀ r {q : ℕ} (y : Page r),
    2 ≤ r → d r y ∈ bideg r 0 q → d r y = 0

attribute [instance] Dim7CJYData.commRing Dim7CJYData.algebraF2

/-- Five-squaring transition from `Page 2` to `Page 8` on column `p = 0`,
squaring at pages `r = 2, 3, 4, 5, 7` and passing without squaring at `r = 6`. -/
def Dim7CJYData.push32 (S : Dim7CJYData) (x : S.Page 2) : S.Page 8 :=
  let y₃ := S.toNext 2 (x ^ 2)
  let y₄ := S.toNext 3 (y₃ ^ 2)
  let y₅ := S.toNext 4 (y₄ ^ 2)
  let y₆ := S.toNext 5 (y₅ ^ 2)
  let y₇ := S.toNext 6 y₆
  S.toNext 7 (y₇ ^ 2)

/-- Mod-two cohomology profile of a closed simply connected manifold `M^n` (`2 ≤ n ≤ 7`)
with monogenic rational cohomology (Sections 6.3–6.4). -/
structure SimplyConnectedMod2Profile where
  n : ℕ
  dim_ge : 2 ≤ n
  dim_le : n ≤ 7
  b : ℕ → ℕ
  b_above : ∀ i : ℕ, n < i → b i = 0
  b0 : b 0 = 1
  b1 : b 1 = 0
  poincare : ∀ i : ℕ, i ≤ n → b i = b (n - i)
  monogenic_dim4 : n = 4 → b 2 ≤ 1
  wu_dim6 : n = 6 → b 3 % 2 = 0
  monogenic_dim6 : n = 6 → b 3 = 0 → b 2 ≤ 1
  uct_dim7 : n = 7 → b 2 ≤ b 3
  u2_nonzero : Bool
  dc_zero : Bool
  dim7_dc_requires_r1 : n = 7 → b 3 = 1 → dc_zero = false → b 2 = 1

/-- The mutually exhaustive resolution branches of Sections 6.3–6.4. -/
inductive Dim2To7Branch : Type
  | mod2Sphere (n : ℕ)
  | mod2CP2
  | mod2CP3
  | polyProjection
  | rankTwoTrace (q : ℕ)
  | dim7CJY
  deriving DecidableEq

/-- Explicit routing classifier for simply connected `2 ≤ n ≤ 7` rationally monogenic
manifolds (Sections 6.3–6.4). -/
def classifyDim2To7 (P : SimplyConnectedMod2Profile) : Dim2To7Branch :=
  if P.n = 2 ∨ P.n = 3 then
    .mod2Sphere P.n
  else if P.n = 4 then
    if P.b 2 = 0 then .mod2Sphere 4 else .mod2CP2
  else if P.n = 5 then
    if P.b 2 = 0 then .mod2Sphere 5
    else if P.b 2 = 1 then .rankTwoTrace 3
    else .polyProjection
  else if P.n = 6 then
    if 2 ≤ P.b 3 then .polyProjection
    else if P.b 2 = 0 then .mod2Sphere 6
    else if P.u2_nonzero then .mod2CP3
    else .rankTwoTrace 4
  else
    if P.b 3 = 0 then .mod2Sphere 7
    else if 2 ≤ P.b 3 then .polyProjection
    else if P.dc_zero then .polyProjection
    else .dim7CJY

/-- Abstract conditional assembly context representing the logical routing of
Theorem 2 across finite-`π₁` manifolds of dimensions `2 ≤ n ≤ 7` and closed 3-manifolds. -/
structure Theorem2Context (Manifold : Type*) where
  dim : Manifold → ℕ
  HasFinitePi1 : Manifold → Prop
  UniversalCover : Manifold → Manifold
  IsFiniteCover : Manifold → Manifold → Prop
  IsRationallyMonogenic : Manifold → Prop
  profileOf : ∀ M : Manifold, 2 ≤ dim M → dim M ≤ 7 → HasFinitePi1 M →
    IsRationallyMonogenic (UniversalCover M) → SimplyConnectedMod2Profile
  profile_dim : ∀ (M : Manifold) (h2 : 2 ≤ dim M) (h7 : dim M ≤ 7)
    (hfin : HasFinitePi1 M) (hmon : IsRationallyMonogenic (UniversalCover M)),
    (profileOf M h2 h7 hfin hmon).n = dim M
  HasInfinitelyManyGeodesics : Manifold → Prop
  finite_pi1_cover : ∀ {N : Manifold}, HasFinitePi1 N → IsFiniteCover (UniversalCover N) N
  cover_descent : ∀ {M N : Manifold},
    IsFiniteCover M N → HasInfinitelyManyGeodesics M → HasInfinitelyManyGeodesics N
  vps_gromoll_meyer : ∀ {N : Manifold},
    2 ≤ dim N → dim N ≤ 7 → HasFinitePi1 N →
    ¬ IsRationallyMonogenic (UniversalCover N) →
    HasInfinitelyManyGeodesics (UniversalCover N)
  branch_mod2_cross : ∀ {N : Manifold} (h2 : 2 ≤ dim N) (h7 : dim N ≤ 7)
    (hfin : HasFinitePi1 N) (hmon : IsRationallyMonogenic (UniversalCover N)),
    (classifyDim2To7 (profileOf N h2 h7 hfin hmon) = .mod2Sphere (dim N) ∨
     classifyDim2To7 (profileOf N h2 h7 hfin hmon) = .mod2CP2 ∨
     classifyDim2To7 (profileOf N h2 h7 hfin hmon) = .mod2CP3) →
    HasInfinitelyManyGeodesics (UniversalCover N)
  branch_unbounded_f2_betti : ∀ {N : Manifold} (h2 : 2 ≤ dim N) (h7 : dim N ≤ 7)
    (hfin : HasFinitePi1 N) (hmon : IsRationallyMonogenic (UniversalCover N)),
    (classifyDim2To7 (profileOf N h2 h7 hfin hmon) = .polyProjection ∨
     classifyDim2To7 (profileOf N h2 h7 hfin hmon) = .rankTwoTrace 3 ∨
     classifyDim2To7 (profileOf N h2 h7 hfin hmon) = .rankTwoTrace 4 ∨
     classifyDim2To7 (profileOf N h2 h7 hfin hmon) = .dim7CJY) →
    HasInfinitelyManyGeodesics (UniversalCover N)
  dim3_infinite_pi1 : ∀ {N : Manifold},
    dim N = 3 → ¬ HasFinitePi1 N → HasInfinitelyManyGeodesics N

end ReversibleFinsler
