-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReversibleFinsler.Core.Basic
import Mathlib.Tactic.Linarith

namespace ReversibleFinsler

/-!
# Concrete Non-Vacuity Witnesses

Explicit, proved witnesses demonstrating non-vacuity of every custom data structure
introduced in `ReversibleFinsler.Core.Basic`:
1. `FilteredFillingSystem` (`nv_filtered_filling_system_nonempty`),
2. `FilteredPersistence` & `FinitePrimeObstructionData` (`nv_obstruction_data_nonempty`),
3. `CoverGeodesicSystem` & `Theorem1Context` (`nv_theorem1_context_nonempty`),
4. `Dim7CJYData` (`nv_dim7_cjy_data_nonempty`), and
5. `SimplyConnectedMod2Profile` (all six branches of `classifyDim2To7`) & `Theorem2Context`
   (`nv_dim2_to_7_profiles_nonempty`).
-/

/-- Concrete non-vacuity witness for `FilteredFillingSystem`: cycles `z : ℝ` with
`NullAt a z ↔ z < a` and `BoundsAt b z ↔ z < b`. -/
public theorem nv_filtered_filling_system_nonempty :
    Nonempty (FilteredFillingSystem ℝ) := by
  refine ⟨{
    NullAt := fun a z => z < a
    BoundsAt := fun b z => z < b
    null_mono := fun hab h => lt_of_lt_of_le h hab
    bounds_mono := fun hab h => lt_of_lt_of_le h hab
    a_j := 2
    H_j := 1
    R := 3
    a_j_pos := by norm_num
    H_j_nonneg := by norm_num
    R_nonneg := by norm_num
    step_shorten := fun {a z} _ hza =>
      ⟨z - 1, by linarith, fun {B} hzB => by
        have h1 : z < a + 1 := by linarith
        exact lt_of_lt_of_le h1 (le_max_left _ _)⟩
    fixed_fill := fun {z} hz => by linarith
  }⟩

/-- Concrete non-vacuity witness for both `FilteredPersistence` (supporting `UD(0)` and
`SR(1, 0)`) and `FinitePrimeObstructionData` (on `Γ = ℕ` with `PrimeGeodesics = Set.univ`). -/
public theorem nv_obstruction_data_nonempty :
    Nonempty (FilteredPersistence (fun _ : ℝ => Unit) Unit) ∧
    Nonempty (FinitePrimeObstructionData ℕ) := by
  refine ⟨⟨{
    mapSub := fun _ x => x
    mapInf := fun _ x => x
    zeroSub := fun _ => ()
    zeroInf := ()
    mapSub_comp := fun _ _ _ => rfl
    mapInf_comp := fun _ _ => rfl
    mapSub_zero := fun _ => rfl
    mapInf_zero := fun _ => rfl
  }⟩, ⟨{
    PrimeGeodesics := Set.univ
    diagramOfFinite := fun hfin => False.elim (Set.infinite_univ hfin)
  }⟩⟩

/-- Concrete non-vacuity witness for both `CoverGeodesicSystem` (double cover
`ℕ × Fin 2 → ℕ` with fiber bound `s = 2`) and `Theorem1Context` (on `CROSSModel`). -/
public theorem nv_theorem1_context_nonempty :
    Nonempty (CoverGeodesicSystem.{0, 0, 0} (ℕ × Fin 2) ℕ) ∧
    Nonempty (Theorem1Context CROSSModel) := by
  refine ⟨⟨{
    proj := Prod.fst
    s := 2
    Fiber := fun _ => Fin 2
    fiberFinite := fun _ => inferInstance
    fiberCardLe := fun _ => by simp
    liftStart := Prod.snd
    liftStart_injective_on_fiber := fun {γ₁ γ₂} h1 h2 => by
      rcases γ₁ with ⟨n₁, i₁⟩
      rcases γ₂ with ⟨n₂, i₂⟩
      dsimp at h1
      subst h1
      dsimp at h2
      exact Prod.ext rfl h2
  }⟩, ⟨{
    IsSimplyConnected := fun P => P.valid
    HasMod2EquivTo := fun M P => M = P
    HasMod2EquivFrom := fun P M => P = M
    IsCROSS := fun M P => M = P
    IsHomotopyEquivToCROSS := fun M P => M = P
    HasMod2CohomRingOf := fun M P => M = P
    IsFiniteCover := fun M N => M = N
    HasInfinitelyManyGeodesics := fun M => M.valid
    forward_transfer := fun hP _ h => h ▸ hP
    reverse_transfer := fun hP _ h => h ▸ hP
    cross_self := fun h => h
    homotopy_realize := fun h => h
    sphere_realize := fun _ _ h => h
    cp_realize := fun _ _ h => h
    hp2_realize := fun _ h => h.symm
    op2_realize := fun _ h => h.symm
    cover_descent := fun h hinf => h ▸ hinf
  }⟩⟩

/-- Concrete non-vacuity witness for `Dim7CJYData`: `Page r = BasePoly` concentrated in
column `p = 0` with zero differentials `d r = 0` and identity transitions `toNext r = id`,
supporting an injective `ι : BasePoly →ₐ[ZMod 2] Page 2` with `X 0 ∈ bideg 2 0 2` and
`X 1 ∈ bideg 2 0 4`. -/
public theorem nv_dim7_cjy_data_nonempty :
    ∃ (S : Dim7CJYData) (ι : BasePoly →ₐ[ZMod 2] S.Page 2),
      Function.Injective ι ∧
      ι (MvPolynomial.X 0) ∈ S.bideg 2 0 2 ∧
      ι (MvPolynomial.X 1) ∈ S.bideg 2 0 4 := by
  let S : Dim7CJYData :=
    { Page := fun _ => BasePoly
      bideg := fun _ p _ => if p = 0 then ⊤ else ⊥
      one_mem_bideg := fun _ => by simp
      mul_mem_bideg := fun _ {p₁ p₂ _ _ x y} hx hy => by
        by_cases hp1 : p₁ = 0
        · by_cases hp2 : p₂ = 0
          · subst hp1; subst hp2; simp
          · simp [hp2] at hy; subst hy; simp
        · simp [hp1] at hx; subst hx; simp
      support_p := fun _ {p _ x} hx hbad => by
        have hp : p ≠ 0 := by rcases hbad with h | h | h <;> omega
        simpa [hp] using hx
      d := fun _ => 0
      d_bideg := fun _ {_ _ _} _ _ => Submodule.zero_mem _
      d_leibniz := fun _ _ _ _ => by simp
      toNext := fun _ x => x
      toNext_add := fun _ {_ _} _ _ => rfl
      toNext_smul := fun _ _ {_} _ => rfl
      toNext_mul := fun _ {_ _} _ _ _ => rfl
      toNext_bideg := fun _ {_ _ _} _ hx => hx
      toNext_eq_zero_iff := fun _ {x} _ =>
        ⟨fun hx => ⟨0, by simp [hx]⟩, fun ⟨_, hy⟩ => by simpa using hy.symm⟩
      no_incoming_col0 := fun _ {_} _ _ _ => rfl }
  refine ⟨S, AlgHom.id (ZMod 2) BasePoly, Function.injective_id, ?_, ?_⟩ <;> simp [S]

private def profSphere3 : SimplyConnectedMod2Profile where
  n := 3
  dim_ge := by decide
  dim_le := by decide
  b := fun i => if i = 0 ∨ i = 3 then 1 else 0
  b_above := fun i hi => by simp [show i ≠ 0 by omega, show i ≠ 3 by omega]
  b0 := by simp
  b1 := by simp
  poincare := fun i hi => by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> rfl
  monogenic_dim4 := fun h => by omega
  wu_dim6 := fun h => by omega
  monogenic_dim6 := fun h => by omega
  uct_dim7 := fun h => by omega
  u2_nonzero := false
  dc_zero := true
  dim7_dc_requires_r1 := fun h => by omega

private def profCP2 : SimplyConnectedMod2Profile where
  n := 4
  dim_ge := by decide
  dim_le := by decide
  b := fun i => if i = 0 ∨ i = 2 ∨ i = 4 then 1 else 0
  b_above := fun i hi => by simp [show i ≠ 0 by omega, show i ≠ 2 by omega, show i ≠ 4 by omega]
  b0 := by simp
  b1 := by simp
  poincare := fun i hi => by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl
  monogenic_dim4 := fun _ => by simp
  wu_dim6 := fun h => by omega
  monogenic_dim6 := fun h => by omega
  uct_dim7 := fun h => by omega
  u2_nonzero := true
  dc_zero := true
  dim7_dc_requires_r1 := fun h => by omega

private def profCP3 : SimplyConnectedMod2Profile where
  n := 6
  dim_ge := by decide
  dim_le := by decide
  b := fun i => if i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 6 then 1 else 0
  b_above := fun i hi => by
    simp [show i ≠ 0 by omega, show i ≠ 2 by omega, show i ≠ 4 by omega, show i ≠ 6 by omega]
  b0 := by simp
  b1 := by simp
  poincare := fun i hi => by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  monogenic_dim4 := fun h => by omega
  wu_dim6 := fun _ => by simp
  monogenic_dim6 := fun _ _ => by simp
  uct_dim7 := fun h => by omega
  u2_nonzero := true
  dc_zero := true
  dim7_dc_requires_r1 := fun h => by omega

private def profPoly5 : SimplyConnectedMod2Profile where
  n := 5
  dim_ge := by decide
  dim_le := by decide
  b := fun i => if i = 0 ∨ i = 5 then 1 else if i = 2 ∨ i = 3 then 2 else 0
  b_above := fun i hi => by
    simp [show i ≠ 0 by omega, show i ≠ 5 by omega, show i ≠ 2 by omega, show i ≠ 3 by omega]
  b0 := by simp
  b1 := by simp
  poincare := fun i hi => by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  monogenic_dim4 := fun h => by omega
  wu_dim6 := fun h => by omega
  monogenic_dim6 := fun h => by omega
  uct_dim7 := fun h => by omega
  u2_nonzero := false
  dc_zero := true
  dim7_dc_requires_r1 := fun h => by omega

private def profTrace5 : SimplyConnectedMod2Profile where
  n := 5
  dim_ge := by decide
  dim_le := by decide
  b := fun i => if i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 5 then 1 else 0
  b_above := fun i hi => by
    simp [show i ≠ 0 by omega, show i ≠ 2 by omega, show i ≠ 3 by omega, show i ≠ 5 by omega]
  b0 := by simp
  b1 := by simp
  poincare := fun i hi => by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  monogenic_dim4 := fun h => by omega
  wu_dim6 := fun h => by omega
  monogenic_dim6 := fun h => by omega
  uct_dim7 := fun h => by omega
  u2_nonzero := false
  dc_zero := true
  dim7_dc_requires_r1 := fun h => by omega

private def profDim7CJY : SimplyConnectedMod2Profile where
  n := 7
  dim_ge := by decide
  dim_le := by decide
  b := fun i => if i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 7 then 1 else 0
  b_above := fun i hi => by
    simp [show i ≠ 0 by omega, show i ≠ 2 by omega, show i ≠ 3 by omega,
          show i ≠ 4 by omega, show i ≠ 5 by omega, show i ≠ 7 by omega]
  b0 := by simp
  b1 := by simp
  poincare := fun i hi => by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  monogenic_dim4 := fun h => by omega
  wu_dim6 := fun h => by omega
  monogenic_dim6 := fun h => by omega
  uct_dim7 := fun _ => by simp
  u2_nonzero := true
  dc_zero := false
  dim7_dc_requires_r1 := fun _ _ _ => by simp

/-- Concrete non-vacuity witness for all six branches of `SimplyConnectedMod2Profile`
and for `Theorem2Context`. -/
public theorem nv_dim2_to_7_profiles_nonempty :
    (∃ P₁ P₂ P₃ P₄ P₅ P₆ : SimplyConnectedMod2Profile,
      classifyDim2To7 P₁ = .mod2Sphere 3 ∧
      classifyDim2To7 P₂ = .mod2CP2 ∧
      classifyDim2To7 P₃ = .mod2CP3 ∧
      classifyDim2To7 P₄ = .polyProjection ∧
      classifyDim2To7 P₅ = .rankTwoTrace 3 ∧
      classifyDim2To7 P₆ = .dim7CJY) ∧
    Nonempty (Theorem2Context SimplyConnectedMod2Profile) := by
  refine ⟨⟨profSphere3, profCP2, profCP3, profPoly5, profTrace5, profDim7CJY, ?_⟩, ⟨{
    dim := fun P => P.n
    HasFinitePi1 := fun _ => True
    UniversalCover := fun P => P
    IsFiniteCover := fun P Q => P = Q
    IsRationallyMonogenic := fun _ => True
    profileOf := fun P _ _ _ _ => P
    profile_dim := fun _ _ _ _ _ => rfl
    HasInfinitelyManyGeodesics := fun _ => True
    finite_pi1_cover := fun _ => rfl
    cover_descent := fun _ _ => trivial
    vps_gromoll_meyer := fun _ _ _ _ => trivial
    branch_mod2_cross := fun _ _ _ _ _ => trivial
    branch_unbounded_f2_betti := fun _ _ _ _ _ => trivial
    dim3_infinite_pi1 := fun _ _ => trivial
  }⟩⟩
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

end ReversibleFinsler
