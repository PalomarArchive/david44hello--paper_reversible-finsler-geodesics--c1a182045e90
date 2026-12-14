-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReversibleFinsler.Core.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FinCases

@[expose] public section

namespace ReversibleFinsler

/-!
# Proof of T12 — Wu Alternating Parity, Exhaustive Dimension 2–7 Routing, and Theorem 2 Assembly
-/

private lemma t12_zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl ha
  · rfl

private lemma t12_wu_alternating_even_aux :
    ∀ d : ℕ, ∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V],
      Module.finrank (ZMod 2) V = d →
      ∀ (B : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2),
        (∀ x : V, B x x = 0) →
        (∀ x : V, (∀ y : V, B x y = 0) → x = 0) →
        d % 2 = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro V _ _ _ hd B halt hnd
    by_cases hd0 : d = 0
    · omega
    · have hBsym : ∀ x y : V, B x y = B y x := by
        intro x y
        have h := halt (x + y)
        simp only [map_add, LinearMap.add_apply, halt x, halt y, zero_add, add_zero] at h
        rw [add_comm] at h
        calc B x y = (B x y + B y x) + B y x := by
              rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
          _ = B y x := by rw [h, zero_add]
      have hpos : 0 < Module.finrank (ZMod 2) V := by omega
      have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
      rcases exists_ne (0 : V) with ⟨v, hv⟩
      have hex_w : ∃ w : V, B v w ≠ 0 := by
        by_contra hall; push Not at hall; exact hv (hnd v hall)
      rcases hex_w with ⟨w, hvw_ne⟩
      have hvw : B v w = 1 := t12_zmod2_eq_one_of_ne_zero hvw_ne
      have hwv : B w v = 1 := by rw [hBsym, hvw]
      let φ : V →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
        { toFun := fun x i => if i = 0 then B v x else B w x
          map_add' := fun x y => by funext i; by_cases hi : i = 0 <;> simp [hi]
          map_smul' := fun r x => by funext i; by_cases hi : i = 0 <;> simp [hi] }
      have hφ_surj : Function.Surjective φ := by
        intro c
        refine ⟨c 0 • w + c 1 • v, ?_⟩
        funext i
        fin_cases i
        · simp [φ, halt v, hvw]
        · simp [φ, halt w, hwv]
      have hrange_eq : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hφ_surj
      have hfin_range : Module.finrank (ZMod 2) (LinearMap.range φ) = 2 := by
        rw [hrange_eq, finrank_top, Module.finrank_pi, Fintype.card_fin]
      let W : Submodule (ZMod 2) V := LinearMap.ker φ
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      rw [hfin_range, hd] at hrn
      let BW : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun x =>
            { toFun := fun y => B x.1 y.1
              map_add' := fun y₁ y₂ => by simp
              map_smul' := fun r y => by simp }
          map_add' := fun x₁ x₂ => by ext y; simp
          map_smul' := fun r x => by ext y; simp }
      have hBW_alt : ∀ x : W, BW x x = 0 := fun x => halt x.1
      have hBW_nd : ∀ x : W, (∀ y : W, BW x y = 0) → x = 0 := by
        intro x hx
        apply Subtype.ext
        have hxker : φ x.1 = 0 := x.2
        have hxv : B x.1 v = 0 := by
          rw [hBsym]
          have h0 : φ x.1 0 = 0 := congrFun hxker 0
          dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk] at h0
          simp only [↓reduceIte] at h0
          exact h0
        have hxw : B x.1 w = 0 := by
          rw [hBsym]
          have h1 : φ x.1 1 = 0 := congrFun hxker 1
          dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk] at h1
          have h10 : ¬ ((1 : Fin 2) = 0) := by decide
          simp only [h10, ↓reduceIte] at h1
          exact h1
        apply hnd x.1
        intro u
        let y : V := u + B w u • v + B v u • w
        have hyW : y ∈ W := by
          change φ y = 0
          funext i
          fin_cases i
          · change B v y = 0
            simp only [y, map_add, map_smul, halt v, hvw, smul_eq_mul, mul_zero, add_zero, mul_one]
            exact CharTwo.add_self_eq_zero _
          · change B w y = 0
            simp only [y, map_add, map_smul, hwv, halt w, smul_eq_mul, mul_zero, add_zero, mul_one]
            exact CharTwo.add_self_eq_zero _
        have hxy0 : B x.1 y = 0 := hx ⟨y, hyW⟩
        have hexp : B x.1 y = B x.1 u := by
          dsimp only [y]
          simp [map_add, map_smul, hxv, hxw]
        rw [← hexp]; exact hxy0
      have hW_eq : Module.finrank (ZMod 2) W = d - 2 := by
        dsimp only [W]; omega
      have hW_lt : Module.finrank (ZMod 2) W < d := by omega
      have hW_even := ih (Module.finrank (ZMod 2) W) hW_lt W rfl BW hBW_alt hBW_nd
      omega

private lemma t12_classify_profile (P : SimplyConnectedMod2Profile) :
    (classifyDim2To7 P = .mod2Sphere P.n ∧
      (∀ i : ℕ, 0 < i → i < P.n → P.b i = 0)) ∨
    (classifyDim2To7 P = .mod2CP2 ∧
      P.n = 4 ∧ P.b 2 = 1) ∨
    (classifyDim2To7 P = .mod2CP3 ∧
      P.n = 6 ∧ P.b 2 = 1 ∧ P.b 3 = 0 ∧ P.b 4 = 1 ∧ P.u2_nonzero = true) ∨
    (classifyDim2To7 P = .polyProjection ∧
      ((P.n = 5 ∧ 2 ≤ P.b 2 ∧ P.b 4 = 0) ∨
       (P.n = 6 ∧ 2 ≤ P.b 3 ∧ P.b 5 = 0) ∨
       (P.n = 7 ∧ 2 ≤ P.b 3) ∨
       (P.n = 7 ∧ P.b 3 = 1 ∧ P.b 4 = 1 ∧ P.dc_zero = true))) ∨
    (classifyDim2To7 P = .rankTwoTrace 3 ∧
      P.n = 5 ∧ P.b 2 = 1 ∧ P.b 3 = 1 ∧ P.b 4 = 0) ∨
    (classifyDim2To7 P = .rankTwoTrace 4 ∧
      P.n = 6 ∧ P.b 2 = 1 ∧ P.b 3 = 0 ∧ P.b 4 = 1 ∧ P.u2_nonzero = false) ∨
    (classifyDim2To7 P = .dim7CJY ∧
      P.n = 7 ∧ P.b 2 = 1 ∧ P.b 3 = 1 ∧ P.b 4 = 1 ∧ P.b 5 = 1 ∧
      P.b 6 = 0 ∧ P.dc_zero = false) := by
  have hdim : P.n = 2 ∨ P.n = 3 ∨ P.n = 4 ∨ P.n = 5 ∨ P.n = 6 ∨ P.n = 7 := by
    have := P.dim_ge; have := P.dim_le; omega
  rcases hdim with h2 | h3 | h4 | h5 | h6 | h7
  · left
    refine ⟨by simp [classifyDim2To7, h2], ?_⟩
    intro i hi1 hi2
    have hi : i = 1 := by omega
    subst hi; exact P.b1
  · left
    refine ⟨by simp [classifyDim2To7, h3], ?_⟩
    intro i hi1 hi2
    have hpd2 : P.b 2 = P.b 1 := by simpa [h3] using P.poincare 2 (by omega)
    have : i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl
    · exact P.b1
    · rw [hpd2, P.b1]
  · have hb2le : P.b 2 ≤ 1 := P.monogenic_dim4 h4
    have hpd3 : P.b 3 = P.b 1 := by simpa [h4] using P.poincare 3 (by omega)
    by_cases hb20 : P.b 2 = 0
    · left
      refine ⟨by simp [classifyDim2To7, h4, hb20], ?_⟩
      intro i hi1 hi2
      have : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl
      · exact P.b1
      · exact hb20
      · rw [hpd3, P.b1]
    · right; left
      refine ⟨by simp [classifyDim2To7, h4, hb20], h4, by omega⟩
  · have hpd3 : P.b 3 = P.b 2 := by simpa [h5] using P.poincare 3 (by omega)
    have hpd4 : P.b 4 = P.b 1 := by simpa [h5] using P.poincare 4 (by omega)
    have hb40 : P.b 4 = 0 := by rw [hpd4, P.b1]
    by_cases hb20 : P.b 2 = 0
    · left
      refine ⟨by simp [classifyDim2To7, h5, hb20], ?_⟩
      intro i hi1 hi2
      have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact P.b1
      · exact hb20
      · rw [hpd3, hb20]
      · exact hb40
    · by_cases hb21 : P.b 2 = 1
      · right; right; right; right; left
        refine ⟨by simp [classifyDim2To7, h5, hb21], h5, hb21, by rw [hpd3, hb21], hb40⟩
      · right; right; right; left
        refine ⟨by simp [classifyDim2To7, h5, hb20, hb21], Or.inl ⟨h5, by omega, hb40⟩⟩
  · have hwu : P.b 3 % 2 = 0 := P.wu_dim6 h6
    have hpd4 : P.b 4 = P.b 2 := by simpa [h6] using P.poincare 4 (by omega)
    have hpd5 : P.b 5 = P.b 1 := by simpa [h6] using P.poincare 5 (by omega)
    have hb50 : P.b 5 = 0 := by rw [hpd5, P.b1]
    by_cases hb3ge : 2 ≤ P.b 3
    · right; right; right; left
      refine ⟨by simp [classifyDim2To7, h6, hb3ge], Or.inr (Or.inl ⟨h6, hb3ge, hb50⟩)⟩
    · have hb30 : P.b 3 = 0 := by omega
      have hb2le : P.b 2 ≤ 1 := P.monogenic_dim6 h6 hb30
      by_cases hb20 : P.b 2 = 0
      · left
        refine ⟨by simp [classifyDim2To7, h6, hb3ge, hb20], ?_⟩
        intro i hi1 hi2
        have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl
        · exact P.b1
        · exact hb20
        · exact hb30
        · rw [hpd4, hb20]
        · exact hb50
      · have hb21 : P.b 2 = 1 := by omega
        have hb41 : P.b 4 = 1 := by rw [hpd4, hb21]
        cases hu2 : P.u2_nonzero
        · right; right; right; right; right; left
          refine ⟨by simp [classifyDim2To7, h6, hb3ge, hb20, hu2], h6, hb21, hb30, hb41, rfl⟩
        · right; right; left
          refine ⟨by simp [classifyDim2To7, h6, hb3ge, hb20, hu2], h6, hb21, hb30, hb41, rfl⟩
  · have huct : P.b 2 ≤ P.b 3 := P.uct_dim7 h7
    have hpd4 : P.b 4 = P.b 3 := by simpa [h7] using P.poincare 4 (by omega)
    have hpd5 : P.b 5 = P.b 2 := by simpa [h7] using P.poincare 5 (by omega)
    have hpd6 : P.b 6 = P.b 1 := by simpa [h7] using P.poincare 6 (by omega)
    have hb60 : P.b 6 = 0 := by rw [hpd6, P.b1]
    by_cases hb30 : P.b 3 = 0
    · have hb20 : P.b 2 = 0 := by omega
      left
      refine ⟨by simp [classifyDim2To7, h7, hb30], ?_⟩
      intro i hi1 hi2
      have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · exact P.b1
      · exact hb20
      · exact hb30
      · rw [hpd4, hb30]
      · rw [hpd5, hb20]
      · exact hb60
    · by_cases hb3ge : 2 ≤ P.b 3
      · right; right; right; left
        refine ⟨by simp [classifyDim2To7, h7, hb30, hb3ge], Or.inr (Or.inr (Or.inl ⟨h7, hb3ge⟩))⟩
      · have hb31 : P.b 3 = 1 := by omega
        have hb41 : P.b 4 = 1 := by rw [hpd4, hb31]
        cases hdc : P.dc_zero
        · have hb21 : P.b 2 = 1 := P.dim7_dc_requires_r1 h7 hb31 hdc
          have hb51 : P.b 5 = 1 := by rw [hpd5, hb21]
          right; right; right; right; right; right
          refine ⟨by simp [classifyDim2To7, h7, hb30, hb3ge, hdc],
            h7, hb21, hb31, hb41, hb51, hb60, rfl⟩
        · right; right; right; left
          refine ⟨by simp [classifyDim2To7, h7, hb30, hb3ge, hdc],
            Or.inr (Or.inr (Or.inr ⟨h7, hb31, hb41, rfl⟩))⟩

theorem t12_dim2_to_7_exhaustive_routing_and_theorem2_assembly :
    (∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
      (B : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2),
      (∀ x : V, B x x = 0) →
      (∀ x : V, (∀ y : V, B x y = 0) → x = 0) →
      Module.finrank (ZMod 2) V % 2 = 0) ∧
    (∀ P : SimplyConnectedMod2Profile,
      (classifyDim2To7 P = .mod2Sphere P.n ∧
        (∀ i : ℕ, 0 < i → i < P.n → P.b i = 0)) ∨
      (classifyDim2To7 P = .mod2CP2 ∧
        P.n = 4 ∧ P.b 2 = 1) ∨
      (classifyDim2To7 P = .mod2CP3 ∧
        P.n = 6 ∧ P.b 2 = 1 ∧ P.b 3 = 0 ∧ P.b 4 = 1 ∧ P.u2_nonzero = true) ∨
      (classifyDim2To7 P = .polyProjection ∧
        ((P.n = 5 ∧ 2 ≤ P.b 2 ∧ P.b 4 = 0) ∨
         (P.n = 6 ∧ 2 ≤ P.b 3 ∧ P.b 5 = 0) ∨
         (P.n = 7 ∧ 2 ≤ P.b 3) ∨
         (P.n = 7 ∧ P.b 3 = 1 ∧ P.b 4 = 1 ∧ P.dc_zero = true))) ∨
      (classifyDim2To7 P = .rankTwoTrace 3 ∧
        P.n = 5 ∧ P.b 2 = 1 ∧ P.b 3 = 1 ∧ P.b 4 = 0) ∨
      (classifyDim2To7 P = .rankTwoTrace 4 ∧
        P.n = 6 ∧ P.b 2 = 1 ∧ P.b 3 = 0 ∧ P.b 4 = 1 ∧ P.u2_nonzero = false) ∨
      (classifyDim2To7 P = .dim7CJY ∧
        P.n = 7 ∧ P.b 2 = 1 ∧ P.b 3 = 1 ∧ P.b 4 = 1 ∧ P.b 5 = 1 ∧
        P.b 6 = 0 ∧ P.dc_zero = false)) ∧
    (∀ {Manifold : Type} (ctx : Theorem2Context Manifold) (N : Manifold),
      ((2 ≤ ctx.dim N ∧ ctx.dim N ≤ 7 ∧ ctx.HasFinitePi1 N) →
        ctx.HasInfinitelyManyGeodesics N) ∧
      (ctx.dim N = 3 → ctx.HasInfinitelyManyGeodesics N)) := by
  refine ⟨?_, t12_classify_profile, ?_⟩
  · intro V _ _ _ B halt hnd
    exact t12_wu_alternating_even_aux (Module.finrank (ZMod 2) V) V rfl B halt hnd
  · intro Manifold ctx N
    have hpart1 : (2 ≤ ctx.dim N ∧ ctx.dim N ≤ 7 ∧ ctx.HasFinitePi1 N) →
        ctx.HasInfinitelyManyGeodesics N := by
      rintro ⟨h2, h7, hfin⟩
      apply ctx.cover_descent (ctx.finite_pi1_cover hfin)
      by_cases hmon : ctx.IsRationallyMonogenic (ctx.UniversalCover N)
      · have hcl := t12_classify_profile (ctx.profileOf N h2 h7 hfin hmon)
        have hdim := ctx.profile_dim N h2 h7 hfin hmon
        rcases hcl with ⟨hbr, _⟩ | ⟨hbr, _⟩ | ⟨hbr, _⟩ | ⟨hbr, _⟩ | ⟨hbr, _⟩ | ⟨hbr, _⟩ | ⟨hbr, _⟩
        · rw [hdim] at hbr
          exact ctx.branch_mod2_cross h2 h7 hfin hmon (Or.inl hbr)
        · exact ctx.branch_mod2_cross h2 h7 hfin hmon (Or.inr (Or.inl hbr))
        · exact ctx.branch_mod2_cross h2 h7 hfin hmon (Or.inr (Or.inr hbr))
        · exact ctx.branch_unbounded_f2_betti h2 h7 hfin hmon (Or.inl hbr)
        · exact ctx.branch_unbounded_f2_betti h2 h7 hfin hmon (Or.inr (Or.inl hbr))
        · exact ctx.branch_unbounded_f2_betti h2 h7 hfin hmon (Or.inr (Or.inr (Or.inl hbr)))
        · exact ctx.branch_unbounded_f2_betti h2 h7 hfin hmon (Or.inr (Or.inr (Or.inr hbr)))
      · exact ctx.vps_gromoll_meyer h2 h7 hfin hmon
    refine ⟨hpart1, ?_⟩
    intro h3
    by_cases hfin : ctx.HasFinitePi1 N
    · exact hpart1 ⟨by omega, by omega, hfin⟩
    · exact ctx.dim3_infinite_pi1 h3 hfin

end ReversibleFinsler
