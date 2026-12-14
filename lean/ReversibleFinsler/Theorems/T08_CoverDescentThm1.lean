-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReversibleFinsler.Core.Basic
import Mathlib.Data.Set.Finite.Basic

@[expose] public section

namespace ReversibleFinsler

/-!
# Proof of T08 — Finite-Cover Geodesic Descent and Theorem 1 Assembly
-/

private lemma t08_eq_rec_cancel {α : Type*} {F : α → Type*} {a b c : α}
    (ha : a = c) (hb : b = c) (x : F a) (y : F b)
    (h : ha ▸ x = hb ▸ y) :
    (ha.trans hb.symm) ▸ x = y := by
  subst ha; subst hb; exact h

theorem t08_finite_cover_descent_and_theorem1_assembly :
    (∀ {Up Down : Type} (C : CoverGeodesicSystem Up Down),
      (∀ c : Down, (C.proj ⁻¹' {c}).Finite ∧ (C.proj ⁻¹' {c}).ncard ≤ C.s) ∧
      (∀ U : Set Up, U.Infinite → (C.proj '' U).Infinite)) ∧
    (∀ {Manifold : Type} (ctx : Theorem1Context Manifold),
      (∀ M N : Manifold, ∀ P : CROSSModel,
        P.valid → ctx.IsFiniteCover M N → ctx.IsSimplyConnected M →
        (ctx.HasMod2EquivTo M P ∨ ctx.HasMod2EquivFrom P M) →
        ctx.HasInfinitelyManyGeodesics N) ∧
      (∀ M N : Manifold, ∀ P : CROSSModel,
        P.valid → ctx.IsFiniteCover M N → ctx.IsSimplyConnected M →
        (ctx.IsCROSS M P ∨
         ctx.IsHomotopyEquivToCROSS M P ∨
         (∃ n : ℕ, 2 ≤ n ∧ P = .sphere n ∧ ctx.HasMod2CohomRingOf M (.sphere n)) ∨
         (∃ m : ℕ, 1 ≤ m ∧ P = .cp m ∧ ctx.HasMod2CohomRingOf M (.cp m)) ∨
         (P = .hp 2 ∧ ctx.HasMod2CohomRingOf M (.hp 2)) ∨
         (P = .op2 ∧ ctx.HasMod2CohomRingOf M .op2)) →
        ctx.HasInfinitelyManyGeodesics N)) := by
  refine ⟨?_, ?_⟩
  · intro Up Down C
    have hfib : ∀ c : Down, (C.proj ⁻¹' {c}).Finite ∧ (C.proj ⁻¹' {c}).ncard ≤ C.s := by
      intro c
      let φ : ↥(C.proj ⁻¹' {c}) → C.Fiber c := fun γ =>
        (Set.mem_singleton_iff.mp γ.2) ▸ C.liftStart γ.1
      have hφ_inj : Function.Injective φ := by
        intro γ₁ γ₂ heq
        apply Subtype.ext
        have h1 : C.proj γ₁.1 = c := Set.mem_singleton_iff.mp γ₁.2
        have h2 : C.proj γ₂.1 = c := Set.mem_singleton_iff.mp γ₂.2
        exact C.liftStart_injective_on_fiber (h1.trans h2.symm)
          (t08_eq_rec_cancel h1 h2 (C.liftStart γ₁.1) (C.liftStart γ₂.1) heq)
      have _ : Finite (C.Fiber c) := C.fiberFinite c
      have _ : Finite ↥(C.proj ⁻¹' {c}) := Finite.of_injective φ hφ_inj
      refine ⟨Set.toFinite _, ?_⟩
      rw [Set.ncard_def]
      exact le_trans (Nat.card_le_card_of_injective φ hφ_inj) (C.fiberCardLe c)
    refine ⟨hfib, ?_⟩
    intro U hU_inf hImg_fin
    have hsub : U ⊆ ⋃ c ∈ C.proj '' U, C.proj ⁻¹' {c} := by
      intro u hu
      exact Set.mem_biUnion ⟨u, hu, rfl⟩ rfl
    have hunion_fin : (⋃ c ∈ C.proj '' U, C.proj ⁻¹' {c}).Finite :=
      hImg_fin.biUnion fun c _ => (hfib c).1
    exact hU_inf (hunion_fin.subset hsub)
  · intro Manifold ctx
    have hmain : ∀ M N : Manifold, ∀ P : CROSSModel,
        P.valid → ctx.IsFiniteCover M N → ctx.IsSimplyConnected M →
        (ctx.HasMod2EquivTo M P ∨ ctx.HasMod2EquivFrom P M) →
        ctx.HasInfinitelyManyGeodesics N := by
      intro M N P hP hcov hsc hor
      apply ctx.cover_descent hcov
      rcases hor with hto | hfrom
      · exact ctx.forward_transfer hP hsc hto
      · exact ctx.reverse_transfer hP hsc hfrom
    refine ⟨hmain, ?_⟩
    intro M N P hP hcov hsc hcases
    rcases hcases with hcross | hhom | ⟨n, hn, rfl, hsph⟩ | ⟨m, hm, rfl, hcp⟩ | ⟨rfl, hhp2⟩ | ⟨rfl, hop2⟩
    · exact hmain M N P hP hcov hsc (Or.inl (ctx.cross_self hcross))
    · exact hmain M N P hP hcov hsc (Or.inl (ctx.homotopy_realize hhom))
    · exact hmain M N (.sphere n) hP hcov hsc (Or.inl (ctx.sphere_realize hn hsc hsph))
    · exact hmain M N (.cp m) hP hcov hsc (Or.inl (ctx.cp_realize hm hsc hcp))
    · exact hmain M N (.hp 2) hP hcov hsc (Or.inr (ctx.hp2_realize hsc hhp2))
    · exact hmain M N .op2 hP hcov hsc (Or.inr (ctx.op2_realize hsc hop2))

end ReversibleFinsler
