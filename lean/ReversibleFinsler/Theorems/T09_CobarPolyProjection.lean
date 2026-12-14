-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReversibleFinsler.Core.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Ring

@[expose] public section

namespace ReversibleFinsler

/-!
# Proof of T09 — Minimal Cobar Hochschild Descent and Polynomial Projection
-/

private lemma t09_pow_mem_deg {A : Type*} [Ring A] [Algebra (ZMod 2) A]
    (deg : ℕ → Submodule (ZMod 2) A)
    (h_one : (1 : A) ∈ deg 0)
    (h_mul : ∀ {p q : ℕ} {x y : A}, x ∈ deg p → y ∈ deg q → x * y ∈ deg (p + q))
    {x : A} {h : ℕ} (hx : x ∈ deg h) :
    ∀ k : ℕ, x ^ k ∈ deg (k * h) := by
  intro k
  induction k with
  | zero => simpa using h_one
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact h_mul ih hx

private lemma t09_d_one {A : Type*} [Ring A] [Algebra (ZMod 2) A]
    (d : A →ₗ[ZMod 2] A)
    (h_leibniz : ∀ x y : A, d (x * y) = d x * y + x * d y) :
    d 1 = 0 := by
  have h := h_leibniz 1 1
  rw [mul_one, mul_one, one_mul] at h
  have : d 1 + d 1 = d 1 + 0 := by rw [← h, add_zero]
  exact add_left_cancel this

private lemma t09_add_self_zmod2 {R : Type*} [AddCommGroup R] [Module (ZMod 2) R] (x : R) :
    x + x = 0 := by
  calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = ((1 : ZMod 2) + 1) • x := (add_smul 1 1 x).symm
    _ = (0 : ZMod 2) • x := by rw [show (1 : ZMod 2) + 1 = 0 by decide]
    _ = 0 := zero_smul _ _

private lemma t09_d_pow {A : Type*} [Ring A] [Algebra (ZMod 2) A]
    (d : A →ₗ[ZMod 2] A)
    (h_leibniz : ∀ x y : A, d (x * y) = d x * y + x * d y)
    {x : A} (hx : d x = 0) :
    ∀ k : ℕ, d (x ^ k) = 0 := by
  intro k
  induction k with
  | zero => simpa using t09_d_one d h_leibniz
  | succ k ih =>
    rw [pow_succ, h_leibniz, ih, hx, zero_mul, mul_zero, add_zero]

private lemma t09_hochschild_descent
    {A Z : Type*} [Ring A] [Algebra (ZMod 2) A]
    [AddCommGroup Z] [Module (ZMod 2) Z]
    (d : A →ₗ[ZMod 2] A) (ϑ : A →ₗ[ZMod 2] Z)
    (hd : ∀ a : A, ϑ (d a) = 0)
    (hc : ∀ x y : A, ϑ (commutator2 x y) = 0) :
    ∃! ϑbar : (A ⧸ hochschildB0 d) →ₗ[ZMod 2] Z,
      ∀ a : A, ϑbar (Submodule.Quotient.mk a) = ϑ a := by
  have hle : hochschildB0 d ≤ LinearMap.ker ϑ := by
    unfold hochschildB0
    refine sup_le ?_ ?_
    · rintro _ ⟨a, rfl⟩
      exact hd a
    · rw [Submodule.span_le]
      rintro _ ⟨x, y, rfl⟩
      exact hc x y
  refine ⟨Submodule.liftQ (hochschildB0 d) ϑ hle, fun a => rfl, ?_⟩
  intro g hg
  apply LinearMap.ext
  intro q
  refine Quotient.inductionOn' q fun a => hg a

theorem t09_minimal_cobar_hochschild_descent_and_poly_projection :
    (∀ {A Z : Type} [Ring A] [Algebra (ZMod 2) A]
      [AddCommGroup Z] [Module (ZMod 2) Z]
      (d : A →ₗ[ZMod 2] A) (ϑ : A →ₗ[ZMod 2] Z),
      (∀ a : A, ϑ (d a) = 0) →
      (∀ x y : A, ϑ (commutator2 x y) = 0) →
      ∃! ϑbar : (A ⧸ hochschildB0 d) →ₗ[ZMod 2] Z,
        ∀ a : A, ϑbar (Submodule.Quotient.mk a) = ϑ a) ∧
    (∀ {A : Type} [Ring A] [Algebra (ZMod 2) A]
      (deg : ℕ → Submodule (ZMod 2) A)
      (_h_one : (1 : A) ∈ deg 0)
      (_h_mul : ∀ {p q : ℕ} {x y : A}, x ∈ deg p → y ∈ deg q → x * y ∈ deg (p + q))
      (d : A →ₗ[ZMod 2] A)
      (_h_leibniz : ∀ x y : A, d (x * y) = d x * y + x * d y)
      (φ : A →ₐ[ZMod 2] BasePoly)
      (_h_φ_d : ∀ a : A, φ (d a) = 0)
      (x₁ x₂ : A) (h₁ h₂ : ℕ),
      1 ≤ h₁ → 1 ≤ h₂ →
      x₁ ∈ deg h₁ → x₂ ∈ deg h₂ →
      d x₁ = 0 → d x₂ = 0 →
      φ x₁ = MvPolynomial.X 0 → φ x₂ = MvPolynomial.X 1 →
      ∀ m : ℕ,
        let word : Fin (m + 1) → A :=
          fun r => x₁ ^ (r.1 * h₂) * x₂ ^ ((m - r.1) * h₁)
        (∀ r : Fin (m + 1), word r ∈ deg (m * h₁ * h₂) ∧ d (word r) = 0) ∧
        LinearIndependent (ZMod 2) (fun r : Fin (m + 1) =>
          (Submodule.Quotient.mk (word r) : A ⧸ hochschildB0 d))) := by
  refine ⟨?_, ?_⟩
  · intro A Z _ _ _ _ d ϑ hd hc
    exact t09_hochschild_descent d ϑ hd hc
  · intro A _ _ deg h_one h_mul d h_leibniz φ h_φ_d x₁ x₂ h₁ h₂ hh₁ hh₂ hx₁ hx₂ hdx₁ hdx₂
      hφ₁ hφ₂ m
    dsimp only
    let word : Fin (m + 1) → A := fun r => x₁ ^ (r.1 * h₂) * x₂ ^ ((m - r.1) * h₁)
    refine ⟨?_, ?_⟩
    · intro r
      refine ⟨?_, ?_⟩
      · have hdeg : r.1 * h₂ * h₁ + (m - r.1) * h₁ * h₂ = m * h₁ * h₂ := by
          have hr : r.1 ≤ m := Nat.le_of_lt_succ r.2
          have h1 : r.1 * h₂ * h₁ = r.1 * (h₁ * h₂) := by ring
          have h2 : (m - r.1) * h₁ * h₂ = (m - r.1) * (h₁ * h₂) := by ring
          have h3 : m * h₁ * h₂ = m * (h₁ * h₂) := by ring
          rw [h1, h2, h3, ← Nat.add_mul, Nat.add_sub_of_le hr]
        rw [← hdeg]
        exact h_mul (t09_pow_mem_deg deg h_one h_mul hx₁ (r.1 * h₂))
          (t09_pow_mem_deg deg h_one h_mul hx₂ ((m - r.1) * h₁))
      · rw [h_leibniz, t09_d_pow d h_leibniz hdx₁, t09_d_pow d h_leibniz hdx₂,
          zero_mul, mul_zero, add_zero]
    · have hφ_comm : ∀ x y : A, φ.toLinearMap (commutator2 x y) = 0 := by
        intro x y
        change φ (x * y + y * x) = 0
        rw [map_add, map_mul, map_mul, mul_comm (φ y) (φ x)]
        exact t09_add_self_zmod2 _
      rcases t09_hochschild_descent d φ.toLinearMap h_φ_d hφ_comm with ⟨φbar, hφbar, _⟩
      apply LinearIndependent.of_comp φbar
      rw [Fintype.linearIndependent_iff]
      intro c hc r
      have hφ_word : ∀ s : Fin (m + 1),
          φbar (Submodule.Quotient.mk (word s)) =
            MvPolynomial.monomial
              (Finsupp.single (0 : Fin 2) (s.1 * h₂) +
               Finsupp.single (1 : Fin 2) ((m - s.1) * h₁)) (1 : ZMod 2) := by
        intro s
        rw [hφbar]
        change φ (x₁ ^ (s.1 * h₂) * x₂ ^ ((m - s.1) * h₁)) = _
        rw [map_mul, map_pow, map_pow, hφ₁, hφ₂, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
      let expOf : Fin (m + 1) → (Fin 2 →₀ ℕ) :=
        fun s => Finsupp.single (0 : Fin 2) (s.1 * h₂) +
          Finsupp.single (1 : Fin 2) ((m - s.1) * h₁)
      have hexp_inj : Function.Injective expOf := by
        intro s₁ s₂ heq
        have h0 := congrFun (congrArg DFunLike.coe heq) (0 : Fin 2)
        have h10 : ¬ ((1 : Fin 2) = 0) := by decide
        simp only [expOf, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_apply,
          h10, ↓reduceIte, add_zero] at h0
        have hval : s₁.1 = s₂.1 := Nat.eq_of_mul_eq_mul_right (by omega) h0
        exact Fin.ext hval
      have hcoeff := congrArg (fun p : BasePoly => p.coeff (expOf r)) hc
      have hzero : (0 : BasePoly).coeff (expOf r) = 0 := rfl
      simp only [Function.comp_apply, hzero, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_smul, smul_eq_mul] at hcoeff
      have hsum_eval : ∑ s : Fin (m + 1),
          c s * (φbar (Submodule.Quotient.mk (x₁ ^ (s.1 * h₂) * x₂ ^ ((m - s.1) * h₁)))).coeff (expOf r) =
          c r := by
        rw [Finset.sum_eq_single r]
        · have hw := hφ_word r; dsimp only [word] at hw
          rw [hw, MvPolynomial.coeff_monomial]; simp [expOf]
        · intro s _ hs
          have hw := hφ_word s; dsimp only [word] at hw
          rw [hw, MvPolynomial.coeff_monomial]
          have hne : expOf s ≠ expOf r := fun h => hs (hexp_inj h)
          simp [expOf, hne]
        · intro h; exact absurd (Finset.mem_univ r) h
      rw [hsum_eval] at hcoeff
      exact hcoeff

end ReversibleFinsler
