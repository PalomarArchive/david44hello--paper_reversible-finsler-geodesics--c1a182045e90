-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReversibleFinsler.Core.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace ReversibleFinsler

/-!
# Proof of T10 — Rank-Two Differential-Operator Hochschild Trace over `𝔽₂[x², y]`
-/

private lemma t10_add_self {R : Type*} [AddCommGroup R] [Module (ZMod 2) R] (x : R) :
    x + x = 0 := by
  calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = ((1 : ZMod 2) + 1) • x := (add_smul 1 1 x).symm
    _ = (0 : ZMod 2) • x := by rw [show (1 : ZMod 2) + 1 = 0 by decide]
    _ = 0 := zero_smul _ _

private lemma t10_matA_sq :
    matA * matA = (MvPolynomial.X (0 : Fin 2) : BasePoly) • (1 : Matrix (Fin 2) (Fin 2) BasePoly) := by
  apply Matrix.ext; intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [matA]

private lemma t10_matA_pow_even (r : ℕ) :
    matA ^ (2 * r) =
      ((MvPolynomial.X (0 : Fin 2) : BasePoly) ^ r) • (1 : Matrix (Fin 2) (Fin 2) BasePoly) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) = 2 * r + 2 by omega, pow_add, ih, pow_two, t10_matA_sq,
      smul_mul_assoc, mul_smul_comm, Matrix.one_mul, smul_smul, pow_succ]

private lemma t10_matA_pow_odd (r : ℕ) :
    matA ^ (2 * r + 1) = ((MvPolynomial.X (0 : Fin 2) : BasePoly) ^ r) • matA := by
  rw [pow_succ, t10_matA_pow_even, smul_mul_assoc, Matrix.one_mul]

private lemma t10_matZ_apply (q : ℕ) (i j : Fin 2) :
    matZ q i j = (if i = j then (MvPolynomial.X (1 : Fin 2) : BasePoly) else 0) + matDq q i j := by
  simp [matZ, Matrix.one_apply]

private noncomputable def t10_matZ3_closed (j : ℕ) : Matrix (Fin 2) (Fin 2) BasePoly :=
  Matrix.of ![![(MvPolynomial.X (1 : Fin 2) : BasePoly) ^ j, 0],
    ![0, (MvPolynomial.X (1 : Fin 2) + MvPolynomial.X (0 : Fin 2)) ^ j]]

private lemma t10_matZ3_pow (j : ℕ) : matZ 3 ^ j = t10_matZ3_closed j := by
  induction j with
  | zero =>
    apply Matrix.ext; intro i k
    fin_cases i <;> fin_cases k <;> simp [t10_matZ3_closed]
  | succ j ih =>
    rw [pow_succ, ih]
    apply Matrix.ext; intro i k
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases k <;>
      simp [t10_matZ3_closed, t10_matZ_apply, matDq, pow_succ]

private noncomputable def t10_matZ4_closed (j : ℕ) : Matrix (Fin 2) (Fin 2) BasePoly :=
  Matrix.of ![![(MvPolynomial.X (1 : Fin 2) : BasePoly) ^ j,
      (j : BasePoly) * (MvPolynomial.X (1 : Fin 2) : BasePoly) ^ (j - 1) *
        (MvPolynomial.X (0 : Fin 2) : BasePoly) ^ 2],
    ![0, (MvPolynomial.X (1 : Fin 2) : BasePoly) ^ j]]

private lemma t10_matZ4_pow (j : ℕ) (hj : 1 ≤ j) : matZ 4 ^ j = t10_matZ4_closed j := by
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      apply Matrix.ext; intro i k
      fin_cases i <;> fin_cases k <;> simp [t10_matZ4_closed, t10_matZ_apply, matDq]
    | succ j' =>
      have ih' := ih (by omega)
      rw [pow_succ, ih']
      apply Matrix.ext; intro i k
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases k
      · simp [t10_matZ4_closed, t10_matZ_apply, matDq, pow_succ]
      · simp [t10_matZ4_closed, t10_matZ_apply, matDq,
          show (j' + 1 + 1 : ℕ) - 1 = j' + 1 by omega,
          show (j' + 1 : ℕ) - 1 = j' by omega, pow_succ]
        ring
      · simp [t10_matZ4_closed, t10_matZ_apply, matDq]
      · simp [t10_matZ4_closed, t10_matZ_apply, matDq, pow_succ]

private lemma t10_rel_zero (q : ℕ) (hq : q = 3 ∨ q = 4) :
    rankTwoRep q (commutator2 cobarA cobarZ + cobarA ^ q) = 0 := by
  have hrepA : rankTwoRep q cobarA = matA := by simp [rankTwoRep, cobarA]
  have hrepZ : rankTwoRep q cobarZ = matZ q := by simp [rankTwoRep, cobarZ]
  unfold commutator2
  rw [map_add, map_add, map_mul, map_mul, map_pow, hrepA, hrepZ]
  have htwo : (2 : BasePoly) = 0 := by
    rw [show (2 : BasePoly) = 1 + 1 by ring]; exact t10_add_self 1
  rcases hq with rfl | rfl
  · have hA3 : matA ^ 3 = (MvPolynomial.X (0 : Fin 2) : BasePoly) • matA := by
      simpa using t10_matA_pow_odd 1
    rw [hA3]
    apply Matrix.ext; intro i j
    simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp [matA, t10_matZ_apply, matDq] <;> ring_nf <;> simp [htwo]
  · have hA4 : matA ^ 4 = ((MvPolynomial.X (0 : Fin 2) : BasePoly) ^ 2) •
        (1 : Matrix (Fin 2) (Fin 2) BasePoly) := by
      simpa using t10_matA_pow_even 2
    rw [hA4]
    apply Matrix.ext; intro i j
    simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp [matA, t10_matZ_apply, matDq] <;> ring_nf <;> simp [htwo]

private lemma t10_trace_commutator (q : ℕ) (u v : FreeAlgebra (ZMod 2) (Fin 3)) :
    rankTwoTrace q (commutator2 u v) = 0 := by
  unfold rankTwoTrace commutator2
  rw [map_add, map_mul, map_mul, Matrix.trace_add, Matrix.trace_mul_comm]
  exact t10_add_self _

private lemma t10_monomial_pow_eq (a b : ℕ) :
    (MvPolynomial.X (0 : Fin 2) : BasePoly) ^ a * (MvPolynomial.X (1 : Fin 2) : BasePoly) ^ b =
      MvPolynomial.monomial
        (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b) (1 : ZMod 2) := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one]

private lemma t10_odd_natCast (j : ℕ) (hj : j % 2 = 1) : (j : BasePoly) = 1 := by
  have h1 : (j : ZMod 2) = 1 := by
    rw [← ZMod.natCast_mod, hj]; simp
  calc (j : BasePoly) = MvPolynomial.C (j : ZMod 2) := by simp
    _ = MvPolynomial.C 1 := by rw [h1]
    _ = 1 := map_one _

private lemma t10_trace_q3_formula (i j : ℕ) (hj : j % 2 = 1) (hiq : (i + 3) % 2 = 1) :
    let P := rankTwoTrace 3 (cobarA ^ i * cobarZ ^ j)
    P.coeff
      (Finsupp.single (0 : Fin 2) ((i + 3 - 1) / 2) +
       Finsupp.single (1 : Fin 2) (j - 1)) = 1 ∧
    (∀ d : Fin 2 →₀ ℕ, j ≤ d 1 → P.coeff d = 0) := by
  dsimp only
  set r : ℕ := i / 2
  have hi_eq : i = 2 * r := by omega
  have hr1 : (i + 3 - 1) / 2 = r + 1 := by omega
  have hP_eq : rankTwoTrace 3 (cobarA ^ i * cobarZ ^ j) =
      ∑ k ∈ Finset.range j,
        ((j.choose (k + 1) : ZMod 2)) •
          MvPolynomial.monomial
            (Finsupp.single (0 : Fin 2) (r + (k + 1)) +
             Finsupp.single (1 : Fin 2) (j - (k + 1))) (1 : ZMod 2) := by
    unfold rankTwoTrace
    have hrepA : rankTwoRep 3 cobarA = matA := by simp [rankTwoRep, cobarA]
    have hrepZ : rankTwoRep 3 cobarZ = matZ 3 := by simp [rankTwoRep, cobarZ]
    rw [map_mul, map_pow, map_pow, hrepA, hrepZ, hi_eq, t10_matA_pow_even r, t10_matZ3_pow j,
      smul_mul_assoc, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    have htr : Matrix.trace (t10_matZ3_closed j) =
        (MvPolynomial.X 1 : BasePoly) ^ j + (MvPolynomial.X 1 + MvPolynomial.X 0) ^ j := by
      simp [t10_matZ3_closed, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    rw [htr]
    have hbin : (MvPolynomial.X (1 : Fin 2) + MvPolynomial.X (0 : Fin 2) : BasePoly) ^ j =
        ∑ k ∈ Finset.range (j + 1),
          (MvPolynomial.X 0 : BasePoly) ^ k * (MvPolynomial.X 1 : BasePoly) ^ (j - k) *
            (j.choose k : BasePoly) := by
      rw [add_comm, add_pow]
    rw [hbin, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    have hcancel : (MvPolynomial.X (1 : Fin 2) : BasePoly) ^ j +
        ((∑ k ∈ Finset.range j,
            (MvPolynomial.X 0 : BasePoly) ^ (k + 1) * (MvPolynomial.X 1 : BasePoly) ^ (j - (k + 1)) *
              (j.choose (k + 1) : BasePoly)) +
          (MvPolynomial.X 1 : BasePoly) ^ j) =
        ∑ k ∈ Finset.range j,
          (MvPolynomial.X 0 : BasePoly) ^ (k + 1) * (MvPolynomial.X 1 : BasePoly) ^ (j - (k + 1)) *
            (j.choose (k + 1) : BasePoly) := by
      have h0 : (MvPolynomial.X (1 : Fin 2) : BasePoly) ^ j + (MvPolynomial.X 1 : BasePoly) ^ j = 0 :=
        t10_add_self _
      calc _ = ((MvPolynomial.X 1 : BasePoly) ^ j + (MvPolynomial.X 1 : BasePoly) ^ j) +
            ∑ k ∈ Finset.range j,
              (MvPolynomial.X 0 : BasePoly) ^ (k + 1) * (MvPolynomial.X 1 : BasePoly) ^ (j - (k + 1)) *
                (j.choose (k + 1) : BasePoly) := by ring
        _ = _ := by rw [h0, zero_add]
    rw [hcancel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hmul : (MvPolynomial.X (0 : Fin 2) : BasePoly) ^ r *
        ((MvPolynomial.X 0 : BasePoly) ^ (k + 1) * (MvPolynomial.X 1 : BasePoly) ^ (j - (k + 1)) *
          (j.choose (k + 1) : BasePoly)) =
        (j.choose (k + 1) : BasePoly) *
          ((MvPolynomial.X 0 : BasePoly) ^ (r + (k + 1)) *
           (MvPolynomial.X 1 : BasePoly) ^ (j - (k + 1))) := by
      rw [pow_add]; ring
    rw [hmul, t10_monomial_pow_eq, ← map_natCast MvPolynomial.C, MvPolynomial.C_mul']
  rw [hP_eq, hr1]
  refine ⟨?_, ?_⟩
  · rw [MvPolynomial.coeff_sum]
    have h0mem : 0 ∈ Finset.range j := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single 0]
    · simp only [Nat.choose_one_right, zero_add, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
        ↓reduceIte, smul_eq_mul, mul_one]
      rw [← ZMod.natCast_mod, hj]; simp
    · intro k hk hk0
      simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
      have hne : Finsupp.single (0 : Fin 2) (r + (k + 1)) + Finsupp.single (1 : Fin 2) (j - (k + 1)) ≠
          Finsupp.single (0 : Fin 2) (r + 1) + Finsupp.single (1 : Fin 2) (j - 1) := by
        intro heq
        have h0 := congrFun (congrArg DFunLike.coe heq) (0 : Fin 2)
        have h10 : ¬ ((1 : Fin 2) = 0) := by decide
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_apply,
          h10, ↓reduceIte, add_zero] at h0
        omega
      simp only [hne, ↓reduceIte, mul_zero]
    · intro h; exact absurd h0mem h
  · intro d hd
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
    have hne : Finsupp.single (0 : Fin 2) (r + (k + 1)) + Finsupp.single (1 : Fin 2) (j - (k + 1)) ≠ d := by
      intro heq
      have h1 := congrFun (congrArg DFunLike.coe heq) (1 : Fin 2)
      have h01 : ¬ ((0 : Fin 2) = 1) := by decide
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_apply,
        h01, ↓reduceIte, zero_add] at h1
      omega
    simp only [hne, ↓reduceIte, mul_zero]

private lemma t10_trace_q4_formula (i j : ℕ) (hj : j % 2 = 1) (hiq : (i + 4) % 2 = 1) :
    let P := rankTwoTrace 4 (cobarA ^ i * cobarZ ^ j)
    P.coeff
      (Finsupp.single (0 : Fin 2) ((i + 4 - 1) / 2) +
       Finsupp.single (1 : Fin 2) (j - 1)) = 1 ∧
    (∀ d : Fin 2 →₀ ℕ, j ≤ d 1 → P.coeff d = 0) := by
  dsimp only
  set r : ℕ := i / 2
  have hi_eq : i = 2 * r + 1 := by omega
  have hr2 : (i + 4 - 1) / 2 = r + 2 := by omega
  have hP_eq : rankTwoTrace 4 (cobarA ^ i * cobarZ ^ j) =
      MvPolynomial.monomial
        (Finsupp.single (0 : Fin 2) (r + 2) + Finsupp.single (1 : Fin 2) (j - 1)) (1 : ZMod 2) := by
    unfold rankTwoTrace
    have hrepA : rankTwoRep 4 cobarA = matA := by simp [rankTwoRep, cobarA]
    have hrepZ : rankTwoRep 4 cobarZ = matZ 4 := by simp [rankTwoRep, cobarZ]
    rw [map_mul, map_pow, map_pow, hrepA, hrepZ, hi_eq, t10_matA_pow_odd r,
      t10_matZ4_pow j (by omega), smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
    have htr : Matrix.trace (matA * t10_matZ4_closed j) =
        (MvPolynomial.X (0 : Fin 2) : BasePoly) ^ 2 * (MvPolynomial.X (1 : Fin 2) : BasePoly) ^ (j - 1) := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply]
      simp [matA, t10_matZ4_closed, t10_odd_natCast j hj]
      ring
    rw [htr, ← mul_assoc, ← pow_add, t10_monomial_pow_eq]
  rw [hP_eq, hr2]
  refine ⟨by rw [MvPolynomial.coeff_monomial]; simp, ?_⟩
  intro d hd
  rw [MvPolynomial.coeff_monomial]
  have hne : Finsupp.single (0 : Fin 2) (r + 2) + Finsupp.single (1 : Fin 2) (j - 1) ≠ d := by
    intro heq
    have h1 := congrFun (congrArg DFunLike.coe heq) (1 : Fin 2)
    have h01 : ¬ ((0 : Fin 2) = 1) := by decide
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_apply,
      h01, ↓reduceIte, zero_add] at h1
    omega
  simp only [hne, ↓reduceIte]

private lemma t10_degreeOf_eq {P : BasePoly} {e : Fin 2 →₀ ℕ} {j : ℕ}
    (hj : 1 ≤ j) (he1 : e 1 = j - 1)
    (hcoeff : P.coeff e = 1)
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

private lemma t10_card_odd_range (N : ℕ) :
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

theorem t10_rank_two_differential_operator_hochschild_trace :
    ∀ q : ℕ, (q = 3 ∨ q = 4) →
      rankTwoRep q (commutator2 cobarA cobarZ + cobarA ^ q) = 0 ∧
      (∀ u v : FreeAlgebra (ZMod 2) (Fin 3), rankTwoTrace q (commutator2 u v) = 0) ∧
      (∀ i j : ℕ, j % 2 = 1 → (i + q) % 2 = 1 →
        let P := rankTwoTrace q (cobarA ^ i * cobarZ ^ j)
        P.coeff
          (Finsupp.single (0 : Fin 2) ((i + q - 1) / 2) +
           Finsupp.single (1 : Fin 2) (j - 1)) = 1 ∧
        (∀ d : Fin 2 →₀ ℕ, j ≤ d 1 → P.coeff d = 0) ∧
        MvPolynomial.degreeOf (1 : Fin 2) P = j - 1) ∧
      (∀ m : ℕ, 1 ≤ m →
        let S := (Finset.range (2 * m / (q - 1) + 1)).filter (fun j => j % 2 = 1)
        S.card = (2 * m / (q - 1) + 1) / 2 ∧
        (∀ j ∈ S, (2 * m - (q - 1) * j) + (q - 1) * j = 2 * m ∧
          ((2 * m - (q - 1) * j) + q) % 2 = 1) ∧
        LinearIndependent (ZMod 2) (fun j : S =>
          rankTwoTrace q (cobarA ^ (2 * m - (q - 1) * j.1) * cobarZ ^ j.1))) ∧
      (∀ K : ℕ, ∃ m : ℕ, 1 ≤ m ∧ K ≤ (2 * m / (q - 1) + 1) / 2) := by
  intro q hq
  have hlead : ∀ i j : ℕ, j % 2 = 1 → (i + q) % 2 = 1 →
      let P := rankTwoTrace q (cobarA ^ i * cobarZ ^ j)
      P.coeff
        (Finsupp.single (0 : Fin 2) ((i + q - 1) / 2) +
         Finsupp.single (1 : Fin 2) (j - 1)) = 1 ∧
      (∀ d : Fin 2 →₀ ℕ, j ≤ d 1 → P.coeff d = 0) ∧
      MvPolynomial.degreeOf (1 : Fin 2) P = j - 1 := by
    intro i j hj hiq
    dsimp only
    have hcore : (rankTwoTrace q (cobarA ^ i * cobarZ ^ j)).coeff
          (Finsupp.single (0 : Fin 2) ((i + q - 1) / 2) +
           Finsupp.single (1 : Fin 2) (j - 1)) = 1 ∧
        (∀ d : Fin 2 →₀ ℕ, j ≤ d 1 → (rankTwoTrace q (cobarA ^ i * cobarZ ^ j)).coeff d = 0) := by
      rcases hq with rfl | rfl
      · exact t10_trace_q3_formula i j hj hiq
      · exact t10_trace_q4_formula i j hj hiq
    refine ⟨hcore.1, hcore.2, ?_⟩
    exact t10_degreeOf_eq (by omega)
      (by simp [Finsupp.add_apply, Finsupp.single_eq_same])
      hcore.1 hcore.2
  refine ⟨t10_rel_zero q hq, t10_trace_commutator q, hlead, ?_, ?_⟩
  · intro m hm
    dsimp only
    set S := (Finset.range (2 * m / (q - 1) + 1)).filter (fun j => j % 2 = 1)
    have hS_props : ∀ j ∈ S, (2 * m - (q - 1) * j) + (q - 1) * j = 2 * m ∧
        ((2 * m - (q - 1) * j) + q) % 2 = 1 := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      have hjle : (q - 1) * j ≤ 2 * m := by
        rcases hq with rfl | rfl <;> omega
      refine ⟨by omega, ?_⟩
      rcases hq with rfl | rfl <;> omega
    refine ⟨t10_card_odd_range _, hS_props, ?_⟩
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
    have hsMax_odd : sMax.1 % 2 = 1 := (Finset.mem_filter.mp sMax.2).2
    have hiMax_odd : ((2 * m - (q - 1) * sMax.1) + q) % 2 = 1 := (hS_props sMax.1 sMax.2).2
    let eMax : Fin 2 →₀ ℕ :=
      Finsupp.single (0 : Fin 2) (((2 * m - (q - 1) * sMax.1) + q - 1) / 2) +
      Finsupp.single (1 : Fin 2) (sMax.1 - 1)
    have heMax1 : eMax 1 = sMax.1 - 1 := by
      simp [eMax, Finsupp.add_apply, Finsupp.single_eq_same]
    have hcoeff0 := congrArg (fun p : BasePoly => p.coeff eMax) hc
    have hzero : (0 : BasePoly).coeff eMax = 0 := rfl
    rw [hzero, MvPolynomial.coeff_sum] at hcoeff0
    have hsum_eq : ∑ s : S, (c s • rankTwoTrace q
        (cobarA ^ (2 * m - (q - 1) * s.1) * cobarZ ^ s.1)).coeff eMax = c sMax := by
      rw [Finset.sum_eq_single sMax]
      · rw [MvPolynomial.coeff_smul, smul_eq_mul,
          (hlead (2 * m - (q - 1) * sMax.1) sMax.1 hsMax_odd hiMax_odd).1, mul_one]
      · intro s _ hs_ne
        by_cases hcs : c s = 0
        · simp [hcs]
        · have hsT : s ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hcs⟩
          have hs_le : s.1 ≤ sMax.1 := hsMax_ge s hsT
          have hs_lt : s.1 < sMax.1 := lt_of_le_of_ne hs_le (fun h => hs_ne (Subtype.ext h))
          have hs_odd : s.1 % 2 = 1 := (Finset.mem_filter.mp s.2).2
          have hi_odd : ((2 * m - (q - 1) * s.1) + q) % 2 = 1 := (hS_props s.1 s.2).2
          have hle_e : s.1 ≤ eMax 1 := by omega
          rw [MvPolynomial.coeff_smul, smul_eq_mul,
            (hlead (2 * m - (q - 1) * s.1) s.1 hs_odd hi_odd).2.1 eMax hle_e, mul_zero]
      · intro h; exact absurd (Finset.mem_univ sMax) h
    rw [hsum_eq] at hcoeff0
    exact hcMax hcoeff0
  · intro K
    refine ⟨max 1 (3 * K), le_max_left _ _, ?_⟩
    rcases hq with rfl | rfl <;> omega

end ReversibleFinsler
