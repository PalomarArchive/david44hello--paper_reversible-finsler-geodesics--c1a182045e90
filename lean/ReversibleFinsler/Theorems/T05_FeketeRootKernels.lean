-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReversibleFinsler.Core.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ReversibleFinsler

/-! ### Part 1 & 2: Elementary Fekete Subadditive Lemma -/

private lemma subadditive_mul_le (a : ℕ → ℝ)
    (hsub : ∀ r s : ℕ, 1 ≤ r → 1 ≤ s → a (r + s) ≤ a r + a s)
    (q : ℕ) (hq : 1 ≤ q) :
    ∀ k : ℕ, 1 ≤ k → a (k * q) ≤ (k : ℝ) * a q := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
    · simp
    · have h1 : a ((k + 1) * q) = a (k * q + q) := by ring_nf
      rw [h1]
      have hk1 : 1 ≤ k := hkpos
      have hkq : 1 ≤ k * q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      have hstep := hsub (k * q) q hkq hq
      have hIH := ih hk1
      push_cast
      linarith

private lemma fekete_subadditive (a : ℕ → ℝ) (L : ℝ)
    (hsub : ∀ r s : ℕ, 1 ≤ r → 1 ≤ s → a (r + s) ≤ a r + a s)
    (hlow : ∀ r : ℕ, 1 ≤ r → L ≤ a r / (r : ℝ)) :
    ∃ μ : ℝ, L ≤ μ ∧
      Filter.Tendsto (fun r : ℕ => a r / (r : ℝ)) Filter.atTop (nhds μ) ∧
      (∀ r : ℕ, 1 ≤ r → μ ≤ a r / (r : ℝ)) := by
  let S : Set ℝ := { y : ℝ | ∃ r : ℕ, 1 ≤ r ∧ y = a r / (r : ℝ) }
  have hS_ne : S.Nonempty := ⟨a 1 / (1 : ℕ), 1, le_rfl, rfl⟩
  have hS_bdd : BddBelow S := by
    refine ⟨L, ?_⟩
    rintro y ⟨r, hr, rfl⟩
    exact hlow r hr
  set μ : ℝ := sInf S
  have hL_le : L ≤ μ := le_csInf hS_ne fun y ⟨r, hr, hy⟩ => hy ▸ hlow r hr
  have hμ_le : ∀ r : ℕ, 1 ≤ r → μ ≤ a r / (r : ℝ) :=
    fun r hr => csInf_le hS_bdd ⟨r, hr, rfl⟩
  refine ⟨μ, hL_le, ?_, hμ_le⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlt : μ < μ + ε / 2 := by linarith
  obtain ⟨y, ⟨q, hq, rfl⟩, hy_lt⟩ := exists_lt_of_csInf_lt hS_ne hlt
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hq)
  let M : ℝ := (Finset.range q).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ (fun r => max 0 (a r))
  have hM_nn : 0 ≤ M := le_trans (le_max_left 0 (a 0))
    (Finset.le_sup' (fun r => max 0 (a r)) (Finset.mem_range.mpr (by omega)))
  have hM_ge : ∀ r : ℕ, r < q → a r ≤ M := fun r hr =>
    le_trans (le_max_right 0 (a r))
      (Finset.le_sup' (fun j => max 0 (a j)) (Finset.mem_range.mpr hr))
  set C : ℝ := M + (q : ℝ) * |a q / (q : ℝ)|
  have hC_nn : 0 ≤ C := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C / (ε / 2))
  refine ⟨max q (max 1 N₀), ?_⟩
  intro m hm
  have hm_ge_q : q ≤ m := le_trans (le_max_left _ _) hm
  have hm_ge_1 : 1 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hm_ge_N₀ : N₀ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm_ge_1)
  have hlow_m : μ ≤ a m / (m : ℝ) := hμ_le m hm_ge_1
  set k : ℕ := m / q
  set r : ℕ := m % q
  have hk_ge_1 : 1 ≤ k := Nat.div_pos hm_ge_q (by omega)
  have hr_lt : r < q := Nat.mod_lt m (by omega)
  have hm_eq : m = k * q + r := by
    dsimp [k, r]
    have := Nat.div_add_mod m q
    linarith
  have hupper_a : a m ≤ (k : ℝ) * a q + M := by
    by_cases hr0 : r = 0
    · have hm_kq : m = k * q := by omega
      rw [hm_kq]
      have := subadditive_mul_le a hsub q hq k hk_ge_1
      linarith
    · have hr1 : 1 ≤ r := by omega
      have hkq1 : 1 ≤ k * q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      rw [hm_eq]
      have h1 := hsub (k * q) r hkq1 hr1
      have h2 := subadditive_mul_le a hsub q hq k hk_ge_1
      have h3 := hM_ge r hr_lt
      linarith
  have hdiv : a m / (m : ℝ) ≤ a q / (q : ℝ) + C / (m : ℝ) := by
    have hm_cast : (m : ℝ) = (k : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast hm_eq
    have hrew : ((k : ℝ) * a q + M) / (m : ℝ) =
        a q / (q : ℝ) + (M - (r : ℝ) * (a q / (q : ℝ))) / (m : ℝ) := by
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
      field_simp [hm_ne, hq_ne]
      rw [hm_cast]
      ring
    have hnum : M - (r : ℝ) * (a q / (q : ℝ)) ≤ C := by
      have hr_le_q : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hr_lt.le
      have h1 : -(r : ℝ) * (a q / (q : ℝ)) ≤ (r : ℝ) * |a q / (q : ℝ)| := by
        have := neg_le_abs (a q / (q : ℝ))
        nlinarith [Nat.cast_nonneg (α := ℝ) r]
      have h2 : (r : ℝ) * |a q / (q : ℝ)| ≤ (q : ℝ) * |a q / (q : ℝ)| :=
        mul_le_mul_of_nonneg_right hr_le_q (abs_nonneg _)
      dsimp [C]
      linarith
    calc a m / (m : ℝ)
        ≤ ((k : ℝ) * a q + M) / (m : ℝ) := div_le_div_of_nonneg_right hupper_a hm_pos.le
      _ = a q / (q : ℝ) + (M - (r : ℝ) * (a q / (q : ℝ))) / (m : ℝ) := hrew
      _ ≤ a q / (q : ℝ) + C / (m : ℝ) := by
          have := div_le_div_of_nonneg_right hnum hm_pos.le
          linarith
  have hCm_lt : C / (m : ℝ) < ε / 2 := by
    have hm_gt : C / (ε / 2) < (m : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hm_ge_N₀)
    have hε2 : 0 < ε / 2 := by linarith
    rw [div_lt_iff₀ hm_pos]
    have := (div_lt_iff₀ hε2).mp hm_gt
    linarith
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow_m)]
  linarith

/-! ### Part 3: Complex Root-Kernel Periodicity via Polynomial Bézout Factorization -/

private lemma ker_aeval_prod_linear_le {V : Type} [AddCommGroup V] [Module ℂ V]
    (P : Module.End ℂ V) :
    ∀ (S : Finset ℂ),
      LinearMap.ker (Polynomial.aeval P (∏ ζ ∈ S, (Polynomial.X - Polynomial.C ζ))) ≤
        ⨆ ζ ∈ S, LinearMap.ker (P - ζ • (1 : Module.End ℂ V)) := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro v hv
    simp only [Finset.prod_empty, map_one, LinearMap.mem_ker, Module.End.one_apply] at hv
    subst hv
    exact Submodule.zero_mem _
  | @insert ζ S hζ ih =>
    intro v hv
    rw [Finset.prod_insert hζ] at hv
    set q : Polynomial ℂ := ∏ η ∈ S, (Polynomial.X - Polynomial.C η)
    have hq_eval : q.eval ζ ≠ 0 := by
      dsimp [q]
      rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun η hη => ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact sub_ne_zero.mpr (fun h => hζ (h ▸ hη))
    obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr (by simp : (q - Polynomial.C (q.eval ζ)).IsRoot ζ)
    set c : ℂ := (q.eval ζ)⁻¹
    have hbezout : Polynomial.C c * q + (-Polynomial.C c * r) * (Polynomial.X - Polynomial.C ζ) = 1 := by
      have h1 : q - Polynomial.C (q.eval ζ) = (Polynomial.X - Polynomial.C ζ) * r := hr
      have h2 : Polynomial.C c * Polynomial.C (q.eval ζ) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hq_eval, map_one]
      calc Polynomial.C c * q + (-Polynomial.C c * r) * (Polynomial.X - Polynomial.C ζ)
          = Polynomial.C c * (q - (Polynomial.X - Polynomial.C ζ) * r) := by ring
        _ = Polynomial.C c * Polynomial.C (q.eval ζ) := by rw [← h1]; ring
        _ = 1 := h2
    let v₁ : V := Polynomial.aeval P (Polynomial.C c * q) v
    let v₂ : V := Polynomial.aeval P ((-Polynomial.C c * r) * (Polynomial.X - Polynomial.C ζ)) v
    have hv_split : v = v₁ + v₂ := by
      dsimp [v₁, v₂]
      rw [← LinearMap.add_apply, ← map_add, hbezout, map_one, Module.End.one_apply]
    have hv₁_mem : v₁ ∈ LinearMap.ker (P - ζ • (1 : Module.End ℂ V)) := by
      rw [LinearMap.mem_ker]
      have hlin : P - ζ • (1 : Module.End ℂ V) = Polynomial.aeval P (Polynomial.X - Polynomial.C ζ) := by
        simp [Polynomial.aeval_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      rw [hlin]
      dsimp [v₁]
      rw [← Module.End.mul_apply, ← map_mul]
      have hcomm : (Polynomial.X - Polynomial.C ζ) * (Polynomial.C c * q) =
          Polynomial.C c * ((Polynomial.X - Polynomial.C ζ) * q) := by ring
      rw [hcomm, map_mul, Module.End.mul_apply]
      rw [LinearMap.mem_ker] at hv
      rw [hv, map_zero]
    have hv₂_mem : v₂ ∈ LinearMap.ker (Polynomial.aeval P q) := by
      rw [LinearMap.mem_ker]
      dsimp [v₂]
      rw [← Module.End.mul_apply, ← map_mul]
      have hcomm : q * ((-Polynomial.C c * r) * (Polynomial.X - Polynomial.C ζ)) =
          (-Polynomial.C c * r) * ((Polynomial.X - Polynomial.C ζ) * q) := by ring
      rw [hcomm, map_mul, Module.End.mul_apply]
      rw [LinearMap.mem_ker] at hv
      rw [hv, map_zero]
    rw [Finset.iSup_insert]
    rw [hv_split]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hv₁_mem) (Submodule.mem_sup_right (ih hv₂_mem))

private lemma ker_pow_sub_one_eq_iSup {V : Type} [AddCommGroup V] [Module ℂ V]
    (P : Module.End ℂ V) (m : ℕ) (hm : 1 ≤ m) :
    LinearMap.ker (P ^ m - 1) =
      ⨆ (ζ : ℂ) (_ : ζ ^ m = 1), LinearMap.ker (P - ζ • (1 : Module.End ℂ V)) := by
  classical
  apply le_antisymm
  · set p : Polynomial ℂ := Polynomial.X ^ m - 1
    have hp_monic : p.Monic := by
      have hp_eq : p = Polynomial.X ^ m - Polynomial.C (1 : ℂ) := by simp [p]
      rw [hp_eq]
      exact Polynomial.monic_X_pow_sub_C (1 : ℂ) (by omega)
    have hp_ne : p ≠ 0 := hp_monic.ne_zero
    have hp_sep : p.Separable := by
      rw [Polynomial.Separable]
      refine ⟨-1, Polynomial.C ((m : ℂ)⁻¹) * Polynomial.X, ?_⟩
      have hderiv : Polynomial.derivative p = Polynomial.C (m : ℂ) * Polynomial.X ^ (m - 1) := by
        simp [p, Polynomial.derivative_X_pow]
      rw [hderiv]
      have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      have hpow : (Polynomial.X : Polynomial ℂ) * Polynomial.X ^ (m - 1) = Polynomial.X ^ m := by
        cases m with
        | zero => omega
        | succ k => simp [pow_succ']
      calc -1 * (Polynomial.X ^ m - 1) +
            Polynomial.C ((m : ℂ)⁻¹) * Polynomial.X * (Polynomial.C (m : ℂ) * Polynomial.X ^ (m - 1))
          = -(Polynomial.X ^ m) + 1 +
            (Polynomial.C ((m : ℂ)⁻¹) * Polynomial.C (m : ℂ)) * (Polynomial.X * Polynomial.X ^ (m - 1)) := by ring
        _ = -(Polynomial.X ^ m) + 1 + Polynomial.C ((m : ℂ)⁻¹ * (m : ℂ)) * Polynomial.X ^ m := by
            rw [← map_mul, hpow]
        _ = 1 := by rw [inv_mul_cancel₀ hm_ne, map_one, one_mul]; ring
    have hp_nodup : p.roots.Nodup := Polynomial.nodup_roots hp_sep
    have hp_splits : p.Splits := IsAlgClosed.splits p
    have hp_card : p.roots.card = p.natDegree := (Polynomial.Splits.natDegree_eq_card_roots hp_splits).symm
    have hp_prod : p = ∏ ζ ∈ p.roots.toFinset, (Polynomial.X - Polynomial.C ζ) := by
      have h1 := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp_monic hp_card
      have hval : p.roots.toFinset.val = p.roots := by
        rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hp_nodup]
      have h2 : (∏ ζ ∈ p.roots.toFinset, (Polynomial.X - Polynomial.C ζ)) =
          (p.roots.map (fun ζ => Polynomial.X - Polynomial.C ζ)).prod := by
        change (p.roots.toFinset.val.map (fun ζ => Polynomial.X - Polynomial.C ζ)).prod = _
        rw [hval]
      rw [h2, h1]
    have hker_eq : LinearMap.ker (P ^ m - 1) = LinearMap.ker (Polynomial.aeval P p) := by
      congr 1
      simp [p, map_sub, map_pow, map_one, Polynomial.aeval_X]
    rw [hker_eq, hp_prod]
    refine le_trans (ker_aeval_prod_linear_le P p.roots.toFinset) ?_
    refine iSup₂_le fun ζ hζ => ?_
    have hroot : ζ ^ m = 1 := by
      have hmem : ζ ∈ p.roots := Multiset.mem_toFinset.mp hζ
      have heval : p.eval ζ = 0 := (Polynomial.mem_roots hp_ne).mp hmem
      simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at heval
      exact sub_eq_zero.mp heval
    exact le_iSup₂_of_le ζ hroot le_rfl
  · refine iSup₂_le fun ζ hζ v hv => ?_
    rw [LinearMap.mem_ker] at hv ⊢
    have hPv : P v = ζ • v := by
      have h1 : P v - ζ • v = 0 := by simpa using hv
      exact sub_eq_zero.mp h1
    have hpow : ∀ k : ℕ, (P ^ k) v = ζ ^ k • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_smul, hPv, smul_smul, pow_succ', mul_comm]
    simp [hpow m, hζ]

private lemma aeval_apply_of_eigenvector {V : Type} [AddCommGroup V] [Module ℂ V]
    (P : Module.End ℂ V) (ζ : ℂ) (v : V) (hv : P v = ζ • v) :
    ∀ q : Polynomial ℂ, Polynomial.aeval P q v = (q.eval ζ) • v := by
  intro q
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp [map_add, ih₁, ih₂, add_smul]
  | monomial n a =>
    have hpow : ∀ k : ℕ, (P ^ k) v = ζ ^ k • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_smul, hv, smul_smul, pow_succ', mul_comm]
    simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, hpow, smul_smul]

private lemma eigen_mem_minpoly_roots {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (P : Module.End ℂ V) (ζ : ℂ)
    (hne : LinearMap.ker (P - ζ • (1 : Module.End ℂ V)) ≠ ⊥) :
    ζ ∈ (minpoly ℂ P).roots.toFinset := by
  have hint : IsIntegral ℂ P := Algebra.IsIntegral.isIntegral P
  have hmp_ne : minpoly ℂ P ≠ 0 := minpoly.ne_zero hint
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  rw [LinearMap.mem_ker] at hv_mem
  have hPv : P v = ζ • v := sub_eq_zero.mp (by simpa using hv_mem)
  have h0 : Polynomial.aeval P (minpoly ℂ P) v = 0 := by
    rw [minpoly.aeval, LinearMap.zero_apply]
  rw [aeval_apply_of_eigenvector P ζ v hPv] at h0
  have heval : (minpoly ℂ P).eval ζ = 0 := (smul_eq_zero.mp h0).resolve_right hv_ne
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hmp_ne).mpr heval)

private lemma nat_find_order_dvd (ζ : ℂ) (h : ∃ k : ℕ, 1 ≤ k ∧ ζ ^ k = 1)
    {m : ℕ} (hζm : ζ ^ m = 1) :
    Nat.find h ∣ m := by
  classical
  set o := Nat.find h
  have ho_spec : 1 ≤ o ∧ ζ ^ o = 1 := Nat.find_spec h
  have ho_pos : 0 < o := by omega
  set r := m % o
  have hr_lt : r < o := Nat.mod_lt m ho_pos
  have hdiv : o * (m / o) + r = m := Nat.div_add_mod m o
  have hζr : ζ ^ r = 1 := by
    have h1 : ζ ^ (o * (m / o) + r) = 1 := by rw [hdiv]; exact hζm
    rw [pow_add, pow_mul, ho_spec.2, one_pow, one_mul] at h1
    exact h1
  by_contra hndvd
  have hr_ne : r ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hr1 : 1 ≤ r := by omega
  exact Nat.find_min h hr_lt ⟨hr1, hζr⟩

/-- **Target 5 (Lemma 4.5 Eq. (7) and Proposition 3.3 Fekete slope).** -/
public theorem t05_fekete_index_iteration_and_root_kernels :
    (∀ (I : ℕ → ℤ) (n : ℕ),
      (∀ m k : ℕ, 1 ≤ m → 1 ≤ k → |I (m + k) - I m - I k| ≤ (n : ℤ)) →
      ∃ Δ : ℝ,
        Filter.Tendsto (fun m : ℕ => (I m : ℝ) / (m : ℝ)) Filter.atTop (nhds Δ) ∧
        (∀ m : ℕ, 1 ≤ m → |(I m : ℝ) - (m : ℝ) * Δ| ≤ (n : ℝ)) ∧
        (∀ k : ℕ, 1 ≤ k → |I (2 * k) - 2 * I k| ≤ (n : ℤ)) ∧
        ((∀ m : ℕ, 1 ≤ m → 0 ≤ I m) → 0 ≤ Δ)) ∧
    (∀ (c : ℕ → ℝ) (α : ℝ),
      0 < α →
      (∀ r s : ℕ, 1 ≤ r → 1 ≤ s → c (r + s) ≤ c r + c s) →
      (∀ r : ℕ, 1 ≤ r → α * (r : ℝ) ≤ c r) →
      ∃ μ : ℝ, α ≤ μ ∧
        Filter.Tendsto (fun r : ℕ => c r / (r : ℝ)) Filter.atTop (nhds μ) ∧
        (∀ r : ℕ, 1 ≤ r → μ ≤ c r / (r : ℝ))) ∧
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (P : Module.End ℂ V),
      ∃ d : ℕ, 1 ≤ d ∧
        ∀ m : ℕ, 1 ≤ m →
          LinearMap.ker (P ^ m - 1) = LinearMap.ker (P ^ (Nat.gcd m d) - 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro I n hI
    let a : ℕ → ℝ := fun m => (I m : ℝ) + (n : ℝ)
    let b : ℕ → ℝ := fun m => -(I m : ℝ) + (n : ℝ)
    have ha_sub : ∀ r s : ℕ, 1 ≤ r → 1 ≤ s → a (r + s) ≤ a r + a s := by
      intro r s hr hs
      have h := (abs_le.mp (hI r s hr hs)).2
      have hR : (I (r + s) : ℝ) - (I r : ℝ) - (I s : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
      dsimp [a]; linarith
    have hb_sub : ∀ r s : ℕ, 1 ≤ r → 1 ≤ s → b (r + s) ≤ b r + b s := by
      intro r s hr hs
      have h := (abs_le.mp (hI r s hr hs)).1
      have hR : -(n : ℝ) ≤ (I (r + s) : ℝ) - (I r : ℝ) - (I s : ℝ) := by exact_mod_cast h
      dsimp [b]; linarith
    have hI_low : ∀ m : ℕ, 1 ≤ m → (m : ℝ) * ((I 1 : ℝ) - (n : ℝ)) ≤ (I m : ℝ) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hmpos
        · simp
        · have hstep := (abs_le.mp (hI m 1 hmpos le_rfl)).1
          have hstepR : -(n : ℝ) ≤ (I (m + 1) : ℝ) - (I m : ℝ) - (I 1 : ℝ) := by exact_mod_cast hstep
          have hIH := ih hmpos
          push_cast
          linarith
    have hI_high : ∀ m : ℕ, 1 ≤ m → (I m : ℝ) ≤ (m : ℝ) * ((I 1 : ℝ) + (n : ℝ)) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hmpos
        · simp
        · have hstep := (abs_le.mp (hI m 1 hmpos le_rfl)).2
          have hstepR : (I (m + 1) : ℝ) - (I m : ℝ) - (I 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hstep
          have hIH := ih hmpos
          push_cast
          linarith
    have ha_low : ∀ r : ℕ, 1 ≤ r → (I 1 : ℝ) - (n : ℝ) ≤ a r / (r : ℝ) := by
      intro r hr
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hr)
      rw [le_div_iff₀ hr_pos]
      have := hI_low r hr
      dsimp [a]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hb_low : ∀ r : ℕ, 1 ≤ r → -((I 1 : ℝ) + (n : ℝ)) ≤ b r / (r : ℝ) := by
      intro r hr
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hr)
      rw [le_div_iff₀ hr_pos]
      have := hI_high r hr
      dsimp [b]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨μ₁, _, hμ₁_lim, hμ₁_le⟩ := fekete_subadditive a ((I 1 : ℝ) - (n : ℝ)) ha_sub ha_low
    obtain ⟨μ₂, _, hμ₂_lim, hμ₂_le⟩ := fekete_subadditive b (-((I 1 : ℝ) + (n : ℝ))) hb_sub hb_low
    have hsum_lim : Filter.Tendsto (fun m : ℕ => a m / (m : ℝ) + b m / (m : ℝ))
        Filter.atTop (nhds (μ₁ + μ₂)) := hμ₁_lim.add hμ₂_lim
    have hsum_zero : Filter.Tendsto (fun m : ℕ => a m / (m : ℝ) + b m / (m : ℝ))
        Filter.atTop (nhds 0) := by
      have hrew : (fun m : ℕ => a m / (m : ℝ) + b m / (m : ℝ)) =
          (fun m : ℕ => (2 * (n : ℝ)) * ((m : ℝ)⁻¹)) := by
        funext m
        dsimp [a, b]
        ring
      rw [hrew]
      have hinv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa using hinv.const_mul (2 * (n : ℝ))
    have hμ_sum : μ₁ + μ₂ = 0 := tendsto_nhds_unique hsum_lim hsum_zero
    have hI_lim : Filter.Tendsto (fun m : ℕ => (I m : ℝ) / (m : ℝ)) Filter.atTop (nhds μ₁) := by
      have hrew : (fun m : ℕ => (I m : ℝ) / (m : ℝ)) =
          (fun m : ℕ => a m / (m : ℝ) - (n : ℝ) * ((m : ℝ)⁻¹)) := by
        funext m
        dsimp [a]
        ring
      rw [hrew]
      have hinv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa using hμ₁_lim.sub (hinv.const_mul (n : ℝ))
    refine ⟨μ₁, hI_lim, ?_, ?_, ?_⟩
    · intro m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
      have h1 := (le_div_iff₀ hm_pos).mp (hμ₁_le m hm)
      have h2 := (le_div_iff₀ hm_pos).mp (hμ₂_le m hm)
      dsimp [a, b] at h1 h2
      rw [abs_le]
      constructor <;> nlinarith
    · intro k hk
      have h := hI k k hk hk
      have h2k : 2 * k = k + k := by omega
      rw [h2k]
      have hsub : I (k + k) - 2 * I k = I (k + k) - I k - I k := by ring
      rw [hsub]
      exact h
    · intro hInn
      exact ge_of_tendsto hI_lim (Filter.eventually_atTop.mpr ⟨1, fun m hm =>
        div_nonneg (by exact_mod_cast hInn m hm) (Nat.cast_nonneg m)⟩)
  · intro c α hα hc_sub hc_low
    have hlow : ∀ r : ℕ, 1 ≤ r → α ≤ c r / (r : ℝ) := by
      intro r hr
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hr)
      rw [le_div_iff₀ hr_pos]
      have := hc_low r hr
      linarith
    exact fekete_subadditive c α hc_sub hlow
  · classical
    intro V _ _ _ P
    let Eigs : Finset ℂ := (minpoly ℂ P).roots.toFinset
    let ord : ℂ → ℕ := fun ζ =>
      if h : ∃ k : ℕ, 1 ≤ k ∧ ζ ^ k = 1 then Nat.find h else 1
    have hord_pos : ∀ ζ : ℂ, 1 ≤ ord ζ := by
      intro ζ
      dsimp [ord]
      split_ifs with h
      · exact (Nat.find_spec h).1
      · exact le_rfl
    let d : ℕ := ∏ ζ ∈ Eigs, ord ζ
    have hd_pos : 1 ≤ d := by
      have : 0 < d := Finset.prod_pos fun ζ _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (hord_pos ζ)
      omega
    refine ⟨d, hd_pos, ?_⟩
    intro m hm
    have hgcd_pos : 1 ≤ Nat.gcd m d :=
      Nat.pos_of_ne_zero (mt Nat.gcd_eq_zero_iff.mp (by omega))
    rw [ker_pow_sub_one_eq_iSup P m hm, ker_pow_sub_one_eq_iSup P (Nat.gcd m d) hgcd_pos]
    apply le_antisymm
    · refine iSup₂_le fun ζ hζm => ?_
      by_cases hbot : LinearMap.ker (P - ζ • (1 : Module.End ℂ V)) = ⊥
      · rw [hbot]; exact bot_le
      · have hmem : ζ ∈ Eigs := eigen_mem_minpoly_roots P ζ hbot
        have hex : ∃ k : ℕ, 1 ≤ k ∧ ζ ^ k = 1 := ⟨m, hm, hζm⟩
        have hord_eq : ord ζ = Nat.find hex := by simp [ord, hex]
        have hdvd_m : ord ζ ∣ m := hord_eq ▸ nat_find_order_dvd ζ hex hζm
        have hdvd_d : ord ζ ∣ d := Finset.dvd_prod_of_mem ord hmem
        have hdvd_g : ord ζ ∣ Nat.gcd m d := Nat.dvd_gcd hdvd_m hdvd_d
        obtain ⟨t, ht⟩ := hdvd_g
        have hζg : ζ ^ (Nat.gcd m d) = 1 := by
          rw [ht, pow_mul, hord_eq, (Nat.find_spec hex).2, one_pow]
        exact le_iSup₂_of_le ζ hζg le_rfl
    · refine iSup₂_le fun ζ hζg => ?_
      obtain ⟨t, ht⟩ := Nat.gcd_dvd_left m d
      have hζm : ζ ^ m = 1 := by
        rw [ht, pow_mul, hζg, one_pow]
      exact le_iSup₂_of_le ζ hζm le_rfl

end ReversibleFinsler
