-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReversibleFinsler.Core.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ReversibleFinsler

private lemma mapSub_eq_zero_of_eq {H : ℝ → Type} {HInf : Type}
    (P : FilteredPersistence H HInf) {a b c : ℝ} (hbc : b = c)
    (hab : a ≤ b) (x : H a) (hzero : P.mapSub hab x = P.zeroSub b) :
    ∃ hac : a ≤ c, P.mapSub hac x = P.zeroSub c := by
  subst hbc
  exact ⟨hab, hzero⟩

private lemma exists_surj_of_eq {H : ℝ → Type} {HInf : Type}
    (P : FilteredPersistence H HInf) {a b : ℝ} (hab : a = b)
    (x : H a) (y : HInf) (h : P.mapInf a x = y) :
    ∃ x' : H b, P.mapInf b x' = y := by
  subst hab
  exact ⟨x, h⟩

private lemma halving_chain (Regular : Set ℝ) (T : ℝ → ℕ)
    (h_half : ∀ x ∈ Regular, x / 2 ∈ Regular)
    (h_dbl : ∀ x ∈ Regular, T (x / 2) ≤ T x) :
    ∀ (k : ℕ) (x : ℝ), x ∈ Regular →
      x / (2 : ℝ) ^ k ∈ Regular ∧ T (x / (2 : ℝ) ^ k) ≤ T x := by
  intro k
  induction k with
  | zero =>
    intro x hx
    simpa using hx
  | succ k ih =>
    intro x hx
    have h1 := ih x hx
    have hdiv : x / (2 : ℝ) ^ (k + 1) = (x / (2 : ℝ) ^ k) / 2 := by
      rw [pow_succ, div_div]
    rw [hdiv]
    exact ⟨h_half _ h1.1, le_trans (h_dbl _ h1.1) h1.2⟩

private lemma exists_max_attained (Regular : Set ℝ) (T : ℝ → ℕ) (T_max : ℕ)
    (hne : Regular.Nonempty) (hbdd : ∀ x ∈ Regular, T x ≤ T_max) :
    ∃ xstar ∈ Regular, ∀ y ∈ Regular, T y ≤ T xstar := by
  classical
  let S : Finset ℕ := (Finset.range (T_max + 1)).filter (fun m => ∃ x ∈ Regular, T x = m)
  obtain ⟨x₀, hx₀⟩ := hne
  have hS_ne : S.Nonempty :=
    ⟨T x₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbdd x₀ hx₀)), x₀, hx₀, rfl⟩⟩
  set M := S.max' hS_ne
  have hM_mem : M ∈ S := Finset.max'_mem S hS_ne
  obtain ⟨xstar, hxstar, hxstar_eq⟩ := (Finset.mem_filter.mp hM_mem).2
  refine ⟨xstar, hxstar, ?_⟩
  intro y hy
  have hy_mem : T y ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbdd y hy)), y, hy, rfl⟩
  rw [hxstar_eq]
  exact Finset.le_max' S (T y) hy_mem

private lemma maximal_interval_halving (Regular : Set ℝ) (T : ℝ → ℕ) (T_max : ℕ)
    (hne : Regular.Nonempty)
    (hpos : ∀ x ∈ Regular, 0 < x)
    (hhalf : ∀ x ∈ Regular, x / 2 ∈ Regular)
    (hbdd : ∀ x ∈ Regular, T x ≤ T_max)
    (hdbl : ∀ x ∈ Regular, T (x / 2) ≤ T x)
    (hloc : ∀ x ∈ Regular, ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Regular, |y - x| < δ → T y = T x) :
    ∃ (a b : ℝ) (M_T : ℕ),
      0 < a ∧ a < b ∧
      (∀ y ∈ Regular, a < y → y < b → T y = M_T) ∧
      (∀ y ∈ Regular, T y ≤ M_T) ∧
      (∀ (k : ℕ) (x : ℝ), 1 ≤ k → x ∈ Regular →
        (2 : ℝ) ^ k * a < x → x < (2 : ℝ) ^ k * b →
        T x = T (x / 2) ∧ T x = M_T) := by
  obtain ⟨xstar, hxstar, hmax⟩ := exists_max_attained Regular T T_max hne hbdd
  obtain ⟨δ, hδ, hconst⟩ := hloc xstar hxstar
  have hxstar_pos : 0 < xstar := hpos xstar hxstar
  set ε := min (xstar / 2) δ
  have hε_pos : 0 < ε := lt_min (by linarith) hδ
  refine ⟨xstar - ε, xstar + ε, T xstar, ?_, ?_, ?_, hmax, ?_⟩
  · have : ε ≤ xstar / 2 := min_le_left _ _
    linarith
  · linarith
  · intro y hy ha hb
    apply hconst y hy
    have hε_le : ε ≤ δ := min_le_right _ _
    rw [abs_lt]
    constructor <;> linarith
  · intro k x hk hx hxa hxb
    have hhalf_x : x / 2 ∈ Regular := hhalf x hx
    have hchain := halving_chain Regular T hhalf hdbl (k - 1) (x / 2) hhalf_x
    have hpow_eq : (x / 2) / (2 : ℝ) ^ (k - 1) = x / (2 : ℝ) ^ k := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_rhs => rw [hk1, pow_succ', ← div_div]
    rw [hpow_eq] at hchain
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hlow : xstar - ε < x / (2 : ℝ) ^ k := (lt_div_iff₀ h2k_pos).mpr (by linarith)
    have hhigh : x / (2 : ℝ) ^ k < xstar + ε := (div_lt_iff₀ h2k_pos).mpr (by linarith)
    have hε_le : ε ≤ δ := min_le_right _ _
    have hat : T (x / (2 : ℝ) ^ k) = T xstar := by
      apply hconst _ hchain.1
      rw [abs_lt]
      constructor <;> linarith
    have h1 : T xstar ≤ T (x / 2) := hat ▸ hchain.2
    have h2 : T (x / 2) ≤ T x := hdbl x hx
    have h3 : T x ≤ T xstar := hmax x hx
    omega

/-- **Target 6 (Proposition 3.3 filtration passage, maximal-interval halving, and
abstract conditional obstruction assembly for Theorem 4.9).** -/
public theorem t06_ud_sr_and_finite_prime_obstruction_assembly :
    (∀ {HA HX : ℝ → Type} {HInf : Type}
      (PA : FilteredPersistence HA HInf) (PX : FilteredPersistence HX HInf)
      (inc : ∀ a : ℝ, HX a → HA a)
      (rep : ∀ a : ℝ, HA a → HX (a + 1)),
      PA.zeroInf = PX.zeroInf →
      (∀ a x, PA.mapInf a (inc a x) = PX.mapInf a x) →
      (∀ a y, PX.mapInf (a + 1) (rep a y) = PA.mapInf a y) →
      (∀ a, rep a (PA.zeroSub a) = PX.zeroSub (a + 1)) →
      (∀ (a b : ℝ) (hab : a ≤ b) (x : HX a),
        rep b (PA.mapSub hab (inc a x)) =
          PX.mapSub (hab.trans (le_add_of_nonneg_right zero_le_one)) x) →
      ∀ (D χ C : ℝ) (j : ℕ),
      0 ≤ D → 0 < χ → 0 ≤ C →
      (HasUniformDeath PA D → HasUniformDeath PX (D + 1)) ∧
      (HasSpectralResonanceAt PA χ C j → HasSpectralResonanceAt PX χ (C + 1) j)) ∧
    (∀ (Regular : Set ℝ) (T : ℝ → ℕ) (T_max : ℕ),
      Regular.Nonempty →
      (∀ x ∈ Regular, 0 < x) →
      (∀ x ∈ Regular, x / 2 ∈ Regular) →
      (∀ x ∈ Regular, T x ≤ T_max) →
      (∀ x ∈ Regular, T (x / 2) ≤ T x) →
      (∀ x ∈ Regular, ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Regular, |y - x| < δ → T y = T x) →
      ∃ (a b : ℝ) (M_T : ℕ),
        0 < a ∧ a < b ∧
        (∀ y ∈ Regular, a < y → y < b → T y = M_T) ∧
        (∀ y ∈ Regular, T y ≤ M_T) ∧
        (∀ (k : ℕ) (x : ℝ), 1 ≤ k → x ∈ Regular →
          (2 : ℝ) ^ k * a < x → x < (2 : ℝ) ^ k * b →
          T x = T (x / 2) ∧ T x = M_T)) ∧
    (∀ {Γ : Type} (O : FinitePrimeObstructionData Γ),
      O.PrimeGeodesics.Infinite) := by
  refine ⟨?_, maximal_interval_halving, ?_⟩
  · intro HA HX HInf PA PX inc rep h_zeroInf h_inc_inf h_rep_inf h_rep_zero h_comp D χ C j hD hχ hC
    constructor
    · intro hUD a x ha hx_inf
      have hA_inf : PA.mapInf a (inc a x) = PA.zeroInf := by
        rw [h_inc_inf, hx_inf, h_zeroInf]
      obtain ⟨hDa, hkill⟩ := hUD a (inc a x) ha hA_inf
      have hrep_kill : PX.mapSub (hDa.trans (le_add_of_nonneg_right zero_le_one)) x =
          PX.zeroSub (a + D + 1) := by
        rw [← h_comp a (a + D) hDa x, hkill, h_rep_zero]
      exact mapSub_eq_zero_of_eq PX (add_assoc a D 1)
        (hDa.trans (le_add_of_nonneg_right zero_le_one)) x hrep_kill
    · rintro ⟨hSR_zero, hSR_surj⟩
      constructor
      · intro a x ha hlt
        have hlt' : a < χ * (j : ℝ) - C := by linarith
        rw [← h_inc_inf, hSR_zero a (inc a x) ha hlt', h_zeroInf]
      · intro a y ha hgt
        have hχj_nn : 0 ≤ χ * (j : ℝ) := mul_nonneg hχ.le (Nat.cast_nonneg j)
        have ha1_pos : 0 < a - 1 := by linarith
        have hgt' : χ * (j : ℝ) + C < a - 1 := by linarith
        obtain ⟨yA, hyA⟩ := hSR_surj (a - 1) y ha1_pos hgt'
        have hinf : PX.mapInf ((a - 1) + 1) (rep (a - 1) yA) = y := by
          rw [h_rep_inf, hyA]
        exact exists_surj_of_eq PX (sub_add_cancel a 1) (rep (a - 1) yA) y hinf
  · intro Γ O hfin
    obtain ⟨Regular, T, T_max, hInjectiveAt, hne, hpos, hhalf, hbdd, hdbl, hloc,
      heq_inj, hbad⟩ := O.diagramOfFinite hfin
    obtain ⟨a, b, M_T, ha, hab, _, _, hdyad⟩ :=
      maximal_interval_halving Regular T T_max hne hpos hhalf hbdd hdbl hloc
    obtain ⟨k, x, hk, hx_reg, hxa, hxb, hnot_inj⟩ := hbad a b ha hab
    have heq : T x = T (x / 2) := (hdyad k x hk hx_reg hxa hxb).1
    exact hnot_inj (heq_inj x hx_reg heq)

end ReversibleFinsler
