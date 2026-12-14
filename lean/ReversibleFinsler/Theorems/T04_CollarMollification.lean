-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReversibleFinsler.Core.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ReversibleFinsler

private lemma kleinMul_self (k : KleinFour) : kleinMul k k = (0, 0) := by
  rcases k with ⟨a, b⟩
  ext
  · fin_cases a <;> rfl
  · fin_cases b <;> rfl

private lemma kleinMul_assoc (a b c : KleinFour) :
    kleinMul (kleinMul a b) c = kleinMul a (kleinMul b c) := by
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  rcases c with ⟨c1, c2⟩
  ext <;> simp [kleinMul, add_assoc]

private lemma kleinMul_zero_right (a : KleinFour) : kleinMul a (0, 0) = a := by
  rcases a with ⟨a1, a2⟩
  ext <;> simp [kleinMul]

/-- **Target 4 (Lemma 4.3, Proposition 4.4(2), Lemmas 4.7 and 4.8).** -/
public theorem t04_damped_series_blending_and_k_collar_mollification :
    (∀ {X : Type} (act : KleinFour → X → X) (f g df dg : X → ℝ) (δ c₀ : ℝ),
      (∀ k h x, act k (act h x) = act (kleinMul k h) x) →
      (∀ k x, f (act k x) = f x) →
      (∀ k x, df (act k x) = df x) →
      (∀ x, df x ≤ -c₀) →
      (∀ x, |g x - f x| < δ / 4) →
      (∀ x, |dg x - df x| < c₀ / 2) →
      (∀ k x, kleinAvg act g (act k x) = kleinAvg act g x) ∧
      (∀ x, |kleinAvg act g x - f x| < δ / 4) ∧
      (∀ x, kleinAvg act dg x ≤ -c₀ / 2) ∧
      (∀ (x : X) (a : ℝ), kleinAvg act g x = 4 * a ^ 2 →
        4 * a ^ 2 - δ / 2 < f x ∧ f x < 4 * a ^ 2 + δ / 2)) ∧
    (∀ (term : ℕ → ℝ) (c : ℕ → ℝ),
      (∀ j, 0 < c j) →
      (∀ j, term j ≤ 0) →
      (∀ j, |c j * term j| ≤ (2 : ℝ)⁻¹ ^ j) →
      Summable (fun j => c j * term j) ∧
      (∑' j, c j * term j) ≤ 0 ∧
      ((∃ j₀, term j₀ < 0) → (∑' j, c j * term j) < 0)) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (L : E →L[ℝ] ℝ) (g Vtilde : E) (χ : ℝ),
      0 ≤ χ → χ ≤ 1 → L (-g) < 0 → L Vtilde < 0 →
      let Z := χ • (-g) + (1 - χ) • Vtilde
      let V := (Real.sqrt (1 + ‖Z‖ ^ 2))⁻¹ • Z
      ‖V‖ < 1 ∧ L V < 0) ∧
    (∀ (f : ℝ → ℝ) (a₀ ε c₁ T : ℝ),
      0 < c₁ → 0 < ε → 0 ≤ T → f 0 < a₀ ^ 2 →
      (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt f (deriv f t) t) →
      (∀ t ∈ Set.Ico (0 : ℝ) T, ε / 2 ≤ f t ∧ deriv f t ≤ -c₁) →
      0 ≤ f T →
      T ≤ a₀ ^ 2 / c₁) ∧
    (∀ {S : Type} (actS : KleinFour → S → S) (t₁ t₂ : S → ℝ),
      (∀ z, 0 < t₁ z) → (∀ z, 0 < t₂ z) →
      (∀ k z, t₁ (actS k z) = t₁ z) →
      (∀ k z, t₂ (actS k z) = t₂ z) →
      (∀ k p, collarRescale t₁ t₂ (actS k p.1, p.2) =
        (actS k (collarRescale t₁ t₂ p).1, (collarRescale t₁ t₂ p).2)) ∧
      (∀ z, collarRescale t₁ t₂ (z, 0) = (z, 0)) ∧
      (∀ z, collarRescale t₁ t₂ (z, t₁ z) = (z, t₂ z)) ∧
      Set.BijOn (collarRescale t₁ t₂)
        { p : S × ℝ | 0 ≤ p.2 ∧ p.2 ≤ t₁ p.1 }
        { q : S × ℝ | 0 ≤ q.2 ∧ q.2 ≤ t₂ q.1 }) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X act f g df dg δ c₀ hact hf hdf hdf_le hgf hdg
    have hcard : (Finset.univ : Finset KleinFour).card = 4 := by decide
    have hinv : ∀ k x, kleinAvg act g (act k x) = kleinAvg act g x := by
      intro k x
      unfold kleinAvg
      congr 1
      let e : KleinFour ≃ KleinFour :=
        { toFun := fun h => kleinMul h k
          invFun := fun h => kleinMul h k
          left_inv := fun h => by
            dsimp only
            rw [kleinMul_assoc, kleinMul_self, kleinMul_zero_right]
          right_inv := fun h => by
            dsimp only
            rw [kleinMul_assoc, kleinMul_self, kleinMul_zero_right] }
      have hrew : ∀ h : KleinFour, g (act h (act k x)) = g (act (e h) x) :=
        fun h => by rw [hact]; rfl
      simp only [hrew]
      exact Equiv.sum_comp e (fun h => g (act h x))
    have hclose : ∀ x, |kleinAvg act g x - f x| < δ / 4 := by
      intro x
      have hdiff : kleinAvg act g x - f x =
          (1 / 4 : ℝ) * ∑ k : KleinFour, (g (act k x) - f (act k x)) := by
        unfold kleinAvg
        rw [Finset.sum_sub_distrib]
        have hfsum : ∑ k : KleinFour, f (act k x) = 4 * f x := by
          simp only [hf, Finset.sum_const, hcard, nsmul_eq_mul]
          ring
        rw [hfsum]
        ring
      rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      have hsum_lt : |∑ k : KleinFour, (g (act k x) - f (act k x))| < 4 * (δ / 4) := by
        calc |∑ k : KleinFour, (g (act k x) - f (act k x))|
            ≤ ∑ k : KleinFour, |g (act k x) - f (act k x)| := Finset.abs_sum_le_sum_abs _ _
          _ < ∑ _k : KleinFour, (δ / 4) :=
              Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ => hgf (act k x)
          _ = 4 * (δ / 4) := by
              simp only [Finset.sum_const, hcard, nsmul_eq_mul]
              ring
      linarith
    have hdesc : ∀ x, kleinAvg act dg x ≤ -c₀ / 2 := by
      intro x
      unfold kleinAvg
      have hterm : ∀ k : KleinFour, dg (act k x) ≤ -c₀ / 2 := by
        intro k
        have h1 := (abs_lt.mp (hdg (act k x))).2
        have h2 := hdf_le (act k x)
        linarith
      have hsum : ∑ k : KleinFour, dg (act k x) ≤ ∑ _k : KleinFour, (-c₀ / 2) :=
        Finset.sum_le_sum fun k _ => hterm k
      simp only [Finset.sum_const, hcard, nsmul_eq_mul] at hsum
      linarith
    refine ⟨hinv, hclose, hdesc, ?_⟩
    intro x a hEq
    have hcl := hclose x
    rw [hEq] at hcl
    have hδ_pos : 0 < δ / 4 := lt_of_le_of_lt (abs_nonneg _) hcl
    have hab := abs_lt.mp hcl
    constructor <;> linarith
  · intro term c hc hterm hbound
    have hgeom : Summable (fun j : ℕ => ((2 : ℝ)⁻¹) ^ j) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hsumm : Summable (fun j => c j * term j) := by
      refine Summable.of_norm_bounded (g := fun j : ℕ => ((2 : ℝ)⁻¹) ^ j) hgeom ?_
      intro j
      simpa [Real.norm_eq_abs] using hbound j
    have hterm_le : ∀ j, c j * term j ≤ 0 := fun j =>
      mul_nonpos_of_nonneg_of_nonpos (hc j).le (hterm j)
    have hle0 : (∑' j, c j * term j) ≤ 0 := by
      have := hsumm.tsum_le_tsum hterm_le summable_zero
      simpa using this
    refine ⟨hsumm, hle0, ?_⟩
    rintro ⟨j₀, hj₀⟩
    have hlt : c j₀ * term j₀ < 0 := mul_neg_of_pos_of_neg (hc j₀) hj₀
    have hsplit : (∑' j, c j * term j) =
        c j₀ * term j₀ + ∑' j, if j = j₀ then 0 else c j * term j :=
      hsumm.tsum_eq_add_tsum_ite j₀
    have hrem_summ : Summable (fun j => if j = j₀ then (0 : ℝ) else c j * term j) := by
      refine Summable.of_norm_bounded (g := fun j : ℕ => ((2 : ℝ)⁻¹) ^ j) hgeom ?_
      intro j
      split_ifs
      · simp
      · simpa [Real.norm_eq_abs] using hbound j
    have hrem_le : (∑' j, if j = j₀ then (0 : ℝ) else c j * term j) ≤ 0 := by
      have hle_pt : ∀ j, (if j = j₀ then (0 : ℝ) else c j * term j) ≤ 0 := fun j => by
        split_ifs
        · exact le_rfl
        · exact hterm_le j
      have := hrem_summ.tsum_le_tsum hle_pt summable_zero
      simpa using this
    linarith
  · intro E _ _ L g Vtilde χ hχ0 hχ1 hLg hLV
    dsimp only
    set Z := χ • (-g) + (1 - χ) • Vtilde
    set s := Real.sqrt (1 + ‖Z‖ ^ 2)
    have hsq_pos : 0 < 1 + ‖Z‖ ^ 2 := by positivity
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hsq_pos
    have hnorm_lt : ‖s⁻¹ • Z‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos)]
      rw [inv_mul_lt_iff₀ hs_pos, mul_one]
      have hlt : ‖Z‖ ^ 2 < 1 + ‖Z‖ ^ 2 := by linarith
      calc ‖Z‖ = Real.sqrt (‖Z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg Z)).symm
        _ < Real.sqrt (1 + ‖Z‖ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
    have hLZ : L Z < 0 := by
      have hmap : L Z = χ * L (-g) + (1 - χ) * L Vtilde := by
        simp [Z, map_add, map_smul, smul_eq_mul]
      rw [hmap]
      by_cases h0 : χ = 0
      · subst h0; linarith
      · have hχpos : 0 < χ := lt_of_le_of_ne hχ0 (Ne.symm h0)
        have h1 : χ * L (-g) < 0 := mul_neg_of_pos_of_neg hχpos hLg
        have h2 : (1 - χ) * L Vtilde ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hLV.le
        linarith
    have hLV_neg : L (s⁻¹ • Z) < 0 := by
      rw [map_smul, smul_eq_mul]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr hs_pos) hLZ
    exact ⟨hnorm_lt, hLV_neg⟩
  · intro f a₀ ε c₁ T hc₁ hε hT hf0 hderiv hband hfT
    rcases eq_or_lt_of_le hT with rfl | hTpos
    · positivity
    · have hcont : ContinuousOn f (Set.Icc 0 T) :=
        fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
      have hoo : ∀ t ∈ Set.Ioo (0 : ℝ) T, HasDerivAt f (deriv f t) t :=
        fun t ht => hderiv t (Set.Ioo_subset_Icc_self ht)
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) hTpos hcont hoo
      have hξ_d : deriv f ξ ≤ -c₁ := (hband ξ ⟨hξ.1.le, hξ.2⟩).2
      have hdiff : f T - f 0 = deriv f ξ * T := by
        have h1 : deriv f ξ = (f T - f 0) / T := by simpa [sub_zero] using hslope
        have := (eq_div_iff hTpos.ne').mp h1
        linarith
      have hmul : c₁ * T ≤ a₀ ^ 2 := by nlinarith
      exact (le_div_iff₀ hc₁).mpr (by linarith)
  · intro S actS t₁ t₂ ht₁ ht₂ ht₁_inv ht₂_inv
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k ⟨z, t⟩
      simp [collarRescale, ht₁_inv, ht₂_inv]
    · intro z
      simp [collarRescale]
    · intro z
      have hne : t₁ z ≠ 0 := (ht₁ z).ne'
      simp [collarRescale, div_mul_cancel₀ _ hne]
    · refine ⟨?_, ?_, ?_⟩
      · intro ⟨z, t⟩ ⟨ht0, htle⟩
        dsimp only [collarRescale]
        have hratio_pos : 0 < t₂ z / t₁ z := div_pos (ht₂ z) (ht₁ z)
        refine ⟨mul_nonneg hratio_pos.le ht0, ?_⟩
        calc (t₂ z / t₁ z) * t ≤ (t₂ z / t₁ z) * t₁ z :=
              mul_le_mul_of_nonneg_left htle hratio_pos.le
          _ = t₂ z := div_mul_cancel₀ _ (ht₁ z).ne'
      · intro ⟨z₁, s₁⟩ _ ⟨z₂, s₂⟩ _ hEq
        have hz : z₁ = z₂ := congrArg Prod.fst hEq
        subst hz
        have hs : (t₂ z₁ / t₁ z₁) * s₁ = (t₂ z₁ / t₁ z₁) * s₂ := congrArg Prod.snd hEq
        have hratio_ne : t₂ z₁ / t₁ z₁ ≠ 0 := (div_pos (ht₂ z₁) (ht₁ z₁)).ne'
        exact Prod.ext rfl (mul_left_cancel₀ hratio_ne hs)
      · intro ⟨z, s⟩ ⟨hs0, hsle⟩
        refine ⟨(z, (t₁ z / t₂ z) * s), ?_, ?_⟩
        · have hratio_pos : 0 < t₁ z / t₂ z := div_pos (ht₁ z) (ht₂ z)
          refine ⟨mul_nonneg hratio_pos.le hs0, ?_⟩
          calc (t₁ z / t₂ z) * s ≤ (t₁ z / t₂ z) * t₂ z :=
                mul_le_mul_of_nonneg_left hsle hratio_pos.le
            _ = t₁ z := div_mul_cancel₀ _ (ht₂ z).ne'
        · dsimp only [collarRescale]
          ext
          · rfl
          · have h1 : t₁ z ≠ 0 := (ht₁ z).ne'
            have h2 : t₂ z ≠ 0 := (ht₂ z).ne'
            field_simp [h1, h2]

end ReversibleFinsler
