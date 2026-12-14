-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReversibleFinsler.Core.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ReversibleFinsler

private lemma diff_bounds_no_crossing
    (dφ ddφ : ℝ → ℝ) (t₀ μ_lo μ_hi c a b : ℝ)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b)
    (hcont : ContinuousOn dφ (Set.Icc 0 1))
    (hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ≠ t₀ → HasDerivAt dφ (ddφ t) t)
    (hbound : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ≠ t₀ → μ_lo * c ≤ ddφ t ∧ ddφ t ≤ μ_hi * c)
    (hno : t₀ ∉ Set.Ioo a b) :
    μ_lo * c * (b - a) ≤ dφ b - dφ a ∧ dφ b - dφ a ≤ μ_hi * c * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hsub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc ha.1 hb.2
    have hsub_oo : Set.Ioo a b ⊆ Set.Ioo (0 : ℝ) 1 := Set.Ioo_subset_Ioo ha.1 hb.2
    have hcont' : ContinuousOn dφ (Set.Icc a b) := hcont.mono hsub
    have hderiv' : ∀ t ∈ Set.Ioo a b, HasDerivAt dφ (ddφ t) t := by
      intro t ht
      exact hderiv t (hsub_oo ht) (fun h => hno (h ▸ ht))
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope dφ ddφ hlt hcont' hderiv'
    have hξ_ne : ξ ≠ t₀ := fun h => hno (h ▸ hξ)
    have hξ_b := hbound ξ (hsub_oo hξ) hξ_ne
    have hpos : 0 < b - a := sub_pos.mpr hlt
    have heq : dφ b - dφ a = ddφ ξ * (b - a) := by
      have := (eq_div_iff hpos.ne').mp hslope
      linarith
    rw [heq]
    constructor
    · exact mul_le_mul_of_nonneg_right hξ_b.1 hpos.le
    · exact mul_le_mul_of_nonneg_right hξ_b.2 hpos.le

private lemma diff_bounds_all
    (dφ ddφ : ℝ → ℝ) (t₀ μ_lo μ_hi c a b : ℝ)
    (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b)
    (hcont : ContinuousOn dφ (Set.Icc 0 1))
    (hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ≠ t₀ → HasDerivAt dφ (ddφ t) t)
    (hbound : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ≠ t₀ → μ_lo * c ≤ ddφ t ∧ ddφ t ≤ μ_hi * c) :
    μ_lo * c * (b - a) ≤ dφ b - dφ a ∧ dφ b - dφ a ≤ μ_hi * c * (b - a) := by
  by_cases hmem : t₀ ∈ Set.Ioo a b
  · have h1 := diff_bounds_no_crossing dφ ddφ t₀ μ_lo μ_hi c a t₀ ha ht₀ hmem.1.le
      hcont hderiv hbound (fun h => lt_irrefl t₀ h.2)
    have h2 := diff_bounds_no_crossing dφ ddφ t₀ μ_lo μ_hi c t₀ b ht₀ hb hmem.2.le
      hcont hderiv hbound (fun h => lt_irrefl t₀ h.1)
    constructor <;> linarith
  · exact diff_bounds_no_crossing dφ ddφ t₀ μ_lo μ_hi c a b ha hb hab hcont hderiv hbound hmem

/-- **Target 1 (Lemma 2.1, Corollary 2.2, Lemma 4.2 monotonicity).** -/
public theorem t01_quadratic_convexity_and_legendre_monotonicity :
    (∀ (φ dφ ddφ : ℝ → ℝ) (t₀ μ_lo μ_hi c : ℝ),
      0 < μ_lo → μ_lo ≤ μ_hi → 0 ≤ c → t₀ ∈ Set.Icc (0 : ℝ) 1 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (dφ t) t) →
      ContinuousOn dφ (Set.Icc 0 1) →
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, t ≠ t₀ → HasDerivAt dφ (ddφ t) t) →
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, t ≠ t₀ → μ_lo * c ≤ ddφ t ∧ ddφ t ≤ μ_hi * c) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |dφ t - dφ s| ≤ (μ_hi * c) * |t - s|) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, μ_lo * c * t ≤ dφ t - dφ 0) ∧
      (μ_lo / 2) * c ≤ φ 1 - φ 0 - dφ 0) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (G : E → ℝ) (L : E → (E →L[ℝ] ℝ)) (μ_lo : ℝ),
      0 < μ_lo →
      (∀ v w : E, (μ_lo / 2) * ‖w - v‖ ^ 2 ≤ G w - G v - L v (w - v)) →
      (∀ v w : E, μ_lo * ‖w - v‖ ^ 2 ≤ (L w - L v) (w - v)) ∧ Function.Injective L) ∧
    (∀ (D ω Eseq W : ℕ → ℝ) (μ_lo B E : ℝ),
      0 < μ_lo →
      (∀ i, 0 ≤ D i) →
      (∀ i, (μ_lo / 2) * D i ≤ ω i * B + (1 / 2) * (Eseq i - E) - W i) →
      Filter.Tendsto ω Filter.atTop (nhds 0) →
      Filter.Tendsto Eseq Filter.atTop (nhds E) →
      Filter.Tendsto W Filter.atTop (nhds 0) →
      Filter.Tendsto D Filter.atTop (nhds 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro φ dφ ddφ t₀ μ_lo μ_hi c hμ_pos hμ_le hc ht₀ hφ hcont hderiv hbound
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hμc_nonneg : 0 ≤ μ_lo * c := mul_nonneg hμ_pos.le hc
    have hlip : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |dφ t - dφ s| ≤ (μ_hi * c) * |t - s| := by
      intro s hs t ht
      rcases le_total s t with hst | hts
      · have hb := diff_bounds_all dφ ddφ t₀ μ_lo μ_hi c s t ht₀ hs ht hst hcont hderiv hbound
        have hnn : 0 ≤ dφ t - dφ s := le_trans (mul_nonneg hμc_nonneg (sub_nonneg.mpr hst)) hb.1
        rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hst)]
        exact hb.2
      · have hb := diff_bounds_all dφ ddφ t₀ μ_lo μ_hi c t s ht₀ ht hs hts hcont hderiv hbound
        have hnn : 0 ≤ dφ s - dφ t := le_trans (mul_nonneg hμc_nonneg (sub_nonneg.mpr hts)) hb.1
        rw [abs_sub_comm, abs_sub_comm t s, abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hts)]
        exact hb.2
    have hlow : ∀ t ∈ Set.Icc (0 : ℝ) 1, μ_lo * c * t ≤ dφ t - dφ 0 := by
      intro t ht
      have hb := diff_bounds_all dφ ddφ t₀ μ_lo μ_hi c 0 t ht₀ h0_mem ht ht.1 hcont hderiv hbound
      simpa using hb.1
    refine ⟨hlip, hlow, ?_⟩
    let ψ : ℝ → ℝ := fun t => φ t - φ 0 - dφ 0 * t - (μ_lo / 2) * c * t ^ 2
    have hψ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (dφ t - dφ 0 - μ_lo * c * t) t := by
      intro t ht
      have h1 : HasDerivAt (fun s => φ s - φ 0) (dφ t) t := (hφ t ht).sub_const (φ 0)
      have h2 : HasDerivAt (fun s => dφ 0 * s) (dφ 0) t := by
        simpa using (hasDerivAt_id t).const_mul (dφ 0)
      have h3 : HasDerivAt (fun s => (μ_lo / 2) * c * s ^ 2) (μ_lo * c * t) t := by
        have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
          simpa [Nat.cast_ofNat] using hasDerivAt_pow 2 t
        convert hp.const_mul ((μ_lo / 2) * c) using 1
        ring
      exact (h1.sub h2).sub h3
    have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) :=
      fun t ht => (hψ_deriv t ht).continuousAt.continuousWithinAt
    have hψ_oo : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ψ (dφ t - dφ 0 - μ_lo * c * t) t :=
      fun t ht => hψ_deriv t (Set.Ioo_subset_Icc_self ht)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope ψ _ zero_lt_one hψ_cont hψ_oo
    have hξ_ge : 0 ≤ dφ ξ - dφ 0 - μ_lo * c * ξ := by
      have := hlow ξ (Set.Ioo_subset_Icc_self hξ)
      linarith
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    have hψ1 : 0 ≤ ψ 1 := by
      have : ψ 1 - ψ 0 = dφ ξ - dφ 0 - μ_lo * c * ξ := by
        simpa [sub_zero, div_one] using hslope.symm
      linarith
    dsimp [ψ] at hψ1
    linarith
  · intro E _ _ G L μ_lo hμ_pos hconv
    have hmono : ∀ v w : E, μ_lo * ‖w - v‖ ^ 2 ≤ (L w - L v) (w - v) := by
      intro v w
      have h1 := hconv v w
      have h2 := hconv w v
      have hnorm : ‖v - w‖ = ‖w - v‖ := norm_sub_rev v w
      have hlin : L w (v - w) = -L w (w - v) := by
        rw [← neg_sub w v, map_neg]
      rw [hnorm, hlin] at h2
      have hsub : (L w - L v) (w - v) = L w (w - v) - L v (w - v) := rfl
      linarith
    refine ⟨hmono, ?_⟩
    intro v w hEq
    have h1 := hmono v w
    rw [hEq, sub_self, zero_apply] at h1
    have hsq : ‖w - v‖ ^ 2 ≤ 0 := by nlinarith
    have hzero : ‖w - v‖ = 0 := by nlinarith [sq_nonneg ‖w - v‖, norm_nonneg (w - v)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm
  · intro D ω Eseq W μ_lo B E hμ_pos hD_nn hD_ub hω hE hW
    let g : ℕ → ℝ := fun i => (2 / μ_lo) * (ω i * B + (1 / 2) * (Eseq i - E) - W i)
    have hg_tendsto : Filter.Tendsto g Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun i => ω i * B) Filter.atTop (nhds (0 * B)) :=
        hω.mul_const B
      have h2 : Filter.Tendsto (fun i => (1 / 2 : ℝ) * (Eseq i - E)) Filter.atTop
          (nhds ((1 / 2 : ℝ) * (E - E))) :=
        (hE.sub_const E).const_mul (1 / 2 : ℝ)
      have h3 : Filter.Tendsto (fun i => ω i * B + (1 / 2) * (Eseq i - E) - W i) Filter.atTop
          (nhds (0 * B + (1 / 2) * (E - E) - 0)) :=
        (h1.add h2).sub hW
      have h4 := h3.const_mul (2 / μ_lo)
      have hval : (2 / μ_lo) * (0 * B + (1 / 2 : ℝ) * (E - E) - 0) = 0 := by ring
      simpa [g, hval] using h4
    have hD_le_g : ∀ i, D i ≤ g i := by
      intro i
      have hmul := mul_le_mul_of_nonneg_left (hD_ub i) (by positivity : (0 : ℝ) ≤ 2 / μ_lo)
      have hleft : (2 / μ_lo) * ((μ_lo / 2) * D i) = D i := by
        have hne : μ_lo ≠ 0 := hμ_pos.ne'
        field_simp [hne]
      rw [hleft] at hmul
      exact hmul
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg_tendsto hD_nn hD_le_g

end ReversibleFinsler
