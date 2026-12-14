-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReversibleFinsler.Core.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ReversibleFinsler

private lemma arclength_pointwise (u L v : ℝ) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hL : 0 < L) (hv : 0 ≤ v) :
    0 < arclengthFactor u L v ∧
    v ^ 2 / arclengthFactor u L v ≤ (1 - u) * v ^ 2 + u * L * v := by
  have hfac : 0 < arclengthFactor u L v := by
    unfold arclengthFactor
    have : 0 ≤ u * (v / L) := by positivity
    linarith
  refine ⟨hfac, ?_⟩
  rw [div_le_iff₀ hfac]
  unfold arclengthFactor
  have hdiff : ((1 - u) * v ^ 2 + u * L * v) * ((1 - u) + u * (v / L)) - v ^ 2 =
      u * (1 - u) * v * (v - L) ^ 2 / L := by
    have hLne : L ≠ 0 := hL.ne'
    field_simp [hLne]
    ring
  have hnn : 0 ≤ u * (1 - u) * v * (v - L) ^ 2 / L := by
    have h1u : 0 ≤ 1 - u := by linarith
    positivity
  linarith

private lemma weighted_cauchy_schwarz {ι : Type} (s : Finset ι) (w v : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) :
    (∑ i ∈ s, w i * v i) ^ 2 ≤ ∑ i ∈ s, w i * (v i) ^ 2 := by
  set L := ∑ i ∈ s, w i * v i
  have hnn : 0 ≤ ∑ i ∈ s, w i * (v i - L) ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hexp : ∑ i ∈ s, w i * (v i - L) ^ 2 =
      (∑ i ∈ s, w i * (v i) ^ 2) - 2 * L * (∑ i ∈ s, w i * v i) + L ^ 2 * (∑ i ∈ s, w i) := by
    have hterm : ∀ i ∈ s, w i * (v i - L) ^ 2 =
        w i * (v i) ^ 2 - 2 * L * (w i * v i) + L ^ 2 * w i := fun i _ => by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hexp, hsum] at hnn
  linarith

private lemma chebyshev_reparam_step {ι : Type} (s : Finset ι) (w v : ι → ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hw : ∀ i ∈ s, 0 ≤ w i) (hv : ∀ i ∈ s, 0 ≤ v i)
    (hsum : ∑ i ∈ s, w i = 1) :
    let L := ∑ i ∈ s, w i * v i
    let E := ∑ i ∈ s, w i * (v i) ^ 2
    (∑ i ∈ s, w i * ((v i) ^ 2 / reparamFactor δ 1 L (v i))) ≤ E := by
  intro L E
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hv i hi)
  have hLδ : 0 < L + δ := by linarith
  have hLδ_sum : L + δ = ∑ i ∈ s, w i * (v i + δ) := by
    have : ∑ i ∈ s, w i * (v i + δ) = (∑ i ∈ s, w i * v i) + δ * (∑ i ∈ s, w i) := by
      have ht : ∀ i ∈ s, w i * (v i + δ) = w i * v i + δ * w i := fun i _ => by ring
      rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [this, hsum, mul_one]
  have hrew : ∀ i ∈ s, w i * ((v i) ^ 2 / reparamFactor δ 1 L (v i)) =
      (L + δ) * (w i * ((v i) ^ 2 / (v i + δ))) := by
    intro i hi
    unfold reparamFactor
    have hvi : 0 < v i + δ := by linarith [hv i hi]
    field_simp [hLδ.ne', hvi.ne']
    ring
  rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
  have hdouble : 0 ≤ ∑ i ∈ s, ∑ j ∈ s,
      w i * w j * ((v i + δ) - (v j + δ)) * ((v i) ^ 2 / (v i + δ) - (v j) ^ 2 / (v j + δ)) := by
    refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => ?_
    have hvi : 0 < v i + δ := by linarith [hv i hi]
    have hvj : 0 < v j + δ := by linarith [hv j hj]
    have hkey : ((v i + δ) - (v j + δ)) * ((v i) ^ 2 / (v i + δ) - (v j) ^ 2 / (v j + δ)) =
        (v i - v j) ^ 2 * (v i * v j + (v i + v j) * δ) / ((v i + δ) * (v j + δ)) := by
      field_simp [hvi.ne', hvj.ne']
      ring
    rw [mul_assoc, hkey]
    have hnn1 : 0 ≤ w i * w j := mul_nonneg (hw i hi) (hw j hj)
    have hnn2 : 0 ≤ v i * v j + (v i + v j) * δ := by
      have := hv i hi
      have := hv j hj
      positivity
    have hnn3 : 0 ≤ (v i - v j) ^ 2 * (v i * v j + (v i + v j) * δ) / ((v i + δ) * (v j + δ)) := by
      positivity
    exact mul_nonneg hnn1 hnn3
  have hexp : ∑ i ∈ s, ∑ j ∈ s,
      w i * w j * ((v i + δ) - (v j + δ)) * ((v i) ^ 2 / (v i + δ) - (v j) ^ 2 / (v j + δ)) =
      2 * ((∑ i ∈ s, w i) * E - (∑ i ∈ s, w i * (v i + δ)) *
        (∑ j ∈ s, w j * ((v j) ^ 2 / (v j + δ)))) := by
    have hterm : ∀ i ∈ s, ∀ j ∈ s,
        w i * w j * ((v i + δ) - (v j + δ)) * ((v i) ^ 2 / (v i + δ) - (v j) ^ 2 / (v j + δ)) =
        (w j * (w i * (v i) ^ 2) + w i * (w j * (v j) ^ 2)) -
        ((w i * (v i + δ)) * (w j * ((v j) ^ 2 / (v j + δ))) +
         (w j * (v j + δ)) * (w i * ((v i) ^ 2 / (v i + δ)))) := by
      intro i hi j hj
      have hvi : v i + δ ≠ 0 := (by linarith [hv i hi] : 0 < v i + δ).ne'
      have hvj : v j + δ ≠ 0 := (by linarith [hv j hj] : 0 < v j + δ).ne'
      field_simp [hvi, hvj]
      ring
    calc ∑ i ∈ s, ∑ j ∈ s,
          w i * w j * ((v i + δ) - (v j + δ)) * ((v i) ^ 2 / (v i + δ) - (v j) ^ 2 / (v j + δ))
        = ∑ i ∈ s, ∑ j ∈ s,
            ((w j * (w i * (v i) ^ 2) + w i * (w j * (v j) ^ 2)) -
             ((w i * (v i + δ)) * (w j * ((v j) ^ 2 / (v j + δ))) +
              (w j * (v j + δ)) * (w i * ((v i) ^ 2 / (v i + δ))))) :=
          Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hterm i hi j hj
      _ = 2 * ((∑ i ∈ s, w i) * E - (∑ i ∈ s, w i * (v i + δ)) *
            (∑ j ∈ s, w j * ((v j) ^ 2 / (v j + δ)))) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
          have s1 : (∑ i ∈ s, ∑ j ∈ s, w j * (w i * (v i) ^ 2)) = (∑ j ∈ s, w j) * E := by
            simp only [← Finset.sum_mul, E, ← Finset.mul_sum]
          have s2 : (∑ i ∈ s, ∑ j ∈ s, w i * (w j * (v j) ^ 2)) = (∑ i ∈ s, w i) * E := by
            simp only [← Finset.mul_sum, E]
            rw [← Finset.sum_mul]
          have s3 : (∑ i ∈ s, ∑ j ∈ s, (w i * (v i + δ)) * (w j * ((v j) ^ 2 / (v j + δ)))) =
              (∑ i ∈ s, w i * (v i + δ)) * (∑ j ∈ s, w j * ((v j) ^ 2 / (v j + δ))) := by
            simp only [← Finset.mul_sum, ← Finset.sum_mul]
          have s4 : (∑ i ∈ s, ∑ j ∈ s, (w j * (v j + δ)) * (w i * ((v i) ^ 2 / (v i + δ)))) =
              (∑ j ∈ s, w j * (v j + δ)) * (∑ i ∈ s, w i * ((v i) ^ 2 / (v i + δ))) := by
            rw [Finset.sum_comm]
            simp only [← Finset.mul_sum, ← Finset.sum_mul]
          rw [s1, s2, s3, s4]
          ring
  rw [hexp, hsum, one_mul, ← hLδ_sum] at hdouble
  linarith

private lemma inv_convex_step (t c : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hc : 0 < c) :
    1 / ((1 - t) + t * c) ≤ (1 - t) + t / c := by
  have hden : 0 < (1 - t) + t * c := by
    by_cases h : t = 0
    · subst h; linarith
    · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h)
      have : 0 ≤ 1 - t := by linarith
      have : 0 < t * c := mul_pos htpos hc
      linarith
  rw [div_le_iff₀ hden]
  have hdiff : ((1 - t) + t / c) * ((1 - t) + t * c) - 1 = t * (1 - t) * (c - 1) ^ 2 / c := by
    field_simp [hc.ne']
    ring
  have hnn : 0 ≤ t * (1 - t) * (c - 1) ^ 2 / c := by
    have : 0 ≤ 1 - t := by linarith
    positivity
  linarith

private lemma filling_induction {Z : Type} (F : FilteredFillingSystem Z) :
    ∀ (m : ℕ) (a : ℝ) (z : Z),
      0 < a → a ≤ F.a_j + 1 + (m : ℝ) → F.NullAt a z →
      F.BoundsAt (a + (max F.H_j F.R + 1)) z := by
  intro m
  induction m with
  | zero =>
    intro a z ha hle hnull
    have hbase : a ≤ F.a_j + 1 := by simpa using hle
    have hR := F.fixed_fill (F.null_mono hbase hnull)
    refine F.bounds_mono ?_ hR
    have : F.R ≤ max F.H_j F.R := le_max_right _ _
    linarith
  | succ m ih =>
    intro a z ha hle hnull
    by_cases hsmall : a ≤ F.a_j + 1
    · have hR := F.fixed_fill (F.null_mono hsmall hnull)
      refine F.bounds_mono ?_ hR
      have : F.R ≤ max F.H_j F.R := le_max_right _ _
      linarith
    · push Not at hsmall
      have ha_ge : F.a_j ≤ a := by linarith
      obtain ⟨z', hz'_null, hz'_bnd⟩ := F.step_shorten ha_ge hnull
      have ha1_pos : 0 < a - 1 := by linarith [F.a_j_pos]
      have ha1_le : a - 1 ≤ F.a_j + 1 + (m : ℝ) := by
        push_cast at hle
        linarith
      have hIH := ih (a - 1) z' ha1_pos ha1_le hz'_null
      have hmax := hz'_bnd hIH
      refine F.bounds_mono ?_ hmax
      apply max_le
      · have : F.H_j ≤ max F.H_j F.R := le_max_left _ _
        linarith
      · linarith

/-- **Target 2 (Lemma 3.1, Lemma 3.2(2), Lemmas A.1 and A.4, Proposition 2.3).** -/
public theorem t02_reparametrization_arclength_and_shortening_filling :
    (∀ (u L v : ℝ), 0 ≤ u → u < 1 → 0 < L → 0 ≤ v →
      0 < arclengthFactor u L v ∧
      v ^ 2 / arclengthFactor u L v ≤ (1 - u) * v ^ 2 + u * L * v) ∧
    (∀ {ι : Type} (s : Finset ι) (w v : ι → ℝ) (u : ℝ),
      0 ≤ u → u < 1 →
      (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, 0 ≤ v i) →
      (∑ i ∈ s, w i = 1) →
      0 < (∑ i ∈ s, w i * v i) →
      let L := ∑ i ∈ s, w i * v i
      let E := ∑ i ∈ s, w i * (v i) ^ 2
      (∑ i ∈ s, w i * ((v i) ^ 2 / arclengthFactor u L (v i))) ≤ (1 - u) * E + u * L ^ 2 ∧
      (1 - u) * E + u * L ^ 2 ≤ E) ∧
    (∀ {ι : Type} (s : Finset ι) (w v : ι → ℝ) (δ t : ℝ),
      0 < δ → 0 ≤ t → t ≤ 1 →
      (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, 0 ≤ v i) →
      (∑ i ∈ s, w i = 1) →
      let L := ∑ i ∈ s, w i * v i
      let E := ∑ i ∈ s, w i * (v i) ^ 2
      (∀ i ∈ s, v i / reparamFactor δ 1 L (v i) ≤ L + δ) ∧
      (∑ i ∈ s, w i * ((v i) ^ 2 / reparamFactor δ 1 L (v i))) ≤ L * (L + δ) ∧
      (∑ i ∈ s, w i * ((v i) ^ 2 / reparamFactor δ t L (v i))) ≤ E) ∧
    (∀ (r₀ c : ℝ) (n j : ℕ),
      0 < r₀ → 0 ≤ c → 1 ≤ n →
      (∀ (a δ : ℝ), c < a → 0 < δ →
        ∀ N : ℕ, ((N : ℝ) - 1 ≤ (a + δ) / r₀ ∧ (a + δ) / r₀ < (N : ℝ)) →
        (j : ℝ) ≤ (n : ℝ) * ((N : ℝ) - 1)) →
      (r₀ / (n : ℝ)) * (j : ℝ) ≤ c) ∧
    (∀ (D₀ C B a_j a ℓ : ℝ) (j : ℕ),
      0 ≤ D₀ → 0 ≤ C →
      2 * (D₀ + (j : ℝ) * C + 2) < B →
      max (((j : ℝ) + 1) * B) (2 * (D₀ + ((j : ℝ) + 1) * C + 2)) < a_j →
      a_j ≤ a → 0 ≤ ℓ → ℓ < a →
      let k : ℕ := Nat.floor (a / B)
      j + 1 ≤ k ∧
      (a / 2 ≤ ℓ → ℓ - B / 2 + D₀ + (j : ℝ) * C < a - 1) ∧
      (ℓ < a / 2 → a / 2 + D₀ + (j : ℝ) * C < a - 1)) ∧
    (∀ {Z : Type} (F : FilteredFillingSystem Z),
      ∃ C_j : ℝ, 0 < C_j ∧
        ∀ (a : ℝ) (z : Z), 0 < a → F.NullAt a z → F.BoundsAt (a + C_j) z) := by
  refine ⟨arclength_pointwise, ?_, ?_, ?_, ?_, ?_⟩
  · intro ι s w v u hu0 hu1 hw hv hsum hL
    dsimp only
    set L := ∑ i ∈ s, w i * v i
    set E := ∑ i ∈ s, w i * (v i) ^ 2
    constructor
    · calc ∑ i ∈ s, w i * ((v i) ^ 2 / arclengthFactor u L (v i))
          ≤ ∑ i ∈ s, w i * ((1 - u) * (v i) ^ 2 + u * L * v i) := by
            refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi)
            exact (arclength_pointwise u L (v i) hu0 hu1 hL (hv i hi)).2
        _ = (1 - u) * E + u * L ^ 2 := by
            have ht : ∀ i ∈ s, w i * ((1 - u) * (v i) ^ 2 + u * L * v i) =
                (1 - u) * (w i * (v i) ^ 2) + (u * L) * (w i * v i) := fun i _ => by ring
            rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            ring
    · have hcs := weighted_cauchy_schwarz s w v hw hsum
      have : u * L ^ 2 ≤ u * E := mul_le_mul_of_nonneg_left hcs hu0
      linarith
  · intro ι s w v δ t hδ ht0 ht1 hw hv hsum
    dsimp only
    set L := ∑ i ∈ s, w i * v i
    set E := ∑ i ∈ s, w i * (v i) ^ 2
    have hL_nn : 0 ≤ L := Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hv i hi)
    have hLδ : 0 < L + δ := by linarith
    have hspd : ∀ i ∈ s, v i / reparamFactor δ 1 L (v i) ≤ L + δ := by
      intro i hi
      unfold reparamFactor
      have hvi : 0 < v i + δ := by linarith [hv i hi]
      have hrew : v i / ((1 - 1) + 1 * (v i + δ) / (L + δ)) = (L + δ) * v i / (v i + δ) := by
        field_simp [hLδ.ne', hvi.ne']
        ring
      rw [hrew, div_le_iff₀ hvi]
      nlinarith [hv i hi]
    refine ⟨hspd, ?_, ?_⟩
    · calc ∑ i ∈ s, w i * ((v i) ^ 2 / reparamFactor δ 1 L (v i))
          ≤ ∑ i ∈ s, w i * (v i * (L + δ)) := by
            refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi)
            have h1 := hspd i hi
            have h2 := mul_le_mul_of_nonneg_left h1 (hv i hi)
            have : v i * (v i / reparamFactor δ 1 L (v i)) =
                (v i) ^ 2 / reparamFactor δ 1 L (v i) := by ring
            linarith
        _ = L * (L + δ) := by
            have ht : ∀ i ∈ s, w i * (v i * (L + δ)) = (L + δ) * (w i * v i) := fun i _ => by ring
            rw [Finset.sum_congr rfl ht, ← Finset.mul_sum]
            ring
    · have hcheb := chebyshev_reparam_step s w v δ hδ hw hv hsum
      calc ∑ i ∈ s, w i * ((v i) ^ 2 / reparamFactor δ t L (v i))
          ≤ ∑ i ∈ s, w i * ((1 - t) * (v i) ^ 2 +
              t * ((v i) ^ 2 / reparamFactor δ 1 L (v i))) := by
            refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi)
            have hvi : 0 < v i + δ := by linarith [hv i hi]
            set c := (v i + δ) / (L + δ)
            have hc : 0 < c := div_pos hvi hLδ
            have hconv := inv_convex_step t c ht0 ht1 hc
            have hf1 : reparamFactor δ t L (v i) = (1 - t) + t * c := by
              unfold reparamFactor
              dsimp [c]
              ring
            have hf2 : reparamFactor δ 1 L (v i) = c := by
              unfold reparamFactor
              dsimp [c]
              ring
            rw [hf1, hf2]
            have hmul := mul_le_mul_of_nonneg_left hconv (sq_nonneg (v i))
            have hl : (v i) ^ 2 * (1 / ((1 - t) + t * c)) = (v i) ^ 2 / ((1 - t) + t * c) := by
              ring
            have hr : (v i) ^ 2 * ((1 - t) + t / c) =
                (1 - t) * (v i) ^ 2 + t * ((v i) ^ 2 / c) := by ring
            linarith
        _ = (1 - t) * E + t * (∑ i ∈ s, w i * ((v i) ^ 2 / reparamFactor δ 1 L (v i))) := by
            have ht : ∀ i ∈ s,
                w i * ((1 - t) * (v i) ^ 2 + t * ((v i) ^ 2 / reparamFactor δ 1 L (v i))) =
                (1 - t) * (w i * (v i) ^ 2) +
                t * (w i * ((v i) ^ 2 / reparamFactor δ 1 L (v i))) := fun i _ => by ring
            rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ (1 - t) * E + t * E := by
            have := mul_le_mul_of_nonneg_left hcheb ht0
            linarith
        _ = E := by ring
  · intro r₀ c n j hr₀ hc hn hhyp
    apply le_of_forall_pos_le_add
    intro ε hε
    set a := c + ε / 2
    set δ := ε / 2
    have ha : c < a := by dsimp [a]; linarith
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hratio_nn : 0 ≤ (a + δ) / r₀ := by
      have : 0 ≤ a + δ := by linarith
      exact div_nonneg this hr₀.le
    set N : ℕ := Nat.floor ((a + δ) / r₀) + 1
    have hN1 : (N : ℝ) - 1 ≤ (a + δ) / r₀ := by
      have hfl := Nat.floor_le hratio_nn
      dsimp [N]
      push_cast
      linarith
    have hN2 : (a + δ) / r₀ < (N : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((a + δ) / r₀)
      dsimp [N]
      push_cast
      linarith
    have hj_le := hhyp a δ ha hδ N ⟨hN1, hN2⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    have hstep1 : (j : ℝ) ≤ (n : ℝ) * ((a + δ) / r₀) :=
      le_trans hj_le (mul_le_mul_of_nonneg_left hN1 hn_pos.le)
    have hstep2 : (r₀ / (n : ℝ)) * (j : ℝ) ≤ a + δ := by
      have hmul := mul_le_mul_of_nonneg_left hstep1 (by positivity : (0 : ℝ) ≤ r₀ / (n : ℝ))
      have hrhs : (r₀ / (n : ℝ)) * ((n : ℝ) * ((a + δ) / r₀)) = a + δ := by
        field_simp [hn_pos.ne', hr₀.ne']
      linarith
    dsimp [a, δ] at hstep2
    linarith
  · intro D₀ C B a_j a ℓ j hD₀ hC hB ha_j ha hℓ0 hℓa
    dsimp only
    have hB_pos : 0 < B := by
      have : 0 ≤ (j : ℝ) * C := mul_nonneg (Nat.cast_nonneg j) hC
      linarith
    have ha_gt1 : ((j : ℝ) + 1) * B < a := lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) ha_j) ha
    have ha_gt2 : 2 * (D₀ + ((j : ℝ) + 1) * C + 2) < a :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) ha_j) ha
    have hk : j + 1 ≤ Nat.floor (a / B) := by
      have ha_pos : 0 ≤ a := le_trans hℓ0 hℓa.le
      rw [Nat.le_floor_iff (div_nonneg ha_pos hB_pos.le)]
      rw [le_div_iff₀ hB_pos]
      push_cast
      linarith
    refine ⟨hk, ?_, ?_⟩
    · intro hge
      linarith
    · intro hlt
      linarith
  · intro Z F
    refine ⟨max F.H_j F.R + 1, ?_, ?_⟩
    · have : 0 ≤ max F.H_j F.R := le_trans F.H_j_nonneg (le_max_left _ _)
      linarith
    · intro a z ha hnull
      set m : ℕ := Nat.ceil (max 0 (a - (F.a_j + 1)))
      have hle : a ≤ F.a_j + 1 + (m : ℝ) := by
        have h1 : a - (F.a_j + 1) ≤ max 0 (a - (F.a_j + 1)) := le_max_right _ _
        have h2 : max 0 (a - (F.a_j + 1)) ≤ (m : ℝ) := Nat.le_ceil _
        linarith
      exact filling_induction F m a z ha hle hnull

end ReversibleFinsler
