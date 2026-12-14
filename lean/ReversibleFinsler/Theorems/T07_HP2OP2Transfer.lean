-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReversibleFinsler.Core.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic.Ring

@[expose] public section

namespace ReversibleFinsler

/-!
# Proof of T07 — Suspension-Hopf Modular Arithmetic and Odd-Degree Transfer
-/

private lemma t07_zmod_unit_odd {k : ℕ} (hk : 1 ≤ k) (u : (ZMod (2 ^ k))ˣ) :
    (u : ZMod (2 ^ k)).val % 2 = 1 := by
  have hcop : Nat.Coprime (u : ZMod (2 ^ k)).val (2 ^ k) :=
    (ZMod.isUnit_iff_coprime (u : ZMod (2 ^ k)).val (2 ^ k)).mp (by simp)
  have h2dvd : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  have hcop2 : Nat.Coprime (u : ZMod (2 ^ k)).val 2 := hcop.coprime_dvd_right h2dvd
  exact Nat.odd_iff.mp (Nat.coprime_two_right.mp hcop2)

private lemma t07_suspension_hopf_general
    (k m_odd : ℕ) [NeZero (2 ^ k * m_odd)]
    (hk : 1 ≤ k) (hm_odd : m_odd % 2 = 1)
    (e_φ e_α : ZMod (2 ^ k * m_odd)) (h₀ : ℤ)
    (hφ : e_φ.val % 2 = 1) (hα : e_α.val % 2 = 1) (hh₀ : h₀ % 2 = 1) :
    ∃ L l t : ℤ,
      L % 2 = 1 ∧ l % 2 = 1 ∧ t % 2 = 1 ∧
      l = h₀ * L ∧ t = h₀ * L ^ 2 ∧
      (l : ZMod (2 ^ k * m_odd)) * e_φ = (t : ZMod (2 ^ k * m_odd)) * e_α ∧
      l ^ 2 = t * h₀ := by
  have _ : NeZero (2 ^ k) := ⟨pow_ne_zero k (by norm_num)⟩
  have hcop_2k_m : Nat.Coprime (2 ^ k) m_odd :=
    (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hm_odd)).pow_left k
  have hcop_m_2k : Nat.Coprime m_odd (2 ^ k) := hcop_2k_m.symm
  have hcop_φ_2k : Nat.Coprime e_φ.val (2 ^ k) :=
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hφ)).pow_right k
  have hcop_α_2k : Nat.Coprime e_α.val (2 ^ k) :=
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hα)).pow_right k
  let u_m : (ZMod (2 ^ k))ˣ := ZMod.unitOfCoprime m_odd hcop_m_2k
  let u_φ : (ZMod (2 ^ k))ˣ := ZMod.unitOfCoprime e_φ.val hcop_φ_2k
  let u_α : (ZMod (2 ^ k))ˣ := ZMod.unitOfCoprime e_α.val hcop_α_2k
  let u : (ZMod (2 ^ k))ˣ := u_m⁻¹ * u_φ * u_α⁻¹
  have hu_odd : (u : ZMod (2 ^ k)).val % 2 = 1 := t07_zmod_unit_odd hk u
  let L : ℤ := (m_odd : ℤ) * ((u : ZMod (2 ^ k)).val : ℤ)
  let l : ℤ := h₀ * L
  let t : ℤ := h₀ * L ^ 2
  have hL_odd : L % 2 = 1 := by
    dsimp only [L]
    rw [Int.mul_emod]
    have hm_int : (m_odd : ℤ) % 2 = 1 := by omega
    have hu_int : ((u : ZMod (2 ^ k)).val : ℤ) % 2 = 1 := by omega
    rw [hm_int, hu_int]; decide
  have hl_odd : l % 2 = 1 := by
    dsimp only [l]; rw [Int.mul_emod, hh₀, hL_odd]; decide
  have ht_odd : t % 2 = 1 := by
    dsimp only [t]; rw [pow_two, Int.mul_emod, Int.mul_emod L L, hh₀, hL_odd]; decide
  have hL_cong : (L : ZMod (2 ^ k * m_odd)) * e_φ = (L : ZMod (2 ^ k * m_odd)) ^ 2 * e_α := by
    let crt := ZMod.chineseRemainder hcop_2k_m
    apply crt.injective
    apply Prod.ext
    · simp only [map_mul, map_pow, map_intCast]
      have hcast_φ : (crt e_φ).1 = (u_φ : ZMod (2 ^ k)) := by
        have h1 : crt e_φ = crt (e_φ.val : ZMod (2 ^ k * m_odd)) := by
          rw [ZMod.natCast_zmod_val]
        rw [h1, map_natCast]
        rfl
      have hcast_α : (crt e_α).1 = (u_α : ZMod (2 ^ k)) := by
        have h1 : crt e_α = crt (e_α.val : ZMod (2 ^ k * m_odd)) := by
          rw [ZMod.natCast_zmod_val]
        rw [h1, map_natCast]
        rfl
      have hL_2k : (L : ZMod (2 ^ k)) = (u_φ : ZMod (2 ^ k)) * (u_α⁻¹ : (ZMod (2 ^ k))ˣ) := by
        dsimp only [L]
        push_cast
        rw [ZMod.natCast_zmod_val]
        change (u_m : ZMod (2 ^ k)) * ((u_m⁻¹ * u_φ * u_α⁻¹ : (ZMod (2 ^ k))ˣ) : ZMod (2 ^ k)) = _
        simp only [Units.val_mul]
        rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
      change (L : ZMod (2 ^ k)) * (crt e_φ).1 = (L : ZMod (2 ^ k)) ^ 2 * (crt e_α).1
      rw [hcast_φ, hcast_α, hL_2k]
      have hα_cancel : ((u_α⁻¹ : (ZMod (2 ^ k))ˣ) : ZMod (2 ^ k)) * (u_α : ZMod (2 ^ k)) = 1 :=
        Units.inv_mul u_α
      calc ((u_φ : ZMod (2 ^ k)) * (u_α⁻¹ : (ZMod (2 ^ k))ˣ)) * (u_φ : ZMod (2 ^ k))
          = ((u_φ : ZMod (2 ^ k)) * (u_α⁻¹ : (ZMod (2 ^ k))ˣ)) * (u_φ : ZMod (2 ^ k)) * 1 := by ring
        _ = ((u_φ : ZMod (2 ^ k)) * (u_α⁻¹ : (ZMod (2 ^ k))ˣ)) * (u_φ : ZMod (2 ^ k)) *
              (((u_α⁻¹ : (ZMod (2 ^ k))ˣ) : ZMod (2 ^ k)) * (u_α : ZMod (2 ^ k))) := by rw [hα_cancel]
        _ = ((u_φ : ZMod (2 ^ k)) * (u_α⁻¹ : (ZMod (2 ^ k))ˣ)) ^ 2 * (u_α : ZMod (2 ^ k)) := by ring
    · simp only [map_mul, map_pow, map_intCast]
      change (L : ZMod m_odd) * (crt e_φ).2 = (L : ZMod m_odd) ^ 2 * (crt e_α).2
      have hL_m : (L : ZMod m_odd) = 0 := by
        dsimp only [L]; push_cast; simp
      rw [hL_m]; simp
  refine ⟨L, l, t, hL_odd, hl_odd, ht_odd, rfl, rfl, ?_, by dsimp only [l, t]; ring⟩
  dsimp only [l, t]
  push_cast
  calc (h₀ : ZMod (2 ^ k * m_odd)) * (L : ZMod (2 ^ k * m_odd)) * e_φ
      = (h₀ : ZMod (2 ^ k * m_odd)) * ((L : ZMod (2 ^ k * m_odd)) * e_φ) := by ring
    _ = (h₀ : ZMod (2 ^ k * m_odd)) * ((L : ZMod (2 ^ k * m_odd)) ^ 2 * e_α) := by rw [hL_cong]
    _ = (h₀ : ZMod (2 ^ k * m_odd)) * (L : ZMod (2 ^ k * m_odd)) ^ 2 * e_α := by ring

theorem t07_hp2_op2_suspension_hopf_arithmetic_and_reverse_transfer :
    (∀ (k m_odd : ℕ) [NeZero (2 ^ k * m_odd)],
      1 ≤ k → m_odd % 2 = 1 →
      ∀ (e_φ e_α : ZMod (2 ^ k * m_odd)) (h₀ : ℤ),
        e_φ.val % 2 = 1 → e_α.val % 2 = 1 → h₀ % 2 = 1 →
        ∃ L l t : ℤ,
          L % 2 = 1 ∧ l % 2 = 1 ∧ t % 2 = 1 ∧
          l = h₀ * L ∧ t = h₀ * L ^ 2 ∧
          (l : ZMod (2 ^ k * m_odd)) * e_φ = (t : ZMod (2 ^ k * m_odd)) * e_α ∧
          l ^ 2 = t * h₀) ∧
    (∀ (e_φ e_α : ZMod 24) (h₀ : ℤ),
      e_φ.val % 2 = 1 → e_α.val % 2 = 1 → h₀ % 2 = 1 →
      ∃ L l t : ℤ,
        L % 2 = 1 ∧ l % 2 = 1 ∧ t % 2 = 1 ∧
        (l : ZMod 24) * e_φ = (t : ZMod 24) * e_α ∧ l ^ 2 = t * h₀) ∧
    (∀ (e_φ e_α : ZMod 240) (h₀ : ℤ),
      e_φ.val % 2 = 1 → e_α.val % 2 = 1 → h₀ % 2 = 1 →
      ∃ L l t : ℤ,
        L % 2 = 1 ∧ l % 2 = 1 ∧ t % 2 = 1 ∧
        (l : ZMod 240) * e_φ = (t : ZMod 240) * e_α ∧ l ^ 2 = t * h₀) ∧
    (∀ (bQP bQM b2M b2P : ℕ → ℕ),
      (∀ i, bQP i ≤ bQM i) → (∀ i, bQM i ≤ b2M i) →
      (∀ i, b2M i = b2P i) → (∀ i, b2P i = bQP i) →
      (∀ i, bQM i = bQP i) ∧ (∀ i, b2M i = bQM i)) ∧
    (∀ (n : ℕ) (bQM b2M bQP b2P : ℕ → ℕ),
      (∀ i, bQM i ≤ b2M i) →
      (∀ i, b2M i = b2P i) →
      (∀ i, b2P i = bQP i) →
      (∀ i, n < i → b2M i = 0) →
      bQM 0 = 1 → bQM n = 1 → bQP 0 = 1 → bQP n = 1 →
      (∀ i, 0 < i → i < n → b2M i = 0) →
      ∀ i, bQM i = bQP i) ∧
    (∀ (deg_f : ℤ) (V : Type) [AddCommGroup V] [Module (ZMod 2) V] (T : V),
      deg_f % 2 = 1 → ((deg_f : ZMod 2) • T) = T) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k m_odd _ hk hm_odd e_φ e_α h₀ hφ hα hh₀
    exact t07_suspension_hopf_general k m_odd hk hm_odd e_φ e_α h₀ hφ hα hh₀
  · intro e_φ e_α h₀ hφ hα hh₀
    rcases t07_suspension_hopf_general 3 3 (by omega) (by norm_num) e_φ e_α h₀ hφ hα hh₀ with
      ⟨L, l, t, hL, hl, ht, _, _, hcong, hsq⟩
    exact ⟨L, l, t, hL, hl, ht, hcong, hsq⟩
  · intro e_φ e_α h₀ hφ hα hh₀
    rcases t07_suspension_hopf_general 4 15 (by omega) (by norm_num) e_φ e_α h₀ hφ hα hh₀ with
      ⟨L, l, t, hL, hl, ht, _, _, hcong, hsq⟩
    exact ⟨L, l, t, hL, hl, ht, hcong, hsq⟩
  · intro bQP bQM b2M b2P h1 h2 h3 h4
    exact ⟨fun i => by have := h1 i; have := h2 i; have := h3 i; have := h4 i; omega,
           fun i => by have := h1 i; have := h2 i; have := h3 i; have := h4 i; omega⟩
  · intro n bQM b2M bQP b2P hle h2eq hpeq habove hM0 hMn hP0 hPn hmid i
    by_cases h0 : i = 0
    · subst h0; omega
    · by_cases hn : i = n
      · subst hn; omega
      · by_cases hlt : i < n
        · have hm := hmid i (by omega) hlt
          have h1 := hle i; have h2 := h2eq i; have h3 := hpeq i; omega
        · have ha := habove i (by omega)
          have h1 := hle i; have h2 := h2eq i; have h3 := hpeq i; omega
  · intro deg_f V _ _ T hodd
    have h1 : (deg_f : ZMod 2) = 1 := by
      have heq : (deg_f : ZMod 2) = ((deg_f % 2 : ℤ) : ZMod 2) := by
        rw [ZMod.intCast_eq_intCast_iff]; exact (Int.ModEq.symm (Int.mod_modEq deg_f 2))
      rw [heq, hodd]; simp
    rw [h1, one_smul]

end ReversibleFinsler
