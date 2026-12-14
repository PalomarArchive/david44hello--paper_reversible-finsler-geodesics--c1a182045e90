-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReversibleFinsler.Core.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ReversibleFinsler

private lemma two_mul_self_zmod (m : ℕ) :
    (m : ZMod (2 * m)) + (m : ZMod (2 * m)) = 0 := by
  have h : ((m : ZMod (2 * m)) + (m : ZMod (2 * m))) = ((2 * m : ℕ) : ZMod (2 * m)) := by
    push_cast
    ring
  rw [h, ZMod.natCast_self]

private lemma neg_m_eq_m (m : ℕ) :
    -(m : ZMod (2 * m)) = (m : ZMod (2 * m)) := by
  have h := two_mul_self_zmod m
  exact neg_eq_iff_add_eq_zero.mpr h

private lemma sum_zmod_mul_cast {k m : ℕ} [NeZero k] [NeZero m] (f : ZMod m → ℝ) :
    ∑ j : ZMod (k * m), f (ZMod.castHom (dvd_mul_left m k) (ZMod m) j) =
      (k : ℝ) * ∑ r : ZMod m, f r := by
  have hk_pos : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  let e : Fin k × Fin m ≃ ZMod (k * m) :=
    { toFun := fun p => ((p.1.1 * m + p.2.1 : ℕ) : ZMod (k * m))
      invFun := fun j =>
        (⟨j.val / m, (Nat.div_lt_iff_lt_mul hm_pos).mpr (by simpa [Nat.mul_comm] using j.val_lt)⟩,
         ⟨j.val % m, Nat.mod_lt j.val hm_pos⟩)
      left_inv := fun ⟨⟨q, hq⟩, ⟨r, hr⟩⟩ => by
        have hlt : q * m + r < k * m := by
          calc q * m + r < q * m + m := Nat.add_lt_add_left hr _
            _ = (q + 1) * m := by ring
            _ ≤ k * m := Nat.mul_le_mul_right m hq
        have hval : (((q * m + r : ℕ) : ZMod (k * m))).val = q * m + r := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        ext
        · simp only [hval]
          rw [Nat.mul_comm q m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hr, Nat.add_zero]
        · simp only [hval]
          rw [Nat.mul_add_mod_of_lt hr]
      right_inv := fun j => by
        have heq : j.val / m * m + j.val % m = j.val := by
          have := Nat.div_add_mod j.val m
          linarith
        simp only [heq, ZMod.natCast_zmod_val] }
  rw [← Equiv.sum_comp e]
  rw [Fintype.sum_prod_type]
  have hterm : ∀ (q : Fin k) (r : Fin m),
      ZMod.castHom (dvd_mul_left m k) (ZMod m) (e (q, r)) = (r.1 : ZMod m) := by
    intro q r
    dsimp [e]
    rw [ZMod.cast_natCast (dvd_mul_left m k)]
    push_cast
    simp
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  let e2 : Fin m ≃ ZMod m :=
    { toFun := fun r => (r.1 : ZMod m)
      invFun := fun z => ⟨z.val, z.val_lt⟩
      left_inv := fun r => by
        ext
        exact ZMod.val_natCast_of_lt r.2
      right_inv := fun z => ZMod.natCast_zmod_val z }
  rw [← Equiv.sum_comp e2]
  rfl

/-- **Target 3 (Lemmas 4.1 and 4.2, Eq. (5)).** -/
public theorem t03_polygon_momentum_matching_and_k_symmetry :
    (∀ {X : Type} (m : ℕ) [NeZero m] (d : X → X → ℝ),
      (∀ u v : X, d u v = d v u) →
      ∀ x : ZMod (2 * m) → X,
        polyRho (2 * m) (polyRho (2 * m) x) = x ∧
        polyTau m (polyTau m x) = x ∧
        polyRho (2 * m) (polyTau m x) = polyTau m (polyRho (2 * m) x) ∧
        (polyNondegen (2 * m) x → polyNondegen (2 * m) (polyRho (2 * m) x)) ∧
        (polyNondegen (2 * m) x → polyNondegen (2 * m) (polyTau m x)) ∧
        polyEnergy (2 * m) d (polyRho (2 * m) x) = polyEnergy (2 * m) d x ∧
        polyEnergy (2 * m) d (polyTau m x) = polyEnergy (2 * m) d x) ∧
    (∀ {X : Type} (k m : ℕ) [NeZero k] [NeZero m] (d : X → X → ℝ) (y : ZMod m → X),
      polyEnergy (k * m) d (polyRepeat k m y) = ((k : ℝ) ^ 2) * polyEnergy m d y) ∧
    (∀ {X E : Type} (N : ℕ) [NeZero N]
      (d : X → X → ℝ) (x : ZMod N → X)
      (v_out v_in : ZMod N → E) (speed : E → ℝ) (L : ZMod N → E → E),
      (∀ u v : X, 0 ≤ d u v) →
      (∀ u v : X, d u v = 0 ↔ u = v) →
      (∀ j : ZMod N, Function.Injective (L j)) →
      (∀ j : ZMod N, L j (v_in j) = L j (v_out j)) →
      (∀ j : ZMod N, speed (v_out j) = (N : ℝ) * d (x j) (x (j + 1))) →
      (∀ j : ZMod N, speed (v_in (j + 1)) = speed (v_out j)) →
      (∀ j : ZMod N, v_in j = v_out j) ∧
      ∃ c : ℝ, 0 ≤ c ∧
        (∀ j : ZMod N, (N : ℝ) * d (x j) (x (j + 1)) = c) ∧
        polyEnergy N d x = c ^ 2 ∧
        (0 < polyEnergy N d x →
          (∀ j : ZMod N, d (x j) (x (j + 1)) = Real.sqrt (polyEnergy N d x) / (N : ℝ) ∧
            0 < d (x j) (x (j + 1))) ∧
          polyNondegen N x)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X m hm d hsym x
    have hrho2 : polyRho (2 * m) (polyRho (2 * m) x) = x := by
      funext j
      simp [polyRho]
    have htau2 : polyTau m (polyTau m x) = x := by
      funext j
      simp [polyTau, add_assoc, two_mul_self_zmod]
    have hcomm : polyRho (2 * m) (polyTau m x) = polyTau m (polyRho (2 * m) x) := by
      funext j
      simp only [polyRho, polyTau]
      congr 1
      rw [neg_add, neg_m_eq_m]
    have hnd_rho : polyNondegen (2 * m) x → polyNondegen (2 * m) (polyRho (2 * m) x) := by
      intro hnd j hEq
      have h1 : -(j + 1) + 1 = -j := by ring
      have h2 := hnd (-(j + 1))
      rw [h1] at h2
      exact h2 hEq.symm
    have hnd_tau : polyNondegen (2 * m) x → polyNondegen (2 * m) (polyTau m x) := by
      intro hnd j hEq
      have h1 : j + (m : ZMod (2 * m)) + 1 = j + 1 + (m : ZMod (2 * m)) := by ring
      have h2 := hnd (j + (m : ZMod (2 * m)))
      rw [h1] at h2
      exact h2 hEq
    have he_rho : polyEnergy (2 * m) d (polyRho (2 * m) x) = polyEnergy (2 * m) d x := by
      unfold polyEnergy polyRho
      congr 1
      let e : ZMod (2 * m) ≃ ZMod (2 * m) :=
        { toFun := fun j => -(j + 1)
          invFun := fun j => -(j + 1)
          left_inv := fun j => by ring
          right_inv := fun j => by ring }
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : -(e j) = j + 1 := by dsimp [e]; ring
      have h2 : -(e j + 1) = j := by dsimp [e]; ring
      rw [h1, h2, hsym]
    have he_tau : polyEnergy (2 * m) d (polyTau m x) = polyEnergy (2 * m) d x := by
      unfold polyEnergy polyTau
      congr 1
      let e : ZMod (2 * m) ≃ ZMod (2 * m) := Equiv.addRight (m : ZMod (2 * m))
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : e.symm j + (m : ZMod (2 * m)) = j := by
        dsimp [e]
        ring
      have h2 : e.symm j + 1 + (m : ZMod (2 * m)) = j + 1 := by
        dsimp [e]
        ring
      rw [h1, h2]
    exact ⟨hrho2, htau2, hcomm, hnd_rho, hnd_tau, he_rho, he_tau⟩
  · intro X k m hk hm d y
    unfold polyEnergy polyRepeat
    have hmap : ∀ j : ZMod (k * m),
        ZMod.castHom (dvd_mul_left m k) (ZMod m) (j + 1) =
        ZMod.castHom (dvd_mul_left m k) (ZMod m) j + 1 := fun j => by
      rw [map_add, map_one]
    simp only [hmap]
    rw [sum_zmod_mul_cast (fun r => (d (y r) (y (r + 1))) ^ 2)]
    push_cast
    ring
  · intro X E N hN d x v_out v_in speed L hd_nn hd_zero hL_inj hmatch hspd_out hspd_in
    have hveq : ∀ j : ZMod N, v_in j = v_out j :=
      fun j => hL_inj j (hmatch j)
    refine ⟨hveq, ?_⟩
    have hstep : ∀ j : ZMod N, speed (v_out (j + 1)) = speed (v_out j) := by
      intro j
      rw [← hveq (j + 1), hspd_in j]
    have hnat : ∀ t : ℕ, speed (v_out (t : ZMod N)) = speed (v_out 0) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        push_cast
        rw [hstep (t : ZMod N), ih]
    have hall : ∀ j : ZMod N, speed (v_out j) = speed (v_out 0) := by
      intro j
      have := hnat j.val
      rwa [ZMod.natCast_zmod_val] at this
    set c : ℝ := speed (v_out 0)
    have hc_nn : 0 ≤ c := by
      dsimp [c]
      rw [hspd_out 0]
      exact mul_nonneg (Nat.cast_nonneg N) (hd_nn _ _)
    have hconst : ∀ j : ZMod N, (N : ℝ) * d (x j) (x (j + 1)) = c := by
      intro j
      rw [← hspd_out j, hall j]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne N))
    have hd_val : ∀ j : ZMod N, d (x j) (x (j + 1)) = c / (N : ℝ) := by
      intro j
      have := hconst j
      exact eq_div_of_mul_eq hN_pos.ne' (by linarith)
    have henergy : polyEnergy N d x = c ^ 2 := by
      unfold polyEnergy
      simp only [hd_val, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      field_simp [hN_pos.ne']
    refine ⟨c, hc_nn, hconst, henergy, ?_⟩
    intro he_pos
    have hc_pos : 0 < c := by
      rw [henergy] at he_pos
      nlinarith
    have hsqrt : Real.sqrt (polyEnergy N d x) = c := by
      rw [henergy, Real.sqrt_sq hc_nn]
    refine ⟨?_, ?_⟩
    · intro j
      rw [hd_val j, hsqrt]
      exact ⟨rfl, div_pos hc_pos hN_pos⟩
    · intro j hEq
      have h0 : d (x j) (x (j + 1)) = 0 := (hd_zero _ _).mpr hEq
      have hpos : 0 < d (x j) (x (j + 1)) := by
        rw [hd_val j]
        exact div_pos hc_pos hN_pos
      linarith

end ReversibleFinsler
