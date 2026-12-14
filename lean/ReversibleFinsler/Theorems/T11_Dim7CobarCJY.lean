-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReversibleFinsler.Core.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace ReversibleFinsler

/-!
# Proof of T11 — Dimension-Seven Cobar `E₂`-Collapse and Five Characteristic-Two CJY Squarings
-/

private lemma t11_add_self {R : Type*} [AddCommGroup R] [Module (ZMod 2) R] (x : R) :
    x + x = 0 := by
  calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = ((1 : ZMod 2) + 1) • x := (add_smul 1 1 x).symm
    _ = (0 : ZMod 2) • x := by rw [show (1 : ZMod 2) + 1 = 0 by decide]
    _ = 0 := zero_smul _ _

private lemma t11_bideg_pow (S : Dim7CJYData) (r : ℕ) {q : ℕ} {x : S.Page r}
    (hx : x ∈ S.bideg r 0 q) :
    ∀ n : ℕ, x ^ n ∈ S.bideg r 0 (n * q) := by
  intro n
  induction n with
  | zero => simpa using S.one_mem_bideg r
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    have hmul := S.mul_mem_bideg r ih hx
    simpa using hmul

private lemma t11_d_sq_zero (S : Dim7CJYData) (r : ℕ) (hr : 2 ≤ r) (x : S.Page r) :
    S.d r (x ^ 2) = 0 := by
  rw [pow_two, S.d_leibniz r x x hr, mul_comm (S.d r x) x]
  exact t11_add_self _

private lemma t11_d_gap_zero (S : Dim7CJYData) (r : ℕ) {q : ℕ} {x : S.Page r}
    (hr : 2 ≤ r) (hgap : r = 6 ∨ 8 ≤ r) (hx : x ∈ S.bideg r 0 q) :
    S.d r x = 0 := by
  have hmem := S.d_bideg r hr hx
  apply S.support_p r hmem
  rcases hgap with rfl | h8
  · right; right; omega
  · right; left; omega

private lemma t11_toNext_eq_zero_col0 (S : Dim7CJYData) (r : ℕ) {q : ℕ} {x : S.Page r}
    (hr : 2 ≤ r) (hx : x ∈ S.bideg r 0 q) (hdx : S.d r x = 0)
    (h0 : S.toNext r x = 0) : x = 0 := by
  rcases (S.toNext_eq_zero_iff r hdx).mp h0 with ⟨y, hy⟩
  rw [← hy] at hx ⊢
  exact S.no_incoming_col0 r y hr hx

private lemma t11_toNext_pow (S : Dim7CJYData) (r : ℕ) (hr : 2 ≤ r) {x : S.Page r}
    (hdx : S.d r x = 0) :
    ∀ n : ℕ, 1 ≤ n → S.toNext r (x ^ n) = (S.toNext r x) ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n' =>
      have hdn : S.d r (x ^ (n' + 1)) = 0 := by
        clear ih hn
        induction n' with
        | zero => simpa using hdx
        | succ k ihk =>
          rw [pow_succ, S.d_leibniz r _ _ hr, ihk, hdx, mul_zero, zero_mul, add_zero]
      rw [pow_succ, S.toNext_mul r hr hdn hdx, ih (by omega), ← pow_succ]

private lemma t11_push32_bideg (S : Dim7CJYData) {q : ℕ} {x : S.Page 2}
    (hx : x ∈ S.bideg 2 0 q) :
    S.push32 x ∈ S.bideg 8 0 (32 * q) := by
  unfold Dim7CJYData.push32
  have h2 : x ^ 2 ∈ S.bideg 2 0 (2 * q) := t11_bideg_pow S 2 hx 2
  have h3 : S.toNext 2 (x ^ 2) ∈ S.bideg 3 0 (2 * q) :=
    S.toNext_bideg 2 (t11_d_sq_zero S 2 (by omega) x) h2
  have h3sq : (S.toNext 2 (x ^ 2)) ^ 2 ∈ S.bideg 3 0 (4 * q) := by
    convert t11_bideg_pow S 3 h3 2 using 2; ring
  have h4 : S.toNext 3 ((S.toNext 2 (x ^ 2)) ^ 2) ∈ S.bideg 4 0 (4 * q) :=
    S.toNext_bideg 3 (t11_d_sq_zero S 3 (by omega) _) h3sq
  have h4sq : (S.toNext 3 ((S.toNext 2 (x ^ 2)) ^ 2)) ^ 2 ∈ S.bideg 4 0 (8 * q) := by
    convert t11_bideg_pow S 4 h4 2 using 2; ring
  have h5 : S.toNext 4 ((S.toNext 3 ((S.toNext 2 (x ^ 2)) ^ 2)) ^ 2) ∈ S.bideg 5 0 (8 * q) :=
    S.toNext_bideg 4 (t11_d_sq_zero S 4 (by omega) _) h4sq
  have h5sq : (S.toNext 4 ((S.toNext 3 ((S.toNext 2 (x ^ 2)) ^ 2)) ^ 2)) ^ 2 ∈ S.bideg 5 0 (16 * q) := by
    convert t11_bideg_pow S 5 h5 2 using 2; ring
  have h6 : S.toNext 5 ((S.toNext 4 ((S.toNext 3 ((S.toNext 2 (x ^ 2)) ^ 2)) ^ 2)) ^ 2) ∈
      S.bideg 6 0 (16 * q) :=
    S.toNext_bideg 5 (t11_d_sq_zero S 5 (by omega) _) h5sq
  have h7 : S.toNext 6 (S.toNext 5 ((S.toNext 4 ((S.toNext 3 ((S.toNext 2 (x ^ 2)) ^ 2)) ^ 2)) ^ 2)) ∈
      S.bideg 7 0 (16 * q) :=
    S.toNext_bideg 6 (t11_d_gap_zero S 6 (by omega) (Or.inl rfl) h6) h6
  have h7sq : (S.toNext 6 (S.toNext 5 ((S.toNext 4 ((S.toNext 3 ((S.toNext 2 (x ^ 2)) ^ 2)) ^ 2)) ^ 2))) ^ 2 ∈
      S.bideg 7 0 (32 * q) := by
    convert t11_bideg_pow S 7 h7 2 using 2; ring
  exact S.toNext_bideg 7 (t11_d_sq_zero S 7 (by omega) _) h7sq

private lemma t11_push32_eq_iter (S : Dim7CJYData) {q : ℕ} {x : S.Page 2}
    (hx : x ∈ S.bideg 2 0 q) :
    S.push32 x =
      S.toNext 7 (S.toNext 6 (S.toNext 5 (S.toNext 4 (S.toNext 3 (S.toNext 2 (x ^ 32)))))) := by
  unfold Dim7CJYData.push32
  have hd2_2 : S.d 2 (x ^ 2) = 0 := t11_d_sq_zero S 2 (by omega) x
  have h3sq : (S.toNext 2 (x ^ 2)) ^ 2 = S.toNext 2 (x ^ 4) := by
    rw [← t11_toNext_pow S 2 (by omega) hd2_2 2 (by omega), ← pow_mul]
  have hd2_4 : S.d 2 (x ^ 4) = 0 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]; exact t11_d_sq_zero S 2 (by omega) _
  have hd3_4 : S.d 3 (S.toNext 2 (x ^ 4)) = 0 := by
    rw [← h3sq]; exact t11_d_sq_zero S 3 (by omega) _
  have h4sq : (S.toNext 3 (S.toNext 2 (x ^ 4))) ^ 2 = S.toNext 3 (S.toNext 2 (x ^ 8)) := by
    rw [← t11_toNext_pow S 3 (by omega) hd3_4 2 (by omega),
      ← t11_toNext_pow S 2 (by omega) hd2_4 2 (by omega), ← pow_mul]
  have hd2_8 : S.d 2 (x ^ 8) = 0 := by
    rw [show (8 : ℕ) = 4 * 2 by norm_num, pow_mul]; exact t11_d_sq_zero S 2 (by omega) _
  have hd3_8 : S.d 3 (S.toNext 2 (x ^ 8)) = 0 := by
    rw [show (8 : ℕ) = 4 * 2 by norm_num, pow_mul, t11_toNext_pow S 2 (by omega) hd2_4 2 (by omega)]
    exact t11_d_sq_zero S 3 (by omega) _
  have hd4_8 : S.d 4 (S.toNext 3 (S.toNext 2 (x ^ 8))) = 0 := by
    rw [← h4sq]; exact t11_d_sq_zero S 4 (by omega) _
  have h5sq : (S.toNext 4 (S.toNext 3 (S.toNext 2 (x ^ 8)))) ^ 2 =
      S.toNext 4 (S.toNext 3 (S.toNext 2 (x ^ 16))) := by
    rw [← t11_toNext_pow S 4 (by omega) hd4_8 2 (by omega),
      ← t11_toNext_pow S 3 (by omega) hd3_8 2 (by omega),
      ← t11_toNext_pow S 2 (by omega) hd2_8 2 (by omega), ← pow_mul]
  have hd2_16 : S.d 2 (x ^ 16) = 0 := by
    rw [show (16 : ℕ) = 8 * 2 by norm_num, pow_mul]; exact t11_d_sq_zero S 2 (by omega) _
  have hd3_16 : S.d 3 (S.toNext 2 (x ^ 16)) = 0 := by
    rw [show (16 : ℕ) = 8 * 2 by norm_num, pow_mul, t11_toNext_pow S 2 (by omega) hd2_8 2 (by omega)]
    exact t11_d_sq_zero S 3 (by omega) _
  have hd4_16 : S.d 4 (S.toNext 3 (S.toNext 2 (x ^ 16))) = 0 := by
    rw [show (16 : ℕ) = 8 * 2 by norm_num, pow_mul,
      t11_toNext_pow S 2 (by omega) hd2_8 2 (by omega),
      t11_toNext_pow S 3 (by omega) hd3_8 2 (by omega)]
    exact t11_d_sq_zero S 4 (by omega) _
  have hd5_16 : S.d 5 (S.toNext 4 (S.toNext 3 (S.toNext 2 (x ^ 16)))) = 0 := by
    rw [← h5sq]; exact t11_d_sq_zero S 5 (by omega) _
  have hmem6 : S.toNext 5 (S.toNext 4 (S.toNext 3 (S.toNext 2 (x ^ 16)))) ∈ S.bideg 6 0 (16 * q) := by
    have h2m : x ^ 16 ∈ S.bideg 2 0 (16 * q) := t11_bideg_pow S 2 hx 16
    exact S.toNext_bideg 5 hd5_16 (S.toNext_bideg 4 hd4_16
      (S.toNext_bideg 3 hd3_16 (S.toNext_bideg 2 hd2_16 h2m)))
  have hd6_16 : S.d 6 (S.toNext 5 (S.toNext 4 (S.toNext 3 (S.toNext 2 (x ^ 16))))) = 0 :=
    t11_d_gap_zero S 6 (by omega) (Or.inl rfl) hmem6
  have h7sq : (S.toNext 6 (S.toNext 5 (S.toNext 4 (S.toNext 3 (S.toNext 2 (x ^ 16)))))) ^ 2 =
      S.toNext 6 (S.toNext 5 (S.toNext 4 (S.toNext 3 (S.toNext 2 (x ^ 32))))) := by
    rw [← t11_toNext_pow S 6 (by omega) hd6_16 2 (by omega),
      ← t11_toNext_pow S 5 (by omega) hd5_16 2 (by omega),
      ← t11_toNext_pow S 4 (by omega) hd4_16 2 (by omega),
      ← t11_toNext_pow S 3 (by omega) hd3_16 2 (by omega),
      ← t11_toNext_pow S 2 (by omega) hd2_16 2 (by omega), ← pow_mul]
  dsimp only
  rw [h3sq, h4sq, h5sq, h7sq]

private lemma t11_iter_eq_zero_of_col0 (S : Dim7CJYData) {q : ℕ} {x : S.Page 2}
    (hx : x ∈ S.bideg 2 0 q)
    (h0 : S.toNext 7 (S.toNext 6 (S.toNext 5 (S.toNext 4 (S.toNext 3 (S.toNext 2 (x ^ 32)))))) = 0) :
    x ^ 32 = 0 := by
  have hpow : ∀ k : ℕ, 1 ≤ k → S.d 2 (x ^ (2 * k)) = 0 := fun k _ => by
    rw [mul_comm, pow_mul]; exact t11_d_sq_zero S 2 (by omega) _
  have hd2_2 : S.d 2 (x ^ 2) = 0 := hpow 1 (by omega)
  have hd2_4 : S.d 2 (x ^ 4) = 0 := hpow 2 (by omega)
  have hd2_8 : S.d 2 (x ^ 8) = 0 := hpow 4 (by omega)
  have hd2_16 : S.d 2 (x ^ 16) = 0 := hpow 8 (by omega)
  have hd2_32 : S.d 2 (x ^ 32) = 0 := hpow 16 (by omega)
  have h2m : x ^ 32 ∈ S.bideg 2 0 (32 * q) := t11_bideg_pow S 2 hx 32
  have h3m : S.toNext 2 (x ^ 32) ∈ S.bideg 3 0 (32 * q) := S.toNext_bideg 2 hd2_32 h2m
  have hd3_16 : S.d 3 (S.toNext 2 (x ^ 16)) = 0 := by
    rw [show (16 : ℕ) = 8 * 2 by norm_num, pow_mul, t11_toNext_pow S 2 (by omega) hd2_8 2 (by omega)]
    exact t11_d_sq_zero S 3 (by omega) _
  have hd3_32 : S.d 3 (S.toNext 2 (x ^ 32)) = 0 := by
    rw [show (32 : ℕ) = 16 * 2 by norm_num, pow_mul, t11_toNext_pow S 2 (by omega) hd2_16 2 (by omega)]
    exact t11_d_sq_zero S 3 (by omega) _
  have h4m : S.toNext 3 (S.toNext 2 (x ^ 32)) ∈ S.bideg 4 0 (32 * q) := S.toNext_bideg 3 hd3_32 h3m
  have hd4_16 : S.d 4 (S.toNext 3 (S.toNext 2 (x ^ 16))) = 0 := by
    rw [show (16 : ℕ) = 8 * 2 by norm_num, pow_mul,
      t11_toNext_pow S 2 (by omega) hd2_8 2 (by omega),
      t11_toNext_pow S 3 (by omega) (by
        rw [show (8 : ℕ) = 4 * 2 by norm_num, pow_mul, t11_toNext_pow S 2 (by omega) hd2_4 2 (by omega)]
        exact t11_d_sq_zero S 3 (by omega) _) 2 (by omega)]
    exact t11_d_sq_zero S 4 (by omega) _
  have hd4_32 : S.d 4 (S.toNext 3 (S.toNext 2 (x ^ 32))) = 0 := by
    rw [show (32 : ℕ) = 16 * 2 by norm_num, pow_mul,
      t11_toNext_pow S 2 (by omega) hd2_16 2 (by omega),
      t11_toNext_pow S 3 (by omega) hd3_16 2 (by omega)]
    exact t11_d_sq_zero S 4 (by omega) _
  have h5m : S.toNext 4 (S.toNext 3 (S.toNext 2 (x ^ 32))) ∈ S.bideg 5 0 (32 * q) :=
    S.toNext_bideg 4 hd4_32 h4m
  have hd5_32 : S.d 5 (S.toNext 4 (S.toNext 3 (S.toNext 2 (x ^ 32)))) = 0 := by
    rw [show (32 : ℕ) = 16 * 2 by norm_num, pow_mul,
      t11_toNext_pow S 2 (by omega) hd2_16 2 (by omega),
      t11_toNext_pow S 3 (by omega) hd3_16 2 (by omega),
      t11_toNext_pow S 4 (by omega) hd4_16 2 (by omega)]
    exact t11_d_sq_zero S 5 (by omega) _
  have h6m : S.toNext 5 (S.toNext 4 (S.toNext 3 (S.toNext 2 (x ^ 32)))) ∈ S.bideg 6 0 (32 * q) :=
    S.toNext_bideg 5 hd5_32 h5m
  have hd6_32 : S.d 6 (S.toNext 5 (S.toNext 4 (S.toNext 3 (S.toNext 2 (x ^ 32))))) = 0 :=
    t11_d_gap_zero S 6 (by omega) (Or.inl rfl) h6m
  have h7m : S.toNext 6 (S.toNext 5 (S.toNext 4 (S.toNext 3 (S.toNext 2 (x ^ 32))))) ∈
      S.bideg 7 0 (32 * q) := S.toNext_bideg 6 hd6_32 h6m
  have hd7_32 : S.d 7 (S.toNext 6 (S.toNext 5 (S.toNext 4 (S.toNext 3 (S.toNext 2 (x ^ 32)))))) = 0 := by
    have h6_16 : S.toNext 5 (S.toNext 4 (S.toNext 3 (S.toNext 2 (x ^ 16)))) ∈ S.bideg 6 0 (16 * q) := by
      have hd5_16 : S.d 5 (S.toNext 4 (S.toNext 3 (S.toNext 2 (x ^ 16)))) = 0 := by
        have hd3_8 : S.d 3 (S.toNext 2 (x ^ 8)) = 0 := by
          rw [show (8 : ℕ) = 4 * 2 by norm_num, pow_mul, t11_toNext_pow S 2 (by omega) hd2_4 2 (by omega)]
          exact t11_d_sq_zero S 3 (by omega) _
        have hd4_8 : S.d 4 (S.toNext 3 (S.toNext 2 (x ^ 8))) = 0 := by
          rw [show (8 : ℕ) = 4 * 2 by norm_num, pow_mul,
            t11_toNext_pow S 2 (by omega) hd2_4 2 (by omega),
            t11_toNext_pow S 3 (by omega) (by
              rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, t11_toNext_pow S 2 (by omega) hd2_2 2 (by omega)]
              exact t11_d_sq_zero S 3 (by omega) _) 2 (by omega)]
          exact t11_d_sq_zero S 4 (by omega) _
        rw [show (16 : ℕ) = 8 * 2 by norm_num, pow_mul,
          t11_toNext_pow S 2 (by omega) hd2_8 2 (by omega),
          t11_toNext_pow S 3 (by omega) hd3_8 2 (by omega),
          t11_toNext_pow S 4 (by omega) hd4_8 2 (by omega)]
        exact t11_d_sq_zero S 5 (by omega) _
      exact S.toNext_bideg 5 hd5_16 (S.toNext_bideg 4 hd4_16
        (S.toNext_bideg 3 hd3_16 (S.toNext_bideg 2 hd2_16 (t11_bideg_pow S 2 hx 16))))
    have hd6_16 : S.d 6 (S.toNext 5 (S.toNext 4 (S.toNext 3 (S.toNext 2 (x ^ 16))))) = 0 :=
      t11_d_gap_zero S 6 (by omega) (Or.inl rfl) h6_16
    have hd5_16 : S.d 5 (S.toNext 4 (S.toNext 3 (S.toNext 2 (x ^ 16)))) = 0 := by
      have hd3_8 : S.d 3 (S.toNext 2 (x ^ 8)) = 0 := by
        rw [show (8 : ℕ) = 4 * 2 by norm_num, pow_mul, t11_toNext_pow S 2 (by omega) hd2_4 2 (by omega)]
        exact t11_d_sq_zero S 3 (by omega) _
      have hd4_8 : S.d 4 (S.toNext 3 (S.toNext 2 (x ^ 8))) = 0 := by
        rw [show (8 : ℕ) = 4 * 2 by norm_num, pow_mul,
          t11_toNext_pow S 2 (by omega) hd2_4 2 (by omega),
          t11_toNext_pow S 3 (by omega) (by
            rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, t11_toNext_pow S 2 (by omega) hd2_2 2 (by omega)]
            exact t11_d_sq_zero S 3 (by omega) _) 2 (by omega)]
        exact t11_d_sq_zero S 4 (by omega) _
      rw [show (16 : ℕ) = 8 * 2 by norm_num, pow_mul,
        t11_toNext_pow S 2 (by omega) hd2_8 2 (by omega),
        t11_toNext_pow S 3 (by omega) hd3_8 2 (by omega),
        t11_toNext_pow S 4 (by omega) hd4_8 2 (by omega)]
      exact t11_d_sq_zero S 5 (by omega) _
    rw [show (32 : ℕ) = 16 * 2 by norm_num, pow_mul,
      t11_toNext_pow S 2 (by omega) hd2_16 2 (by omega),
      t11_toNext_pow S 3 (by omega) hd3_16 2 (by omega),
      t11_toNext_pow S 4 (by omega) hd4_16 2 (by omega),
      t11_toNext_pow S 5 (by omega) hd5_16 2 (by omega),
      t11_toNext_pow S 6 (by omega) hd6_16 2 (by omega)]
    exact t11_d_sq_zero S 7 (by omega) _
  have e7 := t11_toNext_eq_zero_col0 S 7 (by omega) h7m hd7_32 h0
  have e6 := t11_toNext_eq_zero_col0 S 6 (by omega) h6m hd6_32 e7
  have e5 := t11_toNext_eq_zero_col0 S 5 (by omega) h5m hd5_32 e6
  have e4 := t11_toNext_eq_zero_col0 S 4 (by omega) h4m hd4_32 e5
  have e3 := t11_toNext_eq_zero_col0 S 3 (by omega) h3m hd3_32 e4
  exact t11_toNext_eq_zero_col0 S 2 (by omega) h2m hd2_32 e3

private lemma t11_push32_add_sq {R : Type*} [CommRing R] [Module (ZMod 2) R] (a b : R) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  have h2 : a * b + a * b = 0 := t11_add_self _
  calc (a + b) ^ 2 = a ^ 2 + (a * b + a * b) + b ^ 2 := by ring
    _ = a ^ 2 + b ^ 2 := by rw [h2, add_zero]

private lemma t11_zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma t11_push32_smul_sq {R : Type*} [CommRing R] [Algebra (ZMod 2) R]
    (c : ZMod 2) (a : R) :
    (c • a) ^ 2 = c • a ^ 2 := by
  rcases t11_zmod2_cases c with rfl | rfl <;> simp

private lemma t11_push32_bideg6 (S : Dim7CJYData) {q : ℕ} {x : S.Page 2}
    (hx : x ∈ S.bideg 2 0 q) :
    S.toNext 5 ((S.toNext 4 ((S.toNext 3 ((S.toNext 2 (x ^ 2)) ^ 2)) ^ 2)) ^ 2) ∈
      S.bideg 6 0 (16 * q) := by
  have h3 := S.toNext_bideg 2 (t11_d_sq_zero S 2 (by omega) x) (t11_bideg_pow S 2 hx 2)
  have h4 := S.toNext_bideg 3 (t11_d_sq_zero S 3 (by omega) _) (t11_bideg_pow S 3 h3 2)
  have h5 := S.toNext_bideg 4 (t11_d_sq_zero S 4 (by omega) _) (t11_bideg_pow S 4 h4 2)
  have h6 := S.toNext_bideg 5 (t11_d_sq_zero S 5 (by omega) _) (t11_bideg_pow S 5 h5 2)
  convert h6 using 2; ring

private lemma t11_push32_add (S : Dim7CJYData) {q : ℕ} {x y : S.Page 2}
    (hx : x ∈ S.bideg 2 0 q) (hy : y ∈ S.bideg 2 0 q) :
    S.push32 (x + y) = S.push32 x + S.push32 y := by
  unfold Dim7CJYData.push32
  have hstep : ∀ (r : ℕ) (hr : 2 ≤ r) (u v : S.Page r),
      S.toNext r ((u + v) ^ 2) = S.toNext r (u ^ 2) + S.toNext r (v ^ 2) := fun r hr u v => by
    rw [t11_push32_add_sq, S.toNext_add r (t11_d_sq_zero S r hr u) (t11_d_sq_zero S r hr v)]
  dsimp only
  rw [hstep 2 (by omega), hstep 3 (by omega), hstep 4 (by omega), hstep 5 (by omega),
    S.toNext_add 6 (t11_d_gap_zero S 6 (by omega) (Or.inl rfl) (t11_push32_bideg6 S hx))
      (t11_d_gap_zero S 6 (by omega) (Or.inl rfl) (t11_push32_bideg6 S hy)),
    hstep 7 (by omega)]

private lemma t11_push32_smul (S : Dim7CJYData) (c : ZMod 2) {q : ℕ} {x : S.Page 2}
    (hx : x ∈ S.bideg 2 0 q) :
    S.push32 (c • x) = c • S.push32 x := by
  unfold Dim7CJYData.push32
  have hstep : ∀ (r : ℕ) (hr : 2 ≤ r) (u : S.Page r),
      S.toNext r ((c • u) ^ 2) = c • S.toNext r (u ^ 2) := fun r hr u => by
    rw [t11_push32_smul_sq, S.toNext_smul r c (t11_d_sq_zero S r hr u)]
  dsimp only
  rw [hstep 2 (by omega), hstep 3 (by omega), hstep 4 (by omega), hstep 5 (by omega),
    S.toNext_smul 6 c (t11_d_gap_zero S 6 (by omega) (Or.inl rfl) (t11_push32_bideg6 S hx)),
    hstep 7 (by omega)]

private lemma t11_push32_mul (S : Dim7CJYData) {q₁ q₂ : ℕ} {x y : S.Page 2}
    (hx : x ∈ S.bideg 2 0 q₁) (hy : y ∈ S.bideg 2 0 q₂) :
    S.push32 (x * y) = S.push32 x * S.push32 y := by
  unfold Dim7CJYData.push32
  have hstep : ∀ (r : ℕ) (hr : 2 ≤ r) (u v : S.Page r),
      S.toNext r ((u * v) ^ 2) = S.toNext r (u ^ 2) * S.toNext r (v ^ 2) := fun r hr u v => by
    rw [mul_pow, S.toNext_mul r hr (t11_d_sq_zero S r hr u) (t11_d_sq_zero S r hr v)]
  dsimp only
  rw [hstep 2 (by omega), hstep 3 (by omega), hstep 4 (by omega), hstep 5 (by omega),
    S.toNext_mul 6 (by omega) (t11_d_gap_zero S 6 (by omega) (Or.inl rfl) (t11_push32_bideg6 S hx))
      (t11_d_gap_zero S 6 (by omega) (Or.inl rfl) (t11_push32_bideg6 S hy)),
    hstep 7 (by omega)]

private lemma t11_push32_pow (S : Dim7CJYData) {q : ℕ} {x : S.Page 2}
    (hx : x ∈ S.bideg 2 0 q) :
    ∀ k : ℕ, 1 ≤ k → S.push32 (x ^ k) = (S.push32 x) ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k' =>
      rw [pow_succ, t11_push32_mul S (t11_bideg_pow S 2 hx (k' + 1)) hx, ih (by omega), ← pow_succ]

private lemma t11_push32_zero (S : Dim7CJYData) : S.push32 0 = 0 := by
  have h := t11_push32_smul S 0 (S.bideg 2 0 0).zero_mem
  simpa using h

private lemma t11_push32_sum (S : Dim7CJYData) {α : Type*} (s : Finset α) {q : ℕ}
    (f : α → S.Page 2) (hf : ∀ a ∈ s, f a ∈ S.bideg 2 0 q) :
    S.push32 (∑ a ∈ s, f a) = ∑ a ∈ s, S.push32 (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [t11_push32_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : f a ∈ S.bideg 2 0 q := hf a (Finset.mem_insert_self a s)
    have hfs : ∑ b ∈ s, f b ∈ S.bideg 2 0 q :=
      Submodule.sum_mem _ fun b hb => hf b (Finset.mem_insert_of_mem hb)
    rw [t11_push32_add S hfa hfs, ih fun b hb => hf b (Finset.mem_insert_of_mem hb)]

private lemma t11_basePoly_monomials_linind (m : ℕ) :
    LinearIndependent (ZMod 2) (fun i : Fin (m + 1) =>
      ((MvPolynomial.X (0 : Fin 2) : BasePoly) ^ (2 * i.1)) *
      ((MvPolynomial.X (1 : Fin 2) : BasePoly) ^ (m - i.1))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let expOf : Fin (m + 1) → (Fin 2 →₀ ℕ) :=
    fun k => Finsupp.single (0 : Fin 2) (2 * k.1) + Finsupp.single (1 : Fin 2) (m - k.1)
  have hexp_inj : Function.Injective expOf := by
    intro k₁ k₂ heq
    have h0 := congrFun (congrArg DFunLike.coe heq) (0 : Fin 2)
    have h10 : ¬ ((1 : Fin 2) = 0) := by decide
    simp only [expOf, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_apply,
      h10, ↓reduceIte, add_zero] at h0
    exact Fin.ext (by omega)
  have hmon : ∀ k : Fin (m + 1),
      ((MvPolynomial.X (0 : Fin 2) : BasePoly) ^ (2 * k.1)) *
      ((MvPolynomial.X (1 : Fin 2) : BasePoly) ^ (m - k.1)) =
      MvPolynomial.monomial (expOf k) (1 : ZMod 2) := by
    intro k
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one]
  have hcoeff := congrArg (fun p : BasePoly => p.coeff (expOf i)) hc
  have hzero : (0 : BasePoly).coeff (expOf i) = 0 := rfl
  rw [hzero, MvPolynomial.coeff_sum] at hcoeff
  have hsum_eq : ∑ k : Fin (m + 1), (c k •
      (((MvPolynomial.X (0 : Fin 2) : BasePoly) ^ (2 * k.1)) *
       ((MvPolynomial.X (1 : Fin 2) : BasePoly) ^ (m - k.1)))).coeff (expOf i) = c i := by
    rw [Finset.sum_eq_single i]
    · rw [hmon i, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]; simp
    · intro k _ hki
      rw [hmon k, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
      have hne : expOf k ≠ expOf i := fun h => hki (hexp_inj h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hsum_eq] at hcoeff
  exact hcoeff

theorem t11_dim7_cobar_e2_collapse_and_cjy_five_squarings :
    (∀ (ε a b : ℕ), ε ≤ 1 →
      ε + a + 2 * b = ceilHalf (ε + 2 * a + 4 * b)) ∧
    (∀ (j r : ℕ), 2 ≤ r → ceilHalf (j - 1) < ceilHalf j + r) ∧
    (∀ (i j : ℕ), ceilHalf (i + j) + 1 ≤ ceilHalf i + ceilHalf j + 1) ∧
    (∀ {H : Type} [Ring H] [Algebra (ZMod 2) H]
      (Hdeg : ℕ → Submodule (ZMod 2) H)
      (F : ℕ → ℕ → Submodule (ZMod 2) H),
      (∀ j p₁ p₂, p₁ ≤ p₂ → F p₂ j ≤ F p₁ j) →
      (∀ j, Hdeg j ≤ F (ceilHalf j) j) →
      (∀ j, F (ceilHalf j + 1) j = ⊥) →
      (∀ i j x y, x ∈ Hdeg i → y ∈ Hdeg j →
        commutator2 x y ∈ F (ceilHalf i + ceilHalf j + 1) (i + j)) →
      ∀ i j x y, x ∈ Hdeg i → y ∈ Hdeg j → x * y = y * x) ∧
    (∀ (S : Dim7CJYData) (q : ℕ) (x : S.Page 2),
      x ∈ S.bideg 2 0 q →
      S.push32 x ∈ S.bideg 8 0 (32 * q) ∧
      ∀ (r : ℕ) (Q : ℕ) (z : S.Page r), 8 ≤ r → z ∈ S.bideg r 0 Q → S.d r z = 0) ∧
    (∀ (S : Dim7CJYData) (ι : BasePoly →ₐ[ZMod 2] S.Page 2),
      Function.Injective ι →
      ι (MvPolynomial.X 0) ∈ S.bideg 2 0 2 →
      ι (MvPolynomial.X 1) ∈ S.bideg 2 0 4 →
      ∀ m : ℕ,
        (∀ i : Fin (m + 1), 2 * (32 * (2 * i.1)) + 4 * (32 * (m - i.1)) = 128 * m) ∧
        (∀ i : Fin (m + 1),
          (S.push32 (ι (MvPolynomial.X 0))) ^ (2 * i.1) *
          (S.push32 (ι (MvPolynomial.X 1))) ^ (m - i.1) ∈ S.bideg 8 0 (128 * m)) ∧
        LinearIndependent (ZMod 2) (fun i : Fin (m + 1) =>
          (S.push32 (ι (MvPolynomial.X 0))) ^ (2 * i.1) *
          (S.push32 (ι (MvPolynomial.X 1))) ^ (m - i.1))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ε a b hε; unfold ceilHalf; omega
  · intro j r hr; unfold ceilHalf; omega
  · intro i j; unfold ceilHalf; omega
  · intro H _ _ Hdeg F hanti _ hbot hcomm i j x y hx hy
    have hle : ceilHalf (i + j) + 1 ≤ ceilHalf i + ceilHalf j + 1 := by
      unfold ceilHalf; omega
    have hmem : commutator2 x y ∈ F (ceilHalf (i + j) + 1) (i + j) :=
      hanti (i + j) _ _ hle (hcomm i j x y hx hy)
    rw [hbot, Submodule.mem_bot] at hmem
    unfold commutator2 at hmem
    calc x * y = (x * y + y * x) + y * x := by
          rw [add_assoc, t11_add_self, add_zero]
      _ = y * x := by rw [hmem, zero_add]
  · intro S q x hx
    exact ⟨t11_push32_bideg S hx,
      fun r Q z hr hz => t11_d_gap_zero S r (by omega) (Or.inr hr) hz⟩
  · intro S ι hι_inj hX0 hX1 m
    have hβ8 : S.push32 (ι (MvPolynomial.X 0)) ∈ S.bideg 8 0 64 := by
      simpa using t11_push32_bideg S hX0
    have hζ8 : S.push32 (ι (MvPolynomial.X 1)) ∈ S.bideg 8 0 128 := by
      simpa using t11_push32_bideg S hX1
    refine ⟨fun i => by have := i.2; omega, ?_, ?_⟩
    · intro i
      have h1 := t11_bideg_pow S 8 hβ8 (2 * i.1)
      have h2 := t11_bideg_pow S 8 hζ8 (m - i.1)
      have hmul := S.mul_mem_bideg 8 h1 h2
      have hdeg : (2 * i.1) * 64 + (m - i.1) * 128 = 128 * m := by have := i.2; omega
      simpa [hdeg] using hmul
    · cases m with
      | zero =>
        rw [Fintype.linearIndependent_iff]
        intro c hc i
        have hi0 : i = 0 := Fin.eq_zero i
        subst hi0
        have hc1 : c 0 • (1 : S.Page 8) = 0 := by simpa using hc
        have h1_ne : (1 : S.Page 8) ≠ 0 := by
          intro h10
          have hβ0 : S.push32 (ι (MvPolynomial.X 0)) = 0 := by
            rw [← mul_one (S.push32 _), h10, mul_zero]
          rw [t11_push32_eq_iter S hX0] at hβ0
          have h32 : (ι (MvPolynomial.X 0)) ^ 32 = 0 := t11_iter_eq_zero_of_col0 S hX0 hβ0
          rw [← map_pow] at h32
          have hX32 : ((MvPolynomial.X (0 : Fin 2) : BasePoly) ^ 32) = 0 :=
            hι_inj (by rwa [map_zero])
          have hcoeff := congrArg (fun p : BasePoly => p.coeff (Finsupp.single (0 : Fin 2) 32)) hX32
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial] at hcoeff
          have hzero : (0 : BasePoly).coeff (Finsupp.single (0 : Fin 2) 32) = 0 := rfl
          rw [hzero] at hcoeff
          simp at hcoeff
        rcases t11_zmod2_cases (c 0) with h | h
        · exact h
        · rw [h, one_smul] at hc1; exact absurd hc1 h1_ne
      | succ m' =>
        set M : ℕ := m' + 1
        rw [Fintype.linearIndependent_iff]
        intro c hc
        let term2 : Fin (M + 1) → S.Page 2 :=
          fun i => ι (((MvPolynomial.X (0 : Fin 2) : BasePoly) ^ (2 * i.1)) *
                      ((MvPolynomial.X (1 : Fin 2) : BasePoly) ^ (M - i.1)))
        have hterm2_bideg : ∀ i : Fin (M + 1), term2 i ∈ S.bideg 2 0 (4 * M) := by
          intro i
          dsimp only [term2]
          rw [map_mul, map_pow, map_pow]
          have h1 := t11_bideg_pow S 2 hX0 (2 * i.1)
          have h2 := t11_bideg_pow S 2 hX1 (M - i.1)
          have hmul := S.mul_mem_bideg 2 h1 h2
          have hdeg : (2 * i.1) * 2 + (M - i.1) * 4 = 4 * M := by have := i.2; omega
          simpa [hdeg] using hmul
        have hpush_term : ∀ i : Fin (M + 1),
            S.push32 (term2 i) =
              (S.push32 (ι (MvPolynomial.X 0))) ^ (2 * i.1) *
              (S.push32 (ι (MvPolynomial.X 1))) ^ (M - i.1) := by
          intro i
          dsimp only [term2]
          rw [map_mul, map_pow, map_pow]
          by_cases hi0 : i.1 = 0
          · simp only [hi0, mul_zero, pow_zero, one_mul, Nat.sub_zero]
            exact t11_push32_pow S hX1 M (by omega)
          · by_cases hiM : i.1 = M
            · simp only [hiM, Nat.sub_self, pow_zero, mul_one]
              exact t11_push32_pow S hX0 (2 * M) (by omega)
            · have h1 := t11_bideg_pow S 2 hX0 (2 * i.1)
              have h2 := t11_bideg_pow S 2 hX1 (M - i.1)
              rw [t11_push32_mul S h1 h2,
                t11_push32_pow S hX0 (2 * i.1) (by omega),
                t11_push32_pow S hX1 (M - i.1) (by have := i.2; omega)]
        let P : BasePoly := ∑ i : Fin (M + 1),
          c i • (((MvPolynomial.X (0 : Fin 2) : BasePoly) ^ (2 * i.1)) *
                 ((MvPolynomial.X (1 : Fin 2) : BasePoly) ^ (M - i.1)))
        have hιP_eq : ι P = ∑ i : Fin (M + 1), c i • term2 i := by
          dsimp only [P, term2]; rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => map_smul ι (c i) _
        have hιP_bideg : ι P ∈ S.bideg 2 0 (4 * M) := by
          rw [hιP_eq]
          exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hterm2_bideg i)
        have hpushP_zero : S.push32 (ι P) = 0 := by
          rw [hιP_eq, t11_push32_sum S Finset.univ (fun i => c i • term2 i)
            (fun i _ => Submodule.smul_mem _ _ (hterm2_bideg i))]
          have heq : ∑ i : Fin (M + 1), S.push32 (c i • term2 i) =
              ∑ i : Fin (M + 1), c i •
                ((S.push32 (ι (MvPolynomial.X 0))) ^ (2 * i.1) *
                 (S.push32 (ι (MvPolynomial.X 1))) ^ (M - i.1)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [t11_push32_smul S (c i) (hterm2_bideg i), hpush_term i]
          rw [heq]; exact hc
        rw [t11_push32_eq_iter S hιP_bideg] at hpushP_zero
        have h32 : (ι P) ^ 32 = 0 := t11_iter_eq_zero_of_col0 S hιP_bideg hpushP_zero
        rw [← map_pow] at h32
        have hP32 : P ^ 32 = 0 := hι_inj (by rwa [map_zero])
        have hP0 : P = 0 := by by_contra hne; exact pow_ne_zero 32 hne hP32
        exact Fintype.linearIndependent_iff.mp (t11_basePoly_monomials_linind M) c hP0

end ReversibleFinsler
