module

public import Collatz.WordComplexity

set_option linter.style.header false

/-!
# Allgemeine affine Wortdarstellung und Zyklusschließung (LEAN-V2-01)

Zähler N(w), rekursiv: N([]) = 0, N(A·w) = 4·N(w), N(B·w) = 8·N(w) + 3^q(w).

* `trace_affine`: Trace w x y ⇒ 2^p(w)·y = 3^q(w)·x + N(w)            (beliebiges Wort)
* `numerator_append`: N(u ++ v) = 3^q(v)·N(u) + 2^p(u)·N(v)
* `Nw_pos`: enthält w ein B, dann N(w) > 0
* `closed_trace_equation`: Trace w s s ⇒ s·(2^p − 3^q) = N(w)
* `closed_gap_pos`: geschlossen mit B-Schritt ⇒ 3^q < 2^p und s > 0
* `closed_trace_dvd`: geschlossen ⇒ (2^p − 3^q) ∣ N(w)
-/

@[expose] public section

namespace Collatz414

/-- Affiner Zähler eines Schrittworts. -/
def Nw : List Bool → ℕ
  | [] => 0
  | true :: w => 4 * Nw w
  | false :: w => 8 * Nw w + 3 ^ qExp w

theorem pExp_append (u v : List Bool) : pExp (u ++ v) = pExp u + pExp v := by
  induction u with
  | nil => simp [pExp]
  | cons c u ih => cases c <;> simp [pExp, ih] <;> omega

theorem qExp_append (u v : List Bool) : qExp (u ++ v) = qExp u + qExp v := by
  induction u with
  | nil => simp [qExp]
  | cons c u ih => cases c <;> simp [qExp, ih] <;> omega

theorem trace_affine (w : List Bool) : ∀ {x y : ℕ}, Trace w x y →
    2 ^ pExp w * y = 3 ^ qExp w * x + Nw w := by
  induction w with
  | nil =>
    intro x y h
    simp only [Trace] at h
    subst h
    simp [pExp, qExp, Nw]
  | cons c w ih =>
    intro x z h
    obtain ⟨u, hs, hw⟩ := h
    have ihz : (2:ℤ) ^ pExp w * z = 3 ^ qExp w * u + Nw w := by exact_mod_cast ih hw
    cases c with
    | true =>
      simp only [step, A] at hs
      have hsz : (4:ℤ) * u = 3 * x := by exact_mod_cast hs
      have key : (2:ℤ) ^ pExp (true :: w) * z = 3 ^ qExp (true :: w) * x + Nw (true :: w) := by
        simp only [pExp, qExp, Nw]
        push_cast
        linear_combination 4 * ihz + (3:ℤ) ^ qExp w * hsz
      exact_mod_cast key
    | false =>
      simp only [step, B] at hs
      have hsz : (8:ℤ) * (u + 1) = 9 * (x + 1) := by exact_mod_cast hs
      have key : (2:ℤ) ^ pExp (false :: w) * z
          = 3 ^ qExp (false :: w) * x + Nw (false :: w) := by
        simp only [pExp, qExp, Nw]
        push_cast
        linear_combination 8 * ihz + (3:ℤ) ^ qExp w * hsz
      exact_mod_cast key

theorem numerator_append (u v : List Bool) :
    Nw (u ++ v) = 3 ^ qExp v * Nw u + 2 ^ pExp u * Nw v := by
  induction u with
  | nil => simp [Nw, pExp]
  | cons c u ih =>
    cases c
    · simp only [List.cons_append, Nw, pExp, ih, qExp_append]
      ring
    · simp only [List.cons_append, Nw, pExp, ih]
      ring

theorem Nw_pos {w : List Bool} (h : false ∈ w) : 0 < Nw w := by
  induction w with
  | nil => simp at h
  | cons c w ih =>
    cases c
    · simp only [Nw]
      have : 0 < 3 ^ qExp w := by positivity
      omega
    · simp only [Nw]
      have hw : false ∈ w := by simpa using h
      have := ih hw
      omega

theorem closed_trace_equation {w : List Bool} {s : ℕ} (h : Trace w s s) :
    (s : ℤ) * (2 ^ pExp w - 3 ^ qExp w) = Nw w := by
  have e := trace_affine w h
  have ez : (2:ℤ) ^ pExp w * s = 3 ^ qExp w * s + Nw w := by exact_mod_cast e
  linear_combination ez

theorem closed_gap_pos {w : List Bool} {s : ℕ} (h : Trace w s s) (hB : false ∈ w) :
    3 ^ qExp w < 2 ^ pExp w ∧ 0 < s := by
  have e := trace_affine w h
  have hN := Nw_pos hB
  have hlt : 3 ^ qExp w * s < 2 ^ pExp w * s := by omega
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · subst h0
      simp at hlt
    · exact h0
  exact ⟨Nat.lt_of_mul_lt_mul_right hlt, hs⟩

theorem closed_trace_dvd {w : List Bool} {s : ℕ} (h : Trace w s s) :
    ((2:ℤ) ^ pExp w - 3 ^ qExp w) ∣ (Nw w : ℤ) :=
  ⟨s, by rw [← closed_trace_equation h]; ring⟩

end Collatz414
