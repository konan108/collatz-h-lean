module

public import Collatz.SwapCube

set_option linter.style.header false

/-!
# Minimumschranke für geschlossene H-Pfade (ohne Rhin, ohne Logarithmen)

Ist s eine untere Schranke aller Zustände eines Pfads `Trace w x y`, dann gilt
  (9s+1)·(2^p·y − 3^q·x) ≤ b·2^p·y      (p = pExp w, q = qExp w, b = #B in w).
Hintergrund: 2^p·y/(3^q·x) = ∏_B (1 + 1/(9x_k)); die Ungleichung ist
1 − ∏(1 − 1/(9x_k+1)) ≤ Σ 1/(9x_k+1) ≤ b/(9s+1), divisionsfrei per Induktion.

Für einen geschlossenen Pfad (x = y = u > 0) folgt
  `closed_min_bound`: (9s+1)·(2^p − 3^q) ≤ b·2^p,   also (9s+1)·Δ ≤ b·P.
Die Schranke s wird wie in `block_swap_lt_cube` als Bedingung an alle Präfixe formuliert.
-/

@[expose] public section

namespace Collatz414

theorem trace_min_bound (s : ℕ) (w : List Bool) : ∀ {x y : ℕ}, Trace w x y →
    (∀ (w₁ w₂ : List Bool) (z : ℕ), w₁ ++ w₂ = w → Trace w₁ x z → s ≤ z) →
    ((9:ℤ) * s + 1) * ((2:ℤ) ^ (pExp w) * y - 3 ^ (qExp w) * x)
      ≤ (w.count false : ℤ) * 2 ^ (pExp w) * y := by
  induction w with
  | nil =>
    intro x y h _
    simp only [Trace] at h
    subst h
    simp [pExp, qExp]
  | cons c w ih =>
    intro x z h hs
    obtain ⟨y, hst, hw⟩ := h
    have hs' : ∀ (w₁ w₂ : List Bool) (t : ℕ), w₁ ++ w₂ = w → Trace w₁ y t → s ≤ t :=
      fun w₁ w₂ t heq ht => hs (c :: w₁) w₂ t (by rw [List.cons_append, heq]) ⟨y, hst, ht⟩
    have IH := ih hw hs'
    have hsx : s ≤ x := hs [] (c :: w) x (by simp) (by simp [Trace])
    have hsxz : (s : ℤ) ≤ x := by exact_mod_cast hsx
    have hS : (0:ℤ) < 3 ^ (qExp w) := by positivity
    have hT : (0:ℤ) < 2 ^ (pExp w) := by positivity
    cases c with
    | true =>
      simp only [step, A] at hst
      have hA : (4:ℤ) * y = 3 * x := by exact_mod_cast hst
      have ep : (2:ℤ) ^ (pExp (true :: w)) = 4 * 2 ^ (pExp w) := by
        simp only [pExp]
        ring
      have eq : (3:ℤ) ^ (qExp (true :: w)) = 3 * 3 ^ (qExp w) := by
        simp only [qExp]
        ring
      have hc : ((true :: w).count false : ℤ) = (w.count false : ℤ) := by simp
      rw [ep, eq, hc]
      have hE : ((9:ℤ) * s + 1) * 3 ^ (qExp w) * (3 * x)
          = ((9:ℤ) * s + 1) * 3 ^ (qExp w) * (4 * y) := by rw [hA]
      nlinarith [IH, hE]
    | false =>
      simp only [step, B] at hst
      have hB : (8:ℤ) * (y + 1) = 9 * (x + 1) := by exact_mod_cast hst
      have ep : (2:ℤ) ^ (pExp (false :: w)) = 8 * 2 ^ (pExp w) := by
        simp only [pExp]
        ring
      have eq : (3:ℤ) ^ (qExp (false :: w)) = 9 * 3 ^ (qExp w) := by
        simp only [qExp]
        ring
      have hc : ((false :: w).count false : ℤ) = (w.count false : ℤ) + 1 := by simp
      rw [ep, eq, hc]
      have hgap := (trace_gap w hw).1
      have hy : (8:ℤ) * y = 9 * x + 1 := by linarith
      have hE : ((9:ℤ) * s + 1) * 3 ^ (qExp w) * (8 * y)
          = ((9:ℤ) * s + 1) * 3 ^ (qExp w) * (9 * x + 1) := by rw [hy]
      have hF : (3:ℤ) ^ (qExp w) * (8 * y) = 3 ^ (qExp w) * (9 * x + 1) := by rw [hy]
      have hSx : (3:ℤ) ^ (qExp w) * (9 * s + 1) ≤ 3 ^ (qExp w) * (9 * x + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hS.le
      nlinarith [IH, hE, hF, hSx, hgap]

/-- Geschlossener Pfad: (9s+1)·(2^p − 3^q) ≤ b·2^p. -/
theorem closed_min_bound (s : ℕ) (w : List Bool) {u : ℕ} (hu0 : 0 < u) (h : Trace w u u)
    (hs : ∀ (w₁ w₂ : List Bool) (z : ℕ), w₁ ++ w₂ = w → Trace w₁ u z → s ≤ z) :
    ((9:ℤ) * s + 1) * ((2:ℤ) ^ (pExp w) - 3 ^ (qExp w))
      ≤ (w.count false : ℤ) * 2 ^ (pExp w) := by
  have hb := trace_min_bound s w h hs
  have hu : (0:ℤ) < u := by exact_mod_cast hu0
  have h' : ((9:ℤ) * s + 1) * ((2:ℤ) ^ (pExp w) - 3 ^ (qExp w)) * u
      ≤ (w.count false : ℤ) * 2 ^ (pExp w) * u := by
    linarith [hb]
  exact le_of_mul_le_mul_right h' hu

end Collatz414
