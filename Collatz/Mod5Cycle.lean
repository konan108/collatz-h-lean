module

public import Collatz.HMap
public import Mathlib.Data.ZMod.Basic

set_option linter.style.header false

/-!
# Modulo-5-Kriterium am Zyklusminimum und Ausschluss der P/Q-Familie

Vorwärtsschritte: A: x ↦ 3x/4 (x ≡ 0 mod 4), B: x ↦ (9x+1)/8 (x ≡ 7 mod 8);
Wörter als `List Bool` (true = A, false = B), von links nach rechts ausgeführt.

* `invStep5`, `eval5`: inverse Schritte in ZMod 5, Ā(y) = 3y, B̄(y) = 2y + 1;
  eval5 (U ++ V) x = eval5 V (eval5 U x).
* M5-01 `inv_step`, `trace_eval5`: Aus Trace U x y folgt eval5 U.reverse y = x (mod 5).
* M5-02 `min_cycle_mod5`: Ein positiver geschlossener Pfad w mit Minimum am Start hat die
  Form w = B U A, und das innere Rückwärtswort R = U.reverse erfüllt
  eval5 R (3s) = 3s + 2. `min_cycle_translation`: Wirkt R als x ↦ x + β, so ist β = 2.
* M5-03 `eval5_PQ`, `no_PQ_cycle`: P = (Ā B̄²)^4 und Q = (Ā B̄³)^2 wirken als Identität;
  daher ist keine endliche Verkettung von P- und Q-Blöcken inneres Rückwärtswort eines
  positiven H-Zyklus an seinem Minimum (ohne Längenschranke).
* M5-04: Kontrollfälle Ā B̄ Ā B̄ ↦ x + 2 (Test bestanden), Ā B̄ B̄ Ā ↦ x + 4 (ausgeschlossen).

Ohne RhinBound und EllisonBound.
-/

@[expose] public section

namespace Collatz414

/-! ### Inverse Schritte modulo 5 -/

/-- Inverser Schritt in ZMod 5: Ā(y) = 3y, B̄(y) = 2y + 1. -/
def invStep5 : Bool → ZMod 5 → ZMod 5
  | true, y => 3 * y
  | false, y => 2 * y + 1

/-- Auswertung eines Rückwärtsworts in ZMod 5, von links nach rechts. -/
def eval5 : List Bool → ZMod 5 → ZMod 5
  | [], x => x
  | c :: w, x => eval5 w (invStep5 c x)

theorem eval5_append (u v : List Bool) (x : ZMod 5) :
    eval5 (u ++ v) x = eval5 v (eval5 u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons c u ih => simp only [List.cons_append, eval5, ih]

/-! ### M5-01: Rekonstruktion des Vorgängers -/

theorem inv_step (c : Bool) {x y : ℕ} (h : step c x y) :
    invStep5 c (y : ZMod 5) = (x : ZMod 5) := by
  cases c with
  | true =>
    have hA : 4 * y = 3 * x := h
    have hm : x % 5 = (3 * y) % 5 := by omega
    have e := (ZMod.natCast_eq_natCast_iff' x (3 * y) 5).mpr hm
    push_cast at e
    simp only [invStep5]
    exact e.symm
  | false =>
    have hB : 8 * (y + 1) = 9 * (x + 1) := h
    have hm : x % 5 = (2 * y + 1) % 5 := by omega
    have e := (ZMod.natCast_eq_natCast_iff' x (2 * y + 1) 5).mpr hm
    push_cast at e
    simp only [invStep5]
    exact e.symm

theorem trace_eval5 : ∀ (U : List Bool) {x y : ℕ}, Trace U x y →
    eval5 U.reverse (y : ZMod 5) = (x : ZMod 5)
  | [], x, y, h => by
    simp only [Trace] at h
    subst h
    rfl
  | c :: U, x, z, h => by
    simp only [Trace] at h
    obtain ⟨y, hs, ht⟩ := h
    rw [List.reverse_cons, eval5_append, trace_eval5 U ht]
    simp only [eval5]
    exact inv_step c hs

/-! ### M5-02: Zerlegung B U A am Minimum und Randbedingung -/

theorem zmod5_B_bound : ∀ v t : ZMod 5, 2 * v + 1 = t → v = 3 * t + 2 := by decide +kernel

theorem zmod5_ne_add_two : ∀ t : ZMod 5, t ≠ t + 2 := by decide +kernel

/-- Zykluslemma: Ein positiver geschlossener Pfad mit Minimum am Startpunkt s hat die Form
w = B U A, und das innere Rückwärtswort R = U.reverse bildet 3s auf 3s + 2 ab (mod 5). -/
theorem min_cycle_mod5 {w : List Bool} {s : ℕ} (hs0 : 0 < s) (hne : w ≠ [])
    (h : Trace w s s)
    (hmin : ∀ (w₁ w₂ : List Bool) (z : ℕ), w₁ ++ w₂ = w → Trace w₁ s z → s ≤ z) :
    ∃ U, w = false :: (U ++ [true]) ∧
      eval5 U.reverse (3 * (s : ZMod 5)) = 3 * (s : ZMod 5) + 2 := by
  obtain ⟨c, w', rfl⟩ : ∃ c w', w = c :: w' := by
    cases w with
    | nil => exact absurd rfl hne
    | cons c w' => exact ⟨c, w', rfl⟩
  have h' := h
  simp only [Trace] at h'
  obtain ⟨v, hsv, hw'⟩ := h'
  -- w' ist nicht leer (kein Einschritt-Zyklus)
  have hne' : w' ≠ [] := by
    rintro rfl
    simp only [Trace] at hw'
    rw [hw'] at hsv
    cases c with
    | true =>
      have : 4 * s = 3 * s := hsv
      omega
    | false =>
      have : 8 * (s + 1) = 9 * (s + 1) := hsv
      omega
  have hsplit := List.dropLast_append_getLast hne'
  set U := w'.dropLast
  set d := w'.getLast hne'
  rw [← hsplit] at hw' hmin
  obtain ⟨u, hU, hd⟩ := trace_append.mp hw'
  have hd' : step d u s := trace_single.mp hd
  -- erster Buchstabe B
  have hc : c = false := by
    cases c with
    | false => rfl
    | true =>
      have hA : 4 * v = 3 * s := hsv
      have := hmin [true] (U ++ [d]) v rfl (trace_single.mpr hsv)
      omega
  subst hc
  -- letzter Buchstabe A
  have hdA : d = true := by
    cases hdd : d with
    | true => rfl
    | false =>
      rw [hdd] at hd'
      have hB : 8 * (s + 1) = 9 * (u + 1) := hd'
      have htr : Trace (false :: U) s u := by
        simp only [Trace]
        exact ⟨v, hsv, hU⟩
      have := hmin (false :: U) [d] u (by simp) htr
      omega
  refine ⟨U, by rw [← hsplit, hdA], ?_⟩
  -- Randwerte modulo 5
  have hE := trace_eval5 U hU
  rw [hdA] at hd'
  have hu : (u : ZMod 5) = 3 * (s : ZMod 5) := by
    have := inv_step true hd'
    simp only [invStep5] at this
    exact this.symm
  have hv : 2 * (v : ZMod 5) + 1 = (s : ZMod 5) := by
    have := inv_step false hsv
    simpa only [invStep5] using this
  rw [← hu, hE, hu]
  exact zmod5_B_bound _ _ hv

/-- Wirkt das innere Rückwärtswort als Translation x ↦ x + β, so ist β = 2. -/
theorem min_cycle_translation {w : List Bool} {s : ℕ} (hs0 : 0 < s) (hne : w ≠ [])
    (h : Trace w s s)
    (hmin : ∀ (w₁ w₂ : List Bool) (z : ℕ), w₁ ++ w₂ = w → Trace w₁ s z → s ≤ z)
    {U : List Bool} (hw : w = false :: (U ++ [true])) {β : ZMod 5}
    (hβ : ∀ x, eval5 U.reverse x = x + β) : β = 2 := by
  obtain ⟨U', hw', hE⟩ := min_cycle_mod5 hs0 hne h hmin
  have hUU : U = U' := List.append_cancel_right (List.cons.inj (hw.symm.trans hw')).2
  rw [← hUU, hβ] at hE
  exact (add_left_cancel hE)

/-! ### M5-03: Die Familie aus P- und Q-Blöcken -/

/-- P = (Ā B̄²)^4 als Rückwärtswort. -/
def Pw : List Bool := (List.replicate 4 [true, false, false]).flatten

/-- Q = (Ā B̄³)^2 als Rückwärtswort. -/
def Qw : List Bool := (List.replicate 2 [true, false, false, false]).flatten

/-- Block zu einem Kennbit: true = P, false = Q. -/
def blockOf : Bool → List Bool
  | true => Pw
  | false => Qw

/-- Verkettung von P- und Q-Blöcken gemäß der Kennliste l. -/
def PQword (l : List Bool) : List Bool := (l.map blockOf).flatten

theorem eval5_ABB : ∀ x : ZMod 5, eval5 [true, false, false] x = 2 * x + 3 := by decide +kernel

theorem eval5_ABBB : ∀ x : ZMod 5, eval5 [true, false, false, false] x = 4 * x + 2 := by
  decide +kernel

theorem eval5_P : ∀ x : ZMod 5, eval5 Pw x = x := by decide +kernel

theorem eval5_Q : ∀ x : ZMod 5, eval5 Qw x = x := by decide +kernel

theorem eval5_PQ (l : List Bool) (x : ZMod 5) : eval5 (PQword l) x = x := by
  induction l generalizing x with
  | nil => rfl
  | cons b l ih =>
    simp only [PQword, List.map_cons, List.flatten_cons, eval5_append]
    cases b with
    | true =>
      simp only [blockOf, eval5_P]
      exact ih x
    | false =>
      simp only [blockOf, eval5_Q]
      exact ih x

/-- Familienkorollar: Für keine endliche Liste l von P/Q-Blöcken ist
B · (PQword l)ʳ · A ein positiver geschlossener H-Pfad mit Minimum am Start. -/
theorem no_PQ_cycle (l : List Bool) {s : ℕ} (hs0 : 0 < s)
    (h : Trace (false :: ((PQword l).reverse ++ [true])) s s)
    (hmin : ∀ (w₁ w₂ : List Bool) (z : ℕ),
      w₁ ++ w₂ = false :: ((PQword l).reverse ++ [true]) → Trace w₁ s z → s ≤ z) :
    False := by
  obtain ⟨U, hw, hE⟩ := min_cycle_mod5 hs0 (List.cons_ne_nil _ _) h hmin
  have hU : (PQword l).reverse = U := List.append_cancel_right (List.cons.inj hw).2
  rw [← hU, List.reverse_reverse, eval5_PQ] at hE
  exact zmod5_ne_add_two _ hE

/-! ### M5-04: Kontrollfälle -/

theorem eval5_ABAB : ∀ x : ZMod 5, eval5 [true, false, true, false] x = x + 2 := by
  decide +kernel

theorem eval5_ABBA : ∀ x : ZMod 5, eval5 [true, false, false, true] x = x + 4 := by
  decide +kernel

/-- Das Wort mit innerem Rückwärtswort Ā B̄ B̄ Ā ist für jedes s ausgeschlossen. -/
theorem no_ABBA_cycle {s : ℕ} (hs0 : 0 < s)
    (h : Trace (false :: ([true, false, false, true].reverse ++ [true])) s s)
    (hmin : ∀ (w₁ w₂ : List Bool) (z : ℕ),
      w₁ ++ w₂ = false :: ([true, false, false, true].reverse ++ [true]) →
        Trace w₁ s z → s ≤ z) : False := by
  have hβ := min_cycle_translation hs0 (List.cons_ne_nil _ _) h hmin rfl (β := 4)
    (by rw [List.reverse_reverse]; exact eval5_ABBA)
  exact absurd hβ (by decide)

end Collatz414
