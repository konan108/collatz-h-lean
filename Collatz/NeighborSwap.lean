module

public import Collatz.WordComplexity

set_option linter.style.header false

/-!
# Nachbartausch AB ↔ BA schließt positive H-Zyklen aus

Satz `no_closed_traces_ABR_BAR`: Für kein Restwort R gibt es positive ganze Zahlen u, v
mit einem geschlossenen Pfad ABR von u nach u und einem geschlossenen Pfad BAR von v nach v.
(A = `true`, B = `false`; Wörter werden von links nach rechts ausgeführt.)

Beweisidee:
* B(A(x)) = (27x+4)/32 und A(B(x)) = (27x+3)/32. Mit `trace_diff` über R folgt
  D·(u − v) = 3^q(R) für D = 32·2^p(R) − 27·3^q(R).
* D > 0, weil ein positiver Zyklus mit B-Schritt wächst (`trace_gap`).
* D teilt eine Dreierpotenz, also D = 3^i. Für i ≥ 1 widerspricht das 3 ∤ 32·2^p(R),
  für i = 0 widerspricht D = 1 der Rechnung modulo 8.

Anwendung: Kein positiver H-Zyklus hat ein ausgewogenes (Christoffel-)Schrittwort,
für beliebig viele Wechsel B→A. Keine externe Annahme, kein `native_decide`.
-/

@[expose] public section

namespace Collatz414

/-! ### Wachstum entlang eines Pfads -/

/-- Für Trace w x y gilt 2^p·y ≥ 3^q·x, strikt sobald w einen B-Schritt enthält. -/
theorem trace_gap (w : List Bool) : ∀ {x y : ℕ}, Trace w x y →
    0 ≤ (2:ℤ) ^ (pExp w) * y - 3 ^ (qExp w) * x ∧
    (false ∈ w → 0 < (2:ℤ) ^ (pExp w) * y - 3 ^ (qExp w) * x) := by
  induction w with
  | nil =>
    intro x y h
    simp only [Trace] at h
    subst h
    constructor
    · simp [pExp, qExp]
    · intro hf
      simp at hf
  | cons s w ih =>
    intro x y h
    obtain ⟨u, hs, hw⟩ := h
    obtain ⟨ih1, ih2⟩ := ih hw
    cases s with
    | true =>
      simp only [step, A] at hs
      have h1 : (4:ℤ) * u = 3 * x := by exact_mod_cast hs
      have key : (2:ℤ) ^ (pExp (true :: w)) * y - 3 ^ (qExp (true :: w)) * x
          = 4 * ((2:ℤ) ^ (pExp w) * y - 3 ^ (qExp w) * u)
            + 3 ^ (qExp w) * (4 * u - 3 * x) := by
        simp only [pExp, qExp]
        ring
      rw [key, show (4:ℤ) * u - 3 * x = 0 by linarith, mul_zero, add_zero]
      constructor
      · linarith
      · intro hf
        have hf' : false ∈ w := by simpa using hf
        linarith [ih2 hf']
    | false =>
      simp only [step, B] at hs
      have h1 : (8:ℤ) * (u + 1) = 9 * (x + 1) := by exact_mod_cast hs
      have key : (2:ℤ) ^ (pExp (false :: w)) * y - 3 ^ (qExp (false :: w)) * x
          = 8 * ((2:ℤ) ^ (pExp w) * y - 3 ^ (qExp w) * u)
            + 3 ^ (qExp w) * (8 * u - 9 * x) := by
        simp only [pExp, qExp]
        ring
      have h2 : (8:ℤ) * u - 9 * x = 1 := by linarith
      rw [key, h2, mul_one]
      have h3 : (0:ℤ) < 3 ^ (qExp w) := by positivity
      constructor
      · linarith
      · intro _
        linarith

/-! ### Reste von Potenzen -/

theorem pow3_mod8 (n : ℕ) : 3 ^ n % 8 = 1 ∨ 3 ^ n % 8 = 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    omega

theorem pow2_mod3 (n : ℕ) : 2 ^ n % 3 = 1 ∨ 2 ^ n % 3 = 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    omega

/-! ### Hauptsatz -/

/-- Für kein Restwort R gibt es geschlossene Pfade ABR (von u) und BAR (von v)
mit positiven ganzen Zahlen u, v. -/
theorem no_closed_traces_ABR_BAR (R : List Bool) {u v : ℕ}
    (hu : Trace (true :: false :: R) u u) (hv : Trace (false :: true :: R) v v) :
    False := by
  have hu0 := hu
  -- Pfade zerlegen: u →A u₁ →B u₂ →R u  und  v →B v₁ →A v₂ →R v
  obtain ⟨u1, hA, hu'⟩ := hu
  obtain ⟨u2, hB, hu''⟩ := hu'
  obtain ⟨v1, hB', hv'⟩ := hv
  obtain ⟨v2, hA', hv''⟩ := hv'
  simp only [step, A, B] at hA hB hB' hA'
  have a1 : (4:ℤ) * u1 = 3 * u := by exact_mod_cast hA
  have a2 : (8:ℤ) * (u2 + 1) = 9 * (u1 + 1) := by exact_mod_cast hB
  have a3 : (8:ℤ) * (v1 + 1) = 9 * (v + 1) := by exact_mod_cast hB'
  have a4 : (4:ℤ) * v2 = 3 * v1 := by exact_mod_cast hA'
  -- 32(u₂ − v₂) = 27(u − v) + 1
  have e : (32:ℤ) * ((u2 : ℤ) - v2) = 27 * ((u : ℤ) - v) + 1 := by linarith
  -- gleiches Restwort R ⇒ 2^p(R)(u − v) = 3^q(R)(u₂ − v₂)
  have hd := trace_diff R hu'' hv''
  have hkey : (32 * (2:ℤ) ^ (pExp R) - 27 * 3 ^ (qExp R)) * ((u : ℤ) - v)
      = 3 ^ (qExp R) := by
    linear_combination 32 * hd + (3:ℤ) ^ (qExp R) * e
  -- D > 0, weil der Zyklus ABR einen B-Schritt enthält
  have hgap := (trace_gap (true :: false :: R) hu0).2 (by simp)
  have hDu : 0 < (32 * (2:ℤ) ^ (pExp R) - 27 * 3 ^ (qExp R)) * u := by
    have eq : (2:ℤ) ^ (pExp (true :: false :: R)) * u
        - 3 ^ (qExp (true :: false :: R)) * u
        = (32 * (2:ℤ) ^ (pExp R) - 27 * 3 ^ (qExp R)) * u := by
      simp only [pExp, qExp]
      ring
    linarith
  have hu_nonneg : (0:ℤ) ≤ u := by positivity
  have hD : 0 < 32 * (2:ℤ) ^ (pExp R) - 27 * 3 ^ (qExp R) := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  have h3pos : (0:ℤ) < 3 ^ (qExp R) := by positivity
  have hdiff : (0:ℤ) < (u : ℤ) - v := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  -- Übergang nach ℕ: D · (u − v) = 3^q(R)
  have hMN : 27 * 3 ^ (qExp R) < 32 * 2 ^ (pExp R) := by
    have : (27:ℤ) * 3 ^ (qExp R) < 32 * 2 ^ (pExp R) := by linarith
    exact_mod_cast this
  have hvu : v < u := by
    have : (v : ℤ) < u := by linarith
    exact_mod_cast this
  have hnat : (32 * 2 ^ (pExp R) - 27 * 3 ^ (qExp R)) * (u - v) = 3 ^ (qExp R) := by
    have hz : (((32 * 2 ^ (pExp R) - 27 * 3 ^ (qExp R) : ℕ) : ℤ) * ((u - v : ℕ) : ℤ))
        = ((3 ^ (qExp R) : ℕ) : ℤ) := by
      rw [Nat.cast_sub hMN.le, Nat.cast_sub hvu.le]
      push_cast
      linear_combination hkey
    exact_mod_cast hz
  -- D teilt 3^q(R), also D = 3^i
  obtain ⟨i, _, hDi⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp ⟨u - v, hnat.symm⟩
  cases i with
  | zero =>
    rw [pow_zero] at hDi
    have h8 := pow3_mod8 (qExp R)
    omega
  | succ k =>
    rw [pow_succ] at hDi
    have h3 := pow2_mod3 (pExp R)
    omega

end Collatz414
