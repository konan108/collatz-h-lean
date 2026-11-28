module

public import Collatz.HBranches

set_option linter.style.header false

/-!
Schritt 2: Verbindung zur Abbildung H aus Gleichung (10) / Proposition 4.15
(Yolcu–Aaronson–Heule, arXiv:2105.14697v3):

  H(n) = 3n/4        falls n ≡ 0 (mod 4)
  H(n) = (9n+1)/8    falls n ≡ 7 (mod 8)
  H(n) = ⊥           sonst

Inhalt:
* `H` als partielle Funktion (`Option ℕ`, `none` = ⊥) und `H x = some y ↔ A x y ∨ B x y`.
* `Trace w x y`: x läuft entlang eines Schrittworts `w` (true = A, false = B) nach y.
* `hpath_iff`: Jeder H-Pfad der Länge n ist eine Trace eines Worts der Länge n und umgekehrt.
* Rotation: Ein geschlossener Pfad bleibt geschlossen, wenn man den Startpunkt verschiebt.
* Ausschluss reiner Zyklen: keiner nur aus A-Schritten (für x > 0), keiner nur aus B-Schritten.
* Blockwörter `wordAB`, `wordABAB`.

Die früheren Bereichssätze (A^a B^b mit a < 40, A^i B^j A^k B^l mit i + k < 120) sind
entfernt (27.11.2026); ersetzt durch OnePairWeak, TwoPairWeak und GapEllison.
-/

@[expose] public section

namespace Collatz414

/-! ### Die Abbildung H -/

/-- H aus Gleichung (10); `none` steht für ⊥. -/
def H (n : ℕ) : Option ℕ :=
  if n % 4 = 0 then some (3 * n / 4)
  else if n % 8 = 7 then some ((9 * n + 1) / 8)
  else none

/-- Ein H-Schritt ist genau ein A- oder ein B-Schritt. -/
theorem H_eq_some_iff {x y : ℕ} : H x = some y ↔ A x y ∨ B x y := by
  rw [A_iff, B_iff]
  unfold H
  split_ifs with h4 h8
  · simp only [Option.some.injEq]
    constructor <;> intro h <;> omega
  · simp only [Option.some.injEq]
    constructor <;> intro h <;> omega
  · constructor
    · intro h
      cases h
    · intro h
      omega

/-! ### Schrittwörter -/

/-- Ein Schritt der angegebenen Art: `true` = A-Schritt, `false` = B-Schritt. -/
def step : Bool → ℕ → ℕ → Prop
  | true => A
  | false => B

/-- Ein Wort von Schrittarten, von links nach rechts abgelaufen. -/
def Trace : List Bool → ℕ → ℕ → Prop
  | [], x, y => x = y
  | s :: w, x, z => ∃ y, step s x y ∧ Trace w y z

theorem H_of_step {s : Bool} {x y : ℕ} (h : step s x y) : H x = some y := by
  apply H_eq_some_iff.mpr
  cases s
  · exact Or.inr h
  · exact Or.inl h

theorem step_of_H {x y : ℕ} (h : H x = some y) : ∃ s, step s x y := by
  rcases H_eq_some_iff.mp h with hA | hB
  · exact ⟨true, hA⟩
  · exact ⟨false, hB⟩

theorem trace_append {u v : List Bool} {x z : ℕ} :
    Trace (u ++ v) x z ↔ ∃ y, Trace u x y ∧ Trace v y z := by
  induction u generalizing x with
  | nil => simp [Trace]
  | cons s u ih =>
    simp only [List.cons_append, Trace, ih]
    constructor
    · rintro ⟨y, hs, w, hu, hv⟩
      exact ⟨w, ⟨y, hs, hu⟩, hv⟩
    · rintro ⟨w, ⟨y, hs, hu⟩, hv⟩
      exact ⟨y, hs, w, hu, hv⟩

theorem trace_single {s : Bool} {x y : ℕ} : Trace [s] x y ↔ step s x y := by
  simp [Trace]

/-- Ein geschlossener Pfad bleibt geschlossen, wenn man den Startpunkt verschiebt. -/
theorem trace_rotate {u v : List Bool} {x : ℕ} (h : Trace (u ++ v) x x) :
    ∃ y, Trace (v ++ u) y y := by
  obtain ⟨y, hu, hv⟩ := trace_append.mp h
  exact ⟨y, trace_append.mpr ⟨x, hv, hu⟩⟩

/-- Ein Block aus n gleichen Schritten ist dasselbe wie `Run`. -/
theorem run_iff_trace (s : Bool) {n x y : ℕ} :
    Run (step s) n x y ↔ Trace (List.replicate n s) x y := by
  induction n generalizing y with
  | zero => simp [Run, Trace]
  | succ n ih =>
    rw [List.replicate_succ', trace_append]
    simp only [Run, ih, trace_single]

/-! ### H-Pfade sind Traces -/

/-- n Iterationen von H führen von x nach y (alle Zwischenwerte definiert). -/
def HPath : ℕ → ℕ → ℕ → Prop := Run (fun x y => H x = some y)

theorem hpath_iff {n x y : ℕ} :
    HPath n x y ↔ ∃ w : List Bool, w.length = n ∧ Trace w x y := by
  induction n generalizing y with
  | zero =>
    simp only [HPath, Run]
    constructor
    · intro h
      exact ⟨[], rfl, h⟩
    · rintro ⟨w, hw, ht⟩
      cases w with
      | nil => exact ht
      | cons s w => simp at hw
  | succ n ih =>
    simp only [HPath, Run]
    constructor
    · rintro ⟨z, hz, hstep⟩
      obtain ⟨w, hw, ht⟩ := ih.mp hz
      obtain ⟨s, hs⟩ := step_of_H hstep
      exact ⟨w ++ [s], by simp [hw], trace_append.mpr ⟨z, ht, trace_single.mpr hs⟩⟩
    · rintro ⟨w, hw, ht⟩
      have hne : w ≠ [] := by
        rintro rfl
        simp at hw
      rw [← List.dropLast_append_getLast hne] at ht
      obtain ⟨z, h1, h2⟩ := trace_append.mp ht
      exact ⟨z, ih.mpr ⟨w.dropLast, by simp [hw], h1⟩, H_of_step (trace_single.mp h2)⟩

/-! ### Ausschluss reiner Zyklen -/

private theorem strictThreeFour {a : ℕ} (ha : 0 < a) : (3:ℕ)^a < 4^a := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
  have hle : (3:ℕ)^t ≤ 4^t := Nat.pow_le_pow_left (by decide) t
  have hpos : 0 < (4:ℕ)^t := by positivity
  simp only [pow_succ]
  omega

private theorem strictEightNine' {b : ℕ} (hb : 0 < b) : (8:ℕ)^b < 9^b := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  have hle : (8:ℕ)^t ≤ 9^t := Nat.pow_le_pow_left (by decide) t
  have hpos : 0 < (9:ℕ)^t := by positivity
  simp only [pow_succ]
  omega

/-- Kein positiver Zyklus nur aus A-Schritten (A verkleinert strikt). -/
theorem noPureACycle {a x : ℕ} (ha : 0 < a) (hx : 0 < x)
    (h : Trace (List.replicate a true) x x) : False := by
  have e := runA ((run_iff_trace true).mpr h)
  have hlt := mul_lt_mul_of_pos_right (strictThreeFour ha) hx
  rw [← e] at hlt
  exact lt_irrefl _ hlt

/-- Kein Zyklus nur aus B-Schritten (B vergrößert strikt). -/
theorem noPureBCycle {b x : ℕ} (hb : 0 < b)
    (h : Trace (List.replicate b false) x x) : False := by
  have e := runB ((run_iff_trace false).mpr h)
  have hlt := mul_lt_mul_of_pos_right (strictEightNine' hb) (by omega : 0 < x + 1)
  rw [e] at hlt
  exact lt_irrefl _ hlt

/-! ### Blockwörter und die Ausschlusssätze für H-Zyklen -/

/-- Das Wort A^a B^b. -/
def wordAB (a b : ℕ) : List Bool :=
  List.replicate a true ++ List.replicate b false

/-- Das Wort A^i B^j A^k B^l. -/
def wordABAB (i j k l : ℕ) : List Bool :=
  List.replicate i true ++ List.replicate j false ++
    List.replicate k true ++ List.replicate l false

end Collatz414
