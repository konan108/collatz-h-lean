module

public import Collatz.Collatz414

set_option linter.style.header false

/-!
Schritt 1: Die Relationen `A` und `B` aus `Collatz414` sind genau die beiden
Zweige von H aus Proposition 4.15:

* `A x y`  ↔  x ≡ 0 (mod 4)  und  y = 3x/4
* `B x y`  ↔  x ≡ 7 (mod 8)  und  y = (9x+1)/8

Die Kongruenz folgt jeweils schon aus der ganzzahligen Gleichung.
Zusätzlich: Beide Relationen sind Graphen partieller Funktionen, und ihre
Definitionsbereiche sind disjunkt. Damit ist "Schritt mit A oder B" eindeutig.
-/

@[expose] public section

namespace Collatz414

/-- `A` ist genau der Zweig x ≡ 0 (mod 4), x ↦ 3x/4. -/
theorem A_iff {x y : ℕ} : A x y ↔ x % 4 = 0 ∧ y = 3 * x / 4 := by
  unfold A
  constructor
  · intro h
    omega
  · intro h
    omega

/-- `B` ist genau der Zweig x ≡ 7 (mod 8), x ↦ (9x+1)/8. -/
theorem B_iff {x y : ℕ} : B x y ↔ x % 8 = 7 ∧ y = (9 * x + 1) / 8 := by
  unfold B
  constructor
  · intro h
    omega
  · intro h
    omega

/-- Die Kongruenz folgt allein aus der Gleichung von `A`. -/
theorem A_mod {x y : ℕ} (h : A x y) : x % 4 = 0 :=
  (A_iff.mp h).1

/-- Die Kongruenz folgt allein aus der Gleichung von `B`. -/
theorem B_mod {x y : ℕ} (h : B x y) : x % 8 = 7 :=
  (B_iff.mp h).1

/-- `A` ist funktional: Der Nachfolger ist eindeutig. -/
theorem A_unique {x y y' : ℕ} (h : A x y) (h' : A x y') : y = y' := by
  unfold A at h h'
  omega

/-- `B` ist funktional: Der Nachfolger ist eindeutig. -/
theorem B_unique {x y y' : ℕ} (h : B x y) (h' : B x y') : y = y' := by
  unfold B at h h'
  omega

/-- Die Definitionsbereiche von `A` und `B` sind disjunkt. -/
theorem not_A_and_B {x y z : ℕ} (hA : A x y) (hB : B x z) : False := by
  have h1 := A_mod hA
  have h2 := B_mod hB
  omega

end Collatz414
