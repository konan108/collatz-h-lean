module

public import Collatz.SwapBasis

set_option linter.style.header false

/-!
# Rotationsbasis für Rotationszähler

Aus RunPair ausgelagert (28.11.2026), damit RunPair und RunBAB archiviert werden können.

* `stepA`, `stepB`: 4·N(u·A) = 3·N(A·u), 8·N(u·B) + 3^q = 9·N(B·u) + 2^p.
* `pExp_rotate`, `qExp_rotate`: Exponenten sind rotationsinvariant.
* `rot_dvd_iff`: Teiler von Δ teilen N(w) genau dann, wenn sie N(w.rotate k) teilen.

Beweise unverändert aus RunPair übernommen.
-/

@[expose] public section

namespace Collatz414

theorem stepA (u : List Bool) : 4 * Nw (u ++ [true]) = 3 * Nw (true :: u) := by
  rw [numerator_append]
  simp [Nw, qExp]
  ring

theorem stepB (u : List Bool) :
    8 * Nw (u ++ [false]) + 3 ^ qExp (false :: u) =
      9 * Nw (false :: u) + 2 ^ pExp (false :: u) := by
  rw [numerator_append]
  simp [Nw, qExp, pExp]
  ring

theorem pExp_rotate (l : List Bool) (k : ℕ) : pExp (l.rotate k) = pExp l := by
  rw [List.rotate_eq_drop_append_take_mod, pExp_append, add_comm, ← pExp_append,
    List.take_append_drop]

theorem qExp_rotate (l : List Bool) (k : ℕ) : qExp (l.rotate k) = qExp l := by
  rw [List.rotate_eq_drop_append_take_mod, qExp_append, add_comm, ← qExp_append,
    List.take_append_drop]

/-- Rotationsinvarianz der Teilbarkeit durch Teiler von Δ (über `rot_gap_dvd`). -/
theorem rot_dvd_iff (l : List Bool) (k : ℕ) (hp : pExp l ≠ 0) (hq : qExp l ≠ 0)
    (hgap : 3 ^ qExp l < 2 ^ pExp l) {d : ℕ} (hd : d ∣ 2 ^ pExp l - 3 ^ qExp l) :
    d ∣ Nw (l.rotate k) ↔ d ∣ Nw l := by
  have hdz : (d : ℤ) ∣ (2 : ℤ) ^ pExp l - 3 ^ qExp l := by
    have := Int.natCast_dvd_natCast.mpr hd
    rwa [Nat.cast_sub hgap.le, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at this
  have hc := (gap_cop hp hq hdz).1
  set X := l.take (k % l.length)
  set Y := l.drop (k % l.length)
  have hl : l = X ++ Y := (List.take_append_drop _ _).symm
  have hr : l.rotate k = Y ++ X := List.rotate_eq_drop_append_take_mod
  have hpq : pExp l = pExp X + pExp Y ∧ qExp l = qExp X + qExp Y := by
    constructor
    · conv_lhs => rw [hl]
      exact pExp_append X Y
    · conv_lhs => rw [hl]
      exact qExp_append X Y
  rw [hr]
  constructor
  · intro h
    have h' : (d : ℤ) ∣ (Nw (Y ++ X) : ℤ) := Int.natCast_dvd_natCast.mpr h
    have := rot_gap_dvd Y X hc
      (by rw [add_comm (pExp Y), add_comm (qExp Y), ← hpq.1, ← hpq.2]; exact hdz) h'
    rw [← hl] at this
    exact Int.natCast_dvd_natCast.mp this
  · intro h
    have h' : (d : ℤ) ∣ (Nw (X ++ Y) : ℤ) := by rw [← hl]; exact Int.natCast_dvd_natCast.mpr h
    exact Int.natCast_dvd_natCast.mp (rot_gap_dvd X Y hc (by rw [← hpq.1, ← hpq.2]; exact hdz) h')

end Collatz414
