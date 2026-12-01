module

public import Mathlib
public import Collatz.HeightPropUniq

set_option linter.style.header false

/-!
# Höhenfortpflanzung, Teil 8: Dichotomie LongGap / beschränkte Läufe

* `not_longGap_window`: Scheitert `LongGap P K h`, so gibt es ein Zielindex `i`, vor dem
  alle `h + 1` Blöcke (Abstand `d ≤ h`) einen B-Lauf `k < K` haben (kurzes Fenster).
* `longGap_or_short_window`: Dichotomie.
* `longGap_exists_long`: `LongGap` erzwingt mindestens einen Block mit `K ≤ k`.
* `six_m_le_K0`: `6·m ≤ K0 m h` für `h ≥ 1`.
* `longGap_K0_long_run`: unter `K0 m h ≤ K` braucht `LongGap` einen B-Lauf `≥ 6·m`
  (`m ≈ log₂` der Wortlänge).
* `H_cycle_has_short_window`: Kontraposition von `no_H_cycle_word` — jeder verbleibende
  Zykluskandidat hat ein kurzes Fenster (Fall beschränkter Läufe).

Keine Axiome, kein sorry.
-/

@[expose] public section

namespace Collatz414

/-- Komplement von `LongGap`: ein Fenster aus `h + 1` Blöcken mit lauter `k < K`. -/
theorem not_longGap_window (P : List (ℕ × ℕ)) (K h : ℕ) (hL : ¬ LongGap P K h) :
    ∃ i < P.length, ∀ j d, d ≤ h → (j + d) % P.length = i →
      (P.getD (j % P.length) (0, 0)).1 < K := by
  by_contra hc
  apply hL
  intro i hi
  by_contra hn
  apply hc
  refine ⟨i, hi, fun j d hd hjd => ?_⟩
  by_contra hk
  exact hn ⟨j, d, hd, Nat.le_of_not_lt hk, hjd⟩

/-- Dichotomie: `LongGap` oder ein kurzes Fenster. -/
theorem longGap_or_short_window (P : List (ℕ × ℕ)) (K h : ℕ) :
    LongGap P K h ∨ ∃ i < P.length, ∀ j d, d ≤ h → (j + d) % P.length = i →
      (P.getD (j % P.length) (0, 0)).1 < K := by
  by_cases hL : LongGap P K h
  · exact Or.inl hL
  · exact Or.inr (not_longGap_window P K h hL)

/-- `LongGap` erzwingt mindestens einen Block mit `K ≤ k`. -/
theorem longGap_exists_long (P : List (ℕ × ℕ)) (K h : ℕ) (hP : P ≠ [])
    (hL : LongGap P K h) : ∃ p ∈ P, K ≤ p.1 := by
  have hn : 0 < P.length := List.length_pos_of_ne_nil hP
  obtain ⟨j, d, -, hK, -⟩ := hL 0 hn
  have hj : j % P.length < P.length := Nat.mod_lt j hn
  rw [List.getD_eq_getElem _ _ hj] at hK
  exact ⟨_, List.getElem_mem hj, hK⟩

/-- Hilfsungleichung `180·42^h ≤ 143·53^h` für `h ≥ 1`. -/
theorem k0_aux (h : ℕ) (hh : 1 ≤ h) : 180 * 42 ^ h ≤ 143 * 53 ^ h := by
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ n _ ih =>
    rw [pow_succ, pow_succ]
    have hY : 0 ≤ 53 ^ n := Nat.zero_le _
    nlinarith

/-- `K0 m h ≥ 6·m` für `h ≥ 1`. -/
theorem six_m_le_K0 (m h : ℕ) (hh : 1 ≤ h) : 6 * m ≤ K0 m h := by
  unfold K0
  have hb : 0 < 30 * 42 ^ h := by positivity
  rw [Nat.le_div_iff_mul_le hb]
  have h2 : 6 * m * (30 * 42 ^ h) ≤ 143 * m * 53 ^ h := by
    calc 6 * m * (30 * 42 ^ h) = m * (180 * 42 ^ h) := by ring
      _ ≤ m * (143 * 53 ^ h) := Nat.mul_le_mul_left m (k0_aux h hh)
      _ = 143 * m * 53 ^ h := by ring
  generalize 6 * m * (30 * 42 ^ h) = A at *
  generalize 143 * m * 53 ^ h = B at *
  generalize 30 * 42 ^ h = C at *
  omega

/-- Unter `K0 m h ≤ K` verlangt `LongGap` einen B-Lauf der Länge `≥ 6·m`. -/
theorem longGap_K0_long_run (P : List (ℕ × ℕ)) (K h m : ℕ) (hh : 1 ≤ h) (hP : P ≠ [])
    (hK0 : K0 m h ≤ K) (hL : LongGap P K h) : ∃ p ∈ P, 6 * m ≤ p.1 := by
  obtain ⟨p, hp, hk⟩ := longGap_exists_long P K h hP hL
  exact ⟨p, hp, le_trans (six_m_le_K0 m h hh) (le_trans hK0 hk)⟩

/-- **Kontraposition des Endsatzes.** Jeder positive geschlossene H-Pfad mit A und B hat
(unter `RhinBound1987`, `2·(2·#B + #A) ≤ 2^m`, `K0 m h ≤ K`) in seiner kanonischen
Blockdarstellung ein Fenster aus `h + 1` Blöcken mit lauter `k < K`. -/
theorem H_cycle_has_short_window (hR : RhinBound1987) (w : List Bool) (s : ℕ) (hs : 0 < s)
    (hw : Trace w s s) (hT : true ∈ w) (hF : false ∈ w) (K h m : ℕ) (hK1 : 1 ≤ K)
    (hh : 1 ≤ h) (hm : 2 * (2 * w.count false + w.count true) ≤ 2 ^ m) (hK0 : K0 m h ≤ K)
    (P0 : List (ℕ × ℕ)) (hP0c : ∀ p ∈ P0, 1 ≤ p.1 ∧ 1 ≤ p.2) (u0 v0 : List Bool)
    (hw0 : w = u0 ++ v0) (h0 : v0 ++ u0 = blocksWord P0) :
    ∃ i < P0.length, ∀ j d, d ≤ h → (j + d) % P0.length = i →
      (P0.getD (j % P0.length) (0, 0)).1 < K :=
  not_longGap_window P0 K h fun hg =>
    no_H_cycle_word hR w s hs hw hT hF K h m hK1 hh hm hK0 P0 hP0c u0 v0 hw0 h0 hg

end Collatz414
