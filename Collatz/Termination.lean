module

public import Collatz.MinimaResidue

set_option linter.style.header false

/-!
# Minimumsreduktion (LEAN-WP-01) und Injektivität von H (BACK-05)

* `H_injective`: H ist injektiv (A/B-Kollision scheitert modulo 3).
* `forwardMin_of_survives` (MIN-01/02): Jede unendliche Bahn besitzt einen kleinsten Wert;
  die dort beginnende Teilbahn fällt nie unter ihn. Positivität bleibt erhalten.
* `termination_iff_no_forward_minimum` (MIN-06): Alle positiven H-Bahnen sind endlich
  ⇔ es gibt kein positives Vorwärts-Bahnminimum.  (Prüfstein: 0 ist Fixpunkt, daher 0 < s.)
* `orbit_periodic_or_injective` (MIN-04): Jede unendliche Bahn ist rein periodisch oder injektiv.
* `injective_orbit_tendsto` (MIN-03): Injektive Bahnen streben gegen unendlich.

MIN-06 braucht nur die Wohlordnung von ℕ, nicht MIN-03/04.
Die Äquivalenz „Conjecture 4.14 ⇔ alle positiven H-Bahnen endlich“ ist nicht formalisiert
(externe Referenz: Yolcu–Aaronson–Heule).
-/

@[expose] public section

namespace Collatz414

/-- s besitzt eine unendliche H-Bahn. -/
def Survives (s : ℕ) : Prop :=
  ∃ x : ℕ → ℕ, x 0 = s ∧ ∀ n, H (x n) = some (x (n + 1))

/-- s ist Minimum seiner unendlichen Vorwärtsbahn. -/
def ForwardMin (s : ℕ) : Prop :=
  ∃ x : ℕ → ℕ, x 0 = s ∧ (∀ n, H (x n) = some (x (n + 1))) ∧ ∀ n, s ≤ x n

theorem H_pos {x y : ℕ} (h : H x = some y) (hx : 0 < x) : 0 < y := by
  rcases H_eq_some_iff.mp h with hA | hB
  · unfold A at hA
    omega
  · unfold B at hB
    omega

theorem H_injective {x x' y : ℕ} (h : H x = some y) (h' : H x' = some y) : x = x' := by
  rcases H_eq_some_iff.mp h with hA | hB <;> rcases H_eq_some_iff.mp h' with hA' | hB'
  · unfold A at hA hA'
    omega
  · unfold A at hA
    unfold B at hB'
    omega
  · unfold B at hB
    unfold A at hA'
    omega
  · unfold B at hB hB'
    omega

theorem orbit_pos (x : ℕ → ℕ) (hx : ∀ n, H (x n) = some (x (n + 1))) (h0 : 0 < x 0) :
    ∀ n, 0 < x n := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih => exact H_pos (hx n) ih

theorem forwardMin_of_survives {s : ℕ} (h : Survives s) :
    ∃ m, m ≤ s ∧ ForwardMin m ∧ (0 < s → 0 < m) := by
  classical
  obtain ⟨x, hx0, hx⟩ := h
  have hex : ∃ k, ∃ n, x n = k := ⟨x 0, 0, rfl⟩
  obtain ⟨n₀, hn₀⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, Nat.find_min' hex ⟨0, hx0⟩,
    ⟨fun n => x (n₀ + n), by simp [hn₀], fun n => ?_, fun n => ?_⟩, fun hs => ?_⟩
  · have h1 := hx (n₀ + n)
    rwa [show n₀ + n + 1 = n₀ + (n + 1) by omega] at h1
  · exact Nat.find_min' hex ⟨n₀ + n, rfl⟩
  · rw [← hn₀]
    exact orbit_pos x hx (by omega) n₀

theorem termination_iff_no_forward_minimum :
    (∀ s, 0 < s → ¬ Survives s) ↔ (∀ m, 0 < m → ¬ ForwardMin m) := by
  constructor
  · rintro h m hm ⟨x, hx0, hx, -⟩
    exact h m hm ⟨x, hx0, hx⟩
  · intro h s hs hsurv
    obtain ⟨m, -, hmin, hpos⟩ := forwardMin_of_survives hsurv
    exact h m (hpos hs) hmin

/-- Gleiche Werte im Abstand d lassen sich bis zum Anfang zurückverfolgen (H injektiv). -/
theorem orbit_back (x : ℕ → ℕ) (hx : ∀ n, H (x n) = some (x (n + 1))) (d : ℕ) :
    ∀ i, x i = x (i + d) → x 0 = x d := by
  intro i
  induction i with
  | zero =>
    intro h
    simpa using h
  | succ i ih =>
    intro h
    apply ih
    have h1 := hx i
    have h2 := hx (i + d)
    rw [show i + d + 1 = i + 1 + d by omega, ← h] at h2
    exact H_injective h1 h2

theorem orbit_periodic_or_injective (x : ℕ → ℕ) (hx : ∀ n, H (x n) = some (x (n + 1))) :
    (∃ d, 0 < d ∧ x d = x 0) ∨ Function.Injective x := by
  by_cases hinj : Function.Injective x
  · exact Or.inr hinj
  · left
    simp only [Function.Injective, not_forall] at hinj
    obtain ⟨i, j, hij, hne⟩ := hinj
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · refine ⟨j - i, by omega, ?_⟩
      have hb := orbit_back x hx (j - i) i (by rw [show i + (j - i) = j by omega]; exact hij)
      exact hb.symm
    · refine ⟨i - j, by omega, ?_⟩
      have hb := orbit_back x hx (i - j) j (by rw [show j + (i - j) = i by omega]; exact hij.symm)
      exact hb.symm

theorem injective_orbit_tendsto (x : ℕ → ℕ) (hinj : Function.Injective x) :
    Filter.Tendsto x Filter.atTop Filter.atTop := by
  have h := hinj.tendsto_cofinite
  rwa [Nat.cofinite_eq_atTop] at h

end Collatz414
