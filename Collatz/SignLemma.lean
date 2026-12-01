module

public import Mathlib

set_option linter.style.header false

/-!
# Vorzeichenlemma für zwei gleichzeitig gelesene Teilspuren (Idee 1, Z6-Ideenpapier)

Rein ganzzahliger Kern, unabhängig von H-Wörtern. Zwei Spuren lesen gleich zusammengesetzte
Spalten k mit gleichem D k = 2^p, M k = 3^q. Für die Differenz u k der Zustände vor Spalte k gilt
`D k * u (k+1) = M k * u k + E k` (E k = Differenz der affinen Zähler der beiden Spaltenwörter).

* `sign_step`, `sign_step_neg`: Ist |E| < M + D und sind beide Differenzen ≠ 0, so bleibt das
  Vorzeichen erhalten (ein Wechsel erzwänge |E| ≥ M + D).
* `sign_chain`: Erhaltung über beliebig viele Spalten.
* `no_negating_row`: Kehrt eine ganze Zeile die Differenz zu −u 0 ≠ 0 um, ist das ein Widerspruch.

Anwendung auf Z6 (Ableitung der Differenzgleichung aus der Spurformel, Zellenschranken, Marker)
ist hier NICHT enthalten: das ist der offene Teil. Keine Axiome, kein sorry.
-/

@[expose] public section

namespace Collatz414

theorem sign_step {D M u v E : ℤ} (hD : 0 < D) (hM : 0 < M) (h : D * v = M * u + E)
    (hE : |E| < M + D) (hu : 0 < u) (hv : v ≠ 0) : 0 < v := by
  by_contra hneg
  have hv' : v ≤ -1 := by omega
  have hu' : 1 ≤ u := by omega
  have h1 : D * v ≤ D * (-1) := mul_le_mul_of_nonneg_left hv' hD.le
  have h2 : M * 1 ≤ M * u := mul_le_mul_of_nonneg_left hu' hM.le
  obtain ⟨hE1, -⟩ := abs_lt.mp hE
  linarith

theorem sign_step_neg {D M u v E : ℤ} (hD : 0 < D) (hM : 0 < M) (h : D * v = M * u + E)
    (hE : |E| < M + D) (hu : u < 0) (hv : v ≠ 0) : v < 0 := by
  have h' : D * (-v) = M * (-u) + (-E) := by linarith
  have hE' : |(-E)| < M + D := by rwa [abs_neg]
  have := sign_step hD hM h' hE' (by omega) (by omega)
  omega

theorem sign_chain {n : ℕ} (D M E u : ℕ → ℤ)
    (hD : ∀ k, 0 < D k) (hM : ∀ k, 0 < M k)
    (hstep : ∀ k < n, D k * u (k + 1) = M k * u k + E k)
    (hE : ∀ k < n, |E k| < M k + D k) (hne : ∀ k ≤ n, u k ≠ 0) :
    ∀ k ≤ n, (0 < u 0 ↔ 0 < u k) := by
  intro k
  induction k with
  | zero => intro _; exact Iff.rfl
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    have hs := hstep k (by omega)
    have he := hE k (by omega)
    have hk0 := hne k (by omega)
    have hk1 := hne (k + 1) hk
    have key : 0 < u k ↔ 0 < u (k + 1) := by
      rcases lt_or_gt_of_ne hk0 with hneg | hpos
      · have := sign_step_neg (hD k) (hM k) hs he hneg hk1
        constructor <;> intro h <;> omega
      · exact ⟨fun _ => sign_step (hD k) (hM k) hs he hpos hk1, fun _ => hpos⟩
    exact ih'.trans key

/-- Kehrt die ganze Zeile die Differenz um (`u n = - u 0`), obwohl jede Spalte die
Schranke |E| < M + D erfüllt und alle Differenzen ≠ 0 sind, folgt ein Widerspruch. -/
theorem no_negating_row {n : ℕ} (D M E u : ℕ → ℤ)
    (hD : ∀ k, 0 < D k) (hM : ∀ k, 0 < M k)
    (hstep : ∀ k < n, D k * u (k + 1) = M k * u k + E k)
    (hE : ∀ k < n, |E k| < M k + D k) (hne : ∀ k ≤ n, u k ≠ 0)
    (hend : u n = - u 0) : False := by
  have h := sign_chain D M E u hD hM hstep hE hne n le_rfl
  have h0 := hne 0 (Nat.zero_le _)
  omega

/-- Zahlen der Familie aus dem Ideenpapier: U-Zelle (D = 2^8, M = 3^5, E = 8),
V-Zelle (D = 2^11, M = 3^7, E = 64). -/
example : |(8 : ℤ)| < 3 ^ 5 + 2 ^ 8 := by norm_num
example : |(64 : ℤ)| < 3 ^ 7 + 2 ^ 11 := by norm_num

end Collatz414
