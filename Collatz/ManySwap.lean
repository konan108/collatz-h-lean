module

public import Collatz.TwoSwap

set_option linter.style.header false

/-!
# Nichtauslöschung für beliebig viele geänderte Kopien

Für ein Wort U und eine Blockliste V₀, …, V_{k−1} mit pExp Vᵢ = pExp U und
qExp Vᵢ = qExp U gilt, sobald mindestens ein Vᵢ ≠ U ist:
N(V₀ ++ ⋯ ++ V_{k−1}) ≠ N(U^k).

Beweisweg (Summenargument): Mit M = 3^q(U), D = 2^p(U), δᵢ = N(Vᵢ) − N(U) gilt
Δ(V :: rest) = M^|rest|·δ_V + D·Δ(rest). Induktion über die Liste liefert
Δ = M^m·R mit M ∤ R und m < k; m gehört zur letzten tatsächlich geänderten Kopie.
Der Rest R ist modulo M gleich D^j·δ_j und wegen `not_M_dvd` und ggT(M, D) = 1 nicht durch
M teilbar, insbesondere R ≠ 0.

Erlaubt sind benachbarte Änderungen, wiederholte Varianten und beide Vorzeichen.
Ohne EllisonBound und RhinBound.
-/

@[expose] public section

namespace Collatz414

theorem flat_exps (U : List Bool) : ∀ Vs : List (List Bool),
    (∀ V ∈ Vs, pExp V = pExp U ∧ qExp V = qExp U) →
      pExp Vs.flatten = pExp U * Vs.length ∧ qExp Vs.flatten = qExp U * Vs.length
  | [], _ => by simp [pExp, qExp]
  | V :: rest, h => by
    have hV := h V (by simp)
    have ih := flat_exps U rest (fun W hW => h W (by simp [hW]))
    simp only [List.flatten_cons, List.length_cons, pExp_append, qExp_append, hV.1, hV.2,
      ih.1, ih.2]
    constructor <;> ring

theorem flat_eq_wpow (U : List Bool) : ∀ Vs : List (List Bool), (∀ V ∈ Vs, V = U) →
    Vs.flatten = wpow U Vs.length
  | [], _ => by simp [wpow_zero]
  | V :: rest, h => by
    rw [List.flatten_cons, List.length_cons, wpow_succ, h V (by simp),
      flat_eq_wpow U rest (fun W hW => h W (by simp [hW]))]

/-- Bewertungsform: Δ = M^m·R mit M ∤ R und m < k. -/
theorem blocks_val (U : List Bool) (Vs : List (List Bool)) :
    (∀ V ∈ Vs, pExp V = pExp U ∧ qExp V = qExp U) → (∃ V ∈ Vs, V ≠ U) →
      ∃ m : ℕ, ∃ R : ℤ, (Nw Vs.flatten : ℤ) - Nw (wpow U Vs.length) =
        ((3 : ℤ) ^ qExp U) ^ m * R ∧ ¬ (3 : ℤ) ^ qExp U ∣ R ∧ m < Vs.length := by
  have hMD : IsCoprime ((3 : ℤ) ^ qExp U) ((2 : ℤ) ^ pExp U) :=
    (show IsCoprime (3 : ℤ) 2 from ⟨1, -1, by norm_num⟩).pow_left.pow_right
  induction Vs with
  | nil =>
    intro _ hch
    obtain ⟨V, hV, _⟩ := hch
    simp at hV
  | cons V rest ih =>
    intro hexp hch
    have hV := hexp V (by simp)
    have hrest : ∀ W ∈ rest, pExp W = pExp U ∧ qExp W = qExp U :=
      fun W hW => hexp W (by simp [hW])
    have hrec : (Nw (V :: rest).flatten : ℤ) - Nw (wpow U (V :: rest).length) =
        ((3 : ℤ) ^ qExp U) ^ rest.length * ((Nw V : ℤ) - Nw U) +
          (2 : ℤ) ^ pExp U * ((Nw rest.flatten : ℤ) - Nw (wpow U rest.length)) := by
      rw [List.flatten_cons, List.length_cons, wpow_succ, numerator_append V rest.flatten,
        numerator_append U (wpow U rest.length), (flat_exps U rest hrest).2, qExp_wpow, hV.1]
      push_cast
      rw [pow_mul]
      ring
    by_cases hr : ∃ W ∈ rest, W ≠ U
    · obtain ⟨m, R, hR, hMR, hm⟩ := ih hrest hr
      refine ⟨m, ((3 : ℤ) ^ qExp U) ^ (rest.length - m) * ((Nw V : ℤ) - Nw U) +
        (2 : ℤ) ^ pExp U * R, ?_, ?_, ?_⟩
      · rw [hrec, hR]
        have e : ((3 : ℤ) ^ qExp U) ^ rest.length =
            ((3 : ℤ) ^ qExp U) ^ m * ((3 : ℤ) ^ qExp U) ^ (rest.length - m) := by
          rw [← pow_add]
          congr 1
          omega
        rw [e]
        ring
      · intro h
        have h1 : (3 : ℤ) ^ qExp U ∣
            ((3 : ℤ) ^ qExp U) ^ (rest.length - m) * ((Nw V : ℤ) - Nw U) :=
          Dvd.dvd.mul_right (dvd_pow_self _ (by omega)) _
        exact hMR (hMD.dvd_of_dvd_mul_left ((dvd_add_right h1).mp h))
      · simp only [List.length_cons]
        omega
    · have hrest_eq : ∀ W ∈ rest, W = U := by
        intro W hW
        by_contra hne
        exact hr ⟨W, hW, hne⟩
      have hVne : V ≠ U := by
        obtain ⟨W, hW, hWne⟩ := hch
        rcases List.mem_cons.mp hW with rfl | hWr
        · exact hWne
        · exact absurd (hrest_eq W hWr) hWne
      refine ⟨rest.length, (Nw V : ℤ) - Nw U, ?_, not_M_dvd U V hVne hV.1 hV.2, by simp⟩
      rw [hrec, flat_eq_wpow U rest hrest_eq, sub_self]
      ring

/-- K1: Mindestens eine tatsächlich geänderte Kopie ⇒ die Zähler unterscheiden sich. -/
theorem blocks_Nw_ne (U : List Bool) (Vs : List (List Bool))
    (hexp : ∀ V ∈ Vs, pExp V = pExp U ∧ qExp V = qExp U) (hch : ∃ V ∈ Vs, V ≠ U) :
    Nw Vs.flatten ≠ Nw (wpow U Vs.length) := by
  intro heq
  obtain ⟨m, R, hR, hMR, _⟩ := blocks_val U Vs hexp hch
  rw [heq, sub_self] at hR
  have hR0 : R = 0 := by
    rcases mul_eq_zero.mp hR.symm with h | h
    · exact absurd h (pow_ne_zero _ (pow_ne_zero _ (by norm_num)))
    · exact h
  apply hMR
  rw [hR0]
  exact dvd_zero _

end Collatz414
