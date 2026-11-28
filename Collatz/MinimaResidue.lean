module

public import Collatz.WordComplexity

set_option linter.style.header false

/-!
# Restklassen globaler Bahnminima (B-06, K4)

Ist s ein Minimum entlang einer H-Bahn, dann gilt:
* `min_first_step`: der erste Vorwärtsschritt ist B, also s ≡ 7 mod 8  (für s ≥ 1);
* `min_first_three`: für s ≥ 4 beginnt das Vorwärtswort mit BBB, also s ≡ 511 mod 512;
* `min_pred`: der Rückwärtsschritt (vom Vorgänger x ≥ s) ist A, also 3 ∣ s.
Zusammen (`global_min_mod24`, `global_min_mod`): s ≡ 15 mod 24, für s ≥ 4 sogar
s ≡ 1023 mod 1536.  `biorbit_min_mod`: dieselbe Aussage für zweiseitige Bahnen ℤ → ℕ
(insbesondere für die Minima positiver Zyklen und der Menge B).
-/

@[expose] public section

namespace Collatz414

theorem min_first_step {c : Bool} {s y : ℕ} (hs : 1 ≤ s) (h : step c s y) (hy : s ≤ y) :
    c = false ∧ s % 8 = 7 := by
  cases c <;> simp only [step, A, B] at h <;> refine ⟨?_, ?_⟩ <;> first | rfl | omega

theorem min_first_three {s y₁ y₂ y₃ : ℕ} {c₁ c₂ c₃ : Bool} (hs : 4 ≤ s)
    (h₁ : step c₁ s y₁) (h₂ : step c₂ y₁ y₂) (h₃ : step c₃ y₂ y₃)
    (hy₁ : s ≤ y₁) (hy₂ : s ≤ y₂) (hy₃ : s ≤ y₃) :
    c₁ = false ∧ c₂ = false ∧ c₃ = false ∧ s % 512 = 511 := by
  cases c₁ <;> cases c₂ <;> cases c₃ <;> simp only [step, A, B] at h₁ h₂ h₃ <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first | rfl | omega

theorem min_pred {c : Bool} {x s : ℕ} (h : step c x s) (hxs : s ≤ x) :
    c = true ∧ s % 3 = 0 := by
  cases c <;> simp only [step, A, B] at h <;> refine ⟨?_, ?_⟩ <;> first | rfl | omega

theorem global_min_mod24 {x s y : ℕ} {c₀ c₁ : Bool} (hs : 1 ≤ s)
    (h₀ : step c₀ x s) (hx : s ≤ x) (h₁ : step c₁ s y) (hy : s ≤ y) : s % 24 = 15 := by
  have h1 := (min_first_step hs h₁ hy).2
  have h2 := (min_pred h₀ hx).2
  omega

theorem global_min_mod {x s y₁ y₂ y₃ : ℕ} {c₀ c₁ c₂ c₃ : Bool} (hs : 4 ≤ s)
    (h₀ : step c₀ x s) (hx : s ≤ x)
    (h₁ : step c₁ s y₁) (h₂ : step c₂ y₁ y₂) (h₃ : step c₃ y₂ y₃)
    (hy₁ : s ≤ y₁) (hy₂ : s ≤ y₂) (hy₃ : s ≤ y₃) : s % 1536 = 1023 := by
  have h1 := (min_first_three hs h₁ h₂ h₃ hy₁ hy₂ hy₃).2.2.2
  have h2 := (min_pred h₀ hx).2
  omega

/-- Zweiseitige positive H-Bahn mit globalem Minimum x 0 ≥ 4: x 0 ≡ 1023 mod 1536. -/
theorem biorbit_min_mod (x : ℤ → ℕ) (hx : ∀ n, H (x n) = some (x (n + 1)))
    (hmin : ∀ n, x 0 ≤ x n) (h4 : 4 ≤ x 0) : x 0 % 1536 = 1023 := by
  have h0 : H (x (-1)) = some (x 0) := by simpa using hx (-1)
  exact global_min_mod h4 (step_kind h0) (hmin (-1))
    (step_kind (hx 0)) (step_kind (hx (0 + 1))) (step_kind (hx (0 + 1 + 1)))
    (hmin _) (hmin _) (hmin _)

/-- Zweiseitige positive H-Bahn mit globalem Minimum x 0 ≥ 1: x 0 ≡ 15 mod 24. -/
theorem biorbit_min_mod24 (x : ℤ → ℕ) (hx : ∀ n, H (x n) = some (x (n + 1)))
    (hmin : ∀ n, x 0 ≤ x n) (h1 : 1 ≤ x 0) : x 0 % 24 = 15 := by
  have h0 : H (x (-1)) = some (x 0) := by simpa using hx (-1)
  exact global_min_mod24 h1 (step_kind h0) (hmin (-1)) (step_kind (hx 0)) (hmin _)

end Collatz414
