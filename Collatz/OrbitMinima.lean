module

public import Collatz.EntropyCount

set_option linter.style.header false

/-!
# Entropie-Schranke für Minima unendlicher H-Bahnen (R1, Korollar K1 dyadisch)

`entropy_count_orbits`: Für X ≥ 1 und 8X < 2^(N+1) gibt es höchstens 8·(5/4)^N Zahlen
s ∈ (X/2, X], deren H-Bahn unendlich ist und nie unter s fällt
(etwa Minima positiver Zyklen oder globale Minima der Menge B).
Ebenso `survivor_count_orbits`: höchstens (4/3)^N Zahlen s ≤ X mit unendlicher H-Bahn.

Das Stopppräfix wird mit `Nat.find` aus dem Vorwärtswort `fwdWord` gewonnen.
-/

@[expose] public section

namespace Collatz414

/-- Das Schrittwort der Länge L ab Position i, rekursiv definiert. -/
def fwdWord (x : ℕ → ℕ) : ℕ → ℕ → List Bool
  | _, 0 => []
  | i, L + 1 => kind (x i) :: fwdWord x (i + 1) L

theorem fwd_length (x : ℕ → ℕ) : ∀ L i, (fwdWord x i L).length = L
  | 0, _ => rfl
  | L + 1, i => by
    change (kind (x i) :: fwdWord x (i + 1) L).length = L + 1
    rw [List.length_cons, fwd_length x L (i + 1)]

theorem fwd_trace (x : ℕ → ℕ) (hx : ∀ n, H (x n) = some (x (n + 1))) :
    ∀ L i, Trace (fwdWord x i L) (x i) (x (i + L))
  | 0, i => by simp [fwdWord, Trace]
  | L + 1, i => by
    change ∃ y, step (kind (x i)) (x i) y ∧ Trace (fwdWord x (i + 1) L) y (x (i + (L + 1)))
    refine ⟨x (i + 1), step_kind (hx i), ?_⟩
    have h := fwd_trace x hx L (i + 1)
    rwa [show i + 1 + L = i + (L + 1) by omega] at h

theorem step_unique {c : Bool} {x y y' : ℕ} (h : step c x y) (h' : step c x y') : y = y' := by
  cases c
  · exact B_unique h h'
  · exact A_unique h h'

/-- Jedes Präfix des Vorwärtsworts endet im zugehörigen Bahnpunkt. -/
theorem fwd_prefix_state (x : ℕ → ℕ) (hx : ∀ n, H (x n) = some (x (n + 1))) :
    ∀ (w₁ w₂ : List Bool) (i L z : ℕ), w₁ ++ w₂ = fwdWord x i L →
      Trace w₁ (x i) z → z = x (i + w₁.length)
  | [], _, i, _, z, _, ht => by
    simp only [Trace] at ht
    simp [ht]
  | c :: w₁, w₂, i, L, z, heq, ht => by
    cases L with
    | zero => simp [fwdWord] at heq
    | succ L =>
      have heq' : c :: (w₁ ++ w₂) = kind (x i) :: fwdWord x (i + 1) L := heq
      obtain ⟨hc, hrest⟩ := List.cons.inj heq'
      obtain ⟨y, hst, hw⟩ := ht
      rw [hc] at hst
      have hy := step_unique hst (step_kind (hx i))
      subst hy
      have hz := fwd_prefix_state x hx w₁ w₂ (i + 1) L z hrest hw
      rw [hz, List.length_cons]
      congr 1
      omega

theorem pExp_fwd_succ (x : ℕ → ℕ) :
    ∀ L i, pExp (fwdWord x i (L + 1)) ≤ pExp (fwdWord x i L) + 3
  | 0, i => by
    change pExp [kind (x i)] ≤ pExp [] + 3
    cases kind (x i) <;> simp [pExp]
  | L + 1, i => by
    have ih := pExp_fwd_succ x L (i + 1)
    change pExp (kind (x i) :: fwdWord x (i + 1) (L + 1))
      ≤ pExp (kind (x i) :: fwdWord x (i + 1) L) + 3
    cases kind (x i) <;> simp only [pExp] <;> omega

theorem lt_two_pow' (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    omega

/-- Existenz eines Stopppräfixes: X < 2^p ≤ 8X. -/
theorem exists_stop (x : ℕ → ℕ) (X : ℕ) (hX : 1 ≤ X) :
    ∃ L, X < 2 ^ pExp (fwdWord x 0 L) ∧ 2 ^ pExp (fwdWord x 0 L) ≤ 8 * X := by
  classical
  have hex : ∃ L, X < 2 ^ pExp (fwdWord x 0 L) := by
    refine ⟨X, ?_⟩
    have h1 := pExp_ge (fwdWord x 0 X)
    have h2 := fwd_length x X 0
    have h3 : 2 ^ X ≤ 2 ^ pExp (fwdWord x 0 X) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 := lt_two_pow' X
    omega
  obtain ⟨L, hL, hmin⟩ : ∃ L, X < 2 ^ pExp (fwdWord x 0 L) ∧
      ∀ m < L, ¬ X < 2 ^ pExp (fwdWord x 0 m) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  refine ⟨L, hL, ?_⟩
  cases L with
  | zero =>
    simp [fwdWord, pExp] at hL
    omega
  | succ M =>
    have hM := hmin M (by omega)
    have hstep := pExp_fwd_succ x M 0
    have h1 : 2 ^ pExp (fwdWord x 0 (M + 1)) ≤ 2 ^ (pExp (fwdWord x 0 M) + 3) :=
      Nat.pow_le_pow_right (by norm_num) hstep
    have h2 : (2:ℕ) ^ (pExp (fwdWord x 0 M) + 3) = 2 ^ pExp (fwdWord x 0 M) * 8 := by
      rw [pow_add]
      norm_num
    omega

theorem entropy_count_orbits (X N : ℕ) (hX : 1 ≤ X) (hN : 8 * X < 2 ^ (N + 1))
    (S : Finset ℕ)
    (hS : ∀ s ∈ S, s ≤ X ∧ X < 2 * s ∧ ∃ x : ℕ → ℕ, x 0 = s ∧
      (∀ n, H (x n) = some (x (n + 1))) ∧ ∀ n, s ≤ x n) :
    (S.card : ℚ) ≤ 8 * (5/4) ^ N := by
  apply entropy_count X N hN S
  intro s hs
  obtain ⟨hsX, h2s, x, hx0, hx, hmin⟩ := hS s hs
  refine ⟨hsX, h2s, ?_⟩
  obtain ⟨L, hL1, hL2⟩ := exists_stop x X hX
  refine ⟨fwdWord x 0 L, x (0 + L), ?_, hL1, hL2, ?_⟩
  · rw [← hx0]
    exact fwd_trace x hx L 0
  · intro w₁ w₂ z heq ht
    rw [← hx0] at ht
    rw [fwd_prefix_state x hx w₁ w₂ 0 L z heq ht]
    exact hmin _

theorem survivor_count_orbits (X N : ℕ) (hX : 1 ≤ X) (hN : 8 * X < 2 ^ (N + 1))
    (S : Finset ℕ)
    (hS : ∀ s ∈ S, s ≤ X ∧ ∃ x : ℕ → ℕ, x 0 = s ∧ ∀ n, H (x n) = some (x (n + 1))) :
    (S.card : ℚ) ≤ (4/3) ^ N := by
  apply survivor_count X N hN S
  intro s hs
  obtain ⟨hsX, x, hx0, hx⟩ := hS s hs
  refine ⟨hsX, ?_⟩
  obtain ⟨L, hL1, hL2⟩ := exists_stop x X hX
  refine ⟨fwdWord x 0 L, x (0 + L), ?_, hL1, hL2⟩
  rw [← hx0]
  exact fwd_trace x hx L 0

end Collatz414
