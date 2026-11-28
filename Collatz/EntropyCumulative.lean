module

public import Collatz.Termination
public import Collatz.OrbitMinima

set_option linter.style.header false

/-!
# Kumulative Entropieschranke (LEAN-V2-02 / ENTROPY-12)

`forward_min_count_cumulative`: Für jedes K hat jede endliche Menge positiver
Vorwärts-Bahnminima s ≤ 2^K höchstens 32·(5/4)^(K+4) Elemente.
Mit X = 2^K: höchstens 32·(5/4)^4·X^log₂(5/4) ≈ 78,2·X^0,3219.

Beweis: Induktion über K. Die Zahlen in (2^K, 2^(K+1)] zählt `entropy_count_orbits`
mit X = 2^(K+1) und N = K + 4 (8·2^(K+1) = 2^(K+4) < 2^(K+5)); 32·r^(K+4) + 8·r^(K+4)
= 32·r^(K+5) mit r = 5/4.
-/

@[expose] public section

namespace Collatz414

theorem forward_min_count_cumulative : ∀ (K : ℕ) (S : Finset ℕ),
    (∀ s ∈ S, 1 ≤ s ∧ s ≤ 2 ^ K ∧ ForwardMin s) →
    (S.card : ℚ) ≤ 32 * (5/4) ^ (K + 4) := by
  intro K
  induction K with
  | zero =>
    intro S hS
    have hle : S.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      obtain ⟨ha1, ha2, -⟩ := hS a ha
      obtain ⟨hb1, hb2, -⟩ := hS b hb
      simp only [pow_zero] at ha2 hb2
      omega
    have hq : (S.card : ℚ) ≤ 1 := by exact_mod_cast hle
    have h32 : (1:ℚ) ≤ 32 * (5/4) ^ (0 + 4) := by norm_num
    linarith
  | succ K ih =>
    intro S hS
    have h1 := ih (S.filter (fun s => s ≤ 2 ^ K)) (by
      intro s hs
      obtain ⟨hsS, hle⟩ := Finset.mem_filter.mp hs
      obtain ⟨h1s, -, hm⟩ := hS s hsS
      exact ⟨h1s, hle, hm⟩)
    have hpow : (2:ℕ) ^ (K + 1) = 2 * 2 ^ K := by rw [pow_succ]; ring
    have hN : 8 * 2 ^ (K + 1) < 2 ^ (K + 4 + 1) := by
      have e : (2:ℕ) ^ (K + 4 + 1) = 2 ^ (K + 1) * 16 := by
        rw [show K + 4 + 1 = (K + 1) + 4 by omega, pow_add]
        norm_num
      have hp : 0 < 2 ^ (K + 1) := by positivity
      omega
    have h2 := entropy_count_orbits (2 ^ (K + 1)) (K + 4) (Nat.succ_le_of_lt (by positivity))
      hN (S.filter (fun s => ¬ s ≤ 2 ^ K)) (by
        intro s hs
        obtain ⟨hsS, hgt⟩ := Finset.mem_filter.mp hs
        obtain ⟨-, hle, hm⟩ := hS s hsS
        exact ⟨hle, by omega, hm⟩)
    have hsplit : (∑ s ∈ S.filter (fun s => s ≤ 2 ^ K), (1:ℚ))
        + (∑ s ∈ S.filter (fun s => ¬ s ≤ 2 ^ K), (1:ℚ)) = ∑ s ∈ S, (1:ℚ) :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsplit
    have hcq : (S.card : ℚ) = ((S.filter (fun s => s ≤ 2 ^ K)).card : ℚ)
        + ((S.filter (fun s => ¬ s ≤ 2 ^ K)).card : ℚ) := hsplit.symm
    have he : (32:ℚ) * (5/4) ^ (K + 1 + 4) = 32 * (5/4) ^ (K + 4) + 8 * (5/4) ^ (K + 4) := by
      ring
    rw [he, hcq]
    linarith

/-- Nachtrag zu `biorbit_min_mod`: Die Voraussetzung s ≥ 4 ist überflüssig, denn aus
s ≡ 15 mod 24 folgt schon s ≥ 15. Für jedes positive globale zweiseitige Bahnminimum
gilt also s ≡ 1023 mod 1536. -/
theorem biorbit_min_mod_pos (x : ℤ → ℕ) (hx : ∀ n, H (x n) = some (x (n + 1)))
    (hmin : ∀ n, x 0 ≤ x n) (h1 : 1 ≤ x 0) : x 0 % 1536 = 1023 := by
  have h24 := biorbit_min_mod24 x hx hmin h1
  exact biorbit_min_mod x hx hmin (by omega)

end Collatz414
