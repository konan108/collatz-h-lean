module

public import Collatz.BlockSwap

set_option linter.style.header false

/-!
# Bausteine für den allgemeinen Blocktausch-Satz

1. `trace_growth`: Für jeden Pfad `Trace w x y` mit b = Anzahl der B-Schritte gilt
   8^b · (y+1) ≤ 9^b · (x+1). (A-Schritt: y+1 ≤ x+1; B-Schritt: 8(y+1) = 9(x+1).)
2. `prefix_growth`: Dasselbe mit der B-Zahl eines längeren Wortes w₁ ++ w₂;
   angewandt auf einen Zyklus, der am Minimum u beginnt, liefert das
   M ≤ (u+1)·(9/8)^b für jeden Zustand des Umlaufs (divisionsfrei).
3. `A_block_dvd`, `B_block_dvd`: Der Startwert eines A^i-Blocks ist durch 4^i teilbar,
   der um eins erhöhte Startwert eines B^j-Blocks durch 8^j.
-/

@[expose] public section

namespace Collatz414

theorem trace_growth (w : List Bool) : ∀ {x y : ℕ}, Trace w x y →
    8 ^ (w.count false) * (y + 1) ≤ 9 ^ (w.count false) * (x + 1) := by
  induction w with
  | nil =>
    intro x y h
    simp only [Trace] at h
    subst h
    simp
  | cons s w ih =>
    intro x z h
    obtain ⟨y, hs, hw⟩ := h
    have hrec := ih hw
    cases s with
    | true =>
      have hA : 4 * y = 3 * x := hs
      have hyx : y + 1 ≤ x + 1 := by omega
      have hc : (true :: w).count false = w.count false := by simp
      rw [hc]
      calc 8 ^ w.count false * (z + 1) ≤ 9 ^ w.count false * (y + 1) := hrec
        _ ≤ 9 ^ w.count false * (x + 1) := Nat.mul_le_mul_left _ hyx
    | false =>
      have hB : 8 * (y + 1) = 9 * (x + 1) := hs
      have hc : (false :: w).count false = w.count false + 1 := by simp
      rw [hc]
      calc 8 ^ (w.count false + 1) * (z + 1) = 8 * (8 ^ w.count false * (z + 1)) := by ring
        _ ≤ 8 * (9 ^ w.count false * (y + 1)) := Nat.mul_le_mul_left _ hrec
        _ = 9 ^ w.count false * (8 * (y + 1)) := by ring
        _ = 9 ^ w.count false * (9 * (x + 1)) := by rw [hB]
        _ = 9 ^ (w.count false + 1) * (x + 1) := by ring

/-- Präfixfassung: Die Schranke gilt auch mit der B-Zahl des ganzen Umlaufs. -/
theorem prefix_growth {w₁ : List Bool} (w₂ : List Bool) {u y : ℕ} (h : Trace w₁ u y) :
    8 ^ ((w₁ ++ w₂).count false) * (y + 1) ≤ 9 ^ ((w₁ ++ w₂).count false) * (u + 1) := by
  have hg := trace_growth w₁ h
  have h89 : 8 ^ w₂.count false ≤ 9 ^ w₂.count false :=
    Nat.pow_le_pow_left (by norm_num) _
  rw [List.count_append, pow_add, pow_add]
  calc 8 ^ w₁.count false * 8 ^ w₂.count false * (y + 1)
      = 8 ^ w₂.count false * (8 ^ w₁.count false * (y + 1)) := by ring
    _ ≤ 8 ^ w₂.count false * (9 ^ w₁.count false * (u + 1)) := Nat.mul_le_mul_left _ hg
    _ ≤ 9 ^ w₂.count false * (9 ^ w₁.count false * (u + 1)) := Nat.mul_le_mul_right _ h89
    _ = 9 ^ w₁.count false * 9 ^ w₂.count false * (u + 1) := by ring

/-- Der Startwert eines A^i-Blocks ist durch 4^i teilbar. -/
theorem A_block_dvd {i : ℕ} {R : List Bool} {x z : ℕ}
    (h : Trace (List.replicate i true ++ R) x z) : 4 ^ i ∣ x := by
  obtain ⟨y, hA, -⟩ := trace_append.mp h
  have e := runA ((run_iff_trace true).mpr hA)
  have hcop : Nat.Coprime (4 ^ i) (3 ^ i) := Nat.Coprime.pow i i (by norm_num)
  exact Nat.Coprime.dvd_of_dvd_mul_left hcop ⟨y, e.symm⟩

/-- Der um eins erhöhte Startwert eines B^j-Blocks ist durch 8^j teilbar. -/
theorem B_block_dvd {j : ℕ} {R : List Bool} {x z : ℕ}
    (h : Trace (List.replicate j false ++ R) x z) : 8 ^ j ∣ x + 1 := by
  obtain ⟨y, hB, -⟩ := trace_append.mp h
  have e := runB ((run_iff_trace false).mpr hB)
  have hcop : Nat.Coprime (8 ^ j) (9 ^ j) := Nat.Coprime.pow j j (by norm_num)
  exact Nat.Coprime.dvd_of_dvd_mul_left hcop ⟨y + 1, e.symm⟩

theorem A_block_le {i : ℕ} {R : List Bool} {x z : ℕ} (hx : 0 < x)
    (h : Trace (List.replicate i true ++ R) x z) : 4 ^ i ≤ x :=
  Nat.le_of_dvd hx (A_block_dvd h)

theorem B_block_le {j : ℕ} {R : List Bool} {x z : ℕ}
    (h : Trace (List.replicate j false ++ R) x z) : 8 ^ j ≤ x + 1 :=
  Nat.le_of_dvd (Nat.succ_pos x) (B_block_dvd h)

end Collatz414
