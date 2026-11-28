module

public import Collatz.Telescope
public import Collatz.GapEllison

set_option linter.style.header false

/-!
# Drei Laufpaare

Satz `noThreePairCycle`: Kein positiver H-Zyklus besteht aus genau drei Laufpaaren
A^(i₁) B^(j₁) A^(i₂) B^(j₂) A^(i₃) B^(j₃) (alle Exponenten > 0, beliebige Rotation),
sofern die Lückenschranke `FiveSixthGap 28` gilt:

  3^q < 2^p, p ≥ 28  ⇒  32^p ≤ (2^p − 3^q)^6,   d. h.  2^p − 3^q ≥ 2^(5p/6).

Beweis (A = Σ i, B = Σ j, D = 4^A·8^B − 3^A·9^B):
* `telescope_cycle` mit m = 3: D³·9^B < (9^B·4^A)³, also D⁶ < (9^B·9^B·(4^A)³)².
* `telescope_a_lt_b`: A < B, daher 4^A·(9^B)⁴ ≤ (4·9⁴)^B ≤ (8⁵)^B = (8^B)⁵.
* Zusammen D⁶ < (4^A·8^B)⁵ = 32^p ≤ D⁶ für p ≥ 28.
* p ≤ 27: endliche Prüfung `threeSmall` (decide +kernel).

`ellison_fiveSixth`: EllisonBound ⇒ FiveSixthGap 28 (wegen log 2 > 3/5).
Korollar `noThreePairCycle_ellison`.
-/

@[expose] public section

namespace Collatz414

/-- Lückenschranke 2^p − 3^q ≥ 2^(5p/6) für p ≥ p₀. -/
def FiveSixthGap (p₀ : ℕ) : Prop :=
  ∀ p q : ℕ, p₀ ≤ p → 3 ^ q < 2 ^ p → 32 ^ p ≤ (2 ^ p - 3 ^ q) ^ 6

/-- Positiver Zyklus aus Laufpaaren: 3^A·9^B < 4^A·8^B. -/
theorem pairs_gap {ps : List (ℕ × ℕ)} {x : ℕ} (hne : ps ≠ [])
    (hpos : ∀ p ∈ ps, 0 < p.1 ∧ 0 < p.2) (h : Trace (pairsW ps) x x) :
    3 ^ sumA ps * 9 ^ sumB ps < 4 ^ sumA ps * 8 ^ sumB ps := by
  have hB : false ∈ pairsW ps := by
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil ps hne
    obtain ⟨s, t, hst⟩ := List.append_of_mem hp
    rw [hst, pairsW_append]
    obtain ⟨i, j⟩ := p
    have hj : 0 < j := (hpos (i, j) hp).2
    simp [pairsW, pairW, Nat.pos_iff_ne_zero.mp hj]
  have hlt := (closed_gap_pos h hB).1
  have e2 : (2:ℕ) ^ pExp (pairsW ps) = 4 ^ sumA ps * 8 ^ sumB ps := by
    rw [pExp_pairsW, pow_add, pow_mul, pow_mul]
    norm_num
  have e3 : (3:ℕ) ^ qExp (pairsW ps) = 3 ^ sumA ps * 9 ^ sumB ps := by
    rw [qExp_pairsW, pow_add, pow_mul]
    norm_num
  rw [e2, e3] at hlt
  exact hlt

/-- Endlicher Bereich p ≤ 27 für drei Laufpaare (A ≥ 3, A < B). -/
theorem threeSmall : ∀ A B : Fin 28, 3 ≤ A.val → A.val < B.val → 2 * A.val + 3 * B.val ≤ 27 →
    3 ^ A.val * 9 ^ B.val < 4 ^ A.val * 8 ^ B.val →
    ¬ ((4 ^ A.val * 8 ^ B.val - 3 ^ A.val * 9 ^ B.val) ^ 3 * 9 ^ B.val <
      (9 ^ B.val * 4 ^ A.val) ^ 3) := by
  decide +kernel

/-- Aus A < B: 4^A·(9^B)⁴ ≤ (8^B)⁵. -/
theorem three_side {A B : ℕ} (hab : A < B) : 4 ^ A * (9 ^ B) ^ 4 ≤ (8 ^ B) ^ 5 := by
  have h1 : (4:ℕ) ^ A ≤ 4 ^ B := Nat.pow_le_pow_right (by norm_num) hab.le
  have e9 : ((9:ℕ) ^ B) ^ 4 = (9 ^ 4) ^ B := by rw [← pow_mul, ← pow_mul, mul_comm]
  have e8 : ((8:ℕ) ^ B) ^ 5 = (8 ^ 5) ^ B := by rw [← pow_mul, ← pow_mul, mul_comm]
  calc 4 ^ A * (9 ^ B) ^ 4 ≤ 4 ^ B * (9 ^ B) ^ 4 := Nat.mul_le_mul_right _ h1
    _ = (4 * 9 ^ 4) ^ B := by rw [e9, mul_pow]
    _ ≤ (8 ^ 5) ^ B := Nat.pow_le_pow_left (by norm_num) B
    _ = (8 ^ B) ^ 5 := e8.symm

/-- Kein positiver Zyklus aus genau drei Laufpaaren unter `FiveSixthGap 28`. -/
theorem noThreePairCycle (hG : FiveSixthGap 28) {ps : List (ℕ × ℕ)} {x : ℕ}
    (hlen : ps.length = 3) (hpos : ∀ p ∈ ps, 0 < p.1 ∧ 0 < p.2)
    (h : Trace (pairsW ps) x x) : False := by
  have hne : ps ≠ [] := by
    intro he
    rw [he] at hlen
    simp at hlen
  have hc := telescope_cycle hne hpos h
  rw [hlen] at hc
  have hab := telescope_a_lt_b hne hpos h
  have hlt := pairs_gap hne hpos h
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hlen
  have ha := (hpos a (by simp)).1
  have hb := (hpos b (by simp)).1
  have hc' := (hpos c (by simp)).1
  have hA3 : 3 ≤ sumA [a, b, c] := by
    simp only [sumA, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  by_cases hp : 2 * sumA [a, b, c] + 3 * sumB [a, b, c] ≤ 27
  · exact threeSmall ⟨sumA [a, b, c], by omega⟩ ⟨sumB [a, b, c], by omega⟩
      hA3 hab hp hlt hc
  · rw [not_le] at hp
    have e2 : (2:ℕ) ^ (2 * sumA [a, b, c] + 3 * sumB [a, b, c]) =
        4 ^ sumA [a, b, c] * 8 ^ sumB [a, b, c] := by
      rw [pow_add, pow_mul, pow_mul]
      norm_num
    have e3 : (3:ℕ) ^ (sumA [a, b, c] + 2 * sumB [a, b, c]) =
        3 ^ sumA [a, b, c] * 9 ^ sumB [a, b, c] := by
      rw [pow_add, pow_mul]
      norm_num
    have hX : 3 ^ (sumA [a, b, c] + 2 * sumB [a, b, c]) <
        2 ^ (2 * sumA [a, b, c] + 3 * sumB [a, b, c]) := by
      rw [e2, e3]
      exact hlt
    have hG' := hG _ _ (by omega) hX
    have e32 : ∀ n : ℕ, (32:ℕ) ^ n = (2 ^ n) ^ 5 := fun n => by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [e32, e2, e3] at hG'
    -- D³ < 9^B·9^B·(4^A)³
    have h3 : (4 ^ sumA [a, b, c] * 8 ^ sumB [a, b, c] -
        3 ^ sumA [a, b, c] * 9 ^ sumB [a, b, c]) ^ 3 <
        9 ^ sumB [a, b, c] * 9 ^ sumB [a, b, c] *
          (4 ^ sumA [a, b, c] * 4 ^ sumA [a, b, c] * 4 ^ sumA [a, b, c]) := by
      have hc2 : 9 ^ sumB [a, b, c] * (4 ^ sumA [a, b, c] * 8 ^ sumB [a, b, c] -
          3 ^ sumA [a, b, c] * 9 ^ sumB [a, b, c]) ^ 3 <
          9 ^ sumB [a, b, c] * (9 ^ sumB [a, b, c] * 9 ^ sumB [a, b, c] *
            (4 ^ sumA [a, b, c] * 4 ^ sumA [a, b, c] * 4 ^ sumA [a, b, c])) := by
        calc 9 ^ sumB [a, b, c] * (4 ^ sumA [a, b, c] * 8 ^ sumB [a, b, c] -
              3 ^ sumA [a, b, c] * 9 ^ sumB [a, b, c]) ^ 3
            = (4 ^ sumA [a, b, c] * 8 ^ sumB [a, b, c] -
              3 ^ sumA [a, b, c] * 9 ^ sumB [a, b, c]) ^ 3 * 9 ^ sumB [a, b, c] := by ring
          _ < (9 ^ sumB [a, b, c] * 4 ^ sumA [a, b, c]) ^ 3 := hc
          _ = 9 ^ sumB [a, b, c] * (9 ^ sumB [a, b, c] * 9 ^ sumB [a, b, c] *
              (4 ^ sumA [a, b, c] * 4 ^ sumA [a, b, c] * 4 ^ sumA [a, b, c])) := by ring
      exact lt_of_mul_lt_mul_left hc2 (Nat.zero_le _)
    have h6 := Nat.pow_lt_pow_left h3 (show 2 ≠ 0 by norm_num)
    have hs := three_side hab
    have hfin : (4 ^ sumA [a, b, c] * 8 ^ sumB [a, b, c] -
        3 ^ sumA [a, b, c] * 9 ^ sumB [a, b, c]) ^ 6 <
        (4 ^ sumA [a, b, c] * 8 ^ sumB [a, b, c]) ^ 5 :=
      calc (4 ^ sumA [a, b, c] * 8 ^ sumB [a, b, c] -
            3 ^ sumA [a, b, c] * 9 ^ sumB [a, b, c]) ^ 6
          = ((4 ^ sumA [a, b, c] * 8 ^ sumB [a, b, c] -
            3 ^ sumA [a, b, c] * 9 ^ sumB [a, b, c]) ^ 3) ^ 2 := by ring
        _ < (9 ^ sumB [a, b, c] * 9 ^ sumB [a, b, c] *
            (4 ^ sumA [a, b, c] * 4 ^ sumA [a, b, c] * 4 ^ sumA [a, b, c])) ^ 2 := h6
        _ = (4 ^ sumA [a, b, c]) ^ 5 * (4 ^ sumA [a, b, c] * (9 ^ sumB [a, b, c]) ^ 4) := by
            ring
        _ ≤ (4 ^ sumA [a, b, c]) ^ 5 * (8 ^ sumB [a, b, c]) ^ 5 := Nat.mul_le_mul_left _ hs
        _ = (4 ^ sumA [a, b, c] * 8 ^ sumB [a, b, c]) ^ 5 := by ring
    exact absurd hG' (not_le.mpr hfin)

/-- Rotationsfassung: jeder Startpunkt im Zyklus. -/
theorem noThreePairCycle_rot (hG : FiveSixthGap 28) {ps : List (ℕ × ℕ)} {y : ℕ}
    {u v : List Bool} (hlen : ps.length = 3) (hpos : ∀ p ∈ ps, 0 < p.1 ∧ 0 < p.2)
    (hw : u ++ v = pairsW ps) (h : Trace (v ++ u) y y) : False := by
  obtain ⟨x, hx⟩ := trace_rotate h
  rw [hw] at hx
  exact noThreePairCycle hG hlen hpos hx

/-! ### Herkunft der Lückenschranke: Ellison -/

theorem exp_three_fifths_le (p : ℕ) : Real.exp (3 / 5 * (p:ℝ)) ≤ 2 ^ p := by
  have hl : (3:ℝ) / 5 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hp0 : (0:ℝ) ≤ p := Nat.cast_nonneg p
  calc Real.exp (3 / 5 * (p:ℝ)) ≤ Real.exp ((p:ℝ) * Real.log 2) :=
        Real.exp_le_exp.mpr (by nlinarith)
    _ = 2 ^ p := by rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]

theorem ellison_fiveSixth (hE : EllisonBound) : FiveSixthGap 28 := by
  intro p q hp hq
  rcases Nat.eq_zero_or_pos q with hq0 | hq1
  · -- q = 0
    subst hq0
    simp only [pow_zero]
    have h1 : 2 ^ (p - 1) ≤ 2 ^ p - 1 := by
      have e : 2 ^ p = 2 * 2 ^ (p - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      have : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
      omega
    calc 32 ^ p = 2 ^ (5 * p) := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ (6 * (p - 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (2 ^ (p - 1)) ^ 6 := by rw [← pow_mul, mul_comm]
      _ ≤ (2 ^ p - 1) ^ 6 := Nat.pow_le_pow_left h1 6
  · -- q ≥ 1
    have hE' := hE p q hp hq1
    have hpos : (0:ℝ) < (2:ℝ) ^ p - 3 ^ q := by
      have : ((3 ^ q : ℕ) : ℝ) < ((2 ^ p : ℕ) : ℝ) := by exact_mod_cast hq
      push_cast at this
      linarith
    rw [abs_of_pos hpos] at hE'
    have hE0 : 0 ≤ (2:ℝ) ^ p * Real.exp (-(p:ℝ) / 10) := by positivity
    have h6 : ((2:ℝ) ^ p * Real.exp (-(p:ℝ) / 10)) ^ 6 ≤ ((2:ℝ) ^ p - 3 ^ q) ^ 6 :=
      pow_le_pow_left₀ hE0 hE'.le 6
    have hexp : Real.exp (-(p:ℝ) / 10) ^ 6 = Real.exp (-(3 / 5) * (p:ℝ)) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    have key := exp_three_fifths_le p
    have hinv : Real.exp (-(3 / 5) * (p:ℝ)) * Real.exp (3 / 5 * (p:ℝ)) = 1 := by
      have e0 : -(3 / 5) * (p:ℝ) + 3 / 5 * (p:ℝ) = 0 := by ring
      rw [← Real.exp_add, e0, Real.exp_zero]
    have hreal : (32:ℝ) ^ p ≤ ((2:ℝ) ^ p - 3 ^ q) ^ 6 :=
      calc (32:ℝ) ^ p = ((2:ℝ) ^ p) ^ 5 * 1 := by
            rw [mul_one, ← pow_mul, mul_comm, pow_mul]
            norm_num
        _ = ((2:ℝ) ^ p) ^ 5 * (Real.exp (3 / 5 * (p:ℝ)) * Real.exp (-(3 / 5) * (p:ℝ))) := by
            rw [mul_comm (Real.exp _), hinv]
        _ ≤ ((2:ℝ) ^ p) ^ 5 * ((2:ℝ) ^ p * Real.exp (-(3 / 5) * (p:ℝ))) := by gcongr
        _ = ((2:ℝ) ^ p * Real.exp (-(p:ℝ) / 10)) ^ 6 := by rw [mul_pow, hexp]; ring
        _ ≤ ((2:ℝ) ^ p - 3 ^ q) ^ 6 := h6
    have hcast : ((32 ^ p : ℕ) : ℝ) ≤ (((2 ^ p - 3 ^ q) ^ 6 : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hq.le]
      exact hreal
    exact_mod_cast hcast

/-- Unter Ellisons Abschätzung: kein positiver H-Zyklus aus drei Laufpaaren. -/
theorem noThreePairCycle_ellison (hE : EllisonBound) {ps : List (ℕ × ℕ)} {y : ℕ}
    {u v : List Bool} (hlen : ps.length = 3) (hpos : ∀ p ∈ ps, 0 < p.1 ∧ 0 < p.2)
    (hw : u ++ v = pairsW ps) (h : Trace (v ++ u) y y) : False :=
  noThreePairCycle_rot (ellison_fiveSixth hE) hlen hpos hw h

end Collatz414
