module

public import Collatz.ThreePair

set_option linter.style.header false

/-!
# Vier Laufpaare

Satz `noFourPairCycle`: Kein positiver H-Zyklus besteht aus genau vier Laufpaaren
(alle Exponenten > 0, beliebige Rotation), sofern `Gap1720 28` gilt:

  3^q < 2^p, p ≥ 28  ⇒  2^(17p) ≤ (2^p − 3^q)^20,   d. h.  2^p − 3^q ≥ 2^(0,85·p).

Beweis (A = Σ i ≥ 4, B = Σ j ≥ 4, A < B, P = 4^A·8^B, Q = 3^A·9^B, D = P − Q):
`telescope_cycle` mit m = 4 gibt D⁴·9^B < (9^B·4^A)⁴. Drei Fälle:
1. 2A < B (dann p ≥ 35): D²⁰ < (3^B)³⁰·(2^A)⁴⁰ ≤ (2^A)³⁴·(2^B)⁵¹ = 2^(17p),
   mit dem festen Potenzvergleich 3³⁰ ≤ 2⁴⁸ und (2^A)² ≤ 2^B.
2. B ≤ 2A, A ≥ 14: 2Q ≤ P (wegen 2·243^A ≤ 256^A), also 2D ≥ P; dann
   (8^B)⁴ < 16·(9^B)³, unmöglich für B ≥ 2.
3. B ≤ 2A, A ≤ 13: endliche Prüfung `fourSmall` (decide +kernel).

`ellison_gap1720`: EllisonBound ⇒ Gap1720 28 (wegen log 2 > 2/3).
Korollar `noFourPairCycle_ellison`.
-/

@[expose] public section

namespace Collatz414

/-- Lückenschranke 2^p − 3^q ≥ 2^(17p/20) für p ≥ p₀. -/
def Gap1720 (p₀ : ℕ) : Prop :=
  ∀ p q : ℕ, p₀ ≤ p → 3 ^ q < 2 ^ p → 2 ^ (17 * p) ≤ (2 ^ p - 3 ^ q) ^ 20

/-- Endliche Prüfung: B ≤ 2A, 4 ≤ A ≤ 13. -/
theorem fourSmall : ∀ A B : Fin 27, 4 ≤ A.val → A.val ≤ 13 → A.val < B.val →
    B.val ≤ 2 * A.val → 3 ^ A.val * 9 ^ B.val < 4 ^ A.val * 8 ^ B.val →
    ¬ ((4 ^ A.val * 8 ^ B.val - 3 ^ A.val * 9 ^ B.val) ^ 4 * 9 ^ B.val <
      (9 ^ B.val * 4 ^ A.val) ^ 4) := by
  decide +kernel

theorem pow_base_sq (x n : ℕ) : (x ^ 2) ^ n = (x ^ n) ^ 2 := by
  rw [← pow_mul, ← pow_mul, mul_comm]

/-- Fall 2: aus B ≤ 2A und A ≥ 14 folgt 2·3^A·9^B ≤ 4^A·8^B. -/
theorem four_case2_gap {A B : ℕ} (hBA : B ≤ 2 * A) (hA : 14 ≤ A) :
    2 * (3 ^ A * 9 ^ B) ≤ 4 ^ A * 8 ^ B := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hBA
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hA
  have h89 : (8:ℕ) ^ k ≤ 9 ^ k := Nat.pow_le_pow_left (by norm_num) k
  -- 9^B·8^(2A) ≤ 9^(2A)·8^B
  have s1 : 9 ^ B * 8 ^ (2 * (14 + c)) ≤ 9 ^ (2 * (14 + c)) * 8 ^ B := by
    rw [hk, pow_add, pow_add]
    calc 9 ^ B * (8 ^ B * 8 ^ k) = 9 ^ B * 8 ^ B * 8 ^ k := by ring
      _ ≤ 9 ^ B * 8 ^ B * 9 ^ k := Nat.mul_le_mul_left _ h89
      _ = 9 ^ B * 9 ^ k * 8 ^ B := by ring
  -- 2·243^A ≤ 256^A
  have s2 : 2 * 243 ^ (14 + c) ≤ 256 ^ (14 + c) := by
    rw [pow_add, pow_add]
    calc 2 * (243 ^ 14 * 243 ^ c) = (2 * 243 ^ 14) * 243 ^ c := by ring
      _ ≤ 256 ^ 14 * 256 ^ c := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by norm_num) c)
  have e243 : (3:ℕ) ^ (14 + c) * 9 ^ (2 * (14 + c)) = 243 ^ (14 + c) := by
    rw [pow_mul, ← mul_pow]
    norm_num
  have e256 : (4:ℕ) ^ (14 + c) * 8 ^ (2 * (14 + c)) = 256 ^ (14 + c) := by
    rw [pow_mul, ← mul_pow]
    norm_num
  have key : 2 * (3 ^ (14 + c) * 9 ^ B) * 8 ^ (2 * (14 + c)) ≤
      4 ^ (14 + c) * 8 ^ B * 8 ^ (2 * (14 + c)) :=
    calc 2 * (3 ^ (14 + c) * 9 ^ B) * 8 ^ (2 * (14 + c))
        = 2 * 3 ^ (14 + c) * (9 ^ B * 8 ^ (2 * (14 + c))) := by ring
      _ ≤ 2 * 3 ^ (14 + c) * (9 ^ (2 * (14 + c)) * 8 ^ B) := Nat.mul_le_mul_left _ s1
      _ = 2 * (3 ^ (14 + c) * 9 ^ (2 * (14 + c))) * 8 ^ B := by ring
      _ = 2 * 243 ^ (14 + c) * 8 ^ B := by rw [e243]
      _ ≤ 256 ^ (14 + c) * 8 ^ B := Nat.mul_le_mul_right _ s2
      _ = 4 ^ (14 + c) * 8 ^ (2 * (14 + c)) * 8 ^ B := by rw [e256]
      _ = 4 ^ (14 + c) * 8 ^ B * 8 ^ (2 * (14 + c)) := by ring
  exact Nat.le_of_mul_le_mul_right key (by positivity)

/-- Fall 2, Zahlenteil: 16·(9^B)³ ≤ (8^B)⁴ für B ≥ 2. -/
theorem four_case2_num (B : ℕ) (hB : 2 ≤ B) : 16 * (9 ^ B) ^ 3 ≤ (8 ^ B) ^ 4 := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hB
  have e9 : ((9:ℕ) ^ c) ^ 3 = (9 ^ 3) ^ c := by rw [← pow_mul, ← pow_mul, mul_comm]
  have e8 : ((8:ℕ) ^ c) ^ 4 = (8 ^ 4) ^ c := by rw [← pow_mul, ← pow_mul, mul_comm]
  calc 16 * (9 ^ (2 + c)) ^ 3 = (16 * 9 ^ 6) * (9 ^ c) ^ 3 := by ring
    _ = (16 * 9 ^ 6) * (9 ^ 3) ^ c := by rw [e9]
    _ ≤ 8 ^ 8 * (8 ^ 4) ^ c := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by norm_num) c)
    _ = 8 ^ 8 * (8 ^ c) ^ 4 := by rw [e8]
    _ = (8 ^ (2 + c)) ^ 4 := by ring

/-- Kein positiver Zyklus aus genau vier Laufpaaren unter `Gap1720 28`. -/
theorem noFourPairCycle (hG : Gap1720 28) {ps : List (ℕ × ℕ)} {x : ℕ}
    (hlen : ps.length = 4) (hpos : ∀ p ∈ ps, 0 < p.1 ∧ 0 < p.2)
    (h : Trace (pairsW ps) x x) : False := by
  have hne : ps ≠ [] := by
    intro he
    rw [he] at hlen
    simp at hlen
  have hc := telescope_cycle hne hpos h
  rw [hlen] at hc
  have hab := telescope_a_lt_b hne hpos h
  have hlt := pairs_gap hne hpos h
  have hA4 : 4 ≤ sumA ps := by
    rcases ps with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, rest⟩⟩⟩⟩⟩ <;> simp at hlen
    have h1 := (hpos p1 (by simp)).1
    have h2 := (hpos p2 (by simp)).1
    have h3 := (hpos p3 (by simp)).1
    have h4 := (hpos p4 (by simp)).1
    simp only [sumA, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  -- D⁴ < 9^B·9^B·9^B·(4^A)⁴
  have h4 : (4 ^ sumA ps * 8 ^ sumB ps - 3 ^ sumA ps * 9 ^ sumB ps) ^ 4 <
      9 ^ sumB ps * 9 ^ sumB ps * 9 ^ sumB ps *
        (4 ^ sumA ps * 4 ^ sumA ps * 4 ^ sumA ps * 4 ^ sumA ps) := by
    have hc2 : 9 ^ sumB ps * (4 ^ sumA ps * 8 ^ sumB ps - 3 ^ sumA ps * 9 ^ sumB ps) ^ 4 <
        9 ^ sumB ps * (9 ^ sumB ps * 9 ^ sumB ps * 9 ^ sumB ps *
          (4 ^ sumA ps * 4 ^ sumA ps * 4 ^ sumA ps * 4 ^ sumA ps)) :=
      calc 9 ^ sumB ps * (4 ^ sumA ps * 8 ^ sumB ps - 3 ^ sumA ps * 9 ^ sumB ps) ^ 4
          = (4 ^ sumA ps * 8 ^ sumB ps - 3 ^ sumA ps * 9 ^ sumB ps) ^ 4 * 9 ^ sumB ps := by ring
        _ < (9 ^ sumB ps * 4 ^ sumA ps) ^ 4 := hc
        _ = 9 ^ sumB ps * (9 ^ sumB ps * 9 ^ sumB ps * 9 ^ sumB ps *
              (4 ^ sumA ps * 4 ^ sumA ps * 4 ^ sumA ps * 4 ^ sumA ps)) := by ring
    exact lt_of_mul_lt_mul_left hc2 (Nat.zero_le _)
  by_cases h2AB : 2 * sumA ps < sumB ps
  · -- Fall 1: Lückenschranke
    have e2 : (2:ℕ) ^ (2 * sumA ps + 3 * sumB ps) = 4 ^ sumA ps * 8 ^ sumB ps := by
      rw [pow_add, pow_mul, pow_mul]
      norm_num
    have e3 : (3:ℕ) ^ (sumA ps + 2 * sumB ps) = 3 ^ sumA ps * 9 ^ sumB ps := by
      rw [pow_add, pow_mul]
      norm_num
    have hX : 3 ^ (sumA ps + 2 * sumB ps) < 2 ^ (2 * sumA ps + 3 * sumB ps) := by
      rw [e2, e3]
      exact hlt
    have hG' := hG _ _ (by omega) hX
    rw [e2, e3] at hG'
    have c4 : (4:ℕ) ^ sumA ps = (2 ^ sumA ps) ^ 2 :=
      calc (4:ℕ) ^ sumA ps = (2 ^ 2) ^ sumA ps := by norm_num
        _ = (2 ^ sumA ps) ^ 2 := pow_base_sq 2 _
    have c9 : (9:ℕ) ^ sumB ps = (3 ^ sumB ps) ^ 2 :=
      calc (9:ℕ) ^ sumB ps = (3 ^ 2) ^ sumB ps := by norm_num
        _ = (3 ^ sumB ps) ^ 2 := pow_base_sq 3 _
    have c2p : (2:ℕ) ^ (17 * (2 * sumA ps + 3 * sumB ps)) =
        (2 ^ sumA ps) ^ 34 * (2 ^ sumB ps) ^ 51 := by
      rw [show 17 * (2 * sumA ps + 3 * sumB ps) = sumA ps * 34 + sumB ps * 51 by ring,
        pow_add, pow_mul, pow_mul]
    have hu : (2 ^ sumA ps) ^ 2 ≤ 2 ^ sumB ps := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hw : (3 ^ sumB ps) ^ 30 ≤ (2 ^ sumB ps) ^ 48 := by
      rw [← pow_mul, ← pow_mul, mul_comm (sumB ps) 30, mul_comm (sumB ps) 48, pow_mul,
        pow_mul]
      exact Nat.pow_le_pow_left (by norm_num) _
    have key : (3 ^ sumB ps) ^ 30 * (2 ^ sumA ps) ^ 6 ≤ (2 ^ sumB ps) ^ 51 :=
      calc (3 ^ sumB ps) ^ 30 * (2 ^ sumA ps) ^ 6
          = (3 ^ sumB ps) ^ 30 * ((2 ^ sumA ps) ^ 2) ^ 3 := by ring
        _ ≤ (2 ^ sumB ps) ^ 48 * (2 ^ sumB ps) ^ 3 :=
            Nat.mul_le_mul hw (Nat.pow_le_pow_left hu 3)
        _ = (2 ^ sumB ps) ^ 51 := by ring
    have hfin : (4 ^ sumA ps * 8 ^ sumB ps - 3 ^ sumA ps * 9 ^ sumB ps) ^ 20 <
        2 ^ (17 * (2 * sumA ps + 3 * sumB ps)) :=
      calc (4 ^ sumA ps * 8 ^ sumB ps - 3 ^ sumA ps * 9 ^ sumB ps) ^ 20
          = ((4 ^ sumA ps * 8 ^ sumB ps - 3 ^ sumA ps * 9 ^ sumB ps) ^ 4) ^ 5 := by ring
        _ < (9 ^ sumB ps * 9 ^ sumB ps * 9 ^ sumB ps *
              (4 ^ sumA ps * 4 ^ sumA ps * 4 ^ sumA ps * 4 ^ sumA ps)) ^ 5 :=
            Nat.pow_lt_pow_left h4 (by norm_num)
        _ = ((3 ^ sumB ps) ^ 2 * (3 ^ sumB ps) ^ 2 * (3 ^ sumB ps) ^ 2 *
              ((2 ^ sumA ps) ^ 2 * (2 ^ sumA ps) ^ 2 * (2 ^ sumA ps) ^ 2 *
                (2 ^ sumA ps) ^ 2)) ^ 5 := by rw [c9, c4]
        _ = (2 ^ sumA ps) ^ 34 * ((3 ^ sumB ps) ^ 30 * (2 ^ sumA ps) ^ 6) := by ring
        _ ≤ (2 ^ sumA ps) ^ 34 * (2 ^ sumB ps) ^ 51 := Nat.mul_le_mul_left _ key
        _ = 2 ^ (17 * (2 * sumA ps + 3 * sumB ps)) := c2p.symm
    exact absurd hG' (not_le.mpr hfin)
  · rw [not_lt] at h2AB
    by_cases hA14 : 14 ≤ sumA ps
    · -- Fall 2: 2Q ≤ P
      have hQP := four_case2_gap h2AB hA14
      have h2D : 4 ^ sumA ps * 8 ^ sumB ps ≤
          2 * (4 ^ sumA ps * 8 ^ sumB ps - 3 ^ sumA ps * 9 ^ sumB ps) := by omega
      have hnum := four_case2_num (sumB ps) (by omega)
      have hP4 : (4 ^ sumA ps * 8 ^ sumB ps) ^ 4 ≤
          (2 * (4 ^ sumA ps * 8 ^ sumB ps - 3 ^ sumA ps * 9 ^ sumB ps)) ^ 4 :=
        Nat.pow_le_pow_left h2D 4
      have k : (4 ^ sumA ps * 4 ^ sumA ps * 4 ^ sumA ps * 4 ^ sumA ps) * (8 ^ sumB ps) ^ 4 <
          (4 ^ sumA ps * 4 ^ sumA ps * 4 ^ sumA ps * 4 ^ sumA ps) * (16 * (9 ^ sumB ps) ^ 3) :=
        calc (4 ^ sumA ps * 4 ^ sumA ps * 4 ^ sumA ps * 4 ^ sumA ps) * (8 ^ sumB ps) ^ 4
            = (4 ^ sumA ps * 8 ^ sumB ps) ^ 4 := by ring
          _ ≤ (2 * (4 ^ sumA ps * 8 ^ sumB ps - 3 ^ sumA ps * 9 ^ sumB ps)) ^ 4 := hP4
          _ = 16 * (4 ^ sumA ps * 8 ^ sumB ps - 3 ^ sumA ps * 9 ^ sumB ps) ^ 4 := by ring
          _ < 16 * (9 ^ sumB ps * 9 ^ sumB ps * 9 ^ sumB ps *
                (4 ^ sumA ps * 4 ^ sumA ps * 4 ^ sumA ps * 4 ^ sumA ps)) :=
              Nat.mul_lt_mul_of_pos_left h4 (by norm_num)
          _ = (4 ^ sumA ps * 4 ^ sumA ps * 4 ^ sumA ps * 4 ^ sumA ps) *
                (16 * (9 ^ sumB ps) ^ 3) := by ring
      have k' := lt_of_mul_lt_mul_left k (Nat.zero_le _)
      exact absurd hnum (not_le.mpr k')
    · -- Fall 3: endliche Prüfung
      rw [not_le] at hA14
      exact fourSmall ⟨sumA ps, by omega⟩ ⟨sumB ps, by omega⟩ hA4 (show sumA ps ≤ 13 by omega)
        hab h2AB hlt hc

/-- Rotationsfassung. -/
theorem noFourPairCycle_rot (hG : Gap1720 28) {ps : List (ℕ × ℕ)} {y : ℕ}
    {u v : List Bool} (hlen : ps.length = 4) (hpos : ∀ p ∈ ps, 0 < p.1 ∧ 0 < p.2)
    (hw : u ++ v = pairsW ps) (h : Trace (v ++ u) y y) : False := by
  obtain ⟨x, hx⟩ := trace_rotate h
  rw [hw] at hx
  exact noFourPairCycle hG hlen hpos hx

/-! ### Herkunft der Lückenschranke: Ellison -/

theorem exp_two_thirds_le (p : ℕ) : Real.exp (2 / 3 * (p:ℝ)) ≤ 2 ^ p := by
  have hl : (2:ℝ) / 3 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hp0 : (0:ℝ) ≤ p := Nat.cast_nonneg p
  calc Real.exp (2 / 3 * (p:ℝ)) ≤ Real.exp ((p:ℝ) * Real.log 2) :=
        Real.exp_le_exp.mpr (by nlinarith)
    _ = 2 ^ p := by rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]

theorem ellison_gap1720 (hE : EllisonBound) : Gap1720 28 := by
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
    calc 2 ^ (17 * p) ≤ 2 ^ (20 * (p - 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (2 ^ (p - 1)) ^ 20 := by rw [← pow_mul, mul_comm]
      _ ≤ (2 ^ p - 1) ^ 20 := Nat.pow_le_pow_left h1 20
  · -- q ≥ 1
    have hE' := hE p q hp hq1
    have hpos : (0:ℝ) < (2:ℝ) ^ p - 3 ^ q := by
      have : ((3 ^ q : ℕ) : ℝ) < ((2 ^ p : ℕ) : ℝ) := by exact_mod_cast hq
      push_cast at this
      linarith
    rw [abs_of_pos hpos] at hE'
    have hE0 : 0 ≤ (2:ℝ) ^ p * Real.exp (-(p:ℝ) / 10) := by positivity
    have h20 : ((2:ℝ) ^ p * Real.exp (-(p:ℝ) / 10)) ^ 20 ≤ ((2:ℝ) ^ p - 3 ^ q) ^ 20 :=
      pow_le_pow_left₀ hE0 hE'.le 20
    have hexp : Real.exp (-(p:ℝ) / 10) ^ 20 = Real.exp (-2 * (p:ℝ)) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    have hcube : Real.exp (2 / 3 * (p:ℝ)) ^ 3 = Real.exp (2 * (p:ℝ)) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    have key3 : Real.exp (2 * (p:ℝ)) ≤ ((2:ℝ) ^ p) ^ 3 := by
      rw [← hcube]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_two_thirds_le p) 3
    have hinv : Real.exp (2 * (p:ℝ)) * Real.exp (-2 * (p:ℝ)) = 1 := by
      have e0 : 2 * (p:ℝ) + -2 * (p:ℝ) = 0 := by ring
      rw [← Real.exp_add, e0, Real.exp_zero]
    have hreal : (2:ℝ) ^ (17 * p) ≤ ((2:ℝ) ^ p - 3 ^ q) ^ 20 :=
      calc (2:ℝ) ^ (17 * p) = ((2:ℝ) ^ p) ^ 17 * 1 := by rw [mul_one, ← pow_mul, mul_comm]
        _ = ((2:ℝ) ^ p) ^ 17 * (Real.exp (2 * (p:ℝ)) * Real.exp (-2 * (p:ℝ))) := by
            rw [hinv]
        _ ≤ ((2:ℝ) ^ p) ^ 17 * (((2:ℝ) ^ p) ^ 3 * Real.exp (-2 * (p:ℝ))) := by gcongr
        _ = ((2:ℝ) ^ p * Real.exp (-(p:ℝ) / 10)) ^ 20 := by rw [mul_pow, hexp]; ring
        _ ≤ ((2:ℝ) ^ p - 3 ^ q) ^ 20 := h20
    have hcast : ((2 ^ (17 * p) : ℕ) : ℝ) ≤ (((2 ^ p - 3 ^ q) ^ 20 : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hq.le]
      exact hreal
    exact_mod_cast hcast

/-- Unter Ellisons Abschätzung: kein positiver H-Zyklus aus vier Laufpaaren. -/
theorem noFourPairCycle_ellison (hE : EllisonBound) {ps : List (ℕ × ℕ)} {y : ℕ}
    {u v : List Bool} (hlen : ps.length = 4) (hpos : ∀ p ∈ ps, 0 < p.1 ∧ 0 < p.2)
    (hw : u ++ v = pairsW ps) (h : Trace (v ++ u) y y) : False :=
  noFourPairCycle_rot (ellison_gap1720 hE) hlen hpos hw h

end Collatz414
