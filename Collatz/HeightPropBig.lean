module

public import Mathlib
public import Collatz.HeightPropCycle

set_option linter.style.header false

/-!
# Höhenfortpflanzung, Teil 6: Rechenlemma `BigEnough` aus `K`, `q` und `h`

* `logb_four_three_ge`: `α = log_4 3 ≥ 42/53` (aus `2^84 < 3^53`).
* `big_of_bounds`: aus `x^a ≤ 2^b`, `2^E ≤ (9^K − 1)^p` und der ganzzahligen Bedingung
  `143·b·p·53^h ≤ 10·a·E·42^h` folgt `x^14.3 ≤ (9^K − 1)^(α^h)`.
* `bigEnough_of_bounds`: dasselbe für `BigEnough`, mit `blockQ P ≤ Q` (`q = 2Σk + Σl`).
* `K0 m h = ⌈143·m·53^h / (30·42^h)⌉` und `bigEnough_of_K0`: aus `2Q ≤ 2^m`,
  `blockQ P ≤ Q` und `K ≥ K0 m h` folgt `BigEnough P K h` (über `9^K − 1 ≥ 8^K`).
* `bigEnough_q*_h*`: die ganze K-Tabelle (`q ≤ 10^3 … 10^12`, `h = 1 … 4`) in Lean.
* `no_H_cycle_of_K0`: Endsatz mit `q = 2·#B + #A` direkt am Wort `w`; als Voraussetzung
  bleibt neben `RhinBound1987` nur `LongGap`.

Keine Axiome, kein sorry.
-/

@[expose] public section

namespace Collatz414

/-- `α = log_4 3 ≥ 42/53` (aus `2^84 < 3^53`). -/
theorem logb_four_three_ge : (42 / 53 : ℝ) ≤ Real.logb 4 3 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hk := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 84)
    (by norm_num : (2 : ℝ) ^ 84 ≤ 3 ^ 53)
  simp only [Real.log_pow] at hk
  push_cast at hk
  rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num)), h4]
  linarith

/-- Kernabschätzung: `x^a ≤ 2^b`, `2^E ≤ (9^K − 1)^p`, `143·b·p·53^h ≤ 10·a·E·42^h`
ergeben `x^14.3 ≤ (9^K − 1)^(α^h)`. -/
theorem big_of_bounds {x : ℝ} (hx0 : 0 ≤ x) {K h a b E p : ℕ} (ha : 0 < a) (hp : 0 < p)
    (hK : 1 ≤ K) (hxa : x ^ a ≤ 2 ^ b) (hE : (2 : ℝ) ^ E ≤ ((9 : ℝ) ^ K - 1) ^ p)
    (hc : 143 * b * p * 53 ^ h ≤ 10 * a * E * 42 ^ h) :
    x ^ (14.3 : ℝ) ≤ ((9 : ℝ) ^ K - 1) ^ ((Real.logb 4 3) ^ h) := by
  have hY1 := nine_pow_sub_one_ge_one hK
  have hY0 : (0 : ℝ) ≤ (9 : ℝ) ^ K - 1 := by linarith
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hc' : (143 : ℝ) * b * p * 53 ^ h ≤ 10 * a * E * 42 ^ h := by exact_mod_cast hc
  have hxa' : x ^ (a : ℝ) ≤ (2 : ℝ) ^ (b : ℝ) := by
    rw [Real.rpow_natCast, Real.rpow_natCast]; exact hxa
  have hE' : (2 : ℝ) ^ (E : ℝ) ≤ ((9 : ℝ) ^ K - 1) ^ (p : ℝ) := by
    rw [Real.rpow_natCast, Real.rpow_natCast]; exact hE
  have hexp : (b : ℝ) * ((143 / 10) / a) ≤ E * ((42 / 53 : ℝ) ^ h / p) := by
    have l : (b : ℝ) * ((143 / 10) / a) = (143 * b) / (10 * a) := by ring
    have r : (E : ℝ) * ((42 / 53 : ℝ) ^ h / p) = (E * 42 ^ h) / (53 ^ h * p) := by
      rw [div_pow]; ring
    rw [l, r, div_le_div_iff₀ (mul_pos (by norm_num) haR) (mul_pos (by positivity) hpR)]
    calc (143 : ℝ) * b * (53 ^ h * p) = 143 * b * p * 53 ^ h := by ring
      _ ≤ 10 * a * E * 42 ^ h := hc'
      _ = E * 42 ^ h * (10 * a) := by ring
  have hal : (42 / 53 : ℝ) ^ h ≤ (Real.logb 4 3) ^ h := by
    have := logb_four_three_ge
    gcongr
  rw [show (14.3 : ℝ) = 143 / 10 by norm_num]
  calc x ^ ((143 : ℝ) / 10) = (x ^ (a : ℝ)) ^ ((143 / 10 : ℝ) / a) := by
        rw [← Real.rpow_mul hx0]; congr 1; field_simp
    _ ≤ ((2 : ℝ) ^ (b : ℝ)) ^ ((143 / 10 : ℝ) / a) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hx0 _) hxa' (by positivity)
    _ = (2 : ℝ) ^ ((b : ℝ) * ((143 / 10) / a)) := by rw [← Real.rpow_mul (by norm_num)]
    _ ≤ (2 : ℝ) ^ ((E : ℝ) * ((42 / 53 : ℝ) ^ h / p)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = ((2 : ℝ) ^ (E : ℝ)) ^ ((42 / 53 : ℝ) ^ h / p) := by rw [← Real.rpow_mul (by norm_num)]
    _ ≤ (((9 : ℝ) ^ K - 1) ^ (p : ℝ)) ^ ((42 / 53 : ℝ) ^ h / p) :=
        Real.rpow_le_rpow (by positivity) hE' (by positivity)
    _ = ((9 : ℝ) ^ K - 1) ^ ((42 / 53 : ℝ) ^ h) := by
        rw [← Real.rpow_mul hY0]; congr 1; field_simp
    _ ≤ ((9 : ℝ) ^ K - 1) ^ ((Real.logb 4 3) ^ h) :=
        Real.rpow_le_rpow_of_exponent_le hY1 hal

/-- `q = 2 Σk + Σl` einer Blockliste. -/
def blockQ (P : List (ℕ × ℕ)) : ℕ :=
  2 * (∑ i ∈ Finset.range P.length, (P.getD i (0, 0)).1) +
    (∑ i ∈ Finset.range P.length, (P.getD i (0, 0)).2)

/-- `BigEnough` aus Schranken `blockQ P ≤ Q`, `(2Q)^a ≤ 2^b`, `2^E ≤ (9^K − 1)^p`. -/
theorem bigEnough_of_bounds (P : List (ℕ × ℕ)) (K h Q a b E p : ℕ) (hK : 1 ≤ K)
    (ha : 0 < a) (hp : 0 < p) (hq : blockQ P ≤ Q) (hQ : (2 * Q) ^ a ≤ 2 ^ b)
    (hE : 2 ^ E ≤ (9 ^ K - 1) ^ p)
    (hc : 143 * b * p * 53 ^ h ≤ 10 * a * E * 42 ^ h) : BigEnough P K h := by
  unfold BigEnough
  change (((2 * blockQ P : ℕ) : ℝ)) ^ (14.3 : ℝ) ≤ _
  have h9 : 0 < 9 ^ K := by positivity
  have hc9 : ((9 ^ K - 1 : ℕ) : ℝ) = (9 : ℝ) ^ K - 1 := by rw [Nat.cast_sub h9]; push_cast; ring
  have hE' : (2 : ℝ) ^ E ≤ ((9 : ℝ) ^ K - 1) ^ p := by
    rw [← hc9]; exact_mod_cast hE
  have hQ' : (2 * (Q : ℝ)) ^ a ≤ 2 ^ b := by exact_mod_cast hQ
  refine big_of_bounds (Nat.cast_nonneg _) ha hp hK ?_ hE' hc
  have hx : (((2 * blockQ P : ℕ) : ℝ)) ≤ 2 * (Q : ℝ) := by
    have : (blockQ P : ℝ) ≤ Q := by exact_mod_cast hq
    push_cast; linarith
  calc (((2 * blockQ P : ℕ) : ℝ)) ^ a ≤ (2 * (Q : ℝ)) ^ a := by gcongr
    _ ≤ 2 ^ b := hQ'

/-- Aufgerundete Division: `n ≤ d · ⌈n/d⌉`. -/
theorem le_mul_ceil_div (n d : ℕ) (hd : 0 < d) : n ≤ d * ((n + d - 1) / d) := by
  have h1 := Nat.div_add_mod (n + d - 1) d
  have h2 := Nat.mod_lt (n + d - 1) hd
  omega

/-- Mindestlänge `K0 m h = ⌈143·m·53^h / (30·42^h)⌉` für `2q ≤ 2^m`. -/
def K0 (m h : ℕ) : ℕ := (143 * m * 53 ^ h + 30 * 42 ^ h - 1) / (30 * 42 ^ h)

/-- **Rechenlemma.** Aus `blockQ P ≤ Q`, `2Q ≤ 2^m`, `1 ≤ K` und `K0 m h ≤ K` folgt
`BigEnough P K h`. -/
theorem bigEnough_of_K0 (P : List (ℕ × ℕ)) (K h Q m : ℕ) (hK : 1 ≤ K) (hq : blockQ P ≤ Q)
    (hm : 2 * Q ≤ 2 ^ m) (hK0 : K0 m h ≤ K) : BigEnough P K h := by
  refine bigEnough_of_bounds P K h Q 1 m (3 * K) 1 hK one_pos one_pos hq ?_ ?_ ?_
  · rw [pow_one]; exact hm
  · have h89 : 8 ^ K < 9 ^ K := Nat.pow_lt_pow_left (by norm_num) (by omega)
    rw [pow_one, pow_mul, show (2 : ℕ) ^ 3 = 8 by norm_num]; omega
  · have h1 := le_mul_ceil_div (143 * m * 53 ^ h) (30 * 42 ^ h) (by positivity)
    have h2 : 30 * 42 ^ h * ((143 * m * 53 ^ h + 30 * 42 ^ h - 1) / (30 * 42 ^ h)) ≤
        30 * 42 ^ h * K := Nat.mul_le_mul_left _ hK0
    calc 143 * m * 1 * 53 ^ h = 143 * m * 53 ^ h := by ring
      _ ≤ 30 * 42 ^ h * K := h1.trans h2
      _ = 10 * 1 * (3 * K) * 42 ^ h := by ring

/-! ## Die K-Tabelle in Lean (`blockQ P ≤ 10^e`, kleinstes `K` je `h`) -/

theorem bigEnough_q3_h1 (P : List (ℕ × ℕ)) (hq : blockQ P ≤ 10 ^ 3) :
    BigEnough P 63 1 :=
  bigEnough_of_bounds P 63 1 (10 ^ 3) 100 1097 199 1 (by norm_num) (by norm_num) (by norm_num) hq
    (by decide +kernel) (by decide +kernel) (by norm_num)

theorem bigEnough_q3_h2 (P : List (ℕ × ℕ)) (hq : blockQ P ≤ 10 ^ 3) :
    BigEnough P 79 2 :=
  bigEnough_of_bounds P 79 2 (10 ^ 3) 100 1097 250 1 (by norm_num) (by norm_num) (by norm_num) hq
    (by decide +kernel) (by decide +kernel) (by norm_num)

theorem bigEnough_q3_h3 (P : List (ℕ × ℕ)) (hq : blockQ P ≤ 10 ^ 3) :
    BigEnough P 100 3 :=
  bigEnough_of_bounds P 100 3 (10 ^ 3) 100 1097 316 1 (by norm_num) (by norm_num) (by norm_num) hq
    (by decide +kernel) (by decide +kernel) (by norm_num)

theorem bigEnough_q3_h4 (P : List (ℕ × ℕ)) (hq : blockQ P ≤ 10 ^ 3) :
    BigEnough P 126 4 :=
  bigEnough_of_bounds P 126 4 (10 ^ 3) 100 1097 399 1 (by norm_num) (by norm_num) (by norm_num) hq
    (by decide +kernel) (by decide +kernel) (by norm_num)

theorem bigEnough_q6_h1 (P : List (ℕ × ℕ)) (hq : blockQ P ≤ 10 ^ 6) :
    BigEnough P 120 1 :=
  bigEnough_of_bounds P 120 1 (10 ^ 6) 100 2094 380 1 (by norm_num) (by norm_num) (by norm_num) hq
    (by decide +kernel) (by decide +kernel) (by norm_num)

theorem bigEnough_q6_h2 (P : List (ℕ × ℕ)) (hq : blockQ P ≤ 10 ^ 6) :
    BigEnough P 151 2 :=
  bigEnough_of_bounds P 151 2 (10 ^ 6) 100 2094 478 1 (by norm_num) (by norm_num) (by norm_num) hq
    (by decide +kernel) (by decide +kernel) (by norm_num)

theorem bigEnough_q6_h3 (P : List (ℕ × ℕ)) (hq : blockQ P ≤ 10 ^ 6) :
    BigEnough P 190 3 :=
  bigEnough_of_bounds P 190 3 (10 ^ 6) 100 2094 602 1 (by norm_num) (by norm_num) (by norm_num) hq
    (by decide +kernel) (by decide +kernel) (by norm_num)

theorem bigEnough_q6_h4 (P : List (ℕ × ℕ)) (hq : blockQ P ≤ 10 ^ 6) :
    BigEnough P 240 4 :=
  bigEnough_of_bounds P 240 4 (10 ^ 6) 100 2094 760 1 (by norm_num) (by norm_num) (by norm_num) hq
    (by decide +kernel) (by decide +kernel) (by norm_num)

theorem bigEnough_q9_h1 (P : List (ℕ × ℕ)) (hq : blockQ P ≤ 10 ^ 9) :
    BigEnough P 176 1 :=
  bigEnough_of_bounds P 176 1 (10 ^ 9) 100 3090 2231 4 (by norm_num) (by norm_num) (by norm_num) hq
    (by decide +kernel) (by decide +kernel) (by norm_num)

theorem bigEnough_q9_h2 (P : List (ℕ × ℕ)) (hq : blockQ P ≤ 10 ^ 9) :
    BigEnough P 222 2 :=
  bigEnough_of_bounds P 222 2 (10 ^ 9) 100 3090 7037 10 (by norm_num) (by norm_num) (by norm_num) hq
    (by decide +kernel) (by decide +kernel) (by norm_num)

theorem bigEnough_q9_h3 (P : List (ℕ × ℕ)) (hq : blockQ P ≤ 10 ^ 9) :
    BigEnough P 281 3 :=
  bigEnough_of_bounds P 281 3 (10 ^ 9) 100 3090 890 1 (by norm_num) (by norm_num) (by norm_num) hq
    (by decide +kernel) (by decide +kernel) (by norm_num)

theorem bigEnough_q9_h4 (P : List (ℕ × ℕ)) (hq : blockQ P ≤ 10 ^ 9) :
    BigEnough P 354 4 :=
  bigEnough_of_bounds P 354 4 (10 ^ 9) 100 3090 1122 1 (by norm_num) (by norm_num) (by norm_num) hq
    (by decide +kernel) (by decide +kernel) (by norm_num)

theorem bigEnough_q12_h1 (P : List (ℕ × ℕ)) (hq : blockQ P ≤ 10 ^ 12) :
    BigEnough P 233 1 :=
  bigEnough_of_bounds P 233 1 (10 ^ 12) 100 4087 738 1 (by norm_num) (by norm_num) (by norm_num) hq
    (by decide +kernel) (by decide +kernel) (by norm_num)

theorem bigEnough_q12_h2 (P : List (ℕ × ℕ)) (hq : blockQ P ≤ 10 ^ 12) :
    BigEnough P 294 2 :=
  bigEnough_of_bounds P 294 2 (10 ^ 12) 100 4087 931 1 (by norm_num) (by norm_num) (by norm_num) hq
    (by decide +kernel) (by decide +kernel) (by norm_num)

theorem bigEnough_q12_h3 (P : List (ℕ × ℕ)) (hq : blockQ P ≤ 10 ^ 12) :
    BigEnough P 371 3 :=
  bigEnough_of_bounds P 371 3 (10 ^ 12) 100 4087 1176 1 (by norm_num) (by norm_num) (by norm_num) hq
    (by decide +kernel) (by decide +kernel) (by norm_num)

theorem bigEnough_q12_h4 (P : List (ℕ × ℕ)) (hq : blockQ P ≤ 10 ^ 12) :
    BigEnough P 468 4 :=
  bigEnough_of_bounds P 468 4 (10 ^ 12) 100 4087 1483 1 (by norm_num) (by norm_num) (by norm_num) hq
    (by decide +kernel) (by decide +kernel) (by norm_num)

/-! ## Anschluss an den Endsatz: `q` direkt am Wort -/

theorem blocksWord_count_false (P : List (ℕ × ℕ)) :
    (blocksWord P).count false = ∑ i ∈ Finset.range P.length, (P.getD i (0, 0)).1 := by
  induction P with
  | nil => simp [blocksWord]
  | cons p P ih =>
    simp [blocksWord, List.count_append, List.count_replicate, Finset.sum_range_succ', ih]
    omega

theorem blocksWord_count_true (P : List (ℕ × ℕ)) :
    (blocksWord P).count true = ∑ i ∈ Finset.range P.length, (P.getD i (0, 0)).2 := by
  induction P with
  | nil => simp [blocksWord]
  | cons p P ih =>
    simp [blocksWord, List.count_append, List.count_replicate, Finset.sum_range_succ', ih]
    omega

/-- `blockQ` einer Rotation von `w` ist `2·#B + #A` von `w`. -/
theorem blockQ_of_rot (w u v : List Bool) (P : List (ℕ × ℕ)) (h1 : w = u ++ v)
    (h2 : v ++ u = blocksWord P) : blockQ P = 2 * w.count false + w.count true := by
  unfold blockQ
  rw [← blocksWord_count_false, ← blocksWord_count_true, ← h2, h1]
  simp only [List.count_append]
  omega

/-- **Endsatz mit Rechenlemma.** Ist `2·(2·#B + #A) ≤ 2^m` und `K ≥ K0 m h`, so existiert
kein positiver geschlossener H-Pfad `w` mit A und B, dessen Blockrotationen `LongGap P K h`
erfüllen (unter `RhinBound1987`). -/
theorem no_H_cycle_of_K0 (hR : RhinBound1987) (w : List Bool) (s : ℕ) (hs : 0 < s)
    (hw : Trace w s s) (hT : true ∈ w) (hF : false ∈ w) (K h m : ℕ) (hK1 : 1 ≤ K)
    (hh : 1 ≤ h) (hm : 2 * (2 * w.count false + w.count true) ≤ 2 ^ m) (hK0 : K0 m h ≤ K)
    (hgap : ∀ (P : List (ℕ × ℕ)) (u v : List Bool), w = u ++ v → v ++ u = blocksWord P →
      LongGap P K h) : False :=
  no_H_cycle_of_long_runs hR w s hs hw hT hF K h hK1 hh fun P u v h1 h2 =>
    ⟨hgap P u v h1 h2, bigEnough_of_K0 P K h _ m hK1 (blockQ_of_rot w u v P h1 h2).le hm hK0⟩

/-- Sind alle B-Läufe `≥ K`, gilt `LongGap` (mit `d = 0`). -/
theorem longGap_of_all_long (P : List (ℕ × ℕ)) (K h : ℕ) (hK : ∀ p ∈ P, K ≤ p.1) :
    LongGap P K h := by
  intro i hi
  refine ⟨i, 0, Nat.zero_le _, ?_, by simp [Nat.mod_eq_of_lt hi]⟩
  rw [Nat.mod_eq_of_lt hi]
  have hg : P.getD i (0, 0) = P[i] := by
    first | exact List.getD_eq_getElem _ _ hi | simp [List.getD_eq_getElem?_getD, hi]
  rw [hg]
  exact hK _ (List.getElem_mem hi)

/-- **Endsatz, einfachste Klasse:** sind in jeder Blockrotation alle B-Läufe `≥ K` mit
`K ≥ K0 m h`, so gibt es keinen H-Zyklus (unter `RhinBound1987`). -/
theorem no_H_cycle_of_all_long (hR : RhinBound1987) (w : List Bool) (s : ℕ) (hs : 0 < s)
    (hw : Trace w s s) (hT : true ∈ w) (hF : false ∈ w) (K h m : ℕ) (hK1 : 1 ≤ K)
    (hh : 1 ≤ h) (hm : 2 * (2 * w.count false + w.count true) ≤ 2 ^ m) (hK0 : K0 m h ≤ K)
    (hall : ∀ (P : List (ℕ × ℕ)) (u v : List Bool), w = u ++ v → v ++ u = blocksWord P →
      ∀ p ∈ P, K ≤ p.1) : False :=
  no_H_cycle_of_K0 hR w s hs hw hT hF K h m hK1 hh hm hK0 fun P u v h1 h2 =>
    longGap_of_all_long P K h (hall P u v h1 h2)

end Collatz414
