module

public import Mathlib

set_option linter.style.header false

/-!
# Höhenfortpflanzung (H1–H3 der Z6-Notiz)

Konvention: Ein B-Schritt `x → y` heißt legal, wenn `8 * y = 9 * x + 1`; ein A-Schritt `y → x`,
wenn `4 * x = 3 * y`. `BRun k x y` und `ARun l y x` sind k bzw. l aufeinanderfolgende Schritte.

* `bRun_mul`, `bRun_dvd`, `bRun_lower` (H1): `8^k (y+1) = 9^k (x+1)`, `8^k ∣ x+1`, `9^k ≤ y+1`.
* `aRun_form`, `aRun_rpow_le` (H2): `y = 4^l m` und `x = 3^l m`, daher `y^α ≤ x`, α = log₄ 3.
* `height_chain`, `valley_chain` (H3): Iteration `x 0 ^ (α^d) ≤ x d`.

Keine Axiome, kein sorry. Der Ausschluss (H4) ist hier NICHT enthalten.
-/

@[expose] public section

namespace Collatz414

/-- `k` legale B-Schritte (`8 y = 9 x + 1`) von `x` nach `z`. -/
def BRun : ℕ → ℕ → ℕ → Prop
  | 0, x, z => z = x
  | k + 1, x, z => ∃ y, 8 * y = 9 * x + 1 ∧ BRun k y z

/-- `l` legale A-Schritte (`4 x = 3 y`) von `y` nach `z`. -/
def ARun : ℕ → ℕ → ℕ → Prop
  | 0, y, z => z = y
  | l + 1, y, z => ∃ x, 4 * x = 3 * y ∧ ARun l x z

theorem bRun_mul : ∀ (k x y : ℕ), BRun k x y → 8 ^ k * (y + 1) = 9 ^ k * (x + 1)
  | 0, x, y, h => by
    have h' : y = x := h
    subst h'
    simp
  | k + 1, x, z, h => by
    obtain ⟨y, hy, hr⟩ := h
    have ih := bRun_mul k y z hr
    have h8 : 8 * (y + 1) = 9 * (x + 1) := by omega
    calc 8 ^ (k + 1) * (z + 1) = 8 * (8 ^ k * (z + 1)) := by ring
      _ = 8 * (9 ^ k * (y + 1)) := by rw [ih]
      _ = 9 ^ k * (8 * (y + 1)) := by ring
      _ = 9 ^ k * (9 * (x + 1)) := by rw [h8]
      _ = 9 ^ (k + 1) * (x + 1) := by ring

theorem bRun_le : ∀ (k x y : ℕ), BRun k x y → x ≤ y
  | 0, x, y, h => by
    have h' : y = x := h
    omega
  | k + 1, x, z, h => by
    obtain ⟨y, hy, hr⟩ := h
    have := bRun_le k y z hr
    omega

theorem bRun_dvd {k x y : ℕ} (h : BRun k x y) : 8 ^ k ∣ x + 1 := by
  have hm := bRun_mul k x y h
  have hcop : Nat.Coprime (8 ^ k) (9 ^ k) := Nat.Coprime.pow k k (by norm_num)
  have hd : 8 ^ k ∣ (x + 1) * 9 ^ k := ⟨y + 1, by rw [mul_comm (x + 1)]; exact hm.symm⟩
  first
    | exact hcop.dvd_of_dvd_mul_right hd
    | exact hcop.dvd_of_dvd_mul_left (by rwa [mul_comm] at hd)

theorem bRun_lower {k x y : ℕ} (h : BRun k x y) : 8 ^ k ≤ x + 1 ∧ 9 ^ k ≤ y + 1 := by
  have hm := bRun_mul k x y h
  have hx : 8 ^ k ≤ x + 1 := Nat.le_of_dvd (by omega) (bRun_dvd h)
  refine ⟨hx, ?_⟩
  have h8 : 0 < 8 ^ k := by positivity
  have : 8 ^ k * 9 ^ k ≤ 8 ^ k * (y + 1) := by
    calc 8 ^ k * 9 ^ k = 9 ^ k * 8 ^ k := by ring
      _ ≤ 9 ^ k * (x + 1) := Nat.mul_le_mul_left _ hx
      _ = 8 ^ k * (y + 1) := hm.symm
  exact Nat.le_of_mul_le_mul_left this h8

theorem aRun_mul : ∀ (l y x : ℕ), ARun l y x → 4 ^ l * x = 3 ^ l * y
  | 0, y, x, h => by
    have h' : x = y := h
    subst h'
    simp
  | l + 1, y, z, h => by
    obtain ⟨x, hx, hr⟩ := h
    have ih := aRun_mul l x z hr
    calc 4 ^ (l + 1) * z = 4 * (4 ^ l * z) := by ring
      _ = 4 * (3 ^ l * x) := by rw [ih]
      _ = 3 ^ l * (4 * x) := by ring
      _ = 3 ^ l * (3 * y) := by rw [hx]
      _ = 3 ^ (l + 1) * y := by ring

theorem aRun_dvd {l y x : ℕ} (h : ARun l y x) : 4 ^ l ∣ y := by
  have hm := aRun_mul l y x h
  have hcop : Nat.Coprime (4 ^ l) (3 ^ l) := Nat.Coprime.pow l l (by norm_num)
  have hd : 4 ^ l ∣ 3 ^ l * y := ⟨x, hm.symm⟩
  first
    | exact hcop.dvd_of_dvd_mul_left hd
    | exact hcop.dvd_of_dvd_mul_right (by rwa [mul_comm] at hd)

theorem aRun_form {l y x : ℕ} (h : ARun l y x) : ∃ m, y = 4 ^ l * m ∧ x = 3 ^ l * m := by
  obtain ⟨m, hm⟩ := aRun_dvd h
  refine ⟨m, hm, ?_⟩
  have hmul := aRun_mul l y x h
  have h4 : 0 < 4 ^ l := by positivity
  apply Nat.eq_of_mul_eq_mul_left h4
  calc 4 ^ l * x = 3 ^ l * y := hmul
    _ = 3 ^ l * (4 ^ l * m) := by rw [hm]
    _ = 4 ^ l * (3 ^ l * m) := by ring

theorem logb_four_three_le_one : Real.logb 4 3 ≤ 1 := by
  show Real.log 3 / Real.log 4 ≤ 1
  rw [div_le_one (Real.log_pos (by norm_num))]
  exact Real.log_le_log (by norm_num) (by norm_num)

theorem logb_four_three_nonneg : 0 ≤ Real.logb 4 3 := by
  show 0 ≤ Real.log 3 / Real.log 4
  exact div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))

theorem four_pow_rpow (l : ℕ) : ((4 : ℝ) ^ l) ^ (Real.logb 4 3) = 3 ^ l := by
  have h4 : (4 : ℝ) ^ (Real.logb 4 3) = 3 :=
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  calc ((4 : ℝ) ^ l) ^ (Real.logb 4 3) = ((4 : ℝ) ^ (Real.logb 4 3)) ^ l := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
          Real.rpow_natCast]
    _ = 3 ^ l := by rw [h4]

/-- H2: Nach einem legalen A-Lauf der Länge `l` gilt `y ^ α ≤ x`, α = log₄ 3. -/
theorem aRun_rpow_le {l y x : ℕ} (h : ARun l y x) (hy : 0 < y) :
    (y : ℝ) ^ (Real.logb 4 3) ≤ x := by
  obtain ⟨m, hym, hxm⟩ := aRun_form h
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp at hym; omega
    · exact h0
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hy' : (y : ℝ) = 4 ^ l * m := by rw [hym]; push_cast; ring
  have hx' : (x : ℝ) = 3 ^ l * m := by rw [hxm]; push_cast; ring
  rw [hy', hx', Real.mul_rpow (by positivity) (by linarith), four_pow_rpow]
  have : (m : ℝ) ^ (Real.logb 4 3) ≤ m := by
    calc (m : ℝ) ^ (Real.logb 4 3) ≤ (m : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hm' logb_four_three_le_one
      _ = m := Real.rpow_one _
  have h3 : (0 : ℝ) ≤ 3 ^ l := by positivity
  exact mul_le_mul_of_nonneg_left this h3

/-- H3 (Iteration): aus `x d ^ a ≤ x (d+1)` folgt `x 0 ^ (a ^ d) ≤ x d`. -/
theorem height_chain {a : ℝ} (ha0 : 0 ≤ a) (x : ℕ → ℝ) (hx : ∀ d, 1 ≤ x d)
    (hstep : ∀ d, x d ^ a ≤ x (d + 1)) : ∀ d : ℕ, x 0 ^ (a ^ d) ≤ x d := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    have h0 : 0 ≤ x 0 := by linarith [hx 0]
    calc x 0 ^ (a ^ (d + 1)) = (x 0 ^ (a ^ d)) ^ a := by
          rw [← Real.rpow_mul h0, pow_succ]
      _ ≤ (x d) ^ a := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) ih ha0
      _ ≤ x (d + 1) := hstep d

/-- H3 für legale Bahnen: Täler `x d`, Gipfel `y d`, B-Lauf `k d` und A-Lauf `l d`. -/
theorem valley_chain (x y k l : ℕ → ℕ) (hB : ∀ d, BRun (k d) (x d) (y d))
    (hA : ∀ d, ARun (l d) (y d) (x (d + 1))) (hpos : ∀ d, 0 < x d) :
    ∀ d : ℕ, ((x 0 : ℕ) : ℝ) ^ ((Real.logb 4 3) ^ d) ≤ (x d : ℝ) := by
  apply height_chain logb_four_three_nonneg (fun d => (x d : ℝ))
  · intro d
    exact_mod_cast hpos d
  · intro d
    have hle : x d ≤ y d := bRun_le _ _ _ (hB d)
    have hy : 0 < y d := lt_of_lt_of_le (hpos d) hle
    calc ((x d : ℕ) : ℝ) ^ (Real.logb 4 3) ≤ ((y d : ℕ) : ℝ) ^ (Real.logb 4 3) :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hle) logb_four_three_nonneg
      _ ≤ (x (d + 1) : ℝ) := aRun_rpow_le (hA d) hy

end Collatz414
