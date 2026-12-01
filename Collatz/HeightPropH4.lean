module

public import Mathlib
public import Collatz.HeightProp

set_option linter.style.header false

/-!
# Höhenfortpflanzung, Teil 2 (H3 ab Gipfel, H4 Produktformel und Ausschluss)

* `valley_after_long_run`: nach einem B-Lauf der Länge `K ≥ 1` gilt `x_{d+1} ≥ (9^K − 1)^(α^(d+1))`.
* `step_log`, `cycle_log_sum`, `lambda_eq`: Produktformel `Λ = Σ (log(1+1/x_i) − log(1+1/y_i))`.
* `log_gap_lt`: jeder Summand ist `< 1/x_i`.
* `RhinBound1987` (sichtbare Hypothese, Rhin 1987): `H^(-13.3) ≤ |p log 2 − q log 3|`.
* `cycle_valley_bound`: unter `RhinBound1987` gilt für jeden Zyklus mit Tälern `≥ T`
  `T < M^13.3 * n`, `M = max p q`, `n` = Anzahl der Täler.

Keine Axiome, kein sorry. Rhins Schranke ist NICHT bewiesen, sondern Hypothese.
-/

@[expose] public section

namespace Collatz414

/-- Kette ab einem Gipfel `c`: aus `c^α ≤ x 1` und `x d ^ α ≤ x (d+1)` (`d ≥ 1`). -/
theorem chain_from_peak (x : ℕ → ℝ) (c : ℝ) (hc : 1 ≤ c)
    (h0 : c ^ (Real.logb 4 3) ≤ x 1)
    (hstep : ∀ d, 1 ≤ d → x d ^ (Real.logb 4 3) ≤ x (d + 1)) :
    ∀ d : ℕ, c ^ ((Real.logb 4 3) ^ (d + 1)) ≤ x (d + 1) := by
  intro d
  induction d with
  | zero => simpa using h0
  | succ d ih =>
    have h0' : 0 ≤ c := by linarith
    calc c ^ ((Real.logb 4 3) ^ (d + 1 + 1))
        = (c ^ ((Real.logb 4 3) ^ (d + 1))) ^ (Real.logb 4 3) := by
          rw [← Real.rpow_mul h0', pow_succ]
      _ ≤ (x (d + 1)) ^ (Real.logb 4 3) :=
          Real.rpow_le_rpow (Real.rpow_nonneg h0' _) ih logb_four_three_nonneg
      _ ≤ x (d + 1 + 1) := hstep (d + 1) (by omega)

theorem valley_after_long_run (x y k l : ℕ → ℕ) (hB : ∀ d, BRun (k d) (x d) (y d))
    (hA : ∀ d, ARun (l d) (y d) (x (d + 1))) (hpos : ∀ d, 0 < x d)
    (K : ℕ) (hK1 : 1 ≤ K) (hK : K ≤ k 0) :
    ∀ d : ℕ, ((9 : ℝ) ^ K - 1) ^ ((Real.logb 4 3) ^ (d + 1)) ≤ (x (d + 1) : ℝ) := by
  have hlow : 9 ^ (k 0) ≤ y 0 + 1 := (bRun_lower (hB 0)).2
  have hpowle : 9 ^ K ≤ 9 ^ (k 0) := Nat.pow_le_pow_right (by norm_num) hK
  have hN : 9 ^ K ≤ y 0 + 1 := le_trans hpowle hlow
  have hR : (9 : ℝ) ^ K ≤ (y 0 : ℝ) + 1 := by exact_mod_cast hN
  have h9N : 9 ^ 1 ≤ 9 ^ K := Nat.pow_le_pow_right (by norm_num) hK1
  have h9 : (9 : ℝ) ^ 1 ≤ 9 ^ K := by exact_mod_cast h9N
  have hc1 : (1 : ℝ) ≤ (9 : ℝ) ^ K - 1 := by norm_num at h9; linarith
  have hcy : (9 : ℝ) ^ K - 1 ≤ (y 0 : ℝ) := by linarith
  have hy0 : 0 < y 0 := lt_of_lt_of_le (hpos 0) (bRun_le _ _ _ (hB 0))
  apply chain_from_peak (fun d => (x d : ℝ)) ((9 : ℝ) ^ K - 1) hc1
  · calc ((9 : ℝ) ^ K - 1) ^ (Real.logb 4 3) ≤ ((y 0 : ℕ) : ℝ) ^ (Real.logb 4 3) :=
          Real.rpow_le_rpow (by linarith) hcy logb_four_three_nonneg
      _ ≤ (x (0 + 1) : ℝ) := aRun_rpow_le (hA 0) hy0
  · intro d _
    have hle : x d ≤ y d := bRun_le _ _ _ (hB d)
    have hy : 0 < y d := lt_of_lt_of_le (hpos d) hle
    calc ((x d : ℕ) : ℝ) ^ (Real.logb 4 3) ≤ ((y d : ℕ) : ℝ) ^ (Real.logb 4 3) :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hle) logb_four_three_nonneg
      _ ≤ (x (d + 1) : ℝ) := aRun_rpow_le (hA d) hy

/-- Jeder Summand der Produktformel ist `< 1/x`. -/
theorem log_gap_lt {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (1 + 1 / x) - Real.log (1 + 1 / y) < 1 / x := by
  have hx' : 0 < 1 / x := one_div_pos.mpr hx
  have hy' : 0 < 1 / y := one_div_pos.mpr hy
  have h1 : Real.log (1 + 1 / x) ≤ 1 / x := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / x by linarith)
    linarith
  have h2 : 0 < Real.log (1 + 1 / y) := Real.log_pos (by linarith)
  linarith

/-- Ein Schritt (B-Lauf `k`, A-Lauf `l`) der Produktformel. -/
theorem step_log {x y z : ℝ} {k l : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hB : y + 1 = (9 / 8 : ℝ) ^ k * (x + 1)) (hA : z = (3 / 4 : ℝ) ^ l * y) :
    Real.log z - Real.log x
      = (k : ℝ) * Real.log (9 / 8) - (l : ℝ) * Real.log (4 / 3)
        + (Real.log (1 + 1 / x) - Real.log (1 + 1 / y)) := by
  have hx' : 0 < 1 / x := one_div_pos.mpr hx
  have hy' : 0 < 1 / y := one_div_pos.mpr hy
  have hxy : y * (1 + 1 / y) = y + 1 := by
    rw [mul_add, mul_one_div_cancel hy.ne']; ring
  have hxx : x * (1 + 1 / x) = x + 1 := by
    rw [mul_add, mul_one_div_cancel hx.ne']; ring
  have e1 : Real.log (y + 1) = Real.log y + Real.log (1 + 1 / y) := by
    rw [← hxy, Real.log_mul hy.ne' (ne_of_gt (by linarith))]
  have e2 : Real.log (x + 1) = Real.log x + Real.log (1 + 1 / x) := by
    rw [← hxx, Real.log_mul hx.ne' (ne_of_gt (by linarith))]
  have e3 : Real.log (y + 1) = (k : ℝ) * Real.log (9 / 8) + Real.log (x + 1) := by
    rw [hB, Real.log_mul (by positivity) (ne_of_gt (by linarith)), Real.log_pow]
  have e4 : Real.log z = (l : ℝ) * Real.log (3 / 4) + Real.log y := by
    rw [hA, Real.log_mul (by positivity) hy.ne', Real.log_pow]
  have e5 : Real.log (3 / 4) = - Real.log (4 / 3) := by
    rw [show (3 / 4 : ℝ) = (4 / 3)⁻¹ by norm_num, Real.log_inv]
  rw [e5] at e4
  linarith

/-- Über einen geschlossenen Zyklus summiert sich alles zu 0. -/
theorem cycle_log_sum (x y : ℕ → ℝ) (k l : ℕ → ℕ) (n : ℕ)
    (hxp : ∀ i, 0 < x i) (hyp : ∀ i, 0 < y i)
    (hB : ∀ i, y i + 1 = (9 / 8 : ℝ) ^ (k i) * (x i + 1))
    (hA : ∀ i, x (i + 1) = (3 / 4 : ℝ) ^ (l i) * y i)
    (hcyc : x n = x 0) :
    ∑ i ∈ Finset.range n, ((k i : ℝ) * Real.log (9 / 8) - (l i : ℝ) * Real.log (4 / 3))
      + ∑ i ∈ Finset.range n, (Real.log (1 + 1 / x i) - Real.log (1 + 1 / y i)) = 0 := by
  have step : ∀ i, Real.log (x (i + 1)) - Real.log (x i)
      = (k i : ℝ) * Real.log (9 / 8) - (l i : ℝ) * Real.log (4 / 3)
        + (Real.log (1 + 1 / x i) - Real.log (1 + 1 / y i)) :=
    fun i => step_log (hxp i) (hyp i) (hB i) (hA i)
  have hsum : ∑ i ∈ Finset.range n, (Real.log (x (i + 1)) - Real.log (x i)) = 0 := by
    have h := Finset.sum_range_sub (fun i => Real.log (x i)) n
    simp only [hcyc, sub_self] at h
    exact h
  rw [← Finset.sum_add_distrib]
  exact Eq.trans (Finset.sum_congr rfl (fun i _ => (step i).symm)) hsum

theorem lambda_eq (K L : ℕ) :
    (K : ℝ) * Real.log (9 / 8) - (L : ℝ) * Real.log (4 / 3)
      = -(((3 * K + 2 * L : ℕ) : ℝ) * Real.log 2 - ((2 * K + L : ℕ) : ℝ) * Real.log 3) := by
  have h98 : Real.log (9 / 8) = 2 * Real.log 3 - 3 * Real.log 2 := by
    rw [show (9 / 8 : ℝ) = 3 ^ 2 / 2 ^ 3 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have h43 : Real.log (4 / 3) = 2 * Real.log 2 - Real.log 3 := by
    rw [show (4 / 3 : ℝ) = 2 ^ 2 / 3 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    ring
  rw [h98, h43]
  push_cast
  ring

/-- Rhins Schranke (1987, Formel (7)), hier nur als SICHTBARE HYPOTHESE:
`H^(-13.3) ≤ |p log 2 − q log 3|` für `H = max p q ≥ 2`. Nicht bewiesen. -/
def RhinBound1987 : Prop :=
  ∀ p q : ℕ, 2 ≤ max p q →
    ((max p q : ℕ) : ℝ) ^ (-(13.3 : ℝ)) ≤ |(p : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3|

theorem exclusion_of_rhin (hR : RhinBound1987) (p q : ℕ) (hpq : 2 ≤ max p q) (n : ℕ) (T : ℝ)
    (hT : 0 < T) (hpos : 0 < (p : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3)
    (hlt : (p : ℝ) * Real.log 2 - (q : ℝ) * Real.log 3 < (n : ℝ) / T) :
    T < ((max p q : ℕ) : ℝ) ^ (13.3 : ℝ) * n := by
  have hM : (0 : ℝ) < ((max p q : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < max p q)
  have hMc : 0 < ((max p q : ℕ) : ℝ) ^ (13.3 : ℝ) := Real.rpow_pos_of_pos hM _
  have h1 := hR p q hpq
  rw [abs_of_pos hpos, Real.rpow_neg hM.le] at h1
  have h2 : (((max p q : ℕ) : ℝ) ^ (13.3 : ℝ))⁻¹ < (n : ℝ) / T := lt_of_le_of_lt h1 hlt
  have h3 : (((max p q : ℕ) : ℝ) ^ (13.3 : ℝ))⁻¹ * T < n := (lt_div_iff₀ hT).mp h2
  calc T = ((max p q : ℕ) : ℝ) ^ (13.3 : ℝ) * ((((max p q : ℕ) : ℝ) ^ (13.3 : ℝ))⁻¹ * T) := by
        rw [← mul_assoc, mul_inv_cancel₀ hMc.ne', one_mul]
    _ < ((max p q : ℕ) : ℝ) ^ (13.3 : ℝ) * n := mul_lt_mul_of_pos_left h3 hMc

/-- Ausschlussungleichung für Zyklen: alle Täler `≥ T`, `n ≥ 1` Täler, jeder Schritt hat
mindestens einen B-Schritt. Unter `RhinBound1987` folgt `T < M^13.3 · n`, `M = max p q`. -/
theorem cycle_valley_bound (hR : RhinBound1987) (n : ℕ) (hn : 0 < n)
    (x y : ℕ → ℝ) (k l : ℕ → ℕ) (T : ℝ) (hT : 0 < T)
    (hxT : ∀ i, T ≤ x i) (hyp : ∀ i, 0 < y i) (hk : ∀ i, 1 ≤ k i)
    (hB : ∀ i, y i + 1 = (9 / 8 : ℝ) ^ (k i) * (x i + 1))
    (hA : ∀ i, x (i + 1) = (3 / 4 : ℝ) ^ (l i) * y i)
    (hcyc : x n = x 0)
    (hM : 2 ≤ max (3 * (∑ i ∈ Finset.range n, k i) + 2 * (∑ i ∈ Finset.range n, l i))
                  (2 * (∑ i ∈ Finset.range n, k i) + (∑ i ∈ Finset.range n, l i))) :
    T < ((max (3 * (∑ i ∈ Finset.range n, k i) + 2 * (∑ i ∈ Finset.range n, l i))
              (2 * (∑ i ∈ Finset.range n, k i) + (∑ i ∈ Finset.range n, l i)) : ℕ) : ℝ)
          ^ (13.3 : ℝ) * n := by
  have hxp : ∀ i, 0 < x i := fun i => lt_of_lt_of_le hT (hxT i)
  obtain ⟨K, hK⟩ : ∃ K, K = ∑ i ∈ Finset.range n, k i := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = ∑ i ∈ Finset.range n, l i := ⟨_, rfl⟩
  rw [← hK, ← hL] at hM ⊢
  have hsum := cycle_log_sum x y k l n hxp hyp hB hA hcyc
  have hKL : ∑ i ∈ Finset.range n,
      ((k i : ℝ) * Real.log (9 / 8) - (l i : ℝ) * Real.log (4 / 3))
      = (K : ℝ) * Real.log (9 / 8) - (L : ℝ) * Real.log (4 / 3) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    simp [hK, hL, Nat.cast_sum]
  rw [hKL, lambda_eq K L] at hsum
  set Λ : ℝ := ((3 * K + 2 * L : ℕ) : ℝ) * Real.log 2 - ((2 * K + L : ℕ) : ℝ) * Real.log 3
    with hΛ
  have hΛsum : Λ = ∑ i ∈ Finset.range n, (Real.log (1 + 1 / x i) - Real.log (1 + 1 / y i)) := by
    linarith
  have hne : (Finset.range n).Nonempty := Finset.nonempty_range_iff.mpr hn.ne'
  have hpos : 0 < Λ := by
    rw [hΛsum]
    apply Finset.sum_pos _ hne
    intro i _
    have hpow : (1 : ℝ) < (9 / 8 : ℝ) ^ (k i) :=
      one_lt_pow₀ (by norm_num) (by have := hk i; omega)
    have hx1 : 0 < x i + 1 := by linarith [hxp i]
    have hlt : x i + 1 < y i + 1 := by
      rw [hB i]; nlinarith [mul_lt_mul_of_pos_right hpow hx1]
    have hxy : x i < y i := by linarith
    have h1 : 1 / y i < 1 / x i := one_div_lt_one_div_of_lt (hxp i) hxy
    have h0 : 0 < 1 + 1 / y i := by have := one_div_pos.mpr (hyp i); linarith
    have := Real.log_lt_log h0 (by linarith : 1 + 1 / y i < 1 + 1 / x i)
    linarith
  have hlt1 : Λ < ∑ i ∈ Finset.range n, 1 / x i := by
    rw [hΛsum]
    exact Finset.sum_lt_sum_of_nonempty hne (fun i _ => log_gap_lt (hxp i) (hyp i))
  have hle : ∑ i ∈ Finset.range n, 1 / x i ≤ (n : ℝ) / T := by
    have := Finset.sum_le_card_nsmul (Finset.range n) (fun i => 1 / x i) (1 / T)
      (fun i _ => one_div_le_one_div_of_le hT (hxT i))
    simp only [Finset.card_range, nsmul_eq_mul] at this
    calc ∑ i ∈ Finset.range n, 1 / x i ≤ (n : ℝ) * (1 / T) := this
      _ = (n : ℝ) / T := by ring
  exact exclusion_of_rhin hR (3 * K + 2 * L) (2 * K + L) hM n T hT hpos (lt_of_lt_of_le hlt1 hle)

end Collatz414
