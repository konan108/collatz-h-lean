module

public import Mathlib
public import Collatz.HeightProp
public import Collatz.HeightPropH4
public import Collatz.HeightPropBridge

set_option linter.style.header false

/-!
# Höhenfortpflanzung, Teil 4: Talschranke aus langen Läufen

* `valley_floor`: liegt ein B-Lauf der Länge `≥ K` höchstens `h` Laufabstände vor einem Tal,
  so ist dieses Tal `≥ (9^K − 1)^(α^h)`, `α = log_4 3`.
* `valley_at_long_run`, `valley_floor0`: auch das Tal am langen Lauf selbst (`d = 0`, `h ≥ 1`),
  über `9^α ≤ 6` und `6^K < 8^K`.
* `cycle_long_run_bound`: unter `RhinBound1987` folgt für jeden solchen Zyklus
  `(9^K − 1)^(α^h) < M^13.3 · n`.
* `cycle_long_run_bound_M`: wegen `n ≤ Σ k ≤ M` sogar `(9^K − 1)^(α^h) < M^14.3`.
* `no_cycle_of_long_runs`: gilt `M^14.3 ≤ (9^K − 1)^(α^h)`, gibt es keinen solchen Zyklus.
* `cycleM_le_two_q`, `two_le_cycleM`, `no_cycle_of_long_runs_q`: `M ≤ 2q` (`q = 2Σk + Σl`) und
  `M ≥ 2` folgen automatisch, die Hypothese `hM` entfällt.

Die Talbedingung `hlong` und die Talschranke werden nur für `i < n` verlangt. Keine Axiome, kein sorry. Rhins Schranke bleibt Hypothese.
-/

@[expose] public section

namespace Collatz414

/-- `M = max p q` mit `p = 3 Σk + 2 Σl`, `q = 2 Σk + Σl`. -/
def cycleM (n : ℕ) (k l : ℕ → ℕ) : ℕ :=
  max (3 * (∑ i ∈ Finset.range n, k i) + 2 * (∑ i ∈ Finset.range n, l i))
    (2 * (∑ i ∈ Finset.range n, k i) + (∑ i ∈ Finset.range n, l i))

theorem cycleM_eq (n : ℕ) (k l : ℕ → ℕ) :
    cycleM n k l = 3 * (∑ i ∈ Finset.range n, k i) + 2 * (∑ i ∈ Finset.range n, l i) := by
  unfold cycleM; omega

/-- `M ≤ 2q` mit `q = 2 Σk + Σl`. -/
theorem cycleM_le_two_q (n : ℕ) (k l : ℕ → ℕ) :
    cycleM n k l ≤ 2 * (2 * (∑ i ∈ Finset.range n, k i) + (∑ i ∈ Finset.range n, l i)) := by
  rw [cycleM_eq]; omega

/-- Für `n ≥ 1` und `k i ≥ 1` ist `M ≥ 2` automatisch. -/
theorem two_le_cycleM (n : ℕ) (hn : 0 < n) (k l : ℕ → ℕ) (hk : ∀ i, 1 ≤ k i) :
    2 ≤ cycleM n k l := by
  have hnk : n ≤ ∑ i ∈ Finset.range n, k i := by
    have := Finset.card_nsmul_le_sum (Finset.range n) k 1 (fun i _ => hk i)
    simpa using this
  rw [cycleM_eq]; omega

theorem nine_pow_sub_one_ge_one {K : ℕ} (hK1 : 1 ≤ K) : (1 : ℝ) ≤ (9 : ℝ) ^ K - 1 := by
  have h9N : 9 ^ 1 ≤ 9 ^ K := Nat.pow_le_pow_right (by norm_num) hK1
  have h9 : (9 : ℝ) ^ 1 ≤ 9 ^ K := by exact_mod_cast h9N
  norm_num at h9
  linarith

/-- Talschranke: Tal `d + 1 ≤ h` Laufabstände nach einem B-Lauf der Länge `≥ K`. -/
theorem valley_floor (x y k l : ℕ → ℕ) (hB : ∀ i, BRun (k i) (x i) (y i))
    (hA : ∀ i, ARun (l i) (y i) (x (i + 1))) (hpos : ∀ i, 0 < x i)
    (K h : ℕ) (hK1 : 1 ≤ K) (j d : ℕ) (hd : d + 1 ≤ h) (hKj : K ≤ k j) :
    ((9 : ℝ) ^ K - 1) ^ ((Real.logb 4 3) ^ h) ≤ (x (j + (d + 1)) : ℝ) := by
  have hv := valley_after_long_run (fun e => x (j + e)) (fun e => y (j + e))
    (fun e => k (j + e)) (fun e => l (j + e)) (fun e => hB (j + e))
    (fun e => hA (j + e)) (fun e => hpos (j + e)) K hK1 (show K ≤ k (j + 0) from hKj) d
  have hexp : (Real.logb 4 3) ^ h ≤ (Real.logb 4 3) ^ (d + 1) :=
    pow_le_pow_of_le_one logb_four_three_nonneg logb_four_three_le_one hd
  exact le_trans (Real.rpow_le_rpow_of_exponent_le (nine_pow_sub_one_ge_one hK1) hexp) hv

/-- `9^α ≤ 6` für `α = log_4 3` (aus `3^5 < 2^8`). -/
theorem nine_rpow_alpha_le_six : (9 : ℝ) ^ (Real.logb 4 3) ≤ 6 := by
  have ha : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have h58 : 5 * Real.log 3 < 8 * Real.log 2 := by
    have := Real.log_lt_log (by norm_num : (0 : ℝ) < 3 ^ 5) (by norm_num : (3 : ℝ) ^ 5 < 2 ^ 8)
    simp only [Real.log_pow] at this
    push_cast at this
    linarith
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have h9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have key : Real.log 9 * Real.logb 4 3 ≤ Real.log 6 := by
    rw [Real.logb, h4, h9, h6]
    have e : 2 * Real.log 3 * (Real.log 3 / (2 * Real.log 2)) = Real.log 3 ^ 2 / Real.log 2 := by
      first | (field_simp; ring) | field_simp
    rw [e, div_le_iff₀ ha]
    nlinarith [mul_pos (by linarith : 0 < 8 * Real.log 2 - 5 * Real.log 3)
      (by linarith : 0 < Real.log 3 + 0.6 * Real.log 2)]
  calc (9 : ℝ) ^ (Real.logb 4 3) = Real.exp (Real.log 9 * Real.logb 4 3) :=
        Real.rpow_def_of_pos (by norm_num) _
    _ ≤ Real.exp (Real.log 6) := Real.exp_le_exp.mpr key
    _ = 6 := Real.exp_log (by norm_num)

/-- Das Tal am Beginn eines B-Laufs der Länge `≥ K` ist selbst `≥ (9^K − 1)^(α^h)`, `h ≥ 1`. -/
theorem valley_at_long_run {k x y K h : ℕ} (hB : BRun k x y) (hK1 : 1 ≤ K) (hK : K ≤ k)
    (hh : 1 ≤ h) : ((9 : ℝ) ^ K - 1) ^ ((Real.logb 4 3) ^ h) ≤ (x : ℝ) := by
  have hc1 := nine_pow_sub_one_ge_one hK1
  have hαh : (Real.logb 4 3) ^ h ≤ Real.logb 4 3 := by
    simpa using pow_le_pow_of_le_one logb_four_three_nonneg logb_four_three_le_one hh
  have h68N : 6 ^ K < 8 ^ K := Nat.pow_lt_pow_left (by norm_num) (by omega)
  have h68 : (6 : ℝ) ^ K + 1 ≤ 8 ^ K := by exact_mod_cast h68N
  have h8N : 8 ^ K ≤ x + 1 :=
    le_trans (Nat.pow_le_pow_right (by norm_num) hK) (bRun_lower hB).1
  have h8 : (8 : ℝ) ^ K ≤ (x : ℝ) + 1 := by exact_mod_cast h8N
  calc ((9 : ℝ) ^ K - 1) ^ ((Real.logb 4 3) ^ h)
      ≤ ((9 : ℝ) ^ K - 1) ^ (Real.logb 4 3) := Real.rpow_le_rpow_of_exponent_le hc1 hαh
    _ ≤ ((9 : ℝ) ^ K) ^ (Real.logb 4 3) :=
        Real.rpow_le_rpow (by linarith) (by linarith) logb_four_three_nonneg
    _ = ((9 : ℝ) ^ (Real.logb 4 3)) ^ K := by
        rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num)]
    _ ≤ (6 : ℝ) ^ K := pow_le_pow_left₀ (by positivity) nine_rpow_alpha_le_six K
    _ ≤ (x : ℝ) := by linarith

/-- Talschranke für alle Abstände `0 ≤ d ≤ h` (`h ≥ 1`). -/
theorem valley_floor0 (x y k l : ℕ → ℕ) (hB : ∀ i, BRun (k i) (x i) (y i))
    (hA : ∀ i, ARun (l i) (y i) (x (i + 1))) (hpos : ∀ i, 0 < x i)
    (K h : ℕ) (hK1 : 1 ≤ K) (hh : 1 ≤ h) (j d : ℕ) (hd : d ≤ h) (hKj : K ≤ k j) :
    ((9 : ℝ) ^ K - 1) ^ ((Real.logb 4 3) ^ h) ≤ (x (j + d) : ℝ) := by
  cases d with
  | zero => exact valley_at_long_run (hB j) hK1 hKj hh
  | succ e => exact valley_floor x y k l hB hA hpos K h hK1 j e hd hKj

/-- Zyklusschranke: jedes Tal liegt höchstens `h` Laufabstände hinter einem Lauf `≥ K`. -/
theorem cycle_long_run_bound (hR : RhinBound1987) (n : ℕ) (hn : 0 < n)
    (x y k l : ℕ → ℕ) (hB : ∀ i, BRun (k i) (x i) (y i))
    (hA : ∀ i, ARun (l i) (y i) (x (i + 1)))
    (hk : ∀ i, 1 ≤ k i) (hcyc : x n = x 0) (hpos : ∀ i, 0 < x i)
    (K h : ℕ) (hK1 : 1 ≤ K) (hh : 1 ≤ h)
    (hlong : ∀ i, i < n → ∃ j d, d ≤ h ∧ K ≤ k j ∧ x (j + d) = x i)
    :
    ((9 : ℝ) ^ K - 1) ^ ((Real.logb 4 3) ^ h) < ((cycleM n k l : ℕ) : ℝ) ^ (13.3 : ℝ) * n := by
  have hT : 0 < ((9 : ℝ) ^ K - 1) ^ ((Real.logb 4 3) ^ h) :=
    Real.rpow_pos_of_pos (by linarith [nine_pow_sub_one_ge_one hK1]) _
  have hxT : ∀ i, i < n → ((9 : ℝ) ^ K - 1) ^ ((Real.logb 4 3) ^ h) ≤ (x i : ℝ) := by
    intro i hi
    obtain ⟨j, d, hd, hKj, hx⟩ := hlong i hi
    rw [← hx]
    exact valley_floor0 x y k l hB hA hpos K h hK1 hh j d hd hKj
  have hM := two_le_cycleM n hn k l hk
  exact cycle_nat_bound hR n hn x y k l hB hA hk hcyc hpos _ hT hxT hM

private theorem cycle_bound_le_M_pow (n : ℕ) (hn : 0 < n) (k l : ℕ → ℕ)
    (hk : ∀ i, 1 ≤ k i) :
    (cycleM n k l : ℝ) ^ (13.3 : ℝ) * n ≤ (cycleM n k l : ℝ) ^ (14.3 : ℝ) := by
  have hM := two_le_cycleM n hn k l hk
  have hnk : n ≤ ∑ i ∈ Finset.range n, k i := by
    have := Finset.card_nsmul_le_sum (Finset.range n) k 1 (fun i _ => hk i)
    simpa using this
  have hnM : n ≤ cycleM n k l := by
    unfold cycleM
    exact le_trans (by omega) (le_max_right _ _)
  have hnM' : (n : ℝ) ≤ (cycleM n k l : ℝ) := by exact_mod_cast hnM
  have hMpos : (0 : ℝ) < (cycleM n k l : ℝ) := by exact_mod_cast (by omega : 0 < cycleM n k l)
  calc ((cycleM n k l : ℕ) : ℝ) ^ (13.3 : ℝ) * n
      ≤ ((cycleM n k l : ℕ) : ℝ) ^ (13.3 : ℝ) * (cycleM n k l : ℝ) :=
        mul_le_mul_of_nonneg_left hnM' (Real.rpow_nonneg hMpos.le _)
    _ = ((cycleM n k l : ℕ) : ℝ) ^ (14.3 : ℝ) := by
        rw [← Real.rpow_add_one hMpos.ne']
        norm_num

/-- Wegen `n ≤ Σ k ≤ M`: Schranke nur in `M`. -/
theorem cycle_long_run_bound_M (hR : RhinBound1987) (n : ℕ) (hn : 0 < n)
    (x y k l : ℕ → ℕ) (hB : ∀ i, BRun (k i) (x i) (y i))
    (hA : ∀ i, ARun (l i) (y i) (x (i + 1)))
    (hk : ∀ i, 1 ≤ k i) (hcyc : x n = x 0) (hpos : ∀ i, 0 < x i)
    (K h : ℕ) (hK1 : 1 ≤ K) (hh : 1 ≤ h)
    (hlong : ∀ i, i < n → ∃ j d, d ≤ h ∧ K ≤ k j ∧ x (j + d) = x i)
    :
    ((9 : ℝ) ^ K - 1) ^ ((Real.logb 4 3) ^ h) < ((cycleM n k l : ℕ) : ℝ) ^ (14.3 : ℝ) := by
  exact lt_of_lt_of_le (cycle_long_run_bound hR n hn x y k l hB hA hk hcyc hpos K h hK1 hh hlong)
    (cycle_bound_le_M_pow n hn k l hk)

/-- Ausschluss: Ist `M^14.3 ≤ (9^K − 1)^(α^h)`, gibt es keinen Zyklus dieser Form. -/
theorem no_cycle_of_long_runs (hR : RhinBound1987) (n : ℕ) (hn : 0 < n)
    (x y k l : ℕ → ℕ) (hB : ∀ i, BRun (k i) (x i) (y i))
    (hA : ∀ i, ARun (l i) (y i) (x (i + 1)))
    (hk : ∀ i, 1 ≤ k i) (hcyc : x n = x 0) (hpos : ∀ i, 0 < x i)
    (K h : ℕ) (hK1 : 1 ≤ K) (hh : 1 ≤ h)
    (hlong : ∀ i, i < n → ∃ j d, d ≤ h ∧ K ≤ k j ∧ x (j + d) = x i)
    (hbig : ((cycleM n k l : ℕ) : ℝ) ^ (14.3 : ℝ) ≤ ((9 : ℝ) ^ K - 1) ^ ((Real.logb 4 3) ^ h)) :
    False :=
  absurd hbig (not_le.mpr
    (cycle_long_run_bound_M hR n hn x y k l hB hA hk hcyc hpos K h hK1 hh hlong))

/-- Fassung in `q = 2 Σk + Σl`: Ist `(2q)^14.3 ≤ (9^K − 1)^(α^h)`, gibt es keinen solchen Zyklus. -/
theorem no_cycle_of_long_runs_q (hR : RhinBound1987) (n : ℕ) (hn : 0 < n)
    (x y k l : ℕ → ℕ) (hB : ∀ i, BRun (k i) (x i) (y i))
    (hA : ∀ i, ARun (l i) (y i) (x (i + 1)))
    (hk : ∀ i, 1 ≤ k i) (hcyc : x n = x 0) (hpos : ∀ i, 0 < x i)
    (K h : ℕ) (hK1 : 1 ≤ K) (hh : 1 ≤ h)
    (hlong : ∀ i, i < n → ∃ j d, d ≤ h ∧ K ≤ k j ∧ x (j + d) = x i)
    (hbig : (((2 * (2 * (∑ i ∈ Finset.range n, k i) + (∑ i ∈ Finset.range n, l i)) : ℕ) : ℝ)
        ^ (14.3 : ℝ)) ≤ ((9 : ℝ) ^ K - 1) ^ ((Real.logb 4 3) ^ h)) :
    False :=
  no_cycle_of_long_runs hR n hn x y k l hB hA hk hcyc hpos K h hK1 hh hlong
    (le_trans (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast cycleM_le_two_q n k l) (by norm_num)) hbig)

/-- Am minimalen Blockstart sind alle Läufe im rückwärts gerichteten Fenster kurz.
Der Abstand null bezeichnet den dort beginnenden B-Lauf. Die Gleichheit der Talwerte
erlaubt die Anwendung über die Periodengrenze hinweg. -/
theorem short_run_at_minimum_q (hR : RhinBound1987) (n : ℕ) (hn : 0 < n)
    (x y k l : ℕ → ℕ) (hB : ∀ i, BRun (k i) (x i) (y i))
    (hA : ∀ i, ARun (l i) (y i) (x (i + 1)))
    (hk : ∀ i, 1 ≤ k i) (hcyc : x n = x 0) (hpos : ∀ i, 0 < x i)
    (K h : ℕ) (hK1 : 1 ≤ K) (hh : 1 ≤ h)
    (hbig : (((2 * (2 * (∑ i ∈ Finset.range n, k i) + (∑ i ∈ Finset.range n, l i)) : ℕ) : ℝ)
        ^ (14.3 : ℝ)) ≤ ((9 : ℝ) ^ K - 1) ^ ((Real.logb 4 3) ^ h))
    (i : Fin n) (hmin : ∀ a < n, x i ≤ x a)
    (j d : ℕ) (hd : d ≤ h) (hend : x (j + d) = x i) : k j < K := by
  by_contra! hlong
  have hf := valley_floor0 x y k l hB hA hpos K h hK1 hh j d hd hlong
  rw [hend] at hf
  have hupper := cycle_nat_bound hR n hn x y k l hB hA hk hcyc hpos (x i : ℝ)
    (by exact_mod_cast hpos i) (fun a ha => by exact_mod_cast hmin a ha)
    (two_le_cycleM n hn k l hk)
  have hMq : (cycleM n k l : ℝ) ^ (14.3 : ℝ) ≤
      (((2 * (2 * (∑ i ∈ Finset.range n, k i) + (∑ i ∈ Finset.range n, l i)) : ℕ) : ℝ)
        ^ (14.3 : ℝ)) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast cycleM_le_two_q n k l) (by norm_num)
  exact (not_lt_of_ge (le_trans (le_trans hMq hbig) hf))
    (lt_of_lt_of_le hupper (cycle_bound_le_M_pow n hn k l hk))

end Collatz414
