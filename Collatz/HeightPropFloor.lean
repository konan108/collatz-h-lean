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
* `cycle_long_run_bound`: unter `RhinBound1987` folgt für jeden solchen Zyklus
  `(9^K − 1)^(α^h) < M^13.3 · n`.
* `cycle_long_run_bound_M`: wegen `n ≤ Σ k ≤ M` sogar `(9^K − 1)^(α^h) < M^14.3`.
* `no_cycle_of_long_runs`: gilt `M^14.3 ≤ (9^K − 1)^(α^h)`, gibt es keinen solchen Zyklus.

Die Talbedingung `hlong` wird für alle Indizes verlangt (bei periodischen Zyklusfolgen
gleichwertig zu `i < n`). Keine Axiome, kein sorry. Rhins Schranke bleibt Hypothese.
-/

@[expose] public section

namespace Collatz414

/-- `M = max p q` mit `p = 3 Σk + 2 Σl`, `q = 2 Σk + Σl`. -/
def cycleM (n : ℕ) (k l : ℕ → ℕ) : ℕ :=
  max (3 * (∑ i ∈ Finset.range n, k i) + 2 * (∑ i ∈ Finset.range n, l i))
    (2 * (∑ i ∈ Finset.range n, k i) + (∑ i ∈ Finset.range n, l i))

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

/-- Zyklusschranke: jedes Tal liegt höchstens `h` Laufabstände hinter einem Lauf `≥ K`. -/
theorem cycle_long_run_bound (hR : RhinBound1987) (n : ℕ) (hn : 0 < n)
    (x y k l : ℕ → ℕ) (hB : ∀ i, BRun (k i) (x i) (y i))
    (hA : ∀ i, ARun (l i) (y i) (x (i + 1)))
    (hk : ∀ i, 1 ≤ k i) (hcyc : x n = x 0) (hpos : ∀ i, 0 < x i)
    (K h : ℕ) (hK1 : 1 ≤ K)
    (hlong : ∀ i, ∃ j d, d + 1 ≤ h ∧ K ≤ k j ∧ x (j + (d + 1)) = x i)
    (hM : 2 ≤ cycleM n k l) :
    ((9 : ℝ) ^ K - 1) ^ ((Real.logb 4 3) ^ h) < ((cycleM n k l : ℕ) : ℝ) ^ (13.3 : ℝ) * n := by
  have hT : 0 < ((9 : ℝ) ^ K - 1) ^ ((Real.logb 4 3) ^ h) :=
    Real.rpow_pos_of_pos (by linarith [nine_pow_sub_one_ge_one hK1]) _
  have hxT : ∀ i, ((9 : ℝ) ^ K - 1) ^ ((Real.logb 4 3) ^ h) ≤ (x i : ℝ) := by
    intro i
    obtain ⟨j, d, hd, hKj, hx⟩ := hlong i
    rw [← hx]
    exact valley_floor x y k l hB hA hpos K h hK1 j d hd hKj
  exact cycle_nat_bound hR n hn x y k l hB hA hk hcyc hpos _ hT hxT hM

/-- Wegen `n ≤ Σ k ≤ M`: Schranke nur in `M`. -/
theorem cycle_long_run_bound_M (hR : RhinBound1987) (n : ℕ) (hn : 0 < n)
    (x y k l : ℕ → ℕ) (hB : ∀ i, BRun (k i) (x i) (y i))
    (hA : ∀ i, ARun (l i) (y i) (x (i + 1)))
    (hk : ∀ i, 1 ≤ k i) (hcyc : x n = x 0) (hpos : ∀ i, 0 < x i)
    (K h : ℕ) (hK1 : 1 ≤ K)
    (hlong : ∀ i, ∃ j d, d + 1 ≤ h ∧ K ≤ k j ∧ x (j + (d + 1)) = x i)
    (hM : 2 ≤ cycleM n k l) :
    ((9 : ℝ) ^ K - 1) ^ ((Real.logb 4 3) ^ h) < ((cycleM n k l : ℕ) : ℝ) ^ (14.3 : ℝ) := by
  have h1 := cycle_long_run_bound hR n hn x y k l hB hA hk hcyc hpos K h hK1 hlong hM
  have hnk : n ≤ ∑ i ∈ Finset.range n, k i := by
    have := Finset.card_nsmul_le_sum (Finset.range n) k 1 (fun i _ => hk i)
    simpa using this
  have hnM : n ≤ cycleM n k l := by
    unfold cycleM
    exact le_trans (by omega) (le_max_right _ _)
  have hnM' : (n : ℝ) ≤ (cycleM n k l : ℝ) := by exact_mod_cast hnM
  have hMpos : (0 : ℝ) < (cycleM n k l : ℝ) := by exact_mod_cast (by omega : 0 < cycleM n k l)
  calc ((9 : ℝ) ^ K - 1) ^ ((Real.logb 4 3) ^ h)
      < ((cycleM n k l : ℕ) : ℝ) ^ (13.3 : ℝ) * n := h1
    _ ≤ ((cycleM n k l : ℕ) : ℝ) ^ (13.3 : ℝ) * (cycleM n k l : ℝ) :=
        mul_le_mul_of_nonneg_left hnM' (Real.rpow_nonneg hMpos.le _)
    _ = ((cycleM n k l : ℕ) : ℝ) ^ (14.3 : ℝ) := by
        rw [← Real.rpow_add_one hMpos.ne']
        norm_num

/-- Ausschluss: Ist `M^14.3 ≤ (9^K − 1)^(α^h)`, gibt es keinen Zyklus dieser Form. -/
theorem no_cycle_of_long_runs (hR : RhinBound1987) (n : ℕ) (hn : 0 < n)
    (x y k l : ℕ → ℕ) (hB : ∀ i, BRun (k i) (x i) (y i))
    (hA : ∀ i, ARun (l i) (y i) (x (i + 1)))
    (hk : ∀ i, 1 ≤ k i) (hcyc : x n = x 0) (hpos : ∀ i, 0 < x i)
    (K h : ℕ) (hK1 : 1 ≤ K)
    (hlong : ∀ i, ∃ j d, d + 1 ≤ h ∧ K ≤ k j ∧ x (j + (d + 1)) = x i)
    (hM : 2 ≤ cycleM n k l)
    (hbig : ((cycleM n k l : ℕ) : ℝ) ^ (14.3 : ℝ) ≤ ((9 : ℝ) ^ K - 1) ^ ((Real.logb 4 3) ^ h)) :
    False :=
  absurd hbig (not_le.mpr
    (cycle_long_run_bound_M hR n hn x y k l hB hA hk hcyc hpos K h hK1 hlong hM))

end Collatz414
