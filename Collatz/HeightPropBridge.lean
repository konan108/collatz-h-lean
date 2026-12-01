module

public import Mathlib
public import Collatz.HeightProp
public import Collatz.HeightPropH4

set_option linter.style.header false

/-!
# Höhenfortpflanzung, Teil 3: Brücke von `BRun`/`ARun` zu reellen Zyklusfolgen

* `bRun_real`: `y + 1 = (9/8)^k (x + 1)` in `ℝ`.
* `aRun_real`: `x = (3/4)^l y` in `ℝ`.
* `cycle_nat_bound`: `cycle_valley_bound` für natürliche Zyklusfolgen mit legalen Läufen,
  unter der sichtbaren Hypothese `RhinBound1987`.

Keine Axiome, kein sorry.
-/

@[expose] public section

namespace Collatz414

theorem bRun_real {k x y : ℕ} (h : BRun k x y) :
    (y : ℝ) + 1 = (9 / 8 : ℝ) ^ k * ((x : ℝ) + 1) := by
  have hm := bRun_mul k x y h
  have hm' : (8 : ℝ) ^ k * ((y : ℝ) + 1) = 9 ^ k * ((x : ℝ) + 1) := by exact_mod_cast hm
  have h8 : (0 : ℝ) < 8 ^ k := by positivity
  rw [div_pow, div_mul_eq_mul_div, eq_div_iff h8.ne']
  first | linarith | nlinarith [hm']

theorem aRun_real {l y x : ℕ} (h : ARun l y x) :
    (x : ℝ) = (3 / 4 : ℝ) ^ l * (y : ℝ) := by
  have hm := aRun_mul l y x h
  have hm' : (4 : ℝ) ^ l * (x : ℝ) = 3 ^ l * (y : ℝ) := by exact_mod_cast hm
  have h4 : (0 : ℝ) < 4 ^ l := by positivity
  rw [div_pow, div_mul_eq_mul_div, eq_div_iff h4.ne']
  first | linarith | nlinarith [hm']

theorem cycle_nat_bound (hR : RhinBound1987) (n : ℕ) (hn : 0 < n)
    (x y k l : ℕ → ℕ) (hB : ∀ i, BRun (k i) (x i) (y i))
    (hA : ∀ i, ARun (l i) (y i) (x (i + 1)))
    (hk : ∀ i, 1 ≤ k i) (hcyc : x n = x 0) (hpos : ∀ i, 0 < x i)
    (T : ℝ) (hT : 0 < T) (hxT : ∀ i, i < n → T ≤ (x i : ℝ))
    (hM : 2 ≤ max (3 * (∑ i ∈ Finset.range n, k i) + 2 * (∑ i ∈ Finset.range n, l i))
                  (2 * (∑ i ∈ Finset.range n, k i) + (∑ i ∈ Finset.range n, l i))) :
    T < ((max (3 * (∑ i ∈ Finset.range n, k i) + 2 * (∑ i ∈ Finset.range n, l i))
              (2 * (∑ i ∈ Finset.range n, k i) + (∑ i ∈ Finset.range n, l i)) : ℕ) : ℝ)
          ^ (13.3 : ℝ) * n := by
  have hy : ∀ i, 0 < (y i : ℝ) := by
    intro i
    have h1 := bRun_le _ _ _ (hB i)
    have h2 := hpos i
    exact_mod_cast (by omega : 0 < y i)
  have hc : ((x n : ℕ) : ℝ) = (x 0 : ℝ) := by rw [hcyc]
  exact cycle_valley_bound hR n hn (fun i => (x i : ℝ)) (fun i => (y i : ℝ)) k l T hT (fun i => Nat.cast_pos.mpr (hpos i)) hxT hy hk
    (fun i => bRun_real (hB i)) (fun i => aRun_real (hA i)) hc hM

end Collatz414
