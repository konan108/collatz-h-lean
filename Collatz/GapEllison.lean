module

public import Mathlib
public import Collatz.TwoPairWeak

set_option linter.style.header false

/-!
# Herkunft von `QuarterGap 9`: Ellisons Abschätzung als sichtbare Hypothese

Ellison (1971) zeigt: |2^x − 3^y| > 2^x · e^(−x/10) für alle positiven ganzen x, y mit
x ∉ S = {1, …, 11, 13, 14, 16, 19, 27}. Der Beweis stützt sich auf Bakers Schranken für
Linearformen in Logarithmen und auf Kettenbrüche.

Quelle: W. J. Ellison, On a theorem of S. Sivasankaranarayana Pillai, Séminaire de théorie
des nombres de Bordeaux (1970–1971), exposé no. 12 (numdam: STNB_1970-1971____A10_0).

Hier wird nur der für uns nötige Teil x ≥ 28, y ≥ 1 als Hypothese `EllisonBound`
übergeben (kein Axiom). Daraus folgt `QuarterGap 9`:
* 9 ≤ p ≤ 27: endliche Prüfung `quarterSmall` per `decide +kernel`;
* q = 0: elementar, 2^p − 1 ≥ 2^(p−1);
* q ≥ 1, p ≥ 28: Ellison und log 2 > 2/5, also (2^p·e^(−p/10))^4 ≥ 8^p.

Folgerung: Unter `EllisonBound` gibt es keinen positiven H-Zyklus mit genau einem oder
genau zwei Laufpaaren (alle Exponenten, alle Rotationen).
-/

@[expose] public section

namespace Collatz414

/-- Ellisons Abschätzung, eingeschränkt auf x ≥ 28 und y ≥ 1. -/
def EllisonBound : Prop :=
  ∀ x y : ℕ, 28 ≤ x → 1 ≤ y →
    (2:ℝ) ^ x * Real.exp (-(x:ℝ) / 10) < |(2:ℝ) ^ x - 3 ^ y|

/-- Endlicher Bereich 9 ≤ p ≤ 27 (dort ist q < p). -/
theorem quarterSmall : ∀ p q : Fin 28, 9 ≤ p.val → 3 ^ q.val < 2 ^ p.val →
    8 ^ p.val ≤ (2 ^ p.val - 3 ^ q.val) ^ 4 := by
  decide +kernel

theorem exp_two_fifths_le (p : ℕ) : Real.exp (2 / 5 * (p:ℝ)) ≤ 2 ^ p := by
  have hl : (2:ℝ) / 5 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hp0 : (0:ℝ) ≤ p := Nat.cast_nonneg p
  calc Real.exp (2 / 5 * (p:ℝ)) ≤ Real.exp ((p:ℝ) * Real.log 2) :=
        Real.exp_le_exp.mpr (by nlinarith)
    _ = 2 ^ p := by rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]

theorem ellison_quarter (hE : EllisonBound) : QuarterGap 9 := by
  intro p q hp hq
  by_cases hp28 : p ≤ 27
  · have hqp : q < p := by
      by_contra hc
      have h1 := Nat.pow_le_pow_left (show 2 ≤ 3 by norm_num) p
      have h2 := Nat.pow_le_pow_right (show 0 < 3 by norm_num) (not_lt.mp hc)
      omega
    exact quarterSmall ⟨p, by omega⟩ ⟨q, by omega⟩ hp hq
  rw [not_le] at hp28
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
    calc 8 ^ p = 2 ^ (3 * p) := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ (4 * (p - 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (2 ^ (p - 1)) ^ 4 := by rw [← pow_mul, mul_comm]
      _ ≤ (2 ^ p - 1) ^ 4 := Nat.pow_le_pow_left h1 4
  · -- q ≥ 1, p ≥ 28
    have hE' := hE p q (by omega) hq1
    have hpos : (0:ℝ) < (2:ℝ) ^ p - 3 ^ q := by
      have : ((3 ^ q : ℕ) : ℝ) < ((2 ^ p : ℕ) : ℝ) := by exact_mod_cast hq
      push_cast at this
      linarith
    rw [abs_of_pos hpos] at hE'
    have hE0 : 0 ≤ (2:ℝ) ^ p * Real.exp (-(p:ℝ) / 10) := by positivity
    have h4 : ((2:ℝ) ^ p * Real.exp (-(p:ℝ) / 10)) ^ 4 ≤ ((2:ℝ) ^ p - 3 ^ q) ^ 4 :=
      pow_le_pow_left₀ hE0 hE'.le 4
    have hexp : Real.exp (-(p:ℝ) / 10) ^ 4 = Real.exp (-(2 / 5) * (p:ℝ)) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    have key := exp_two_fifths_le p
    have hinv : Real.exp (-(2 / 5) * (p:ℝ)) * Real.exp (2 / 5 * (p:ℝ)) = 1 := by
      have e0 : -(2 / 5) * (p:ℝ) + 2 / 5 * (p:ℝ) = 0 := by ring
      rw [← Real.exp_add, e0, Real.exp_zero]
    have hreal : (8:ℝ) ^ p ≤ ((2:ℝ) ^ p - 3 ^ q) ^ 4 :=
      calc (8:ℝ) ^ p = ((2:ℝ) ^ p) ^ 3 * 1 := by
            rw [mul_one, ← pow_mul, mul_comm, pow_mul]
            norm_num
        _ = ((2:ℝ) ^ p) ^ 3 * (Real.exp (2 / 5 * (p:ℝ)) * Real.exp (-(2 / 5) * (p:ℝ))) := by
            rw [mul_comm (Real.exp _), hinv]
        _ ≤ ((2:ℝ) ^ p) ^ 3 * ((2:ℝ) ^ p * Real.exp (-(2 / 5) * (p:ℝ))) := by gcongr
        _ = ((2:ℝ) ^ p * Real.exp (-(p:ℝ) / 10)) ^ 4 := by rw [mul_pow, hexp]; ring
        _ ≤ ((2:ℝ) ^ p - 3 ^ q) ^ 4 := h4
    have hcast : ((8 ^ p : ℕ) : ℝ) ≤ (((2 ^ p - 3 ^ q) ^ 4 : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hq.le]
      exact hreal
    exact_mod_cast hcast

/-- Unter Ellisons Abschätzung: kein positiver H-Zyklus mit zwei Laufpaaren. -/
theorem noHCycle2_ellison (hE : EllisonBound) {i j k l y : ℕ} {u v : List Bool}
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (hw : u ++ v = pairW i j ++ pairW k l) (h : Trace (v ++ u) y y) : False :=
  noHCycle2_weak (ellison_quarter hE) hi hj hk hl hw h

/-- Unter Ellisons Abschätzung: kein positiver H-Zyklus mit einem Laufpaar. -/
theorem noHCycleAB_ellison (hE : EllisonBound) {a b y : ℕ} {u v : List Bool}
    (ha : 0 < a) (hb : 0 < b)
    (hw : u ++ v = wordAB a b) (h : Trace (v ++ u) y y) : False :=
  noHCycleAB_quarter (ellison_quarter hE) ha hb hw h

end Collatz414
