module

public import Collatz.HMap

set_option linter.style.header false

/-!
# Rhins Ungleichung und Hilfssätze zu einem Blockpaar

* `RhinBound`: Rhins Ungleichung (Formel (7)) als Aussage, nur als Satzhypothese verwendet.
  Quelle: G. Rhin, Approximants de Padé et mesures effectives d'irrationalité,
  Séminaire de Théorie des Nombres Paris 1985–86, Progress in Math. 71 (1987),
  S. 155–164, Proposition auf S. 160, Formel (7).
* `onePairCutoff22`, `rhin_consequence`: genutzt von BlockSwap.
* `onePairFacts`: genutzt von OnePairWeak.

Der frühere Hauptsatz (noOnePairCycle, noHCycleAB_all(_rot) unter RhinBound, mit
oneBlockFinite83 per native_decide) ist entfernt (27.11.2026); ersetzt durch
OnePairWeak.noHCycleAB_weak, TwoPairWeak.noHCycleAB_quarter, GapEllison.noHCycleAB_ellison.
-/

@[expose] public section

namespace Collatz414

/-- Rhins Ungleichung (Formel (7)) als Aussage. -/
def RhinBound : Prop :=
  ∀ u₀ u₁ u₂ : ℤ, 2 ≤ max |u₁| |u₂| →
    ((max |u₁| |u₂| : ℤ) : ℝ) ^ (-(133 / 10 : ℝ)) ≤
      |(u₀ : ℝ) + (u₁ : ℝ) * Real.log 2 + (u₂ : ℝ) * Real.log 3|

/-! ### Ganzzahlige Schwelle (wie `onePairCutoff`, mit Faktor 22 statt 19) -/

-- Geschlossener Zahlenvergleich, vom Kern ausgewertet (früher native_decide).
private theorem cutoffBase22 :
    (22 * 83 : ℕ) ^ 133 < 2 ^ 133 * 3 ^ (10 * 83) := by
  decide +kernel

-- Zweiter geschlossener Zahlenvergleich für den Induktionsschritt.
private theorem cutoffFactor22 : (84 : ℕ) ^ 133 < 83 ^ 133 * 3 ^ 10 := by
  decide +kernel

theorem onePairCutoff22 {a : ℕ} (ha : 83 ≤ a) :
    (22 * a) ^ 133 < 2 ^ 133 * 3 ^ (10 * a) := by
  have advance (n : ℕ) (hn : 83 ≤ n)
      (ih : (22 * n) ^ 133 < 2 ^ 133 * 3 ^ (10 * n)) :
      (22 * (n + 1)) ^ 133 < 2 ^ 133 * 3 ^ (10 * (n + 1)) := by
    have hlinear : 83 * (22 * (n + 1)) ≤ 84 * (22 * n) := by
      omega
    have hpowers : 83 ^ 133 * (22 * (n + 1)) ^ 133 ≤
        84 ^ 133 * (22 * n) ^ 133 := by
      simpa only [mul_pow] using Nat.pow_le_pow_left hlinear 133
    have hscaled :
        83 ^ 133 * (22 * (n + 1)) ^ 133 <
          83 ^ 133 * (2 ^ 133 * 3 ^ (10 * (n + 1))) := by
      calc
        _ ≤ 84 ^ 133 * (22 * n) ^ 133 := hpowers
        _ ≤ (83 ^ 133 * 3 ^ 10) * (22 * n) ^ 133 :=
          Nat.mul_le_mul_right _ (Nat.le_of_lt cutoffFactor22)
        _ < (83 ^ 133 * 3 ^ 10) * (2 ^ 133 * 3 ^ (10 * n)) :=
          mul_lt_mul_of_pos_left ih (by positivity)
        _ = _ := by
          rw [Nat.mul_add, pow_add, Nat.mul_one]
          ac_rfl
    by_contra! h
    exact (not_lt_of_ge (Nat.mul_le_mul_left (83 ^ 133) h)) hscaled
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
  clear ha
  induction k with
  | zero => simpa only [Nat.add_zero] using cutoffBase22
  | succ k ih =>
      simpa only [Nat.add_succ] using advance (83 + k) (by omega) ih

/-! ### Elementare Fakten zu einem Blockpaar -/

private theorem eightLtNine'' {l : ℕ} (hl : 0 < l) : (8:ℕ)^l < 9^l := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hl)
  have hle : (8:ℕ)^t ≤ 9^t := Nat.pow_le_pow_left (by decide) t
  have hpos : 0 < (9:ℕ)^t := by positivity
  simp only [pow_succ]
  omega

theorem onePairFacts {a b x v : ℕ} (_ha : 0 < a) (hb : 0 < b)
    (h₁ : Run A a x v) (h₂ : Run B b v x) :
    gap a b * x = offset a b ∧ 0 < gap a b ∧ b < 3 * a := by
  have e := pairEquation h₁ h₂
  have hg : gap a b * x = offset a b := by
    unfold gap
    rw [Nat.sub_mul]
    unfold growth at e
    omega
  have hoff : 0 < offset a b := by
    have hp := eightLtNine'' hb
    have hpos : 0 < (9:ℕ)^b - 8^b := by omega
    unfold offset
    positivity
  have hd : 0 < gap a b := by
    by_contra! hz
    have hz' : gap a b = 0 := by omega
    rw [hz', zero_mul] at hg
    omega
  have bound : b < 3 * a := by
    by_contra! hh
    have hle := growth_ge_of_manyB hh
    unfold growth at hle
    unfold gap at hd
    omega
  exact ⟨hg, hd, bound⟩

/-! ### Logarithmus und Rhin -/

theorem rhin_consequence (hR : RhinBound) {p q a : ℕ} (hqp : q < p) (hp2 : 2 ≤ p)
    (hX : (3 : ℕ) ^ q < 2 ^ p) (hY : 2 ^ p * 3 ^ a < 3 ^ q * 3 ^ a + 3 ^ q) :
    (3^a)^10 < p^133 := by
  have hXr : (3:ℝ)^q < 2^p := by exact_mod_cast hX
  have hYr : (2:ℝ)^p * 3^a < 3^q * 3^a + 3^q := by exact_mod_cast hY
  have h3q : (0:ℝ) < 3^q := by positivity
  have h3a : (0:ℝ) < 3^a := by positivity
  have h2p : (0:ℝ) < 2^p := by positivity
  -- r = 2^p / 3^q liegt in (1, 1 + 3^(−a))
  have hr1 : 1 < (2:ℝ)^p / 3^q := by
    rw [one_lt_div h3q]
    exact hXr
  have hr2 : (2:ℝ)^p / 3^q - 1 < 1 / 3^a := by
    have key : (2:ℝ)^p / 3^q - 1 - 1 / 3^a =
        (2^p * 3^a - (3^q * 3^a + 3^q)) / (3^q * 3^a) := by
      field_simp
      ring
    have hneg : ((2:ℝ)^p * 3^a - (3^q * 3^a + 3^q)) / (3^q * 3^a) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by positivity)
    linarith
  -- Λ = log r
  have hΛ : (p:ℝ) * Real.log 2 - q * Real.log 3 = Real.log ((2:ℝ)^p / 3^q) := by
    rw [Real.log_div (ne_of_gt h2p) (ne_of_gt h3q), Real.log_pow, Real.log_pow]
  have hΛpos : 0 < (p:ℝ) * Real.log 2 - q * Real.log 3 := by
    rw [hΛ]
    exact Real.log_pos hr1
  have hΛlt : (p:ℝ) * Real.log 2 - q * Real.log 3 < 1 / 3^a := by
    rw [hΛ]
    have := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < (2:ℝ)^p / 3^q)
    linarith
  -- Rhin mit u₀ = 0, u₁ = p, u₂ = −q; H = max(p, q) = p
  have hmaxZ : max |(p:ℤ)| |(-(q:ℤ))| = (p:ℤ) := by
    rw [abs_neg, Nat.abs_cast, Nat.abs_cast]
    exact max_eq_left (by exact_mod_cast hqp.le)
  have hH : 2 ≤ max |(p:ℤ)| |(-(q:ℤ))| := by
    rw [hmaxZ]
    exact_mod_cast hp2
  have h := hR 0 (p:ℤ) (-(q:ℤ)) hH
  have e1 : ((max |(p:ℤ)| |(-(q:ℤ))| : ℤ) : ℝ) = (p:ℝ) := by
    rw [hmaxZ]
    norm_cast
  have e2 : ((0:ℤ):ℝ) + ((p:ℤ):ℝ) * Real.log 2 + ((-(q:ℤ) : ℤ):ℝ) * Real.log 3 =
      (p:ℝ) * Real.log 2 - (q:ℝ) * Real.log 3 := by
    push_cast
    ring
  have hlow : (p:ℝ) ^ (-(133 / 10 : ℝ)) ≤ (p:ℝ) * Real.log 2 - q * Real.log 3 := by
    calc (p:ℝ) ^ (-(133 / 10 : ℝ))
        = ((max |(p:ℤ)| |(-(q:ℤ))| : ℤ) : ℝ) ^ (-(133 / 10 : ℝ)) := by rw [e1]
      _ ≤ |((0:ℤ):ℝ) + ((p:ℤ):ℝ) * Real.log 2 + ((-(q:ℤ) : ℤ):ℝ) * Real.log 3| := h
      _ = (p:ℝ) * Real.log 2 - q * Real.log 3 := by rw [e2, abs_of_pos hΛpos]
  -- 3^a < p^13,3
  have hP : (0:ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hPpow : (0:ℝ) < (p:ℝ) ^ (133 / 10 : ℝ) := Real.rpow_pos_of_pos hP _
  have h3 : (3:ℝ)^a < (p:ℝ) ^ (133 / 10 : ℝ) := by
    by_contra hcon
    rw [not_lt] at hcon
    have h1 : 1 / (3:ℝ)^a ≤ 1 / (p:ℝ) ^ (133 / 10 : ℝ) :=
      one_div_le_one_div_of_le hPpow hcon
    have h2 : (p:ℝ) ^ (-(133 / 10 : ℝ)) = 1 / (p:ℝ) ^ (133 / 10 : ℝ) := by
      rw [Real.rpow_neg hP.le, one_div]
    linarith
  -- hoch 10
  have h10 : ((3:ℝ)^a) ^ (10:ℝ) < ((p:ℝ) ^ (133 / 10 : ℝ)) ^ (10:ℝ) :=
    Real.rpow_lt_rpow (by positivity) h3 (by norm_num)
  have eL : ((3:ℝ)^a) ^ (10:ℝ) = ((3:ℝ)^a) ^ (10:ℕ) := by
    rw [show (10:ℝ) = ((10:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have eR : ((p:ℝ) ^ (133 / 10 : ℝ)) ^ (10:ℝ) = (p:ℝ) ^ (133:ℕ) := by
    rw [← Real.rpow_mul hP.le, show (133 / 10 : ℝ) * 10 = ((133:ℕ):ℝ) by norm_num,
      Real.rpow_natCast]
  rw [eL, eR] at h10
  by_contra hcon
  rw [not_lt] at hcon
  have hc := (Nat.cast_le (α := ℝ)).mpr hcon
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hc
  linarith

end Collatz414
