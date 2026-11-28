module

public import Collatz.MinBound

set_option linter.style.header false

/-!
# Allgemeine Minimumschranke für Zyklen unter RhinBound (LEAN-V2-03)

`cycle_min_rhin`: Für jeden geschlossenen Pfad w von s ≥ 1 mit B-Schritt, dessen
Zustände alle ≥ s sind (s = Zyklusminimum), gilt unter RhinBound
  9s + 1 ≤ b·(1 + p^13,3),    p = pExp w = 2a + 3b,  b = Anzahl der B-Schritte,
für beliebig viele Blockwechsel.

Beweis: (9s+1)(P − Q) ≤ bP (`closed_min_bound`), P = 2^p, Q = 3^q.
Λ = p·log 2 − q·log 3 = log(P/Q) ≤ P/Q − 1, also QΛ ≤ P − Q und damit PΛ ≤ (P − Q)(1 + Λ).
Es folgt (9s+1)·Λ ≤ b·(1 + Λ). Rhin (u₀ = 0, u₁ = p, u₂ = −q, H = p): Λ ≥ p^(−13,3).
-/

@[expose] public section

namespace Collatz414

/-- Rhin für Λ = p·log 2 − q·log 3 mit 3^q < 2^p, q < p, p ≥ 2. -/
theorem rhin_lambda (hR : RhinBound) {p q : ℕ} (hqp : q < p) (hp2 : 2 ≤ p)
    (hX : (3 : ℕ) ^ q < 2 ^ p) :
    0 < (p:ℝ) * Real.log 2 - q * Real.log 3 ∧
      (p:ℝ) ^ (-(133 / 10 : ℝ)) ≤ (p:ℝ) * Real.log 2 - q * Real.log 3 := by
  have hXr : (3:ℝ)^q < 2^p := by exact_mod_cast hX
  have h3q : (0:ℝ) < 3^q := by positivity
  have h2p : (0:ℝ) < 2^p := by positivity
  have hr1 : 1 < (2:ℝ)^p / 3^q := by
    rw [one_lt_div h3q]
    exact hXr
  have hΛ : (p:ℝ) * Real.log 2 - q * Real.log 3 = Real.log ((2:ℝ)^p / 3^q) := by
    rw [Real.log_div (ne_of_gt h2p) (ne_of_gt h3q), Real.log_pow, Real.log_pow]
  have hΛpos : 0 < (p:ℝ) * Real.log 2 - q * Real.log 3 := by
    rw [hΛ]
    exact Real.log_pos hr1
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
  refine ⟨hΛpos, ?_⟩
  calc (p:ℝ) ^ (-(133 / 10 : ℝ))
      = ((max |(p:ℤ)| |(-(q:ℤ))| : ℤ) : ℝ) ^ (-(133 / 10 : ℝ)) := by rw [e1]
    _ ≤ |((0:ℤ):ℝ) + ((p:ℤ):ℝ) * Real.log 2 + ((-(q:ℤ) : ℤ):ℝ) * Real.log 3| := h
    _ = (p:ℝ) * Real.log 2 - q * Real.log 3 := by rw [e2, abs_of_pos hΛpos]

theorem cycle_min_rhin (hR : RhinBound) (w : List Bool) {s : ℕ} (hs : 1 ≤ s)
    (h : Trace w s s) (hB : false ∈ w)
    (hmin : ∀ (w₁ w₂ : List Bool) (z : ℕ), w₁ ++ w₂ = w → Trace w₁ s z → s ≤ z) :
    (9:ℝ) * s + 1 ≤ (w.count false : ℝ) * (1 + (pExp w : ℝ) ^ (133 / 10 : ℝ)) := by
  -- ganzzahlige Minimumschranke
  have hmb := closed_min_bound s w (by omega) h hmin
  have hmbR : ((9:ℝ) * s + 1) * ((2:ℝ) ^ pExp w - 3 ^ qExp w)
      ≤ (w.count false : ℝ) * 2 ^ pExp w := by exact_mod_cast hmb
  -- Δ > 0
  have hgap := (trace_gap w h).2 hB
  have hΔz : (3:ℤ) ^ qExp w < 2 ^ pExp w := by
    by_contra hc
    rw [not_lt] at hc
    have hs0 : (0:ℤ) ≤ s := by positivity
    have : ((2:ℤ) ^ pExp w - 3 ^ qExp w) * s ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hs0
    linarith
  have hX : (3:ℕ) ^ qExp w < 2 ^ pExp w := by exact_mod_cast hΔz
  -- q < p, p ≥ 2
  have hcf : 0 < w.count false := List.count_pos_iff.mpr hB
  have hp := pExp_count w
  have hq := qExp_count w
  have hqp : qExp w < pExp w := by omega
  have hp2 : 2 ≤ pExp w := by omega
  obtain ⟨hΛpos, hL⟩ := rhin_lambda hR hqp hp2 hX
  set Λ := (pExp w : ℝ) * Real.log 2 - (qExp w : ℝ) * Real.log 3 with hΛdef
  set P := (2:ℝ) ^ pExp w with hPdef
  set Q := (3:ℝ) ^ qExp w with hQdef
  have hP : 0 < P := by positivity
  have hQ : 0 < Q := by positivity
  -- Λ = log(P/Q) ≤ P/Q − 1, also Q·Λ ≤ P − Q
  have hlog : Λ = Real.log (P / Q) := by
    rw [hΛdef, hPdef, hQdef, Real.log_div (ne_of_gt hP) (ne_of_gt hQ), Real.log_pow,
      Real.log_pow]
  have hle1 : Λ ≤ P / Q - 1 := by
    rw [hlog]
    exact Real.log_le_sub_one_of_pos (div_pos hP hQ)
  have hQΛ : Q * Λ ≤ P - Q := by
    have h' := mul_le_mul_of_nonneg_left hle1 hQ.le
    have hQne : Q ≠ 0 := ne_of_gt hQ
    have e : Q * (P / Q - 1) = P - Q := by
      field_simp
    linarith
  -- (9s+1)·Λ ≤ b·(1 + Λ)
  have h1 : P * Λ ≤ (P - Q) * (1 + Λ) := by nlinarith [hQΛ]
  have h9 : (0:ℝ) ≤ 9 * s + 1 := by positivity
  have h2 := mul_le_mul_of_nonneg_left h1 h9
  have h3 := mul_le_mul_of_nonneg_right hmbR (by linarith : (0:ℝ) ≤ 1 + Λ)
  have h4 : ((9:ℝ) * s + 1) * Λ * P ≤ ((w.count false : ℝ) * (1 + Λ)) * P := by
    nlinarith [h2, h3]
  have h5 : ((9:ℝ) * s + 1) * Λ ≤ (w.count false : ℝ) * (1 + Λ) :=
    le_of_mul_le_mul_right h4 hP
  -- Rhin einsetzen
  have hpR : (0:ℝ) < pExp w := by exact_mod_cast (show 0 < pExp w by omega)
  set M := (pExp w : ℝ) ^ (133 / 10 : ℝ) with hMdef
  have hM : 0 < M := Real.rpow_pos_of_pos hpR _
  have hLM : (pExp w : ℝ) ^ (-(133 / 10 : ℝ)) * M = 1 := by
    rw [Real.rpow_neg hpR.le, hMdef]
    exact inv_mul_cancel₀ (ne_of_gt hM)
  have hb0 : (0:ℝ) ≤ w.count false := by positivity
  by_cases hcase : (9:ℝ) * s + 1 ≤ w.count false
  · nlinarith [mul_nonneg hb0 hM.le]
  · rw [not_le] at hcase
    have hd : (0:ℝ) ≤ 9 * s + 1 - w.count false := by linarith
    have h6 : ((9:ℝ) * s + 1 - w.count false) * (pExp w : ℝ) ^ (-(133 / 10 : ℝ))
        ≤ w.count false := by
      nlinarith [mul_le_mul_of_nonneg_left hL hd]
    have h7 := mul_le_mul_of_nonneg_right h6 hM.le
    rw [mul_assoc, hLM, mul_one] at h7
    nlinarith [h7]

end Collatz414
