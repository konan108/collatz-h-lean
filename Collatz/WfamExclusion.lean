module

public import Collatz.GapEllison
public import Collatz.Recurrence

set_option linter.style.header false

/-!
# Ganzzahliger Ausschluss der AP5-Familie w(u,v) unter EllisonBound

Wortfamilie (wie in `wfam_asymptotic`): w(u,v) = B⁴A (B³A)^u (B²A)^v = T · W^v mit
W = B²A und T = B⁴A (B³A)^u. Rotiert: W^v · T.

* AP5-Z1 `wpow_identity`, `wpow_closed_dvd` (ohne Hypothese): Für beliebige Wörter W, T
  mit (M, C, D) = (3^q(W), N(W), 2^p(W)), (m, c, d) = (3^q(T), N(T), 2^p(T)),
  Δ_k = d·D^k − m·M^k und K = (m − d)·C + (D − M)·c gilt
  (D − M)·N(W^k T) = C·Δ_k + D^k·K. Ist W^k T geschlossen (mit B), so gilt Δ_k ∣ K.
* AP5-Z2 `wfam_gap_bound` (unter EllisonBound): Für W = B²A, T = B⁴A(B³A)^u und Δ_v > 0
  gilt 0 < K < Δ_v mit K = 51(m − d) + 13c. Intern: v ≥ u + 2, p ≥ 30 + 19u,
  m > d, 139c + 651d < 834m, (129m)^4 < 8^p ≤ Δ^4 (QuarterGap 9 aus Ellison).
* AP5-Z3 `no_wfam_cycle_ellison`: Keine zyklische Rotation von w(u,v) hat einen legalen
  geschlossenen Trace, für alle u, v ∈ ℕ (ohne Minimumbedingung, ohne Schranke an die
  Laufpaarzahl).

Zusammen mit `wfam_asymptotic`: Die Familie besitzt positive rationale Umläufe mit
beliebig vielen Laufpaaren, aber (unter Ellison) keinen ganzzahligen Zyklus.
-/

@[expose] public section

namespace Collatz414

/-! ### Potenzen eines Worts -/

/-- k-fache Verkettung W^k. -/
def wpow (W : List Bool) (k : ℕ) : List Bool := (List.replicate k W).flatten

theorem wpow_zero (W : List Bool) : wpow W 0 = [] := by simp [wpow]

theorem wpow_succ (W : List Bool) (k : ℕ) : wpow W (k + 1) = W ++ wpow W k := by
  simp [wpow, List.replicate_succ]

theorem wpow_succ' (W : List Bool) (k : ℕ) : wpow W (k + 1) = wpow W k ++ W := by
  simp [wpow, List.replicate_succ']

theorem pExp_wpow (W : List Bool) (k : ℕ) : pExp (wpow W k) = pExp W * k := by
  induction k with
  | zero => simp [wpow_zero, pExp]
  | succ k ih =>
    rw [wpow_succ, pExp_append, ih]
    ring

theorem qExp_wpow (W : List Bool) (k : ℕ) : qExp (wpow W k) = qExp W * k := by
  induction k with
  | zero => simp [wpow_zero, qExp]
  | succ k ih =>
    rw [wpow_succ, qExp_append, ih]
    ring

/-- (D − M)·N(W^k) = C·(D^k − M^k). -/
theorem wpow_geom (W : List Bool) (k : ℕ) :
    ((2 : ℤ) ^ pExp W - 3 ^ qExp W) * (Nw (wpow W k) : ℤ) =
      (Nw W : ℤ) * (((2 : ℤ) ^ pExp W) ^ k - ((3 : ℤ) ^ qExp W) ^ k) := by
  induction k with
  | zero => simp [wpow_zero, Nw]
  | succ k ih =>
    have e : (Nw (wpow W (k + 1)) : ℤ) =
        ((3 : ℤ) ^ qExp W) ^ k * Nw W + (2 : ℤ) ^ pExp W * Nw (wpow W k) := by
      rw [wpow_succ, numerator_append, qExp_wpow]
      push_cast
      rw [pow_mul]
    rw [e]
    linear_combination (2 : ℤ) ^ pExp W * ih

/-! ### AP5-Z1: Teilbarkeitslemma (ohne Hypothese) -/

theorem wpow_identity (W T : List Bool) (k : ℕ) :
    ((2 : ℤ) ^ pExp W - 3 ^ qExp W) * (Nw (wpow W k ++ T) : ℤ) =
      (Nw W : ℤ) * ((2 : ℤ) ^ pExp T * ((2 : ℤ) ^ pExp W) ^ k -
          (3 : ℤ) ^ qExp T * ((3 : ℤ) ^ qExp W) ^ k) +
        ((2 : ℤ) ^ pExp W) ^ k *
          (((3 : ℤ) ^ qExp T - 2 ^ pExp T) * Nw W + ((2 : ℤ) ^ pExp W - 3 ^ qExp W) * Nw T) := by
  have hnum : (Nw (wpow W k ++ T) : ℤ) =
      (3 : ℤ) ^ qExp T * Nw (wpow W k) + ((2 : ℤ) ^ pExp W) ^ k * Nw T := by
    rw [numerator_append, pExp_wpow]
    push_cast
    rw [pow_mul]
  rw [hnum]
  linear_combination (3 : ℤ) ^ qExp T * wpow_geom W k

theorem wpow_closed_dvd (W T : List Bool) (k : ℕ) {s : ℕ}
    (h : Trace (wpow W k ++ T) s s) (hB : false ∈ wpow W k ++ T) :
    ((2 : ℤ) ^ pExp (wpow W k ++ T) - 3 ^ qExp (wpow W k ++ T)) ∣
      ((3 : ℤ) ^ qExp T - 2 ^ pExp T) * Nw W + ((2 : ℤ) ^ pExp W - 3 ^ qExp W) * Nw T := by
  have hdvd := closed_trace_dvd h
  have eΔ : (2 : ℤ) ^ pExp (wpow W k ++ T) - 3 ^ qExp (wpow W k ++ T) =
      (2 : ℤ) ^ pExp T * ((2 : ℤ) ^ pExp W) ^ k - (3 : ℤ) ^ qExp T * ((3 : ℤ) ^ qExp W) ^ k := by
    rw [pExp_append, qExp_append, pExp_wpow, qExp_wpow, pow_add, pow_add, pow_mul, pow_mul]
    ring
  -- Δ ist ungerade
  have hgap := (closed_gap_pos h hB).1
  have hp0 : pExp (wpow W k ++ T) ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hgap
    have : 1 ≤ 3 ^ qExp (wpow W k ++ T) := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hodd : Odd ((2 : ℤ) ^ pExp (wpow W k ++ T) - 3 ^ qExp (wpow W k ++ T)) := by
    have e2 : Even ((2 : ℤ) ^ pExp (wpow W k ++ T)) := (even_two).pow_of_ne_zero hp0
    have o3' : Odd (3 : ℤ) := ⟨1, by norm_num⟩
    have o3 : Odd ((3 : ℤ) ^ qExp (wpow W k ++ T)) := o3'.pow
    exact e2.sub_odd o3
  -- Δ ∣ D^k · K
  have hmul := dvd_mul_of_dvd_right hdvd ((2 : ℤ) ^ pExp W - 3 ^ qExp W)
  rw [wpow_identity, eΔ] at hmul
  rw [eΔ] at hodd ⊢
  have hK := (dvd_add_right (dvd_mul_left _ _)).mp hmul
  -- Δ ist teilerfremd zu D^k
  obtain ⟨t, ht⟩ := hodd
  have hc2 : IsCoprime ((2 : ℤ) ^ pExp T * ((2 : ℤ) ^ pExp W) ^ k -
      (3 : ℤ) ^ qExp T * ((3 : ℤ) ^ qExp W) ^ k) 2 :=
    ⟨1, -t, by rw [ht]; ring⟩
  exact (hc2.pow_right.pow_right).dvd_of_dvd_mul_left hK

/-! ### Blockdaten -/

theorem blk2_p : pExp (blkB 2) = 8 := by rfl
theorem blk2_q : qExp (blkB 2) = 5 := by rfl
theorem blk2_N : Nw (blkB 2) = 51 := by rfl
theorem blk3_p : pExp (blkB 3) = 11 := by rfl
theorem blk3_q : qExp (blkB 3) = 7 := by rfl
theorem blk3_N : Nw (blkB 3) = 651 := by rfl
theorem blk4_p : pExp (blkB 4) = 14 := by rfl
theorem blk4_q : qExp (blkB 4) = 9 := by rfl

/-- T = B⁴A (B³A)^u. -/
def tw (u : ℕ) : List Bool := blkB 4 ++ wpow (blkB 3) u

theorem tw_succ (u : ℕ) : tw (u + 1) = tw u ++ blkB 3 := by
  simp [tw, wpow_succ']

theorem tw_p (u : ℕ) : pExp (tw u) = 14 + 11 * u := by
  rw [tw, pExp_append, pExp_wpow, blk4_p, blk3_p]

theorem tw_q (u : ℕ) : qExp (tw u) = 9 + 7 * u := by
  rw [tw, qExp_append, qExp_wpow, blk4_q, blk3_q]

theorem wfam_eq_tw (u v : ℕ) : wfam u v = tw u ++ wpow (blkB 2) v := rfl

/-- Invariante 139c + 651d < 834m für T. -/
theorem tw_inv (u : ℕ) :
    139 * Nw (tw u) + 651 * 2 ^ pExp (tw u) < 834 * 3 ^ qExp (tw u) := by
  induction u with
  | zero => decide +kernel
  | succ u ih =>
    rw [tw_succ, numerator_append, pExp_append, qExp_append, blk3_p, blk3_q, blk3_N,
      pow_add 2 (pExp (tw u)) 11, pow_add 3 (qExp (tw u)) 7]
    nlinarith [ih]

theorem m_gt_d (u : ℕ) : 2 ^ (14 + 11 * u) < 3 ^ (9 + 7 * u) := by
  induction u with
  | zero => norm_num
  | succ u ih =>
    rw [show 14 + 11 * (u + 1) = (14 + 11 * u) + 11 by ring,
      show 9 + 7 * (u + 1) = (9 + 7 * u) + 7 by ring, pow_add 2 (14 + 11 * u) 11,
      pow_add 3 (9 + 7 * u) 7]
    calc 2 ^ (14 + 11 * u) * 2 ^ 11 < 3 ^ (9 + 7 * u) * 2 ^ 11 :=
          Nat.mul_lt_mul_of_pos_right ih (by positivity)
      _ ≤ 3 ^ (9 + 7 * u) * 3 ^ 7 := Nat.mul_le_mul_left _ (by norm_num)

theorem big19 (u : ℕ) : 2 ^ (22 + 19 * u) < 3 ^ (14 + 12 * u) := by
  induction u with
  | zero => norm_num
  | succ u ih =>
    rw [show 22 + 19 * (u + 1) = (22 + 19 * u) + 19 by ring,
      show 14 + 12 * (u + 1) = (14 + 12 * u) + 12 by ring, pow_add 2 (22 + 19 * u) 19,
      pow_add 3 (14 + 12 * u) 12]
    calc 2 ^ (22 + 19 * u) * 2 ^ 19 < 3 ^ (14 + 12 * u) * 2 ^ 19 :=
          Nat.mul_lt_mul_of_pos_right ih (by positivity)
      _ ≤ 3 ^ (14 + 12 * u) * 3 ^ 12 := Nat.mul_le_mul_left _ (by norm_num)

theorem big_quarter (u : ℕ) : (129 * 3 ^ (9 + 7 * u)) ^ 4 < 8 ^ (30 + 19 * u) := by
  induction u with
  | zero => norm_num
  | succ u ih =>
    have e1 : (129 * 3 ^ (9 + 7 * (u + 1))) ^ 4 = (129 * 3 ^ (9 + 7 * u)) ^ 4 * 3 ^ 28 := by
      rw [show 9 + 7 * (u + 1) = (9 + 7 * u) + 7 by ring, pow_add 3 (9 + 7 * u) 7]
      ring
    have e2 : (8 : ℕ) ^ (30 + 19 * (u + 1)) = 8 ^ (30 + 19 * u) * 8 ^ 19 := by
      rw [show 30 + 19 * (u + 1) = (30 + 19 * u) + 19 by ring, pow_add 8 (30 + 19 * u) 19]
    rw [e1, e2]
    calc (129 * 3 ^ (9 + 7 * u)) ^ 4 * 3 ^ 28 < 8 ^ (30 + 19 * u) * 3 ^ 28 :=
          Nat.mul_lt_mul_of_pos_right ih (by positivity)
      _ ≤ 8 ^ (30 + 19 * u) * 8 ^ 19 := Nat.mul_le_mul_left _ (by norm_num)

/-- Aus Δ_v > 0 folgt v ≥ u + 2. -/
theorem wfam_v_ge (u v : ℕ) (h : 3 ^ (9 + 7 * u + 5 * v) < 2 ^ (14 + 11 * u + 8 * v)) :
    u + 2 ≤ v := by
  by_contra hlt
  obtain ⟨t, ht⟩ : ∃ t, v + t = u + 1 := ⟨u + 1 - v, by omega⟩
  have e1 : 2 ^ (14 + 11 * u + 8 * v) * 2 ^ (8 * t) = 2 ^ (22 + 19 * u) := by
    rw [← pow_add]
    congr 1
    omega
  have e2 : 3 ^ (9 + 7 * u + 5 * v) * 3 ^ (5 * t) = 3 ^ (14 + 12 * u) := by
    rw [← pow_add]
    congr 1
    omega
  have e3 : 3 ^ (5 * t) ≤ 2 ^ (8 * t) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) t
  have h1 := Nat.mul_lt_mul_of_pos_right h (by positivity : 0 < 3 ^ (5 * t))
  have h2 := Nat.mul_le_mul_left (2 ^ (14 + 11 * u + 8 * v)) e3
  have h3 := big19 u
  linarith

/-! ### AP5-Z2: Abschätzung unter EllisonBound -/

theorem wfam_gap_bound (hE : EllisonBound) (u v : ℕ)
    (hΔ : 3 ^ (9 + 7 * u + 5 * v) < 2 ^ (14 + 11 * u + 8 * v)) :
    0 < ((3 : ℤ) ^ (9 + 7 * u) - 2 ^ (14 + 11 * u)) * 51 + 13 * (Nw (tw u) : ℤ) ∧
      ((3 : ℤ) ^ (9 + 7 * u) - 2 ^ (14 + 11 * u)) * 51 + 13 * (Nw (tw u) : ℤ) <
        (2 : ℤ) ^ (14 + 11 * u + 8 * v) - 3 ^ (9 + 7 * u + 5 * v) := by
  have hv := wfam_v_ge u v hΔ
  -- Größen von T
  have hmd : (2 : ℤ) ^ (14 + 11 * u) < 3 ^ (9 + 7 * u) := by exact_mod_cast m_gt_d u
  have hinv : 139 * (Nw (tw u) : ℤ) + 651 * 2 ^ (14 + 11 * u) < 834 * 3 ^ (9 + 7 * u) := by
    have := tw_inv u
    rw [tw_p, tw_q] at this
    exact_mod_cast this
  have hc0 : (0 : ℤ) ≤ Nw (tw u) := by positivity
  have hd0 : (0 : ℤ) ≤ 2 ^ (14 + 11 * u) := by positivity
  -- Δ > 129 m über QuarterGap 9
  have hQ := ellison_quarter hE (14 + 11 * u + 8 * v) (9 + 7 * u + 5 * v) (by omega) hΔ
  have hp8 : 8 ^ (30 + 19 * u) ≤ 8 ^ (14 + 11 * u + 8 * v) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hbig := big_quarter u
  have hn' : 129 * 3 ^ (9 + 7 * u) + 3 ^ (9 + 7 * u + 5 * v) < 2 ^ (14 + 11 * u + 8 * v) := by
    by_contra hle
    have hle' : 2 ^ (14 + 11 * u + 8 * v) - 3 ^ (9 + 7 * u + 5 * v) ≤ 129 * 3 ^ (9 + 7 * u) := by
      omega
    have h4 := Nat.pow_le_pow_left hle' 4
    exact absurd (lt_of_le_of_lt h4 (lt_of_lt_of_le hbig hp8)) (not_lt.mpr hQ)
  have hz : (129 : ℤ) * 3 ^ (9 + 7 * u) + 3 ^ (9 + 7 * u + 5 * v) <
      2 ^ (14 + 11 * u + 8 * v) := by exact_mod_cast hn'
  constructor
  · linarith
  · linarith

/-! ### AP5-Z3: kein ganzzahliger Zyklus, alle Rotationen -/

theorem no_wfam_cycle_ellison (hE : EllisonBound) (u v k s : ℕ) :
    ¬ Trace ((wfam u v).rotate k) s s := by
  intro h
  rw [List.rotate_eq_drop_append_take_mod] at h
  obtain ⟨y, hy⟩ := trace_rotate h
  rw [List.take_append_drop, wfam_eq_tw] at hy
  obtain ⟨z, hz⟩ := trace_rotate hy
  have hB : false ∈ wpow (blkB 2) v ++ tw u := by simp [tw, blkB]
  have hdiv := wpow_closed_dvd (blkB 2) (tw u) v hz hB
  have hgap := (closed_gap_pos hz hB).1
  have hp : pExp (wpow (blkB 2) v ++ tw u) = 14 + 11 * u + 8 * v := by
    rw [pExp_append, pExp_wpow, blk2_p, tw_p]
    ring
  have hq : qExp (wpow (blkB 2) v ++ tw u) = 9 + 7 * u + 5 * v := by
    rw [qExp_append, qExp_wpow, blk2_q, tw_q]
    ring
  rw [hp, hq] at hdiv hgap
  rw [tw_p, tw_q, blk2_p, blk2_q, blk2_N] at hdiv
  push_cast at hdiv
  obtain ⟨hK0, hKlt⟩ := wfam_gap_bound hE u v hgap
  obtain ⟨t, ht⟩ := hdiv
  have hΔ0 : (0 : ℤ) ≤ (2 : ℤ) ^ (14 + 11 * u + 8 * v) - 3 ^ (9 + 7 * u + 5 * v) := by
    linarith
  rcases le_or_gt t 0 with h0 | h0
  · have := mul_le_mul_of_nonneg_left h0 hΔ0
    linarith
  · have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ t by omega) hΔ0
    linarith

/-- Spezialfall ohne Rotation. -/
theorem no_wfam_cycle_ellison' (hE : EllisonBound) (u v s : ℕ) :
    ¬ Trace (wfam u v) s s := by
  have := no_wfam_cycle_ellison hE u v 0 s
  rwa [List.rotate_zero] at this

end Collatz414
