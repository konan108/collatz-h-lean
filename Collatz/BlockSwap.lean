module

public import Collatz.NeighborSwap
public import Collatz.OnePairComplete

set_option linter.style.header false

/-!
# Blocktausch A^i B^j ↔ B^j A^i

1. `block_swap_identity` (ohne Annahmen): Gibt es geschlossene Pfade A^i B^j R (von u) und
   B^j A^i R (von v), dann gilt
   (4^i·8^j·2^p(R) − 3^i·9^j·3^q(R)) · (u − v) = 3^q(R) · (4^i − 3^i) · (9^j − 8^j).
   Für i = j = 1 ist das die Identität aus `NeighborSwap`.

2. `no_closed_traces_ABjR_BjAR` (unter `RhinBound`): Für kein j ≥ 1 und kein Restwort R
   gibt es positive u, v mit geschlossenen Pfaden A B^j R und B^j A R.
   Beweis: Δ = 4^a 8^b − 3^a 9^b > 0, Δ teilerfremd zu 3, also Δ ∣ 9^j − 8^j < 9^b.
   Für a ≥ 83 widerspricht das Rhin wie im Ein-Wechsel-Beweis; für a ≤ 82 bleiben nur
   (a,b) ∈ {(1,1), (1,2), (2,4)} (`smallGapPairs`), und dort teilt Δ kein 9^j − 8^j.
-/

@[expose] public section

namespace Collatz414

/-! ### Zählen und Potenzen -/

theorem pExp_count (w : List Bool) : pExp w = 2 * w.count true + 3 * w.count false := by
  induction w with
  | nil => simp [pExp]
  | cons s w ih =>
    cases s <;> simp [pExp, ih] <;> omega

theorem qExp_count (w : List Bool) : qExp w = w.count true + 2 * w.count false := by
  induction w with
  | nil => simp [qExp]
  | cons s w ih =>
    cases s <;> simp [qExp, ih] <;> omega

theorem pow2_split (x y : ℕ) : (2:ℕ) ^ (2 * x + 3 * y) = 4 ^ x * 8 ^ y := by
  rw [pow_add, pow_mul, pow_mul]
  norm_num

theorem pow3_split (x y : ℕ) : (3:ℕ) ^ (x + 2 * y) = 3 ^ x * 9 ^ y := by
  rw [pow_add, pow_mul]
  norm_num

private theorem eightLtNine3 {l : ℕ} (hl : 0 < l) : (8:ℕ) ^ l < 9 ^ l := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hl)
  have hle : (8:ℕ) ^ t ≤ 9 ^ t := Nat.pow_le_pow_left (by decide) t
  have hpos : 0 < (9:ℕ) ^ t := by positivity
  simp only [pow_succ]
  omega

/-! ### Die Blocktausch-Identität -/

theorem block_swap_identity (i j : ℕ) (R : List Bool) {u v : ℕ}
    (hu : Trace (List.replicate i true ++ List.replicate j false ++ R) u u)
    (hv : Trace (List.replicate j false ++ List.replicate i true ++ R) v v) :
    ((4:ℤ) ^ i * 8 ^ j * 2 ^ (pExp R) - 3 ^ i * 9 ^ j * 3 ^ (qExp R)) * ((u : ℤ) - v)
      = 3 ^ (qExp R) * ((4 ^ i - 3 ^ i) * (9 ^ j - 8 ^ j)) := by
  -- u →A^i z1 →B^j y1 →R u   und   v →B^j z2 →A^i y2 →R v
  obtain ⟨y1, hu1, huR⟩ := trace_append.mp hu
  obtain ⟨z1, huA, huB⟩ := trace_append.mp hu1
  obtain ⟨y2, hv1, hvR⟩ := trace_append.mp hv
  obtain ⟨z2, hvB, hvA⟩ := trace_append.mp hv1
  have e1 := runA ((run_iff_trace true).mpr huA)
  have e2 := runB ((run_iff_trace false).mpr huB)
  have e3 := runB ((run_iff_trace false).mpr hvB)
  have e4 := runA ((run_iff_trace true).mpr hvA)
  have h1 : (4:ℤ) ^ i * z1 = 3 ^ i * u := by exact_mod_cast e1
  have h2 : (8:ℤ) ^ j * (y1 + 1) = 9 ^ j * (z1 + 1) := by exact_mod_cast e2
  have h3 : (8:ℤ) ^ j * (z2 + 1) = 9 ^ j * (v + 1) := by exact_mod_cast e3
  have h4 : (4:ℤ) ^ i * y2 = 3 ^ i * z2 := by exact_mod_cast e4
  have hd := trace_diff R huR hvR
  linear_combination (4:ℤ) ^ i * 8 ^ j * hd
    + (3:ℤ) ^ (qExp R) * (4 ^ i * h2 + 9 ^ j * h1 - 8 ^ j * h4 - 3 ^ i * h3)

/-! ### Endliche Prüfung -/

set_option linter.style.native false in
-- ca. 10.000 Fälle (a ≤ 82, b < 3a): alle Paare mit 0 < 4^a·8^b − 3^a·9^b < 9^b.
theorem smallGapPairs : ∀ a : Fin 83, ∀ b : Fin (3 * a.val), 0 < a.val → 0 < b.val →
    3 ^ a.val * 9 ^ b.val < 4 ^ a.val * 8 ^ b.val →
    4 ^ a.val * 8 ^ b.val < 3 ^ a.val * 9 ^ b.val + 9 ^ b.val →
    (a.val = 1 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 4) := by
  decide +kernel

/-! ### Hauptsatz für A B^j ↔ B^j A -/

/-- Unter Rhins Ungleichung: Für kein j ≥ 1 und kein Restwort R gibt es positive u, v
mit geschlossenen Pfaden A B^j R (von u) und B^j A R (von v). -/
theorem no_closed_traces_ABjR_BjAR (hR : RhinBound) (j : ℕ) (hj : 1 ≤ j) (R : List Bool)
    {u v : ℕ}
    (hu : Trace (List.replicate 1 true ++ List.replicate j false ++ R) u u)
    (hv : Trace (List.replicate j false ++ List.replicate 1 true ++ R) v v) : False := by
  have key := block_swap_identity 1 j R hu hv
  -- Gesamtzahlen der A- und B-Schritte
  obtain ⟨a, ha⟩ : ∃ a, a = 1 + R.count true := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = j + R.count false := ⟨_, rfl⟩
  have E1 : (4:ℕ) ^ 1 * 8 ^ j * 2 ^ (pExp R) = 4 ^ a * 8 ^ b := by
    rw [pExp_count R, pow2_split, ha, hb]
    ring
  have E2 : (3:ℕ) ^ 1 * 9 ^ j * 3 ^ (qExp R) = 3 ^ a * 9 ^ b := by
    rw [qExp_count R, pow3_split, ha, hb]
    ring
  have E1z : (4:ℤ) ^ 1 * 8 ^ j * 2 ^ (pExp R) = 4 ^ a * 8 ^ b := by exact_mod_cast E1
  have E2z : (3:ℤ) ^ 1 * 9 ^ j * 3 ^ (qExp R) = 3 ^ a * 9 ^ b := by exact_mod_cast E2
  rw [E1z, E2z] at key
  -- Δ > 0 aus dem Wachstum des Zyklus
  have hmem : false ∈ List.replicate 1 true ++ List.replicate j false ++ R :=
    List.mem_append.mpr (Or.inl (List.mem_append.mpr
      (Or.inr (List.mem_replicate.mpr ⟨by omega, rfl⟩))))
  have hgap := (trace_gap _ hu).2 hmem
  have hpw : pExp (List.replicate 1 true ++ List.replicate j false ++ R) = 2 * a + 3 * b := by
    rw [pExp_count]
    simp [List.count_append, List.count_replicate]
    omega
  have hqw : qExp (List.replicate 1 true ++ List.replicate j false ++ R) = a + 2 * b := by
    rw [qExp_count]
    simp [List.count_append, List.count_replicate]
    omega
  rw [hpw, hqw] at hgap
  have p2z : (2:ℤ) ^ (2 * a + 3 * b) = 4 ^ a * 8 ^ b := by exact_mod_cast pow2_split a b
  have p3z : (3:ℤ) ^ (a + 2 * b) = 3 ^ a * 9 ^ b := by exact_mod_cast pow3_split a b
  rw [p2z, p3z] at hgap
  have hu0 : (0:ℤ) ≤ u := by positivity
  have hDpos : 0 < (4:ℤ) ^ a * 8 ^ b - 3 ^ a * 9 ^ b := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  -- u > v
  have hj' : 0 < j := by omega
  have h89z : (8:ℤ) ^ j < 9 ^ j := by exact_mod_cast eightLtNine3 hj'
  have hK : 0 < (3:ℤ) ^ (qExp R) * ((4 ^ 1 - 3 ^ 1) * (9 ^ j - 8 ^ j)) :=
    mul_pos (by positivity) (mul_pos (by norm_num) (by linarith))
  have hdiff : (0:ℤ) < (u : ℤ) - v := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  -- nach ℕ
  have hMN : 3 ^ a * 9 ^ b < 4 ^ a * 8 ^ b := by
    have : (3:ℤ) ^ a * 9 ^ b < 4 ^ a * 8 ^ b := by linarith
    exact_mod_cast this
  have hvu : v < u := by
    have : (v : ℤ) < u := by linarith
    exact_mod_cast this
  have h89 : 8 ^ j ≤ 9 ^ j := (eightLtNine3 hj').le
  have hnat : (4 ^ a * 8 ^ b - 3 ^ a * 9 ^ b) * (u - v) = 3 ^ (qExp R) * (9 ^ j - 8 ^ j) := by
    have hz : (((4 ^ a * 8 ^ b - 3 ^ a * 9 ^ b) * (u - v) : ℕ) : ℤ)
        = ((3 ^ (qExp R) * (9 ^ j - 8 ^ j) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hMN.le, Nat.cast_sub hvu.le, Nat.cast_sub h89]
      linear_combination key
    exact_mod_cast hz
  -- Δ teilerfremd zu 3, also Δ ∣ 9^j − 8^j
  have hb1 : b ≠ 0 := by omega
  have hX3 : (4 ^ a * 8 ^ b) % 3 = 1 ∨ (4 ^ a * 8 ^ b) % 3 = 2 := by
    rw [← pow2_split]
    exact pow2_mod3 _
  have hY3 : 3 ∣ 3 ^ a * 9 ^ b :=
    Dvd.dvd.mul_left (dvd_pow (by norm_num : (3:ℕ) ∣ 9) hb1) _
  have hnd : ¬ 3 ∣ (4 ^ a * 8 ^ b - 3 ^ a * 9 ^ b) := by omega
  have hcop3 : Nat.Coprime (4 ^ a * 8 ^ b - 3 ^ a * 9 ^ b) 3 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hnd).symm
  have hcop : Nat.Coprime (4 ^ a * 8 ^ b - 3 ^ a * 9 ^ b) (3 ^ (qExp R)) :=
    Nat.Coprime.pow_right _ hcop3
  have hdvdK : (4 ^ a * 8 ^ b - 3 ^ a * 9 ^ b) ∣ 9 ^ j - 8 ^ j :=
    Nat.Coprime.dvd_of_dvd_mul_left hcop ⟨u - v, hnat.symm⟩
  -- Δ < 9^b
  have hjb : j ≤ b := by omega
  have hDle : 4 ^ a * 8 ^ b - 3 ^ a * 9 ^ b ≤ 9 ^ j - 8 ^ j := by
    have := eightLtNine3 hj'
    exact Nat.le_of_dvd (by omega) hdvdK
  have h9jb : 9 ^ j ≤ 9 ^ b := Nat.pow_le_pow_right (by norm_num) hjb
  have h8pos : 0 < 8 ^ j := by positivity
  have hlt9 : 4 ^ a * 8 ^ b < 3 ^ a * 9 ^ b + 9 ^ b := by omega
  -- b < 3a
  have hb3 : b < 3 * a := by
    by_contra hh
    rw [not_lt] at hh
    have hle := growth_ge_of_manyB hh
    unfold scale growth at hle
    omega
  by_cases hr : a < 83
  · -- endlicher Bereich
    have ha0 : 0 < a := by omega
    have hb0 : 0 < b := by omega
    rcases smallGapPairs ⟨a, hr⟩ ⟨b, hb3⟩ ha0 hb0 hMN hlt9 with
      ⟨ha1, hb1'⟩ | ⟨ha1, hb1'⟩ | ⟨ha1, hb1'⟩
    · have ea : a = 1 := ha1
      have eb : b = 1 := hb1'
      subst ea
      subst eb
      interval_cases j
      revert hdvdK
      decide
    · have ea : a = 1 := ha1
      have eb : b = 2 := hb1'
      subst ea
      subst eb
      interval_cases j <;> revert hdvdK <;> decide
    · have ea : a = 2 := ha1
      have eb : b = 4 := hb1'
      subst ea
      subst eb
      interval_cases j <;> revert hdvdK <;> decide
  · -- a ≥ 83: Rhin wie im Ein-Wechsel-Beweis
    rw [not_lt] at hr
    have e2p := pow2_split a b
    have e3q := pow3_split a b
    have hX : (3:ℕ) ^ (a + 2 * b) < 2 ^ (2 * a + 3 * b) := by
      rw [e2p, e3q]
      exact hMN
    have hY : 2 ^ (2 * a + 3 * b) * 3 ^ a < 3 ^ (a + 2 * b) * 3 ^ a + 3 ^ (a + 2 * b) := by
      rw [e2p, e3q]
      have hT : (0:ℕ) < 3 ^ a := by positivity
      calc 4 ^ a * 8 ^ b * 3 ^ a < (3 ^ a * 9 ^ b + 9 ^ b) * 3 ^ a :=
            mul_lt_mul_of_pos_right hlt9 hT
        _ = 3 ^ a * 9 ^ b * 3 ^ a + 3 ^ a * 9 ^ b := by ring
    have hrc := rhin_consequence hR (by omega) (by omega) hX hY
    have e10 : (3 ^ a) ^ 10 = 3 ^ (10 * a) := by
      rw [← pow_mul, mul_comm]
    rw [e10] at hrc
    have h2p : 2 * (2 * a + 3 * b) ≤ 22 * a := by omega
    have hbig : 2 ^ 133 * 3 ^ (10 * a) < (22 * a) ^ 133 := by
      calc 2 ^ 133 * 3 ^ (10 * a) < 2 ^ 133 * (2 * a + 3 * b) ^ 133 :=
            mul_lt_mul_of_pos_left hrc (by positivity)
        _ = (2 * (2 * a + 3 * b)) ^ 133 := by rw [mul_pow]
        _ ≤ (22 * a) ^ 133 := Nat.pow_le_pow_left h2p 133
    exact absurd (onePairCutoff22 hr) (not_lt.mpr hbig.le)

end Collatz414
