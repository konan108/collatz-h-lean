module

public import Collatz.MaxBound

set_option linter.style.header false

/-!
# Blocktausch: Δ < M³ (ohne Rhin)

Für i, j ≥ 1 und geschlossene Pfade A^i B^j R (von u > 0) und B^j A^i R (von v) sei
a = i + #A(R), b = j + #B(R), Δ = 4^a 8^b − 3^a 9^b.

1. `block_swap_gap_le`: Δ > 0 und Δ ≤ (4^i − 3^i)(9^j − 8^j)
   (Tauschidentität, Δ teilerfremd zu 3).
2. `block_swap_lt_cube`: Ist M eine Schranke mit y + 1 ≤ M für jeden Zustand y des
   ersten Umlaufs (also z. B. M = 1 + max), dann gilt Δ < M³.
   Grund: 4^i ≤ u < M, 8^j ≤ (Startwert des B-Blocks) + 1 ≤ M, 9^j < (8^j)².
-/

@[expose] public section

namespace Collatz414

private theorem powLt {a c l : ℕ} (hac : a < c) (hl : 0 < l) : a ^ l < c ^ l := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hl)
  have hle : a ^ t ≤ c ^ t := Nat.pow_le_pow_left hac.le t
  have hpos : 0 < c ^ t := pow_pos (by omega) t
  rw [pow_succ, pow_succ]
  nlinarith [hle, hac, hpos, Nat.zero_le a]

theorem block_swap_gap_le (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (R : List Bool) {u v : ℕ}
    (hu : Trace (List.replicate i true ++ List.replicate j false ++ R) u u)
    (hv : Trace (List.replicate j false ++ List.replicate i true ++ R) v v) :
    3 ^ (i + R.count true) * 9 ^ (j + R.count false)
        < 4 ^ (i + R.count true) * 8 ^ (j + R.count false) ∧
      4 ^ (i + R.count true) * 8 ^ (j + R.count false)
        - 3 ^ (i + R.count true) * 9 ^ (j + R.count false)
        ≤ (4 ^ i - 3 ^ i) * (9 ^ j - 8 ^ j) := by
  have key := block_swap_identity i j R hu hv
  obtain ⟨a, ha⟩ : ∃ a, a = i + R.count true := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = j + R.count false := ⟨_, rfl⟩
  rw [← ha, ← hb]
  have E1 : (4:ℕ) ^ i * 8 ^ j * 2 ^ (pExp R) = 4 ^ a * 8 ^ b := by
    rw [pExp_count R, pow2_split, ha, hb]
    ring
  have E2 : (3:ℕ) ^ i * 9 ^ j * 3 ^ (qExp R) = 3 ^ a * 9 ^ b := by
    rw [qExp_count R, pow3_split, ha, hb]
    ring
  have E1z : (4:ℤ) ^ i * 8 ^ j * 2 ^ (pExp R) = 4 ^ a * 8 ^ b := by exact_mod_cast E1
  have E2z : (3:ℤ) ^ i * 9 ^ j * 3 ^ (qExp R) = 3 ^ a * 9 ^ b := by exact_mod_cast E2
  rw [E1z, E2z] at key
  -- Δ > 0
  have hmem : false ∈ List.replicate i true ++ List.replicate j false ++ R :=
    List.mem_append.mpr (Or.inl (List.mem_append.mpr
      (Or.inr (List.mem_replicate.mpr ⟨by omega, rfl⟩))))
  have hgap := (trace_gap _ hu).2 hmem
  have hpw : pExp (List.replicate i true ++ List.replicate j false ++ R) = 2 * a + 3 * b := by
    rw [pExp_count]
    simp [List.count_append, List.count_replicate]
    omega
  have hqw : qExp (List.replicate i true ++ List.replicate j false ++ R) = a + 2 * b := by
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
  have h34 : 3 ^ i < 4 ^ i := powLt (by norm_num) (by omega)
  have h89 : 8 ^ j < 9 ^ j := powLt (by norm_num) (by omega)
  have h34z : (3:ℤ) ^ i < 4 ^ i := by exact_mod_cast h34
  have h89z : (8:ℤ) ^ j < 9 ^ j := by exact_mod_cast h89
  have hK : 0 < (3:ℤ) ^ (qExp R) * ((4 ^ i - 3 ^ i) * (9 ^ j - 8 ^ j)) :=
    mul_pos (by positivity) (mul_pos (by linarith) (by linarith))
  have hdiff : (0:ℤ) < (u : ℤ) - v := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  -- nach ℕ
  have hMN : 3 ^ a * 9 ^ b < 4 ^ a * 8 ^ b := by
    have : (3:ℤ) ^ a * 9 ^ b < 4 ^ a * 8 ^ b := by linarith
    exact_mod_cast this
  refine ⟨hMN, ?_⟩
  have hvu : v < u := by
    have : (v : ℤ) < u := by linarith
    exact_mod_cast this
  have hnat : (4 ^ a * 8 ^ b - 3 ^ a * 9 ^ b) * (u - v)
      = 3 ^ (qExp R) * ((4 ^ i - 3 ^ i) * (9 ^ j - 8 ^ j)) := by
    have hz : (((4 ^ a * 8 ^ b - 3 ^ a * 9 ^ b) * (u - v) : ℕ) : ℤ)
        = ((3 ^ (qExp R) * ((4 ^ i - 3 ^ i) * (9 ^ j - 8 ^ j)) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hMN.le, Nat.cast_sub hvu.le, Nat.cast_sub h34.le,
        Nat.cast_sub h89.le]
      linear_combination key
    exact_mod_cast hz
  -- Δ teilerfremd zu 3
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
  have hdvdK : (4 ^ a * 8 ^ b - 3 ^ a * 9 ^ b) ∣ (4 ^ i - 3 ^ i) * (9 ^ j - 8 ^ j) :=
    Nat.Coprime.dvd_of_dvd_mul_left hcop ⟨u - v, hnat.symm⟩
  have hKpos : 0 < (4 ^ i - 3 ^ i) * (9 ^ j - 8 ^ j) :=
    Nat.mul_pos (by omega) (by omega)
  exact Nat.le_of_dvd hKpos hdvdK

theorem block_swap_lt_cube (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (R : List Bool) {u v M : ℕ}
    (hu0 : 0 < u)
    (hu : Trace (List.replicate i true ++ List.replicate j false ++ R) u u)
    (hv : Trace (List.replicate j false ++ List.replicate i true ++ R) v v)
    (hM : ∀ (w₁ w₂ : List Bool) (y : ℕ),
      w₁ ++ w₂ = List.replicate i true ++ List.replicate j false ++ R →
      Trace w₁ u y → y + 1 ≤ M) :
    4 ^ (i + R.count true) * 8 ^ (j + R.count false)
        - 3 ^ (i + R.count true) * 9 ^ (j + R.count false) < M ^ 3 := by
  have hle := (block_swap_gap_le i j hi hj R hu hv).2
  -- Blockstartwerte
  have hu' : Trace (List.replicate i true ++ (List.replicate j false ++ R)) u u := by
    rw [← List.append_assoc]
    exact hu
  obtain ⟨z, huA, huBR⟩ := trace_append.mp hu'
  have h4u : 4 ^ i ≤ u := A_block_le hu0 hu'
  have h8z : 8 ^ j ≤ z + 1 := B_block_le huBR
  have huM : u + 1 ≤ M :=
    hM [] (List.replicate i true ++ List.replicate j false ++ R) u (by simp) (by simp [Trace])
  have hzM : z + 1 ≤ M :=
    hM (List.replicate i true) (List.replicate j false ++ R) z
      (by rw [List.append_assoc]) huA
  have h4M : 4 ^ i ≤ M := by omega
  have h8M : 8 ^ j ≤ M := by omega
  -- (4^i − 3^i)(9^j − 8^j) ≤ 4^i·9^j < 4^i·(8^j)² ≤ M·M²
  have hK1 : (4 ^ i - 3 ^ i) * (9 ^ j - 8 ^ j) ≤ 4 ^ i * 9 ^ j :=
    Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have h64 : (8 ^ j) ^ 2 = 64 ^ j := by
    rw [← pow_mul, mul_comm j 2, pow_mul]
    norm_num
  have h964 : 9 ^ j < (8 ^ j) ^ 2 := by
    rw [h64]
    exact powLt (by norm_num) (by omega)
  have h4pos : 0 < 4 ^ i := by positivity
  have h1 : 4 ^ i * 9 ^ j < 4 ^ i * (8 ^ j) ^ 2 := Nat.mul_lt_mul_of_pos_left h964 h4pos
  have h2 : 4 ^ i * (8 ^ j) ^ 2 ≤ M * M ^ 2 :=
    Nat.mul_le_mul h4M (Nat.pow_le_pow_left h8M 2)
  have h3 : M * M ^ 2 = M ^ 3 := by ring
  exact lt_of_le_of_lt (hle.trans hK1) (lt_of_lt_of_le h1 (h2.trans h3.le))

end Collatz414
