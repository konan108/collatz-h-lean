module

public import Collatz.TwoPairWeak

set_option linter.style.header false

/-!
# Gemeinsame Teleskopabschätzung für m Laufpaare

Ein Zykluswort aus m Laufpaaren A^(i_1) B^(j_1) … A^(i_m) B^(j_m) wird als Liste
`ps = [(i_1, j_1), …, (i_m, j_m)]` beschrieben (`pairsW`). Mit A = Σ i_r, B = Σ j_r,
P = 4^A·8^B, Q = 3^A·9^B und D = P − Q gilt:

* `telT_eq`: N(w) + D = T(ps), mit der Rekursion
  T((i,j) :: rest) = 3^A'·9^B'·9^j·(4^i − 3^i) + 4^i·8^j·T(rest)   (A', B' Summen von rest).
* `telT_le` (Teleskop): T(ps) ≤ 9^B·(4^A − 3^A).
* `telT_dvd_last`: 9^j teilt T(ps), wenn (i, j) das letzte Paar ist.
* `telescope_pair_bound`: Für einen positiven Zyklus und jedes Paar (i, j) in ps:
  D · 9^j < 9^B · 4^A.  (Rotation bringt (i, j) ans Ende; ggT(D, 3) = 1.)
* `telescope_cycle`: Multipliziert über alle m Paare:
  D^m · 9^B < (9^B · 4^A)^m.
* `telescope_a_lt_b`: A < B (aus `closed_cntA_lt`).

Für m = 1 ist das D < 4^A, für m = 2 genau D² < 16^A·9^B (wie in TwoPairWeak).
Ohne Hypothese, ohne native_decide.
-/

@[expose] public section

namespace Collatz414

/-- Das Wort aus den Laufpaaren A^i B^j der Liste. -/
def pairsW : List (ℕ × ℕ) → List Bool
  | [] => []
  | (i, j) :: ps => pairW i j ++ pairsW ps

/-- Gesamtzahl der A-Schritte. -/
def sumA (ps : List (ℕ × ℕ)) : ℕ := (ps.map Prod.fst).sum

/-- Gesamtzahl der B-Schritte. -/
def sumB (ps : List (ℕ × ℕ)) : ℕ := (ps.map Prod.snd).sum

theorem sumA_cons (i j : ℕ) (ps : List (ℕ × ℕ)) : sumA ((i, j) :: ps) = i + sumA ps := by
  simp [sumA]

theorem sumB_cons (i j : ℕ) (ps : List (ℕ × ℕ)) : sumB ((i, j) :: ps) = j + sumB ps := by
  simp [sumB]

theorem pairsW_append (s t : List (ℕ × ℕ)) : pairsW (s ++ t) = pairsW s ++ pairsW t := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    obtain ⟨i, j⟩ := p
    simp [pairsW, ih]

theorem pExp_pairsW (ps : List (ℕ × ℕ)) : pExp (pairsW ps) = 2 * sumA ps + 3 * sumB ps := by
  induction ps with
  | nil => simp [pairsW, pExp, sumA, sumB]
  | cons p ps ih =>
    obtain ⟨i, j⟩ := p
    simp only [pairsW, pExp_append, pExp_pair, ih, sumA_cons, sumB_cons]
    ring

theorem qExp_pairsW (ps : List (ℕ × ℕ)) : qExp (pairsW ps) = sumA ps + 2 * sumB ps := by
  induction ps with
  | nil => simp [pairsW, qExp, sumA, sumB]
  | cons p ps ih =>
    obtain ⟨i, j⟩ := p
    simp only [pairsW, qExp_append, qExp_pair, ih, sumA_cons, sumB_cons]
    ring

/-! ### Der Teleskopterm T -/

/-- T(ps) = N(w) + D, rekursiv. -/
def telT : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (i, j) :: ps =>
    3 ^ sumA ps * 9 ^ sumB ps * (9 ^ j * (4 ^ i - 3 ^ i)) + 4 ^ i * 8 ^ j * telT ps

theorem telT_eq (ps : List (ℕ × ℕ)) :
    (Nw (pairsW ps) : ℤ) + (4:ℤ) ^ sumA ps * 8 ^ sumB ps - (3:ℤ) ^ sumA ps * 9 ^ sumB ps =
      (telT ps : ℤ) := by
  induction ps with
  | nil => simp [pairsW, Nw, telT, sumA, sumB]
  | cons p ps ih =>
    obtain ⟨i, j⟩ := p
    have h34 : 3 ^ i ≤ 4 ^ i := Nat.pow_le_pow_left (by norm_num) i
    have hN : Nw (pairsW ((i, j) :: ps)) =
        3 ^ sumA ps * 9 ^ sumB ps * Nw (pairW i j) + 4 ^ i * 8 ^ j * Nw (pairsW ps) := by
      simp only [pairsW]
      rw [numerator_append, qExp_pairsW, pExp_pair]
      have a1 : (3:ℕ) ^ (sumA ps + 2 * sumB ps) = 3 ^ sumA ps * 9 ^ sumB ps := by
        rw [pow_add, pow_mul]
        norm_num
      have a2 : (2:ℕ) ^ (2 * i + 3 * j) = 4 ^ i * 8 ^ j := by
        rw [pow_add, pow_mul, pow_mul]
        norm_num
      rw [a1, a2]
    have n1 : (Nw (pairW i j) : ℤ) = 4 ^ i * 9 ^ j - 4 ^ i * 8 ^ j := by
      have hz : ((Nw (pairW i j) + 4 ^ i * 8 ^ j : ℕ) : ℤ) = ((4 ^ i * 9 ^ j : ℕ) : ℤ) := by
        rw [Nw_pair]
      push_cast at hz
      linarith
    rw [hN, sumA_cons, sumB_cons]
    simp only [telT]
    push_cast [Nat.cast_sub h34]
    rw [n1, ← ih]
    ring

/-- Teleskop: T(ps) ≤ 9^B·(4^A − 3^A). -/
theorem telT_le (ps : List (ℕ × ℕ)) : telT ps ≤ 9 ^ sumB ps * (4 ^ sumA ps - 3 ^ sumA ps) := by
  induction ps with
  | nil => simp [telT, sumA, sumB]
  | cons p ps ih =>
    obtain ⟨i, j⟩ := p
    have h89 : 8 ^ j ≤ 9 ^ j := Nat.pow_le_pow_left (by norm_num) j
    have h34i : 3 ^ i ≤ 4 ^ i := Nat.pow_le_pow_left (by norm_num) i
    have h34A : 3 ^ sumA ps ≤ 4 ^ sumA ps := Nat.pow_le_pow_left (by norm_num) _
    have h34s : 3 ^ (i + sumA ps) ≤ 4 ^ (i + sumA ps) := Nat.pow_le_pow_left (by norm_num) _
    have tel : 3 ^ sumA ps * (4 ^ i - 3 ^ i) + 4 ^ i * (4 ^ sumA ps - 3 ^ sumA ps) =
        4 ^ (i + sumA ps) - 3 ^ (i + sumA ps) := by
      zify [h34i, h34A, h34s]
      ring
    calc telT ((i, j) :: ps)
        = 3 ^ sumA ps * 9 ^ sumB ps * (9 ^ j * (4 ^ i - 3 ^ i)) + 4 ^ i * 8 ^ j * telT ps := by
          simp only [telT]
      _ ≤ 3 ^ sumA ps * 9 ^ sumB ps * (9 ^ j * (4 ^ i - 3 ^ i)) +
            4 ^ i * 9 ^ j * (9 ^ sumB ps * (4 ^ sumA ps - 3 ^ sumA ps)) :=
          Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left _ h89) ih) _
      _ = 9 ^ (j + sumB ps) *
            (3 ^ sumA ps * (4 ^ i - 3 ^ i) + 4 ^ i * (4 ^ sumA ps - 3 ^ sumA ps)) := by ring
      _ = 9 ^ sumB ((i, j) :: ps) * (4 ^ sumA ((i, j) :: ps) - 3 ^ sumA ((i, j) :: ps)) := by
          rw [tel, sumA_cons, sumB_cons]

theorem sumB_snoc (s : List (ℕ × ℕ)) (i j : ℕ) : sumB (s ++ [(i, j)]) = sumB s + j := by
  simp [sumB]

/-- 9^j teilt T, wenn (i, j) das letzte Paar ist. -/
theorem telT_dvd_last (i j : ℕ) : ∀ s : List (ℕ × ℕ), 9 ^ j ∣ telT (s ++ [(i, j)]) := by
  intro s
  induction s with
  | nil =>
    exact ⟨4 ^ i - 3 ^ i, by simp [telT, sumA, sumB]⟩
  | cons p s ih =>
    obtain ⟨i', j'⟩ := p
    simp only [List.cons_append, telT]
    have hjB : j ≤ sumB (s ++ [(i, j)]) := by
      rw [sumB_snoc]
      omega
    exact dvd_add (Dvd.dvd.mul_right (Dvd.dvd.mul_left (pow_dvd_pow 9 hjB) _) _)
      (Dvd.dvd.mul_left ih _)

theorem telT_pos {ps : List (ℕ × ℕ)} (hne : ps ≠ []) (hpos : ∀ p ∈ ps, 0 < p.1) :
    0 < telT ps := by
  cases ps with
  | nil => exact absurd rfl hne
  | cons p ps =>
    obtain ⟨i, j⟩ := p
    have hi : 0 < i := hpos (i, j) (by simp)
    have h : (3:ℕ) ^ i < 4 ^ i := Nat.pow_lt_pow_left (by norm_num) hi.ne'
    have hs : 0 < 4 ^ i - 3 ^ i := Nat.sub_pos_of_lt h
    have hm : 0 < 3 ^ sumA ps * 9 ^ sumB ps * (9 ^ j * (4 ^ i - 3 ^ i)) :=
      Nat.mul_pos (by positivity) (Nat.mul_pos (by positivity) hs)
    simp only [telT]
    omega

/-! ### Schranke für das letzte Paar -/

theorem telescope_last {L : List (ℕ × ℕ)} {i j y : ℕ} (hL : ∃ L0, L = L0 ++ [(i, j)])
    (hpos : ∀ p ∈ L, 0 < p.1) (hj : 0 < j) (h : Trace (pairsW L) y y) :
    (4 ^ sumA L * 8 ^ sumB L - 3 ^ sumA L * 9 ^ sumB L) * 9 ^ j < 9 ^ sumB L * 4 ^ sumA L := by
  obtain ⟨L0, rfl⟩ := hL
  have hB : false ∈ pairsW (L0 ++ [(i, j)]) := by
    rw [pairsW_append]
    simp [pairsW, pairW, Nat.pos_iff_ne_zero.mp hj]
  obtain ⟨hlt, hx⟩ := closed_gap_pos h hB
  have e2 : (2:ℕ) ^ pExp (pairsW (L0 ++ [(i, j)])) =
      4 ^ sumA (L0 ++ [(i, j)]) * 8 ^ sumB (L0 ++ [(i, j)]) := by
    rw [pExp_pairsW, pow_add, pow_mul, pow_mul]
    norm_num
  have e3 : (3:ℕ) ^ qExp (pairsW (L0 ++ [(i, j)])) =
      3 ^ sumA (L0 ++ [(i, j)]) * 9 ^ sumB (L0 ++ [(i, j)]) := by
    rw [qExp_pairsW, pow_add, pow_mul]
    norm_num
  rw [e2, e3] at hlt
  have hN : (4 ^ sumA (L0 ++ [(i, j)]) * 8 ^ sumB (L0 ++ [(i, j)]) -
      3 ^ sumA (L0 ++ [(i, j)]) * 9 ^ sumB (L0 ++ [(i, j)])) ∣ Nw (pairsW (L0 ++ [(i, j)])) := by
    refine ⟨y, ?_⟩
    have e := trace_affine _ h
    rw [e2, e3] at e
    rw [Nat.sub_mul]
    omega
  have hT : Nw (pairsW (L0 ++ [(i, j)])) +
      (4 ^ sumA (L0 ++ [(i, j)]) * 8 ^ sumB (L0 ++ [(i, j)]) -
        3 ^ sumA (L0 ++ [(i, j)]) * 9 ^ sumB (L0 ++ [(i, j)])) = telT (L0 ++ [(i, j)]) := by
    have key := telT_eq (L0 ++ [(i, j)])
    have hz : ((Nw (pairsW (L0 ++ [(i, j)])) +
        (4 ^ sumA (L0 ++ [(i, j)]) * 8 ^ sumB (L0 ++ [(i, j)]) -
          3 ^ sumA (L0 ++ [(i, j)]) * 9 ^ sumB (L0 ++ [(i, j)])) : ℕ) : ℤ) =
        (telT (L0 ++ [(i, j)]) : ℤ) := by
      push_cast [Nat.cast_sub hlt.le]
      linarith
    exact_mod_cast hz
  have hDT : (4 ^ sumA (L0 ++ [(i, j)]) * 8 ^ sumB (L0 ++ [(i, j)]) -
      3 ^ sumA (L0 ++ [(i, j)]) * 9 ^ sumB (L0 ++ [(i, j)])) ∣ telT (L0 ++ [(i, j)]) := by
    rw [← hT]
    exact dvd_add hN dvd_rfl
  obtain ⟨Y, hY⟩ := telT_dvd_last i j L0
  rw [hY] at hDT
  -- ggT(D, 3) = 1
  have hP3 : ¬ 3 ∣ 4 ^ sumA (L0 ++ [(i, j)]) * 8 ^ sumB (L0 ++ [(i, j)]) := by
    intro hd
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp hd with h4 | h8
    · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h4
      norm_num at this
    · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h8
      norm_num at this
  have hB0 : sumB (L0 ++ [(i, j)]) ≠ 0 := by
    rw [sumB_snoc]
    omega
  have hQ3 : 3 ∣ 3 ^ sumA (L0 ++ [(i, j)]) * 9 ^ sumB (L0 ++ [(i, j)]) :=
    Dvd.dvd.mul_left (dvd_pow (by norm_num : (3:ℕ) ∣ 9) hB0) _
  have hD3 : ¬ 3 ∣ (4 ^ sumA (L0 ++ [(i, j)]) * 8 ^ sumB (L0 ++ [(i, j)]) -
      3 ^ sumA (L0 ++ [(i, j)]) * 9 ^ sumB (L0 ++ [(i, j)])) := by
    intro hd
    apply hP3
    have := Nat.dvd_add hd hQ3
    rwa [Nat.sub_add_cancel hlt.le] at this
  have hc3 : Nat.Coprime (4 ^ sumA (L0 ++ [(i, j)]) * 8 ^ sumB (L0 ++ [(i, j)]) -
      3 ^ sumA (L0 ++ [(i, j)]) * 9 ^ sumB (L0 ++ [(i, j)])) 3 :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hD3)
  have e9 : (9:ℕ) ^ j = 3 ^ (2 * j) := by rw [pow_mul]; norm_num
  have hc : Nat.Coprime (4 ^ sumA (L0 ++ [(i, j)]) * 8 ^ sumB (L0 ++ [(i, j)]) -
      3 ^ sumA (L0 ++ [(i, j)]) * 9 ^ sumB (L0 ++ [(i, j)])) (9 ^ j) := by
    rw [e9]
    exact Nat.Coprime.pow_right _ hc3
  have hDY := Nat.Coprime.dvd_of_dvd_mul_left hc hDT
  -- Y > 0
  have hTpos := telT_pos (ps := L0 ++ [(i, j)]) (by simp) hpos
  have hYpos : 0 < Y := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    simp [hY] at hTpos
  have hle := Nat.le_of_dvd hYpos hDY
  have hs : 4 ^ sumA (L0 ++ [(i, j)]) - 3 ^ sumA (L0 ++ [(i, j)]) <
      4 ^ sumA (L0 ++ [(i, j)]) := Nat.sub_lt (by positivity) (by positivity)
  calc (4 ^ sumA (L0 ++ [(i, j)]) * 8 ^ sumB (L0 ++ [(i, j)]) -
        3 ^ sumA (L0 ++ [(i, j)]) * 9 ^ sumB (L0 ++ [(i, j)])) * 9 ^ j
      ≤ Y * 9 ^ j := Nat.mul_le_mul_right _ hle
    _ = telT (L0 ++ [(i, j)]) := by rw [hY]; ring
    _ ≤ 9 ^ sumB (L0 ++ [(i, j)]) *
          (4 ^ sumA (L0 ++ [(i, j)]) - 3 ^ sumA (L0 ++ [(i, j)])) := telT_le _
    _ < 9 ^ sumB (L0 ++ [(i, j)]) * 4 ^ sumA (L0 ++ [(i, j)]) :=
        mul_lt_mul_of_pos_left hs (by positivity)

/-! ### Schranke für jedes Paar (Rotation) -/

theorem telescope_pair_bound {ps : List (ℕ × ℕ)} {x : ℕ}
    (hpos : ∀ p ∈ ps, 0 < p.1 ∧ 0 < p.2) (h : Trace (pairsW ps) x x)
    {i j : ℕ} (hij : (i, j) ∈ ps) :
    (4 ^ sumA ps * 8 ^ sumB ps - 3 ^ sumA ps * 9 ^ sumB ps) * 9 ^ j <
      9 ^ sumB ps * 4 ^ sumA ps := by
  obtain ⟨s, t, hst⟩ := List.append_of_mem hij
  have hA : sumA (t ++ s ++ [(i, j)]) = sumA ps := by
    rw [hst]
    simp only [sumA, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil]
    omega
  have hBs : sumB (t ++ s ++ [(i, j)]) = sumB ps := by
    rw [hst]
    simp only [sumB, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil]
    omega
  have hw : pairsW ps = pairsW s ++ (pairW i j ++ pairsW t) := by
    rw [hst, pairsW_append]
    rfl
  rw [hw] at h
  obtain ⟨y1, h1⟩ := trace_rotate h
  rw [List.append_assoc] at h1
  obtain ⟨y2, h2⟩ := trace_rotate h1
  have hw' : pairsW (t ++ s ++ [(i, j)]) = (pairsW t ++ pairsW s) ++ pairW i j := by
    rw [pairsW_append, pairsW_append]
    simp [pairsW]
  rw [← hw'] at h2
  have hmem : ∀ p ∈ t ++ s ++ [(i, j)], 0 < p.1 := by
    intro p hp
    refine (hpos p ?_).1
    rw [hst]
    simp only [List.mem_append, List.mem_cons] at hp ⊢
    tauto
  have hj : 0 < j := (hpos (i, j) hij).2
  have hb := telescope_last ⟨t ++ s, rfl⟩ hmem hj h2
  rw [hA, hBs] at hb
  exact hb

/-! ### Produkt über alle Paare -/

theorem telescope_prod_le {D K : ℕ} : ∀ l : List (ℕ × ℕ), (∀ p ∈ l, D * 9 ^ p.2 < K) →
    D ^ l.length * 9 ^ sumB l ≤ K ^ l.length := by
  intro l
  induction l with
  | nil => intro _; simp [sumB]
  | cons p l ih =>
    intro hl
    obtain ⟨a, b⟩ := p
    have hp : D * 9 ^ b < K := hl (a, b) (by simp)
    have ih' := ih (fun q hq => hl q (by simp [hq]))
    rw [List.length_cons, sumB_cons]
    calc D ^ (l.length + 1) * 9 ^ (b + sumB l)
        = (D * 9 ^ b) * (D ^ l.length * 9 ^ sumB l) := by ring
      _ ≤ K * K ^ l.length := Nat.mul_le_mul hp.le ih'
      _ = K ^ (l.length + 1) := by ring

theorem telescope_prod_lt {D K : ℕ} {l : List (ℕ × ℕ)} (hne : l ≠ [])
    (hl : ∀ p ∈ l, D * 9 ^ p.2 < K) : D ^ l.length * 9 ^ sumB l < K ^ l.length := by
  cases l with
  | nil => exact absurd rfl hne
  | cons p l =>
    obtain ⟨a, b⟩ := p
    have hp : D * 9 ^ b < K := hl (a, b) (by simp)
    have ih' := telescope_prod_le l (fun q hq => hl q (by simp [hq]))
    have hK : 0 < K ^ l.length := pow_pos (lt_of_le_of_lt (Nat.zero_le _) hp) _
    rw [List.length_cons, sumB_cons]
    calc D ^ (l.length + 1) * 9 ^ (b + sumB l)
        = (D * 9 ^ b) * (D ^ l.length * 9 ^ sumB l) := by ring
      _ ≤ (D * 9 ^ b) * K ^ l.length := Nat.mul_le_mul_left _ ih'
      _ < K * K ^ l.length := mul_lt_mul_of_pos_right hp hK
      _ = K ^ (l.length + 1) := by ring

/-- Gemeinsame Teleskopabschätzung: D^m · 9^B < (9^B · 4^A)^m für jeden positiven
Zyklus aus m ≥ 1 Laufpaaren mit positiven Exponenten. -/
theorem telescope_cycle {ps : List (ℕ × ℕ)} {x : ℕ} (hne : ps ≠ [])
    (hpos : ∀ p ∈ ps, 0 < p.1 ∧ 0 < p.2) (h : Trace (pairsW ps) x x) :
    (4 ^ sumA ps * 8 ^ sumB ps - 3 ^ sumA ps * 9 ^ sumB ps) ^ ps.length * 9 ^ sumB ps <
      (9 ^ sumB ps * 4 ^ sumA ps) ^ ps.length :=
  telescope_prod_lt hne fun p hp =>
    telescope_pair_bound hpos h (i := p.1) (j := p.2) (by simpa using hp)

/-- Außerdem: weniger A- als B-Schritte. -/
theorem telescope_a_lt_b {ps : List (ℕ × ℕ)} {x : ℕ} (hne : ps ≠ [])
    (hpos : ∀ p ∈ ps, 0 < p.1 ∧ 0 < p.2) (h : Trace (pairsW ps) x x) :
    sumA ps < sumB ps := by
  have hB : false ∈ pairsW ps := by
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil ps hne
    obtain ⟨s, t, hst⟩ := List.append_of_mem hp
    rw [hst, pairsW_append]
    obtain ⟨i, j⟩ := p
    have hj : 0 < j := (hpos (i, j) hp).2
    simp [pairsW, pairW, Nat.pos_iff_ne_zero.mp hj]
  have hx := (closed_gap_pos h hB).2
  have hcA : cntA (pairsW ps) = sumA ps := by
    have := pExp_cnt (pairsW ps)
    have := qExp_cnt (pairsW ps)
    have := pExp_pairsW ps
    have := qExp_pairsW ps
    omega
  have hcB : cntB (pairsW ps) = sumB ps := by
    have := pExp_cnt (pairsW ps)
    have := qExp_cnt (pairsW ps)
    have := pExp_pairsW ps
    have := qExp_pairsW ps
    omega
  have hb0 : 0 < cntB (pairsW ps) := by
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil ps hne
    obtain ⟨s, t, hst⟩ := List.append_of_mem hp
    have hj : 0 < p.2 := (hpos p hp).2
    have : p.2 ≤ sumB ps := by
      rw [hst]
      simp only [sumB, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      omega
    omega
  have := closed_cntA_lt h hx hb0
  omega

end Collatz414
