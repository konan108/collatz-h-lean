module

public import Collatz.CycleEquation

set_option linter.style.header false

/-!
# Zyklische Schnittzertifikate (A3, Auftrag K1 bis K4)

Ein Zykluswort wird in Blöcke T_0, …, T_{k−1} zerlegt (zyklisch, Längen und Steigungen
beliebig). Mit x_j = Bahnwert vor T_j, P_j = 2^p(T_j), Q_j = 3^q(T_j), N_j = N(T_j),
h_j = P_j − Q_j und d_j = x_{j+1} − x_j gilt an jedem Übergang (K1, `cut_diff_elim`)

  L_j·d_{j+1} = R_j·d_j + K_j,  L_j = h_j·P_{j+1}, R_j = h_{j+1}·Q_j,
  K_j = h_j·N_{j+1} − h_{j+1}·N_j.

* K2: `SignPres L R K` (striktes Vorzeichen bleibt erhalten, d = 0 nur bei K = 0).
  `signPres_iff`: für K ≠ 0, L, R > 0 genau dann, wenn |K| ≠ L·r + R·s für alle r, s ∈ ℕ.
  `signPres_of_abs_lt`: hinreichend ist |K| < L und |K| < R.
* K3: `cyclic_cut_contradiction` (abstrakt, Σ d_j = 0 gegen Vorzeichentransport),
  `no_closed_of_cut_certificate` und `no_closed_of_cut_size` für Blocklisten.
* K4: `no_closed_mixed_ABB_ABBBABBBAB`: Keine zyklische Verkettung von ABB und
  ABBBABBBAB, in der beide vorkommen, ist geschlossen.

Ohne Rhin, ohne `native_decide`, für jeden Startwert.
-/

@[expose] public section

namespace Collatz414

/-! ### K1: Elimination des Bahnwerts -/

theorem cut_diff_elim {P Q N P' Q' N' x y z : ℤ} (h1 : P * y = Q * x + N)
    (h2 : P' * z = Q' * y + N') :
    (P - Q) * P' * (z - y) = (P' - Q') * Q * (y - x) + ((P - Q) * N' - (P' - Q') * N) := by
  linear_combination (P - Q) * h2 - (P' - Q') * h1

/-! ### K2: lokaler Vorzeichenerhalt -/

/-- Jede ganzzahlige Lösung von L·e = R·d + K erhält das strikte Vorzeichen;
d = 0 ist nur bei K = 0 möglich. -/
def SignPres (L R K : ℤ) : Prop :=
  ∀ d e : ℤ, L * e = R * d + K → (0 < d → 0 < e) ∧ (d < 0 → e < 0) ∧ (d = 0 → K = 0)

/-- |K| = L·r + R·s mit r, s ∈ ℕ. -/
def Repr (L R K : ℤ) : Prop := ∃ r s : ℕ, |K| = L * r + R * s

theorem signPres_of_abs_lt {L R K : ℤ} (hL : 0 < L) (hR : 0 < R) (hKL : |K| < L)
    (hKR : |K| < R) : SignPres L R K := by
  intro d e h
  have hK1 := neg_abs_le K
  have hK2 := le_abs_self K
  refine ⟨fun hd => ?_, fun hd => ?_, fun hd => ?_⟩
  · by_contra hc
    have hc' := not_lt.mp hc
    have hd1 : 1 ≤ d := by omega
    have p1 : L * e ≤ 0 := by nlinarith
    have p2 : R ≤ R * d := by nlinarith
    linarith
  · by_contra hc
    have hc' := not_lt.mp hc
    have hd1 : d ≤ -1 := by omega
    have p1 : 0 ≤ L * e := by nlinarith
    have p2 : R * d ≤ -R := by nlinarith
    linarith
  · subst hd
    rcases lt_trichotomy e 0 with he | he | he
    · have he1 : e ≤ -1 := by omega
      have p : L * e ≤ -L := by nlinarith
      linarith
    · subst he
      linarith
    · have he1 : 1 ≤ e := by omega
      have p : L ≤ L * e := by nlinarith
      linarith

theorem signPres_of_not_repr {L R K : ℤ} (hL : 0 < L) (hR : 0 < R) (hK : K ≠ 0)
    (hn : ¬ Repr L R K) : SignPres L R K := by
  intro d e h
  rcases lt_or_gt_of_ne hK with hneg | hpos
  · have habs : |K| = -K := abs_of_neg hneg
    refine ⟨fun hd => ?_, fun hd => ?_, fun hd => ?_⟩
    · by_contra hc
      apply hn
      refine ⟨(-e).toNat, d.toNat, ?_⟩
      rw [habs, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
      linear_combination h
    · by_contra hc
      have he : 0 ≤ e := by omega
      have p1 : 0 ≤ L * e := by nlinarith
      have p2 : R * d < 0 := by nlinarith
      linarith
    · exfalso
      subst hd
      have he : e < 0 := by
        by_contra hc
        have he' : 0 ≤ e := by omega
        have p1 : 0 ≤ L * e := by nlinarith
        linarith
      apply hn
      refine ⟨(-e).toNat, 0, ?_⟩
      rw [habs, Int.toNat_of_nonneg (by omega)]
      push_cast
      linear_combination h
  · have habs : |K| = K := abs_of_pos hpos
    refine ⟨fun hd => ?_, fun hd => ?_, fun hd => ?_⟩
    · by_contra hc
      have he : e ≤ 0 := by omega
      have p1 : L * e ≤ 0 := by nlinarith
      have p2 : 0 < R * d := by nlinarith
      linarith
    · by_contra hc
      apply hn
      refine ⟨e.toNat, (-d).toNat, ?_⟩
      rw [habs, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
      linear_combination -h
    · exfalso
      subst hd
      have he : 0 < e := by
        by_contra hc
        have he' : e ≤ 0 := by omega
        have p1 : L * e ≤ 0 := by nlinarith
        linarith
      apply hn
      refine ⟨e.toNat, 0, ?_⟩
      rw [habs, Int.toNat_of_nonneg (by omega)]
      push_cast
      linear_combination -h

theorem not_signPres_of_repr {L R K : ℤ} (hK : K ≠ 0) (hr : Repr L R K) :
    ¬ SignPres L R K := by
  intro hs
  obtain ⟨r, s, hrs⟩ := hr
  rcases lt_or_gt_of_ne hK with hneg | hpos
  · rw [abs_of_neg hneg] at hrs
    obtain ⟨h1, -, h3⟩ := hs (s : ℤ) (-(r : ℤ)) (by linear_combination hrs)
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · subst h0
      exact hK (h3 (by simp))
    · have := h1 (by exact_mod_cast h0)
      omega
  · rw [abs_of_pos hpos] at hrs
    obtain ⟨-, h2, h3⟩ := hs (-(s : ℤ)) (r : ℤ) (by linear_combination -hrs)
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · subst h0
      exact hK (h3 (by simp))
    · have := h2 (by omega)
      omega

/-- Exaktes lokales Schnittkriterium. -/
theorem signPres_iff {L R K : ℤ} (hL : 0 < L) (hR : 0 < R) (hK : K ≠ 0) :
    SignPres L R K ↔ ¬ Repr L R K :=
  ⟨fun h hr => not_signPres_of_repr hK hr h, signPres_of_not_repr hL hR hK⟩

/-! ### K3: zyklischer Ausschluss, abstrakt -/

theorem cyclic_cut_contradiction (k : ℕ) (hk : 0 < k) (P Q N x : ℕ → ℤ)
    (hx : ∀ j, x (j + k) = x j)
    (heq : ∀ j, P j * x (j + 1) = Q j * x j + N j)
    (hsp : ∀ j, SignPres ((P j - Q j) * P (j + 1)) ((P (j + 1) - Q (j + 1)) * Q j)
      ((P j - Q j) * N (j + 1) - (P (j + 1) - Q (j + 1)) * N j))
    (hK : ∃ j, (P j - Q j) * N (j + 1) - (P (j + 1) - Q (j + 1)) * N j ≠ 0) : False := by
  have loc := fun j => cut_diff_elim (heq j) (heq (j + 1))
  -- Teleskopsumme
  have hsum : ∑ j ∈ Finset.range k, (x (j + 1) - x j) = 0 := by
    rw [Finset.sum_range_sub x k]
    have := hx 0
    rw [zero_add] at this
    rw [this, sub_self]
  -- Periodizität der Differenzen
  have hxp : ∀ t j, x (j + k * t) = x j := by
    intro t
    induction t with
    | zero => intro j; simp
    | succ t ih =>
      intro j
      rw [show j + k * (t + 1) = (j + k * t) + k by ring, hx, ih]
  have hdp : ∀ t j, x (j + k * t + 1) - x (j + k * t) = x (j + 1) - x j := by
    intro t j
    rw [show j + k * t + 1 = (j + 1) + k * t by ring, hxp, hxp]
  have hshift : ∀ j j1, j1 + (j + k * j1 - j1) = j + k * j1 := by
    intro j j1
    have : j1 ≤ k * j1 := by nlinarith
    omega
  have hne : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr hk⟩
  by_cases hall : ∀ j, x (j + 1) - x j = 0
  · obtain ⟨j0, hj0⟩ := hK
    exact hj0 ((hsp j0 _ _ (loc j0)).2.2 (hall j0))
  · obtain ⟨j1, hj1⟩ := not_forall.mp hall
    rcases lt_or_gt_of_ne hj1 with hneg | hpos
    · have prop : ∀ m, x (j1 + m + 1) - x (j1 + m) < 0 := by
        intro m
        induction m with
        | zero => simpa using hneg
        | succ m ih =>
          have := (hsp (j1 + m) _ _ (loc (j1 + m))).2.1 ih
          rw [show j1 + (m + 1) = j1 + m + 1 by ring]
          exact this
      have hallneg : ∀ j, x (j + 1) - x j < 0 := by
        intro j
        have h1 := prop (j + k * j1 - j1)
        rw [hshift j j1, hdp] at h1
        exact h1
      have hlt : ∑ j ∈ Finset.range k, (x (j + 1) - x j) < ∑ j ∈ Finset.range k, (0:ℤ) :=
        Finset.sum_lt_sum_of_nonempty hne (fun j _ => hallneg j)
      rw [Finset.sum_const_zero] at hlt
      linarith
    · have prop : ∀ m, 0 < x (j1 + m + 1) - x (j1 + m) := by
        intro m
        induction m with
        | zero => simpa using hpos
        | succ m ih =>
          have := (hsp (j1 + m) _ _ (loc (j1 + m))).1 ih
          rw [show j1 + (m + 1) = j1 + m + 1 by ring]
          exact this
      have hallpos : ∀ j, 0 < x (j + 1) - x j := by
        intro j
        have h1 := prop (j + k * j1 - j1)
        rw [hshift j j1, hdp] at h1
        exact h1
      have hlt : ∑ j ∈ Finset.range k, (0:ℤ) < ∑ j ∈ Finset.range k, (x (j + 1) - x j) :=
        Finset.sum_lt_sum_of_nonempty hne (fun j _ => hallpos j)
      rw [Finset.sum_const_zero] at hlt
      linarith

/-! ### K3: Blocklisten -/

/-- j-ter Block (leer außerhalb der Liste). -/
def nthB : List (List Bool) → ℕ → List Bool
  | [], _ => []
  | u :: _, 0 => u
  | _ :: us, i + 1 => nthB us i

theorem nthB_mem : ∀ (bs : List (List Bool)) (j : ℕ), j < bs.length → nthB bs j ∈ bs
  | [], _, h => by simp at h
  | u :: bs, 0, _ => by simp [nthB]
  | u :: bs, j + 1, h => by
    have := nthB_mem bs j (by simp at h; omega)
    simp [nthB, this]

theorem mem_nthB {u : List Bool} (bs : List (List Bool)) (h : u ∈ bs) :
    ∃ i < bs.length, nthB bs i = u := by
  induction bs with
  | nil => simp at h
  | cons v bs ih =>
    rcases List.mem_cons.mp h with e | h'
    · exact ⟨0, by simp, by simp [nthB, e]⟩
    · obtain ⟨i, hi, e⟩ := ih h'
      exact ⟨i + 1, by simp [hi], by simpa [nthB] using e⟩

theorem trace_flatten_points (bs : List (List Bool)) : ∀ {a b : ℕ}, Trace bs.flatten a b →
    ∃ pts : ℕ → ℕ, pts 0 = a ∧ pts bs.length = b ∧
      ∀ j < bs.length, Trace (nthB bs j) (pts j) (pts (j + 1)) := by
  induction bs with
  | nil =>
    intro a b h
    simp only [List.flatten_nil, Trace] at h
    exact ⟨fun _ => a, rfl, h, fun j hj => by simp at hj⟩
  | cons u bs ih =>
    intro a b h
    rw [List.flatten_cons] at h
    obtain ⟨y, hu, hrest⟩ := trace_append.mp h
    obtain ⟨pts, h0, hl, htr⟩ := ih hrest
    refine ⟨fun j => if j = 0 then a else pts (j - 1), by simp, by simp [hl], ?_⟩
    intro j hj
    cases j with
    | zero => simpa [nthB, h0] using hu
    | succ i =>
      simp only [List.length_cons] at hj
      simpa [nthB] using htr i (by omega)

/-- Übergangsgrößen L, R, K für Block u gefolgt von Block v. -/
def pairL (u v : List Bool) : ℤ := (2 ^ pExp u - 3 ^ qExp u) * 2 ^ pExp v

def pairR (u v : List Bool) : ℤ := (2 ^ pExp v - 3 ^ qExp v) * 3 ^ qExp u

def pairK (u v : List Bool) : ℤ :=
  (2 ^ pExp u - 3 ^ qExp u) * Nw v - (2 ^ pExp v - 3 ^ qExp v) * Nw u

def blockAt (bs : List (List Bool)) (j : ℕ) : List Bool := nthB bs (j % bs.length)

def bP (bs : List (List Bool)) (j : ℕ) : ℤ := 2 ^ pExp (blockAt bs j)

def bQ (bs : List (List Bool)) (j : ℕ) : ℤ := 3 ^ qExp (blockAt bs j)

def bN (bs : List (List Bool)) (j : ℕ) : ℤ := Nw (blockAt bs j)

/-- Hauptsatz K3: Erfüllt jeder zyklische Übergang den lokalen Vorzeichenerhalt und ist
mindestens ein K_j ≠ 0, dann ist die Verkettung der Blöcke nie geschlossen. -/
theorem no_closed_of_cut_certificate (bs : List (List Bool)) (hk : 2 ≤ bs.length)
    (hsp : ∀ j < bs.length,
      SignPres (pairL (nthB bs j) (nthB bs ((j + 1) % bs.length)))
        (pairR (nthB bs j) (nthB bs ((j + 1) % bs.length)))
        (pairK (nthB bs j) (nthB bs ((j + 1) % bs.length))))
    (hK : ∃ j < bs.length, pairK (nthB bs j) (nthB bs ((j + 1) % bs.length)) ≠ 0)
    {x : ℕ} (h : Trace bs.flatten x x) : False := by
  obtain ⟨pts, h0, hl, hj⟩ := trace_flatten_points bs h
  have hpos : 0 < bs.length := by omega
  apply cyclic_cut_contradiction bs.length hpos (bP bs) (bQ bs) (bN bs)
    (fun j => (pts (j % bs.length) : ℤ))
  · intro j
    simp only [Nat.add_mod_right]
  · intro j
    have hjk := Nat.mod_lt j hpos
    have tr := hj (j % bs.length) hjk
    have hnext : pts (j % bs.length + 1) = pts ((j + 1) % bs.length) := by
      rcases Nat.lt_or_ge (j % bs.length + 1) bs.length with hlt | hge
      · rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < bs.length by omega), Nat.mod_eq_of_lt hlt]
      · have e1 : j % bs.length + 1 = bs.length := by omega
        have e2 : (j + 1) % bs.length = 0 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < bs.length by omega), e1, Nat.mod_self]
        rw [e1, e2, hl, h0]
    have ta := trace_affine _ tr
    simp only [bP, bQ, bN, blockAt]
    rw [← hnext]
    exact_mod_cast ta
  · intro j
    have e : (j % bs.length + 1) % bs.length = (j + 1) % bs.length :=
      Nat.mod_add_mod j bs.length 1
    have := hsp (j % bs.length) (Nat.mod_lt _ hpos)
    rw [e] at this
    exact this
  · obtain ⟨j0, hj0, hK0⟩ := hK
    refine ⟨j0, ?_⟩
    have e : j0 % bs.length = j0 := Nat.mod_eq_of_lt hj0
    simp only [bP, bQ, bN, blockAt, e]
    exact hK0

/-- Größenkorollar: |K_j| < L_j und |K_j| < R_j an jedem Übergang genügt. -/
theorem no_closed_of_cut_size (bs : List (List Bool)) (hk : 2 ≤ bs.length)
    (hh : ∀ j < bs.length, (3 : ℤ) ^ qExp (nthB bs j) < 2 ^ pExp (nthB bs j))
    (hsize : ∀ j < bs.length,
      |pairK (nthB bs j) (nthB bs ((j + 1) % bs.length))|
          < pairL (nthB bs j) (nthB bs ((j + 1) % bs.length)) ∧
        |pairK (nthB bs j) (nthB bs ((j + 1) % bs.length))|
          < pairR (nthB bs j) (nthB bs ((j + 1) % bs.length)))
    (hK : ∃ j < bs.length, pairK (nthB bs j) (nthB bs ((j + 1) % bs.length)) ≠ 0)
    {x : ℕ} (h : Trace bs.flatten x x) : False := by
  have hpos : 0 < bs.length := by omega
  refine no_closed_of_cut_certificate bs hk (fun j hj => ?_) hK h
  have h1 := hh j hj
  have h2 := hh ((j + 1) % bs.length) (Nat.mod_lt _ hpos)
  refine signPres_of_abs_lt ?_ ?_ (hsize j hj).1 (hsize j hj).2
  · simp only [pairL]
    have : (0:ℤ) < 2 ^ pExp (nthB bs ((j + 1) % bs.length)) := by positivity
    exact mul_pos (by linarith) this
  · simp only [pairR]
    have : (0:ℤ) < 3 ^ qExp (nthB bs j) := by positivity
    exact mul_pos (by linarith) this

/-! ### K4: gemischte Verkettungen von ABB und ABBBABBBAB -/

/-- ABB -/
def wS : List Bool := [true, false, false]

/-- ABBBABBBAB -/
def wT : List Bool := [true, false, false, false, true, false, false, false, true, false]

theorem pS : pExp wS = 8 := by rfl
theorem qS : qExp wS = 5 := by rfl
theorem NS : Nw wS = 68 := by rfl
theorem pT : pExp wT = 27 := by rfl
theorem qT : qExp wT = 17 := by rfl
theorem NT : Nw wT = 116028676 := by rfl

theorem sp_ST (u v : List Bool) (hu : u = wS ∨ u = wT) (hv : v = wS ∨ v = wT) :
    SignPres (pairL u v) (pairR u v) (pairK u v) := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    apply signPres_of_abs_lt <;> norm_num [pairL, pairR, pairK, pS, qS, NS, pT, qT, NT]

theorem pairK_ne (u v : List Bool) (hu : u = wS ∨ u = wT) (hv : v = wS ∨ v = wT)
    (h : u ≠ v) : pairK u v ≠ 0 := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact absurd rfl h
  · norm_num [pairK, pS, qS, NS, pT, qT, NT]
  · norm_num [pairK, pS, qS, NS, pT, qT, NT]
  · exact absurd rfl h

theorem no_closed_mixed_ABB_ABBBABBBAB (bs : List (List Bool))
    (hmem : ∀ u ∈ bs, u = wS ∨ u = wT) (hS : wS ∈ bs) (hT : wT ∈ bs) {x : ℕ}
    (h : Trace bs.flatten x x) : False := by
  obtain ⟨iS, hiS, eS⟩ := mem_nthB bs hS
  obtain ⟨iT, hiT, eT⟩ := mem_nthB bs hT
  have hST : wS ≠ wT := by decide
  have hne : iS ≠ iT := by
    rintro rfl
    exact hST (eS.symm.trans eT)
  have hk : 2 ≤ bs.length := by omega
  have hpos : 0 < bs.length := by omega
  have cls : ∀ j < bs.length, nthB bs j = wS ∨ nthB bs j = wT :=
    fun j hj => hmem _ (nthB_mem bs j hj)
  have cls' : ∀ j, nthB bs ((j + 1) % bs.length) = wS ∨ nthB bs ((j + 1) % bs.length) = wT :=
    fun j => cls _ (Nat.mod_lt _ hpos)
  apply no_closed_of_cut_certificate bs hk (fun j hj => sp_ST _ _ (cls j hj) (cls' j)) ?_ h
  by_contra hno
  have hall : ∀ j < bs.length, nthB bs ((j + 1) % bs.length) = nthB bs j := by
    intro j hj
    by_contra hneq
    exact hno ⟨j, hj, pairK_ne _ _ (cls j hj) (cls' j) (Ne.symm hneq)⟩
  have hconst : ∀ j, j < bs.length → nthB bs j = nthB bs 0 := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have h1 := hall j (by omega)
      rw [Nat.mod_eq_of_lt hj] at h1
      rw [h1]
      exact ih (by omega)
  exact hST (eS.symm.trans ((hconst iS hiS).trans ((hconst iT hiT).symm.trans eT)))

end Collatz414
