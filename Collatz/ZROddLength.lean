module

public import Collatz.ZRJacobi

set_option linter.style.header false

/-!
# Zwei gleichgerichtete Rotations-Tausche bei beliebiger V-Anzahl (ungerade Blocklänge)

Erweiterung des Hauptsatzes `two_swap_no_cycle` (gerade V-Anzahl) auf ungerade V-Anzahl.

* `gcd_bound_d_rev`: q ungerade, q·p_T = p·q_T + d, g ∣ 2^p − 3^q, g ∣ 2^p_T + 3^q_T
  ⇒ g ∣ 2^d + 1. Keine Paritätsbedingung an p.
* `swap_pair_gcd_rev`: Wortform mit umgekehrter Determinantenorientierung.
* `NFParamsW`: Normalformparameter ohne die Bedingung 4b < n (V-Mehrheit zulässig).
* `TwoSwapRot.compl`: Das blockweise Komplement der Rotation, verglichen mit der inversen
  Rotation, hat wieder genau zwei disjunkte Tausche UV → VU an denselben Stellen.
* `cnf_no_cycle`: Das Komplement einer Normalform (beliebiges b) ist kein H-Zyklus:
  Schnittdeterminante −(n − 2m), also Δ ∣ 2^(n−2m) + 1, Widerspruch zum Jacobi-Schritt.
* `two_swap_no_cycle_odd_length`: Hauptsatz für jede ungerade Blocklänge, ohne Bedingung an
  die Parität der V-Anzahl, an Mehrheiten oder an Läufe.

Ohne EllisonBound, QuarterGap und andere externe zahlentheoretische Hypothesen.
-/

@[expose] public section

namespace Collatz414

/-! ### Arithmetik: umgekehrte Orientierung der Schnittdeterminante -/

theorem gcd_bound_d_rev {p q pT qT d : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) (hqo : Odd q)
    (hdet : q * pT = p * qT + d) {g : ℤ}
    (h1 : g ∣ (2 : ℤ) ^ p - 3 ^ q) (h2 : g ∣ (2 : ℤ) ^ pT + 3 ^ qT) :
    g ∣ 2 ^ d + 1 := by
  obtain ⟨c2, -⟩ := gap_cop hp hq h1
  have e1 : (3 : ℤ) ^ q ≡ 2 ^ p [ZMOD g] := Int.modEq_iff_dvd.mpr h1
  have e2 : -(3 : ℤ) ^ qT ≡ 2 ^ pT [ZMOD g] :=
    Int.modEq_iff_dvd.mpr (by rw [sub_neg_eq_add]; exact h2)
  have hA : ((3 : ℤ) ^ q) ^ qT ≡ ((2 : ℤ) ^ p) ^ qT [ZMOD g] := e1.pow _
  have hB : ((3 : ℤ) ^ qT) ^ q ≡ -((2 : ℤ) ^ pT) ^ q [ZMOD g] := by
    have h := e2.pow q
    rw [hqo.neg_pow] at h
    have h' := h.neg
    rwa [neg_neg] at h'
  have eA : ((2 : ℤ) ^ pT) ^ q = ((2 : ℤ) ^ p) ^ qT * 2 ^ d := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    linarith
  have eB : ((3 : ℤ) ^ q) ^ qT = ((3 : ℤ) ^ qT) ^ q := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hfin : ((2 : ℤ) ^ p) ^ qT ≡ -(((2 : ℤ) ^ p) ^ qT * 2 ^ d) [ZMOD g] :=
    calc ((2 : ℤ) ^ p) ^ qT ≡ ((3 : ℤ) ^ q) ^ qT [ZMOD g] := hA.symm
      _ = ((3 : ℤ) ^ qT) ^ q := eB
      _ ≡ -((2 : ℤ) ^ pT) ^ q [ZMOD g] := hB
      _ = -(((2 : ℤ) ^ p) ^ qT * 2 ^ d) := by rw [eA]
  have hd := hfin.dvd
  have e : -(((2 : ℤ) ^ p) ^ qT * 2 ^ d) - ((2 : ℤ) ^ p) ^ qT =
      -(((2 : ℤ) ^ p) ^ qT * (2 ^ d + 1)) := by ring
  rw [e, dvd_neg] at hd
  exact (c2.pow_right.pow_right).dvd_of_dvd_mul_left hd

/-! ### Wortform: zwei Tausche, umgekehrte Determinantenorientierung, p beliebig -/

theorem swap_pair_gcd_rev (A B P Z Q : List Bool) (d : ℕ)
    (hw : A ++ B = P ++ (Uh ++ Vh) ++ Z ++ (Uh ++ Vh) ++ Q)
    (hw' : B ++ A = P ++ (Vh ++ Uh) ++ Z ++ (Vh ++ Uh) ++ Q)
    (hqo : Odd (qExp (A ++ B)))
    (hdet : qExp (A ++ B) * pExp (Uh ++ Vh ++ Z) = pExp (A ++ B) * qExp (Uh ++ Vh ++ Z) + d) :
    gcd ((2 : ℤ) ^ pExp (A ++ B) - 3 ^ qExp (A ++ B)) (Nw (A ++ B) : ℤ) ∣ 2 ^ d + 1 := by
  set g := gcd ((2 : ℤ) ^ pExp (A ++ B) - 3 ^ qExp (A ++ B)) (Nw (A ++ B) : ℤ) with hg
  have hgΔ : g ∣ (2 : ℤ) ^ pExp (A ++ B) - 3 ^ qExp (A ++ B) := gcd_dvd_left _ _
  have hgN : g ∣ (Nw (A ++ B) : ℤ) := gcd_dvd_right _ _
  have hp0 : pExp (A ++ B) ≠ 0 := by
    rw [hw]
    simp only [pExp_append, Uh_p, Vh_p]
    omega
  have hq0 : qExp (A ++ B) ≠ 0 := by
    rw [hw]
    simp only [qExp_append, Uh_q, Vh_q]
    omega
  obtain ⟨c2, c3⟩ := gap_cop hp0 hq0 hgΔ
  have hgΔ' : g ∣ (2 : ℤ) ^ (pExp A + pExp B) - 3 ^ (qExp A + qExp B) := by
    rw [← pExp_append, ← qExp_append]
    exact hgΔ
  have hrot := rot_gap_dvd A B c2 hgΔ' hgN
  rw [hw] at hgN
  rw [hw'] at hrot
  have hpUV : pExp (Uh ++ Vh) = pExp (Vh ++ Uh) := rfl
  have hqUV : qExp (Uh ++ Vh) = qExp (Vh ++ Uh) := rfl
  have hdiff := double_diff P (Uh ++ Vh) (Vh ++ Uh) Z Q hpUV hqUV
  have hgd := dvd_sub hgN hrot
  rw [hdiff, UV_N, VU_N] at hgd
  have hgd' : g ∣ (2 ^ 6 * 3 ^ 5 * 2 ^ pExp P * 3 ^ qExp Q) *
      ((2 : ℤ) ^ pExp (Uh ++ Vh ++ Z) + 3 ^ qExp (Uh ++ Vh ++ Z)) := by
    convert hgd using 1
    rw [pExp_append (Uh ++ Vh) Z, qExp_append (Uh ++ Vh) Z,
      show qExp (Vh ++ Uh) = 12 from rfl, show qExp (Uh ++ Vh) = 12 from rfl,
      show pExp (Uh ++ Vh) = 19 from rfl]
    push_cast
    ring
  have hc : IsCoprime g (2 ^ 6 * 3 ^ 5 * 2 ^ pExp P * 3 ^ qExp Q) :=
    ((c2.pow_right.mul_right c3.pow_right).mul_right c2.pow_right).mul_right c3.pow_right
  have hS := hc.dvd_of_dvd_mul_left hgd'
  exact gcd_bound_d_rev hp0 hq0 hqo hdet hgΔ hS

/-! ### Normalformparameter ohne 4b < n -/

/-- Wie `NFParams`, aber ohne die Bedingung 4b < n (V-Mehrheit zulässig). -/
structure NFParamsW (n b m t L : Nat) : Prop where
  hb : 0 < b
  hm1 : b + 1 ≤ m
  hm2 : 2 * m < n
  hbt : b * t % n = 1
  htn : t < n
  hLm : b * L % n = m
  hLn : L < n

theorem NFParams.toW {n b m t L : Nat} (P : NFParams n b m t L) : NFParamsW n b m t L :=
  ⟨P.hb, P.hm1, P.hm2, P.hbt, P.htn, P.hLm, P.hLn⟩

/-- Aus einem Inversen t₀ von b modulo n entstehen t = t₀ mod n und L = t·m mod n. -/
theorem paramsW_of_inv {n b m t0 : Nat} (hb : 0 < b) (hm1 : b + 1 ≤ m)
    (hm2 : 2 * m < n) (ht0 : b * t0 % n = 1) :
    NFParamsW n b m (t0 % n) (t0 % n * m % n) := by
  have hn : 0 < n := by omega
  have hbt : b * (t0 % n) % n = 1 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    exact ht0
  refine ⟨hb, hm1, hm2, hbt, Nat.mod_lt _ hn, ?_, Nat.mod_lt _ hn⟩
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod, hbt, Nat.one_mul,
    Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]

namespace NFParamsW

variable {n b m t L : Nat} (P : NFParamsW n b m t L)
include P

theorem n_pos : 0 < n := by have := P.hm2; omega

theorem L_ge : 2 ≤ L := by
  have h := P.hLm
  have := P.hm1
  have := P.hm2
  rcases Nat.lt_or_ge L 2 with hl | hl
  · rcases (show L = 0 ∨ L = 1 by omega) with rfl | rfl
    · rw [Nat.mul_zero, Nat.zero_mod] at h
      omega
    · rw [Nat.mul_one, Nat.mod_eq_of_lt (by omega)] at h
      omega
  · exact hl

theorem succ_pos_mod : b * (L + 1) % n = m + b := by
  have h := P.hLm
  have := P.hm1
  have := P.hm2
  rw [Nat.mul_succ, Nat.add_mod, h, Nat.mod_eq_of_lt (show b < n by omega),
    Nat.mod_eq_of_lt (show m + b < n by omega)]

theorem L_le : L + 2 ≤ n := by
  have h := P.succ_pos_mod
  have := P.hm1
  have := P.hm2
  have := P.hLn
  have := P.hb
  rcases Nat.lt_or_ge (L + 1) n with hl | hl
  · omega
  · have e : L + 1 = n := by omega
    rw [e, Nat.mul_mod_left] at h
    omega

theorem agree (i : Nat) (h1 : i < ((nfBits n b m).drop t ++ (nfBits n b m).take t).length)
    (h2 : i < (nfBits n b m).length)
    (i0 : i ≠ 0) (i1 : i ≠ 1) (iL : i ≠ L) (iL1 : i ≠ L + 1) :
    ((nfBits n b m).drop t ++ (nfBits n b m).take t)[i] = (nfBits n b m)[i] := by
  have hlen := nfBits_length n b m
  have hi : i < n := by omega
  have hn := P.n_pos
  have := P.hm1
  have := P.hm2
  have := P.L_le
  rw [rot_get P.htn P.hbt, nfBits_get]
  apply ind_shift (Nat.mod_lt _ hn) (by omega)
  · intro hx
    apply i0
    exact inj_mod P.hbt hi hn (by rw [hx, Nat.mul_zero, Nat.zero_mod])
  · intro hx
    apply i1
    exact inj_mod P.hbt hi (by omega)
      (by rw [hx, Nat.mul_one, Nat.mod_eq_of_lt (by omega)])
  · intro hx
    apply iL
    exact inj_mod P.hbt hi P.hLn (by rw [hx, P.hLm])
  · intro hx
    apply iL1
    exact inj_mod P.hbt hi (by omega) (by rw [hx, P.succ_pos_mod])

theorem bits_head : (nfBits n b m).take 2 = [false, true] := by
  have hlen := nfBits_length n b m
  have := P.hm1
  have := P.hm2
  have := P.hb
  rw [take_two _ (by omega), nfBits_get, nfBits_get, Nat.mul_zero, Nat.zero_mod, Nat.mul_one,
    Nat.mod_eq_of_lt (show b < n by omega)]
  simp [nfInd] ; omega

theorem bits_cut : ((nfBits n b m).drop L).take 2 = [false, true] := by
  have hlen := nfBits_length n b m
  have := P.hm1
  have := P.hm2
  have := P.hb
  have := P.L_le
  rw [take_two _ (by simp ; omega), List.getElem_drop, List.getElem_drop, nfBits_get,
    nfBits_get]
  simp only [Nat.add_zero]
  rw [P.hLm, P.succ_pos_mod]
  simp [nfInd] ; omega

theorem rot_head : (rotBits n b m t).take 2 = [true, false] := by
  have hlen := rotBits_length (b := b) (m := m) P.htn
  have := P.hm1
  have := P.hm2
  have := P.hb
  rw [take_two _ (by omega)]
  unfold rotBits
  rw [rot_get P.htn P.hbt, rot_get P.htn P.hbt, Nat.mul_zero, Nat.zero_mod, Nat.zero_add,
    Nat.mul_one, Nat.mod_eq_of_lt (show b < n by omega), Nat.mod_eq_of_lt (show 1 < n by omega),
    Nat.mod_eq_of_lt (show b + 1 < n by omega)]
  simp [nfInd] ; omega

theorem rot_cut : ((rotBits n b m t).drop L).take 2 = [true, false] := by
  have hlen := rotBits_length (b := b) (m := m) P.htn
  have := P.hm1
  have := P.hm2
  have := P.hb
  have := P.L_le
  rw [take_two _ (by simp ; omega), List.getElem_drop, List.getElem_drop]
  unfold rotBits
  rw [rot_get P.htn P.hbt, rot_get P.htn P.hbt]
  simp only [Nat.add_zero]
  rw [P.hLm, P.succ_pos_mod,
    Nat.mod_eq_of_lt (show m + 1 < n by omega), Nat.mod_eq_of_lt (show m + b + 1 < n by omega)]
  simp [nfInd] ; omega

theorem mid_eq :
    ((rotBits n b m t).drop 2).take (L - 2) = ((nfBits n b m).drop 2).take (L - 2) := by
  have hlen := rotBits_length (b := b) (m := m) P.htn
  have hlen' := nfBits_length n b m
  have := P.L_le
  have := P.L_ge
  apply List.ext_getElem
  · simp [hlen, hlen']
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_drop]
    unfold rotBits
    simp only [List.length_take, List.length_drop] at h1 h2
    apply P.agree <;> omega

theorem tail_eq : (rotBits n b m t).drop (L + 2) = (nfBits n b m).drop (L + 2) := by
  have hlen := rotBits_length (b := b) (m := m) P.htn
  have hlen' := nfBits_length n b m
  have := P.L_le
  have := P.L_ge
  apply List.ext_getElem
  · simp [hlen, hlen']
  · intro i h1 h2
    simp only [List.getElem_drop]
    unfold rotBits
    simp only [List.length_drop] at h1 h2
    apply P.agree <;> omega

theorem count_all : (nfBits n b m).count true = 2 * b := by
  have hn := P.n_pos
  have := P.hm1
  have := P.hm2
  unfold nfBits
  rw [nf_count_range (by omega) (by omega) (by omega),
    hA_eval hn (show b * n = n * b + 0 by rw [Nat.mul_comm, Nat.add_zero]),
    hA_eval hn (show b * n = n * b + 0 by rw [Nat.mul_comm, Nat.add_zero]),
    Nat.div_eq_of_lt (show 0 + (n - b - 0 - 1) < n by omega),
    Nat.div_eq_of_lt (show 0 + (n - b - m - 1) < n by omega)]
  omega

theorem cut_eq : b * L = n * (b * L / n) + m := by
  have h := Nat.div_add_mod (b * L) n
  rw [P.hLm] at h
  omega

theorem count_cut : ((nfBits n b m).take L).count true = 2 * (b * L / n) + 1 := by
  have hn := P.n_pos
  have := P.hm1
  have := P.hm2
  have := P.hLn
  unfold nfBits
  rw [range_map_take _ (by omega), nf_count_range (by omega) (by omega) (by omega),
    hA_eval hn P.cut_eq, hA_eval hn P.cut_eq,
    div01 hn (show m + (n - b - 0 - 1) < 2 * n by omega),
    Nat.div_eq_of_lt (show m + (n - b - m - 1) < n by omega)]
  split <;> omega

/-- Bitzerlegung der Normalform: [U, V] · Mitte · [U, V] · Rest. -/
theorem bits_split :
    nfBits n b m = [false, true] ++ nfMid n b m L ++ [false, true] ++ nfTail n b m L := by
  unfold nfMid nfTail
  conv => lhs; rw [split4 (nfBits n b m) P.L_ge]
  rw [P.bits_head, P.bits_cut]

/-- Bitzerlegung der Rotation um t: [V, U] · Mitte · [V, U] · Rest. -/
theorem rot_split :
    rotBits n b m t = [true, false] ++ nfMid n b m L ++ [true, false] ++ nfTail n b m L := by
  unfold nfMid nfTail
  conv => lhs; rw [split4 (rotBits n b m t) P.L_ge]
  rw [P.rot_head, P.rot_cut, P.mid_eq, P.tail_eq]

theorem mid_length : (nfMid n b m L).length = L - 2 := by
  have := P.L_le
  simp [nfMid, nfBits_length]
  omega

theorem mid_count : (nfMid n b m L).count true = 2 * (b * L / n) := by
  have h := P.count_cut
  have h1 : [false, true].count true = 1 := by decide
  rw [take_split _ P.L_ge, P.bits_head, List.count_append, h1] at h
  unfold nfMid
  omega

end NFParamsW

/-! ### Komplement -/

theorem count_map_not (l : List Bool) : (l.map not).count true + l.count true = l.length := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    cases c <;> simp at ih ⊢ <;> omega

/-- Das Komplement der Rotation, verglichen mit der inversen Rotation, hat wieder genau zwei
disjunkte Tausche UV → VU an denselben Stellen. -/
theorem TwoSwapRot.compl {l : List Bool} {t a e : ℕ} (T : TwoSwapRot l t a e) :
    TwoSwapRot ((l.rotate t).map not) ((l.length - t) % l.length) a e := by
  have hn : 0 < l.length := by have := T.ha; omega
  have hlen : ((l.rotate t).map not).length = l.length := by simp
  have gc : ∀ i < l.length,
      ((l.rotate t).map not).getD i false = !((l.rotate t).getD i false) := by
    intro i hi
    rw [getD_lt (by simpa using hi), getD_lt (by simpa using hi)]
    simp
  have gn : ∀ i < l.length, (l.map not).getD i false = !(l.getD i false) := by
    intro i hi
    rw [getD_lt (by simpa using hi), getD_lt hi]
    simp
  have hback : ((l.rotate t).map not).rotate ((l.length - t) % l.length) = l.map not := by
    rw [← List.map_rotate, List.rotate_rotate, ← List.rotate_mod]
    have h0 : (t + (l.length - t) % l.length) % l.length = 0 := by
      have := T.ht
      rcases Nat.eq_zero_or_pos t with ht0 | ht0
      · subst ht0
        simp
      · rw [Nat.mod_eq_of_lt (show l.length - t < l.length by omega),
          show t + (l.length - t) = l.length by omega, Nat.mod_self]
    rw [h0, List.rotate_zero]
  have ha := T.ha
  have he := T.he
  have ha1 : (a + 1) % l.length < l.length := Nat.mod_lt _ hn
  have he1 : (e + 1) % l.length < l.length := Nat.mod_lt _ hn
  have na1 : (a + 1) % l.length ≠ a := by
    intro h
    have h1 := T.la1
    rw [h, T.la] at h1
    exact absurd h1 (by decide)
  have ne1 : (e + 1) % l.length ≠ e := by
    intro h
    have h1 := T.le1
    rw [h, T.le] at h1
    exact absurd h1 (by decide)
  have d1 := T.d1
  have d2 := T.d2
  have d3 := T.d3
  have ra : (l.rotate t).getD a false = true := by rw [T.rot a ha]; simp
  have re : (l.rotate t).getD e false = true := by rw [T.rot e he]; simp
  have ra1 : (l.rotate t).getD ((a + 1) % l.length) false = false := by
    rw [T.rot _ ha1]
    simp [na1, d2]
  have re1 : (l.rotate t).getD ((e + 1) % l.length) false = false := by
    rw [T.rot _ he1]
    simp [ne1, d3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlen]; exact Nat.mod_lt _ hn
  · rw [hlen]; exact ha
  · rw [hlen]; exact he
  · exact d1
  · rw [hlen]; exact d2
  · rw [hlen]; exact d3
  · rw [gc a ha, ra]; rfl
  · rw [hlen, gc _ ha1, ra1]; rfl
  · rw [gc e he, re]; rfl
  · rw [hlen, gc _ he1, re1]; rfl
  · intro i hi
    rw [hlen] at hi ⊢
    rw [hback, gn i hi, gc i hi, T.rot i hi]
    by_cases h1 : i = a ∨ i = e
    · simp only [h1, ↓reduceIte]
      rcases h1 with rfl | rfl
      · rw [T.la]; rfl
      · rw [T.le]; rfl
    · by_cases h2 : i = (a + 1) % l.length ∨ i = (e + 1) % l.length
      · simp only [h1, h2, ↓reduceIte]
        rcases h2 with rfl | rfl
        · rw [T.la1]; rfl
        · rw [T.le1]; rfl
      · simp only [h1, h2, ↓reduceIte]

/-! ### Das Komplement einer Normalform ist kein H-Zyklus -/

/-- Komplementierte Normalform (beliebiges b, auch V-Mehrheit): keine Spur ist geschlossen. -/
theorem cnf_no_cycle {n b m t L : ℕ} (P : NFParamsW n b m t L) (hodd : n % 2 = 1) (s : ℕ) :
    ¬ Trace (ex ((nfBits n b m).map not)) s s := by
  intro h
  set c := (nfBits n b m).map not with hc
  set A := ex (c.drop t) with hA
  set B := ex (c.take t) with hB
  have hBA : B ++ A = ex c := by rw [hA, hB, ← ex_append, List.take_append_drop]
  have hw : A ++ B = [] ++ (Uh ++ Vh) ++ ex ((nfMid n b m L).map not) ++ (Uh ++ Vh) ++
      ex ((nfTail n b m L).map not) := by
    have e1 : c.drop t ++ c.take t = (rotBits n b m t).map not := by
      rw [hc, rotBits, List.map_append, List.map_drop, List.map_take]
    rw [hA, hB, ← ex_append, e1, P.rot_split]
    simp only [List.map_append, List.map_cons, List.map_nil, Bool.not_true, Bool.not_false]
    rw [ex_append, ex_append, ex_append, ex_FT]
    simp only [List.nil_append, List.append_assoc]
  have hw' : B ++ A = [] ++ (Vh ++ Uh) ++ ex ((nfMid n b m L).map not) ++ (Vh ++ Uh) ++
      ex ((nfTail n b m L).map not) := by
    rw [hBA, hc, P.bits_split]
    simp only [List.map_append, List.map_cons, List.map_nil, Bool.not_true, Bool.not_false]
    rw [ex_append, ex_append, ex_append, ex_TF]
    simp only [List.nil_append, List.append_assoc]
  have hn := P.n_pos
  have hm1 := P.hm1
  have hm2 := P.hm2
  have hLge := P.L_ge
  have hLle := P.L_le
  have hcc : c.count true + 2 * b = n := by
    have h1 := count_map_not (nfBits n b m)
    rw [P.count_all, nfBits_length] at h1
    rw [hc]
    omega
  have hpAB : pExp (A ++ B) = 8 * n + 3 * (n - 2 * b) := by
    rw [pExp_append, Nat.add_comm, ← pExp_append, hBA, pExp_ex, List.length_map,
      nfBits_length]
    omega
  have hqAB : qExp (A ++ B) = 5 * n + 2 * (n - 2 * b) := by
    rw [qExp_append, Nat.add_comm, ← qExp_append, hBA, qExp_ex, List.length_map,
      nfBits_length]
    omega
  have hml := P.mid_length
  have hmc := P.mid_count
  have hmn := count_map_not (nfMid n b m L)
  have hpT : pExp (Uh ++ Vh ++ ex ((nfMid n b m L).map not)) =
      8 * L + 3 * (L - (2 * (b * L / n) + 1)) := by
    simp only [pExp_append, Uh_p, Vh_p, pExp_ex, List.length_map]
    omega
  have hqT : qExp (Uh ++ Vh ++ ex ((nfMid n b m L).map not)) =
      5 * L + 2 * (L - (2 * (b * L / n) + 1)) := by
    simp only [qExp_append, Uh_q, Vh_q, qExp_ex, List.length_map]
    omega
  have hkL : 2 * (b * L / n) + 1 ≤ L := by omega
  have h2b : 2 * b ≤ n := by omega
  have hdet : qExp (A ++ B) * pExp (Uh ++ Vh ++ ex ((nfMid n b m L).map not)) =
      pExp (A ++ B) * qExp (Uh ++ Vh ++ ex ((nfMid n b m L).map not)) + (n - 2 * m) := by
    rw [hpAB, hqAB, hpT, hqT]
    have hL := P.cut_eq
    have h2m : 2 * m ≤ n := by omega
    generalize b * L / n = k at hL hkL ⊢
    have hLz : (b : ℤ) * L = n * k + m := by exact_mod_cast hL
    zify [h2m, h2b, hkL]
    linear_combination (-2 : ℤ) * hLz
  have hqo : Odd (qExp (A ++ B)) := by
    rw [hqAB]
    exact ⟨(5 * n + 2 * (n - 2 * b)) / 2, by omega⟩
  have hg := swap_pair_gcd_rev A B [] (ex ((nfMid n b m L).map not))
    (ex ((nfTail n b m L).map not)) (n - 2 * m) hw hw' hqo hdet
  rw [← hBA] at h
  obtain ⟨y, hy⟩ := trace_rotate h
  have hdv := closed_trace_dvd hy
  have hFalse : false ∈ A ++ B := by
    rw [hw]
    simp [Uh]
  have hgap := (closed_gap_pos hy hFalse).1
  have hΔ := dvd_trans (dvd_gcd dvd_rfl hdv) hg
  have hd : (n - 2 * m) % 2 = 1 := by omega
  have hp3 : 3 ≤ pExp (A ++ B) := by
    rw [hpAB]
    omega
  have h8 := gap_mod8 hp3 hqo
  generalize pExp (A ++ B) = p at hgap hΔ h8
  generalize qExp (A ++ B) = q at hgap hΔ h8
  have hcast : ((2 ^ p - 3 ^ q : ℕ) : ℤ) = (2 : ℤ) ^ p - 3 ^ q := by
    rw [Nat.cast_sub hgap.le]
    push_cast
    rfl
  rw [← hcast] at hΔ h8
  have hD : (2 ^ p - 3 ^ q) % 8 = 5 := by
    have h8' := h8
    unfold Int.ModEq at h8'
    omega
  exact not_dvd_two_pow_odd_add_one hD hd hΔ

/-! ### Hauptsatz für jede ungerade Blocklänge -/

/-- Ist l ein zyklisches U/V-Wort ungerader Länge und unterscheidet sich seine Rotation um t
genau durch zwei disjunkte Tausche UV → VU, so ist keine Rotation des H-Worts ex l für
irgendeinen Startwert ein H-Zyklus. Keine Bedingung an die Parität der V-Anzahl, an
Mehrheiten oder an Läufe. -/
theorem two_swap_no_cycle_odd_length {l : List Bool} {t a e : ℕ}
    (T : TwoSwapRot l t a e) (hodd : l.length % 2 = 1) (r s : ℕ) :
    ¬ Trace ((ex l).rotate r) s s := by
  by_cases hev : l.count true % 2 = 0
  · exact two_swap_no_cycle T hodd hev r s
  · intro h
    have T' := T.compl
    have hlen : ((l.rotate t).map not).length = l.length := by simp
    have hcnt : ((l.rotate t).map not).count true + l.count true = l.length := by
      have h1 := count_map_not (l.rotate t)
      rw [(List.rotate_perm l t).count_eq true, List.length_rotate] at h1
      exact h1
    obtain ⟨b, m, r', hr', -, hbt, hm1, hm2, hrot, -⟩ :=
      T'.classify (by rw [hlen]; exact hodd) (by omega)
    rw [hlen] at hr' hbt hm2 hrot
    have hb0 : 0 < b := by
      rcases Nat.eq_zero_or_pos b with h0 | h0
      · rw [h0] at hbt; simp at hbt
      · exact h0
    have P := paramsW_of_inv hb0 hm1 hm2 hbt
    have hn : 0 < l.length := by omega
    -- l um k rotiert ist das Komplement der Normalform
    set k := (t + r') % l.length with hk
    have hkn : k < l.length := Nat.mod_lt _ hn
    have hrk : l.rotate k = (nfBits l.length b m).map not := by
      have e0 : ((l.rotate t).map not).map not = l.rotate t := by
        have hnn : (not ∘ not) = id := by
          funext x
          cases x <;> rfl
        rw [List.map_map, hnn, List.map_id]
      calc l.rotate k = l.rotate (t + r') := List.rotate_mod l (t + r')
        _ = (l.rotate t).rotate r' := (List.rotate_rotate l t r').symm
        _ = (((l.rotate t).map not).map not).rotate r' := by rw [e0]
        _ = (((l.rotate t).map not).rotate r').map not := (List.map_rotate _ _ _).symm
        _ = (nfBits l.length b m).map not := by rw [hrot]
    rw [List.rotate_eq_drop_append_take_mod] at h
    obtain ⟨y, hy⟩ := trace_rotate h
    rw [List.take_append_drop] at hy
    have e1 : ex l = ex (l.take k) ++ ex (l.drop k) := by
      rw [← ex_append, List.take_append_drop]
    rw [e1] at hy
    obtain ⟨z, hz⟩ := trace_rotate hy
    have e2 : ex (l.drop k) ++ ex (l.take k) = ex ((nfBits l.length b m).map not) := by
      rw [← ex_append, ← List.rotate_eq_drop_append_take hkn.le, hrk]
    rw [e2] at hz
    exact cnf_no_cycle P hodd z hz

end Collatz414
