module

public import Collatz.CycleEquation
public import Collatz.NeighborSwap

set_option linter.style.header false

/-!
# Tauschfamilien über Halbzyklen (Fahrplan A3, Tausch-Paket Teil 1)

Formalisierung von „Mehrfache benachbarte Tausche in Zykluswörtern der partiellen
Collatz-Abbildung H“ (Entwurf 26.11.2026). Ohne Rhin, ohne `native_decide`.

* `half_cycle_dvd`: Ist U ++ V geschlossen und haben U, V dieselben Exponenten p, q, dann
  gilt (2^p + 3^q) ∣ N(U) − N(V).
* `coprime_PQ`: 2^p + 3^q (p, q ≥ 1) ist teilerfremd zu jedem 2^e·3^f.
* `two_swaps_no_cycle` (Satz 2): U = C·T_i·M·T_j·D und V = C·T_{¬i}·M·T_{¬j}·D mit
  T_true = AB, T_false = BA. Dann ist UV kein geschlossenes H-Wort.
* `raster_no_cycle` (Satz 3): W_e = C·(T_{e₀}M)(T_{e₁}M)⋯(T_{e_{r−1}}M)·D. Für e ≠ f
  gleicher Länge ist W_e W_f kein geschlossenes H-Wort.

Beweis jeweils: N(U) − N(V) = 2^α·3^β·S mit S ≠ 0 (Parität) und |S| < 2^p + 3^q.
-/

@[expose] public section

namespace Collatz414

/-! ### Halbzyklus-Identität -/

theorem half_cycle_dvd {U V : List Bool} {x : ℕ} (h : Trace (U ++ V) x x)
    (hp : pExp U = pExp V) (hq : qExp U = qExp V) :
    ((2:ℤ) ^ pExp U + 3 ^ qExp U) ∣ ((Nw U : ℤ) - Nw V) := by
  obtain ⟨y, hU, hV⟩ := trace_append.mp h
  have e1 := trace_affine U hU
  have e2 := trace_affine V hV
  rw [← hp, ← hq] at e2
  have e1z : (2:ℤ) ^ pExp U * y = 3 ^ qExp U * x + Nw U := by exact_mod_cast e1
  have e2z : (2:ℤ) ^ pExp U * x = 3 ^ qExp U * y + Nw V := by exact_mod_cast e2
  exact ⟨(y:ℤ) - x, by linear_combination e2z - e1z⟩

/-! ### Teilerfremdheit und Abschlussargument -/

theorem unit_coprime {a b : ℕ} (ha2 : a % 2 = 0) (hb2 : b % 2 = 1) (ha3 : a % 3 ≠ 0)
    (hb3 : b % 3 = 0) (e f : ℕ) : IsCoprime ((a:ℤ) + b) ((2:ℤ) ^ e * 3 ^ f) := by
  have h2 : IsCoprime ((a:ℤ) + b) 2 := ⟨1, -(((a:ℤ) + b) / 2), by omega⟩
  have h3 : IsCoprime ((a:ℤ) + b) 3 := by
    rcases (show ((a:ℤ) + b) % 3 = 1 ∨ ((a:ℤ) + b) % 3 = 2 by omega) with h | h
    · exact ⟨1, -(((a:ℤ) + b) / 3), by omega⟩
    · exact ⟨-1, ((a:ℤ) + b) / 3 + 1, by omega⟩
  exact h2.pow_right.mul_right h3.pow_right

theorem coprime_PQ {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (e f : ℕ) :
    IsCoprime ((2:ℤ) ^ p + 3 ^ q) ((2:ℤ) ^ e * 3 ^ f) := by
  have ha2 : 2 ^ p % 2 = 0 := by
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    rw [pow_succ]
    omega
  have hb2 : 3 ^ q % 2 = 1 := by
    have := pow3_mod8 q
    omega
  have ha3 : 2 ^ p % 3 ≠ 0 := by
    rcases pow2_mod3 p with h | h <;> omega
  have hb3 : 3 ^ q % 3 = 0 := by
    obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
    rw [pow_succ]
    omega
  have key := unit_coprime ha2 hb2 ha3 hb3 e f
  push_cast at key
  exact key

theorem not_dvd_unit_mul {M K S : ℤ} (hc : IsCoprime M K) (hS0 : S ≠ 0) (hS : |S| < M) :
    ¬ M ∣ K * S := by
  intro h
  have h1 : M ∣ S := hc.dvd_of_dvd_mul_left h
  exact hS0 (Int.eq_zero_of_abs_lt_dvd h1 hS)

/-! ### Zählerdifferenz bei gleichem Kontext -/

theorem outer_diff (C D X Y : List Bool) (hp : pExp X = pExp Y) (hq : qExp X = qExp Y) :
    (Nw (C ++ (X ++ D)) : ℤ) - Nw (C ++ (Y ++ D))
      = 2 ^ pExp C * 3 ^ qExp D * ((Nw X : ℤ) - Nw Y) := by
  simp only [numerator_append, qExp_append, hp, hq]
  push_cast
  ring

/-! ### Tauschblöcke AB und BA -/

/-- T true = AB, T false = BA. -/
def T : Bool → List Bool
  | true => [true, false]
  | false => [false, true]

theorem pExp_T (i : Bool) : pExp (T i) = 5 := by cases i <;> rfl

theorem qExp_T (i : Bool) : qExp (T i) = 3 := by cases i <;> rfl

theorem Nw_T_true : Nw (T true) = 4 := by decide

theorem Nw_T_false : Nw (T false) = 3 := by decide

/-- Vorzeichen: +1 für AB, −1 für BA. -/
def sgn : Bool → ℤ
  | true => 1
  | false => -1

/-- Indikator: 1 für AB, 0 für BA. -/
def ind : Bool → ℤ
  | true => 1
  | false => 0

theorem T_diff (i : Bool) : (Nw (T i) : ℤ) - Nw (T (!i)) = sgn i := by
  cases i <;> norm_num [sgn, Nw_T_true, Nw_T_false]

theorem Nw_T_int (a : Bool) : (Nw (T a) : ℤ) = 3 + ind a := by
  cases a <;> norm_num [ind, Nw_T_true, Nw_T_false]

/-! ### Satz 2: zwei Tausche mit beliebigem Zwischenwort -/

theorem inner_diff (i j : Bool) (M : List Bool) :
    (Nw (T i ++ (M ++ T j)) : ℤ) - Nw (T (!i) ++ (M ++ T (!j)))
      = 27 * 3 ^ qExp M * sgn i + 32 * 2 ^ pExp M * sgn j := by
  have hi := T_diff i
  have hj := T_diff j
  simp only [numerator_append, qExp_append, pExp_T, qExp_T]
  push_cast
  linear_combination (27 * (3:ℤ) ^ qExp M) * hi + (32 * (2:ℤ) ^ pExp M) * hj

/-- U = C·T_i·M·T_j·D. -/
def swap2 (C M D : List Bool) (i j : Bool) : List Bool := C ++ ((T i ++ (M ++ T j)) ++ D)

theorem two_swaps_no_cycle (C M D : List Bool) (i j : Bool) {x : ℕ}
    (h : Trace (swap2 C M D i j ++ swap2 C M D (!i) (!j)) x x) : False := by
  have hpX : pExp (T i ++ (M ++ T j)) = pExp (T (!i) ++ (M ++ T (!j))) := by
    simp only [pExp_append, pExp_T]
  have hqX : qExp (T i ++ (M ++ T j)) = qExp (T (!i) ++ (M ++ T (!j))) := by
    simp only [qExp_append, qExp_T]
  have hp : pExp (swap2 C M D i j) = pExp (swap2 C M D (!i) (!j)) := by
    simp only [swap2, pExp_append, pExp_T]
  have hq : qExp (swap2 C M D i j) = qExp (swap2 C M D (!i) (!j)) := by
    simp only [swap2, qExp_append, qExp_T]
  have hdvd := half_cycle_dvd h hp hq
  have hdiff : (Nw (swap2 C M D i j) : ℤ) - Nw (swap2 C M D (!i) (!j))
      = 2 ^ pExp C * 3 ^ qExp D * (27 * 3 ^ qExp M * sgn i + 32 * 2 ^ pExp M * sgn j) := by
    unfold swap2
    rw [outer_diff C D _ _ hpX hqX, inner_diff]
  rw [hdiff] at hdvd
  have hp1 : 1 ≤ pExp (swap2 C M D i j) := by
    simp only [swap2, pExp_append, pExp_T]
    omega
  have hq1 : 1 ≤ qExp (swap2 C M D i j) := by
    simp only [swap2, qExp_append, qExp_T]
    omega
  have hP : (1024:ℤ) * 2 ^ pExp M ≤ 2 ^ pExp (swap2 C M D i j) := by
    have h1 : pExp M + 10 ≤ pExp (swap2 C M D i j) := by
      simp only [swap2, pExp_append, pExp_T]
      omega
    have h2 : 2 ^ (pExp M + 10) ≤ 2 ^ pExp (swap2 C M D i j) :=
      Nat.pow_le_pow_right (by norm_num) h1
    have h2z : (2:ℤ) ^ (pExp M + 10) ≤ 2 ^ pExp (swap2 C M D i j) := by exact_mod_cast h2
    have h3 : (2:ℤ) ^ (pExp M + 10) = 1024 * 2 ^ pExp M := by ring
    linarith
  have hQ : (729:ℤ) * 3 ^ qExp M ≤ 3 ^ qExp (swap2 C M D i j) := by
    have h1 : qExp M + 6 ≤ qExp (swap2 C M D i j) := by
      simp only [swap2, qExp_append, qExp_T]
      omega
    have h2 : 3 ^ (qExp M + 6) ≤ 3 ^ qExp (swap2 C M D i j) :=
      Nat.pow_le_pow_right (by norm_num) h1
    have h2z : (3:ℤ) ^ (qExp M + 6) ≤ 3 ^ qExp (swap2 C M D i j) := by exact_mod_cast h2
    have h3 : (3:ℤ) ^ (qExp M + 6) = 729 * 3 ^ qExp M := by ring
    linarith
  have ht : (0:ℤ) < 3 ^ qExp M := by positivity
  have hu : (0:ℤ) < 2 ^ pExp M := by positivity
  have ht2 : (3:ℤ) ^ qExp M % 2 = 1 := by
    have h8 := pow3_mod8 (qExp M)
    have h : ((3 ^ qExp M : ℕ) : ℤ) % 2 = 1 := by omega
    exact_mod_cast h
  have hc := coprime_PQ hp1 hq1 (pExp C) (qExp D)
  refine not_dvd_unit_mul hc ?_ ?_ hdvd
  · cases i <;> cases j <;> simp only [sgn] <;> intro h0 <;> omega
  · cases i <;> cases j <;> simp only [sgn] <;> rw [abs_lt] <;> constructor <;> linarith

/-! ### Satz 3: beliebig viele Tausche im festen Blockraster -/

/-- Blockfolge (T e₀ ++ M) ++ (T e₁ ++ M) ++ ⋯ -/
def blk (M : List Bool) : List Bool → List Bool
  | [] => []
  | e :: es => (T e ++ M) ++ blk M es

theorem pExp_blk (M : List Bool) : ∀ es, pExp (blk M es) = (pExp M + 5) * es.length
  | [] => by simp [blk, pExp]
  | e :: es => by
    simp only [blk, pExp_append, pExp_T, pExp_blk M es, List.length_cons]
    ring

theorem qExp_blk (M : List Bool) : ∀ es, qExp (blk M es) = (qExp M + 3) * es.length
  | [] => by simp [blk, qExp]
  | e :: es => by
    simp only [blk, qExp_append, qExp_T, qExp_blk M es, List.length_cons]
    ring

/-- F = Σ_j (e_j − f_j)·P0^j·Q0^(r−1−j), rekursiv. -/
def Fsum (P0 Q0 : ℤ) : List Bool → List Bool → ℤ
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: as, b :: bs => (ind a - ind b) * Q0 ^ as.length + P0 * Fsum P0 Q0 as bs

/-- G(r) = Σ_{j<r} P0^j·Q0^(r−1−j). -/
def Gsum (P0 Q0 : ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => Q0 ^ n + P0 * Gsum P0 Q0 n

theorem blk_diff (M : List Bool) : ∀ (e f : List Bool), e.length = f.length →
    (Nw (blk M e) : ℤ) - Nw (blk M f)
      = 3 ^ qExp M * Fsum (2 ^ (pExp M + 5)) (3 ^ (qExp M + 3)) e f
  | [], [], _ => by simp [blk, Nw, Fsum]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
    have hl : as.length = bs.length := by simpa using h
    have ih := blk_diff M as bs hl
    have ha := Nw_T_int a
    have hb := Nw_T_int b
    simp only [blk, Fsum, numerator_append, pExp_append, pExp_T, qExp_blk, ← hl]
    push_cast
    rw [pow_mul]
    linear_combination ((3:ℤ) ^ (qExp M + 3)) ^ as.length * (3:ℤ) ^ qExp M * (ha - hb)
      + (2:ℤ) ^ (pExp M + 5) * ih

theorem Gsum_mul (P0 Q0 : ℤ) : ∀ n, Gsum P0 Q0 n * (P0 - Q0) = P0 ^ n - Q0 ^ n
  | 0 => by simp [Gsum]
  | n + 1 => by
    have ih := Gsum_mul P0 Q0 n
    simp only [Gsum]
    linear_combination P0 * ih

theorem Gsum_nonneg {P0 Q0 : ℤ} (hP : 0 ≤ P0) (hQ : 0 ≤ Q0) : ∀ n, 0 ≤ Gsum P0 Q0 n
  | 0 => by simp [Gsum]
  | n + 1 => by
    have ih := Gsum_nonneg hP hQ n
    simp only [Gsum]
    have h1 := pow_nonneg hQ n
    have h2 := mul_nonneg hP ih
    linarith

theorem Fsum_abs_le {P0 Q0 : ℤ} (hP : 0 ≤ P0) (hQ : 0 ≤ Q0) :
    ∀ (e f : List Bool), e.length = f.length → |Fsum P0 Q0 e f| ≤ Gsum P0 Q0 e.length
  | [], [], _ => by simp [Fsum, Gsum]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
    have hl : as.length = bs.length := by simpa using h
    have ih := Fsum_abs_le hP hQ as bs hl
    obtain ⟨hF1, hF2⟩ := abs_le.mp ih
    have m1 : P0 * Fsum P0 Q0 as bs ≤ P0 * Gsum P0 Q0 as.length := by nlinarith
    have m2 : -(P0 * Gsum P0 Q0 as.length) ≤ P0 * Fsum P0 Q0 as bs := by nlinarith
    have hX : 0 ≤ Q0 ^ as.length := pow_nonneg hQ _
    have hδ : -1 ≤ ind a - ind b ∧ ind a - ind b ≤ 1 := by
      cases a <;> cases b <;> norm_num [ind]
    have p1 : (ind a - ind b) * Q0 ^ as.length ≤ Q0 ^ as.length := by nlinarith [hδ.2]
    have p2 : -(Q0 ^ as.length) ≤ (ind a - ind b) * Q0 ^ as.length := by nlinarith [hδ.1]
    simp only [Fsum, Gsum, List.length_cons]
    rw [abs_le]
    constructor <;> linarith

theorem Fsum_ne_zero {P0 Q0 : ℤ} (hP : Even P0) (hP0 : P0 ≠ 0) (hQ : Odd Q0) :
    ∀ (e f : List Bool), e.length = f.length → e ≠ f → Fsum P0 Q0 e f ≠ 0
  | [], [], _, hne => absurd rfl hne
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: as, b :: bs, h, hne => by
    have hl : as.length = bs.length := by simpa using h
    simp only [Fsum]
    by_cases hab : a = b
    · subst hab
      have hne' : as ≠ bs := fun h' => hne (by rw [h'])
      have ih := Fsum_ne_zero hP hP0 hQ as bs hl hne'
      rw [sub_self, zero_mul, zero_add]
      exact mul_ne_zero hP0 ih
    · have hδ : ind a - ind b = 1 ∨ ind a - ind b = -1 := by
        cases a <;> cases b <;> simp_all [ind]
      have hX : Q0 ^ as.length % 2 = 1 := Int.odd_iff.mp hQ.pow
      have hE : (P0 * Fsum P0 Q0 as bs) % 2 = 0 := Int.even_iff.mp (hP.mul_right _)
      generalize Q0 ^ as.length = X at hX ⊢
      generalize P0 * Fsum P0 Q0 as bs = Y at hE ⊢
      rcases hδ with hδ | hδ <;> rw [hδ] <;> omega

/-- W_e = C·blk(e)·D. -/
def raster (C M D e : List Bool) : List Bool := C ++ (blk M e ++ D)

theorem raster_no_cycle (C M D e f : List Bool) (hl : e.length = f.length) (hne : e ≠ f)
    {x : ℕ} (h : Trace (raster C M D e ++ raster C M D f) x x) : False := by
  have hp : pExp (raster C M D e) = pExp (raster C M D f) := by
    simp only [raster, pExp_append, pExp_blk, hl]
  have hq : qExp (raster C M D e) = qExp (raster C M D f) := by
    simp only [raster, qExp_append, qExp_blk, hl]
  have hdvd := half_cycle_dvd h hp hq
  have hbp : pExp (blk M e) = pExp (blk M f) := by rw [pExp_blk, pExp_blk, hl]
  have hbq : qExp (blk M e) = qExp (blk M f) := by rw [qExp_blk, qExp_blk, hl]
  have hdiff : (Nw (raster C M D e) : ℤ) - Nw (raster C M D f)
      = 2 ^ pExp C * 3 ^ qExp D
        * (3 ^ qExp M * Fsum (2 ^ (pExp M + 5)) (3 ^ (qExp M + 3)) e f) := by
    unfold raster
    rw [outer_diff C D _ _ hbp hbq, blk_diff M e f hl]
  rw [hdiff] at hdvd
  have e2 : (2:ℤ) ^ pExp C * 3 ^ qExp D
        * (3 ^ qExp M * Fsum (2 ^ (pExp M + 5)) (3 ^ (qExp M + 3)) e f)
      = 2 ^ pExp C * 3 ^ (qExp D + qExp M)
        * Fsum (2 ^ (pExp M + 5)) (3 ^ (qExp M + 3)) e f := by ring
  rw [e2] at hdvd
  -- Länge r ≥ 1
  have hr : 0 < e.length := by
    rcases e with _ | ⟨a, as⟩
    · rcases f with _ | ⟨b, bs⟩
      · exact absurd rfl hne
      · simp at hl
    · simp
  have h5p : 5 ≤ (pExp M + 5) * e.length := by nlinarith
  have h3q : 3 ≤ (qExp M + 3) * e.length := by nlinarith
  have hp1 : 1 ≤ pExp (raster C M D e) := by
    simp only [raster, pExp_append, pExp_blk]
    omega
  have hq1 : 1 ≤ qExp (raster C M D e) := by
    simp only [raster, qExp_append, qExp_blk]
    omega
  have hc := coprime_PQ hp1 hq1 (pExp C) (qExp D + qExp M)
  -- Parität und Größe der Faktoren
  set P0 : ℤ := 2 ^ (pExp M + 5) with hP0def
  set Q0 : ℤ := 3 ^ (qExp M + 3) with hQ0def
  have hPpos : 0 < P0 := by positivity
  have hQpos : 0 < Q0 := by positivity
  have hPeven : Even P0 := ⟨2 ^ (pExp M + 4), by rw [hP0def]; ring⟩
  have hQodd : Odd Q0 := by
    rw [hQ0def]
    exact Odd.pow ⟨1, by norm_num⟩
  have hPr : P0 ^ e.length ≤ 2 ^ pExp (raster C M D e) := by
    rw [hP0def, ← pow_mul]
    have h1 : (pExp M + 5) * e.length ≤ pExp (raster C M D e) := by
      simp only [raster, pExp_append, pExp_blk]
      omega
    have h2 : 2 ^ ((pExp M + 5) * e.length) ≤ 2 ^ pExp (raster C M D e) :=
      Nat.pow_le_pow_right (by norm_num) h1
    exact_mod_cast h2
  have hQr : Q0 ^ e.length ≤ 3 ^ qExp (raster C M D e) := by
    rw [hQ0def, ← pow_mul]
    have h1 : (qExp M + 3) * e.length ≤ qExp (raster C M D e) := by
      simp only [raster, qExp_append, qExp_blk]
      omega
    have h2 : 3 ^ ((qExp M + 3) * e.length) ≤ 3 ^ qExp (raster C M D e) :=
      Nat.pow_le_pow_right (by norm_num) h1
    exact_mod_cast h2
  -- |F| ≤ G(r) ≤ |P0^r − Q0^r| < P0^r + Q0^r
  have hF := Fsum_abs_le hPpos.le hQpos.le e f hl
  have hG := Gsum_mul P0 Q0 e.length
  have hGnn := Gsum_nonneg hPpos.le hQpos.le e.length
  have hPQ : P0 - Q0 ≠ 0 := by
    have h1 : P0 % 2 = 0 := Int.even_iff.mp hPeven
    have h2 : Q0 % 2 = 1 := Int.odd_iff.mp hQodd
    omega
  have h1 : (1:ℤ) ≤ |P0 - Q0| := Int.one_le_abs hPQ
  have h2 : |Gsum P0 Q0 e.length * (P0 - Q0)| = Gsum P0 Q0 e.length * |P0 - Q0| := by
    rw [abs_mul, abs_of_nonneg hGnn]
  have h3 : Gsum P0 Q0 e.length ≤ |P0 ^ e.length - Q0 ^ e.length| := by
    rw [← hG, h2]
    nlinarith
  have hPr0 : 0 < P0 ^ e.length := pow_pos hPpos _
  have hQr0 : 0 < Q0 ^ e.length := pow_pos hQpos _
  have h4 : |P0 ^ e.length - Q0 ^ e.length| < P0 ^ e.length + Q0 ^ e.length := by
    rw [abs_lt]
    constructor <;> linarith
  refine not_dvd_unit_mul hc (Fsum_ne_zero hPeven hPpos.ne' hQodd e f hl hne) ?_ hdvd
  linarith

end Collatz414
