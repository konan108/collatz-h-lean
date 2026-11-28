module

public import Collatz.CycleEquation
public import Collatz.HMap
public import Collatz.OnePairWeak

set_option linter.style.header false

/-!
# Ein und zwei Laufpaare unter einer gemeinsamen schwachen Lückenschranke

Hauptsätze (alle Exponenten > 0, alle Rotationen, ohne native_decide):
* `noHCycle2_weak`: kein positiver H-Zyklus mit Wort A^i B^j A^k B^l unter `QuarterGap 9`.
* `noHCycleAB_quarter`: kein positiver H-Zyklus mit Wort A^a B^b unter `QuarterGap 9`
  (über `quarter_to_sixth` aus `noHCycleAB_weak`, das nur `SixthGap 9` braucht).

`QuarterGap 9`:  3^q < 2^p, p ≥ 9  ⇒  8^p ≤ (2^p − 3^q)^4,  d. h.  2^p − 3^q ≥ 2^(0,75·p).
Ausdrückliche Hypothese, kein Axiom. Zur Herkunft siehe `GapEllison.lean`.

Beweisgang zwei Laufpaare (a = i+k, b = j+l, D = 2^p − 3^q > 0):
1. Zyklusgleichung: N(w) + D = 9^l·Y, Y = 3^k·9^j·(4^i−3^i) + 4^i·8^j·(4^k−3^k);
   ggT(D, 3) = 1 ⇒ D ∣ Y; Rotation ⇒ D ∣ Y'.
2. Teleskop: Y ≤ 9^j·(4^a − 3^a) < 9^j·4^a, ebenso Y' < 9^l·4^a ⇒ D² < 4^a·4^a·9^b.
3. Produktschranke entlang des Umlaufs (4·A(x) = 3x, 4·B(x) ≤ 5x): 4^(a+b) ≤ 3^a·5^b ⇒ a < b.
4. D^4 < (4^a)^4·81^b ≤ (4^a)^3·324^b < (4^a)^3·512^b = 8^p ≤ D^4.
-/

@[expose] public section

namespace Collatz414

/-- Schwache Lückenschranke: 2^p − 3^q ≥ 8^(p/4) für alle p ≥ p₀ mit 3^q < 2^p. -/
def QuarterGap (p₀ : ℕ) : Prop :=
  ∀ p q : ℕ, p₀ ≤ p → 3 ^ q < 2 ^ p → 8 ^ p ≤ (2 ^ p - 3 ^ q) ^ 4

/-- Das Laufpaar A^i B^j. -/
def pairW (i j : ℕ) : List Bool := List.replicate i true ++ List.replicate j false

/-- Der kleine Rest Y aus der Zyklusgleichung zweier Laufpaare. -/
def pairY (i j k _l : ℕ) : ℕ :=
  3 ^ k * 9 ^ j * (4 ^ i - 3 ^ i) + 4 ^ i * 8 ^ j * (4 ^ k - 3 ^ k)

/-! ### Exponenten und Zähler von Blöcken -/

theorem pExp_repT (n : ℕ) : pExp (List.replicate n true) = 2 * n := by
  induction n with
  | zero => simp [pExp]
  | succ n ih =>
    rw [List.replicate_succ]
    simp only [pExp, ih]
    omega

theorem qExp_repT (n : ℕ) : qExp (List.replicate n true) = n := by
  induction n with
  | zero => simp [qExp]
  | succ n ih =>
    rw [List.replicate_succ]
    simp only [qExp, ih]
    omega

theorem pExp_repF (n : ℕ) : pExp (List.replicate n false) = 3 * n := by
  induction n with
  | zero => simp [pExp]
  | succ n ih =>
    rw [List.replicate_succ]
    simp only [pExp, ih]
    omega

theorem qExp_repF (n : ℕ) : qExp (List.replicate n false) = 2 * n := by
  induction n with
  | zero => simp [qExp]
  | succ n ih =>
    rw [List.replicate_succ]
    simp only [qExp, ih]
    omega

theorem Nw_repT (n : ℕ) : Nw (List.replicate n true) = 0 := by
  induction n with
  | zero => simp [Nw]
  | succ n ih =>
    rw [List.replicate_succ]
    simp only [Nw, ih, mul_zero]

theorem Nw_repF (n : ℕ) : Nw (List.replicate n false) + 8 ^ n = 9 ^ n := by
  induction n with
  | zero => simp [Nw]
  | succ n ih =>
    rw [List.replicate_succ]
    simp only [Nw, qExp_repF]
    have e : (3:ℕ) ^ (2 * n) = 9 ^ n := by rw [pow_mul]; norm_num
    rw [e, pow_succ, pow_succ]
    omega

theorem pExp_pair (i j : ℕ) : pExp (pairW i j) = 2 * i + 3 * j := by
  unfold pairW
  rw [pExp_append, pExp_repT, pExp_repF]

theorem qExp_pair (i j : ℕ) : qExp (pairW i j) = i + 2 * j := by
  unfold pairW
  rw [qExp_append, qExp_repT, qExp_repF]

theorem Nw_pair (i j : ℕ) : Nw (pairW i j) + 4 ^ i * 8 ^ j = 4 ^ i * 9 ^ j := by
  unfold pairW
  rw [numerator_append, Nw_repT, pExp_repT, mul_zero, zero_add]
  have e : (2:ℕ) ^ (2 * i) = 4 ^ i := by rw [pow_mul]; norm_num
  rw [e, ← Nat.mul_add, Nw_repF]

/-! ### Schritt 1: D teilt den kleinen Rest Y -/

theorem two_pair_facts {i j k l x : ℕ} (hi : 0 < i) (hj : 0 < j) (_hk : 0 < k) (_hl : 0 < l)
    (h : Trace (pairW i j ++ pairW k l) x x) :
    3 ^ (i + k) * 9 ^ (j + l) < 4 ^ (i + k) * 8 ^ (j + l) ∧
      (4 ^ (i + k) * 8 ^ (j + l) - 3 ^ (i + k) * 9 ^ (j + l)) ∣ pairY i j k l := by
  have hp : pExp (pairW i j ++ pairW k l) = 2 * (i + k) + 3 * (j + l) := by
    rw [pExp_append, pExp_pair, pExp_pair]
    omega
  have hq : qExp (pairW i j ++ pairW k l) = (i + k) + 2 * (j + l) := by
    rw [qExp_append, qExp_pair, qExp_pair]
    omega
  have e2 : (2:ℕ) ^ pExp (pairW i j ++ pairW k l) = 4 ^ (i + k) * 8 ^ (j + l) := by
    rw [hp, pow_add, pow_mul, pow_mul]
    norm_num
  have e3 : (3:ℕ) ^ qExp (pairW i j ++ pairW k l) = 3 ^ (i + k) * 9 ^ (j + l) := by
    rw [hq, pow_add, pow_mul]
    norm_num
  have hB : false ∈ pairW i j ++ pairW k l := by
    simp [pairW]
    omega
  have hlt := (closed_gap_pos h hB).1
  rw [e2, e3] at hlt
  have hN : (2 ^ pExp (pairW i j ++ pairW k l) - 3 ^ qExp (pairW i j ++ pairW k l)) ∣
      Nw (pairW i j ++ pairW k l) := by
    refine ⟨x, ?_⟩
    have e := trace_affine _ h
    rw [Nat.sub_mul]
    omega
  rw [e2, e3] at hN
  have hNw : Nw (pairW i j ++ pairW k l) =
      3 ^ k * 9 ^ l * Nw (pairW i j) + 4 ^ i * 8 ^ j * Nw (pairW k l) := by
    rw [numerator_append, qExp_pair, pExp_pair]
    have a1 : (3:ℕ) ^ (k + 2 * l) = 3 ^ k * 9 ^ l := by rw [pow_add, pow_mul]; norm_num
    have a2 : (2:ℕ) ^ (2 * i + 3 * j) = 4 ^ i * 8 ^ j := by
      rw [pow_add, pow_mul, pow_mul]
      norm_num
    rw [a1, a2]
  have n1 : (Nw (pairW i j) : ℤ) = 4 ^ i * 9 ^ j - 4 ^ i * 8 ^ j := by
    have hz : ((Nw (pairW i j) + 4 ^ i * 8 ^ j : ℕ) : ℤ) = ((4 ^ i * 9 ^ j : ℕ) : ℤ) := by
      rw [Nw_pair]
    push_cast at hz
    linarith
  have n2 : (Nw (pairW k l) : ℤ) = 4 ^ k * 9 ^ l - 4 ^ k * 8 ^ l := by
    have hz : ((Nw (pairW k l) + 4 ^ k * 8 ^ l : ℕ) : ℤ) = ((4 ^ k * 9 ^ l : ℕ) : ℤ) := by
      rw [Nw_pair]
    push_cast at hz
    linarith
  have h34i : 3 ^ i ≤ 4 ^ i := Nat.pow_le_pow_left (by norm_num) i
  have h34k : 3 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have key : ((Nw (pairW i j ++ pairW k l) : ℕ) : ℤ) +
      ((4 ^ (i + k) * 8 ^ (j + l) - 3 ^ (i + k) * 9 ^ (j + l) : ℕ) : ℤ) =
      ((9 ^ l * pairY i j k l : ℕ) : ℤ) := by
    rw [hNw]
    unfold pairY
    push_cast [Nat.cast_sub hlt.le, Nat.cast_sub h34i, Nat.cast_sub h34k]
    rw [n1, n2]
    ring
  have keyN : Nw (pairW i j ++ pairW k l) +
      (4 ^ (i + k) * 8 ^ (j + l) - 3 ^ (i + k) * 9 ^ (j + l)) = 9 ^ l * pairY i j k l := by
    exact_mod_cast key
  have hdvd : (4 ^ (i + k) * 8 ^ (j + l) - 3 ^ (i + k) * 9 ^ (j + l)) ∣
      9 ^ l * pairY i j k l := by
    rw [← keyN]
    exact dvd_add hN dvd_rfl
  have hP3 : ¬ 3 ∣ 4 ^ (i + k) * 8 ^ (j + l) := by
    intro hd
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp hd with h4 | h8
    · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h4
      norm_num at this
    · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h8
      norm_num at this
  have hQ3 : 3 ∣ 3 ^ (i + k) * 9 ^ (j + l) :=
    Dvd.dvd.mul_right (dvd_pow_self 3 (by omega)) _
  have hD3 : ¬ 3 ∣ (4 ^ (i + k) * 8 ^ (j + l) - 3 ^ (i + k) * 9 ^ (j + l)) := by
    intro hd
    apply hP3
    have := Nat.dvd_add hd hQ3
    rwa [Nat.sub_add_cancel hlt.le] at this
  have hc3 : Nat.Coprime (4 ^ (i + k) * 8 ^ (j + l) - 3 ^ (i + k) * 9 ^ (j + l)) 3 :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hD3)
  have e9 : (9:ℕ) ^ l = 3 ^ (2 * l) := by rw [pow_mul]; norm_num
  have hc : Nat.Coprime (4 ^ (i + k) * 8 ^ (j + l) - 3 ^ (i + k) * 9 ^ (j + l)) (9 ^ l) := by
    rw [e9]
    exact Nat.Coprime.pow_right _ hc3
  exact ⟨hlt, Nat.Coprime.dvd_of_dvd_mul_left hc hdvd⟩

/-! ### Schritt 2: Teleskopschranke für Y -/

theorem pairY_pos {i j k l : ℕ} (hk : 0 < k) : 0 < pairY i j k l := by
  have h : (3:ℕ) ^ k < 4 ^ k := Nat.pow_lt_pow_left (by norm_num) hk.ne'
  have hs : 0 < 4 ^ k - 3 ^ k := Nat.sub_pos_of_lt h
  have hm : 0 < 4 ^ i * 8 ^ j * (4 ^ k - 3 ^ k) := Nat.mul_pos (by positivity) hs
  unfold pairY
  omega

theorem pairY_tel (i j k l : ℕ) : pairY i j k l ≤ 9 ^ j * (4 ^ (i + k) - 3 ^ (i + k)) := by
  have h34i : 3 ^ i ≤ 4 ^ i := Nat.pow_le_pow_left (by norm_num) i
  have h34k : 3 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have h34ik : 3 ^ (i + k) ≤ 4 ^ (i + k) := Nat.pow_le_pow_left (by norm_num) (i + k)
  have h89 : 8 ^ j ≤ 9 ^ j := Nat.pow_le_pow_left (by norm_num) j
  have tel : 3 ^ k * (4 ^ i - 3 ^ i) + 4 ^ i * (4 ^ k - 3 ^ k) = 4 ^ (i + k) - 3 ^ (i + k) := by
    zify [h34i, h34k, h34ik]
    ring
  unfold pairY
  calc 3 ^ k * 9 ^ j * (4 ^ i - 3 ^ i) + 4 ^ i * 8 ^ j * (4 ^ k - 3 ^ k)
      ≤ 3 ^ k * 9 ^ j * (4 ^ i - 3 ^ i) + 4 ^ i * 9 ^ j * (4 ^ k - 3 ^ k) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h89)) _
    _ = 9 ^ j * (3 ^ k * (4 ^ i - 3 ^ i) + 4 ^ i * (4 ^ k - 3 ^ k)) := by ring
    _ = 9 ^ j * (4 ^ (i + k) - 3 ^ (i + k)) := by rw [tel]

theorem pairY_lt (i j k l : ℕ) : pairY i j k l < 9 ^ j * 4 ^ (i + k) := by
  have hs : 4 ^ (i + k) - 3 ^ (i + k) < 4 ^ (i + k) :=
    Nat.sub_lt (by positivity) (by positivity)
  calc pairY i j k l ≤ 9 ^ j * (4 ^ (i + k) - 3 ^ (i + k)) := pairY_tel i j k l
    _ < 9 ^ j * 4 ^ (i + k) := mul_lt_mul_of_pos_left hs (by positivity)

/-! ### Schritt 3: Produktschranke, a < b -/

/-- Anzahl der A-Schritte eines Worts. -/
def cntA : List Bool → ℕ
  | [] => 0
  | true :: w => cntA w + 1
  | false :: w => cntA w

/-- Anzahl der B-Schritte eines Worts. -/
def cntB : List Bool → ℕ
  | [] => 0
  | true :: w => cntB w
  | false :: w => cntB w + 1

theorem pExp_cnt (w : List Bool) : pExp w = 2 * cntA w + 3 * cntB w := by
  induction w with
  | nil => simp [pExp, cntA, cntB]
  | cons c w ih => cases c <;> simp only [pExp, cntA, cntB, ih] <;> omega

theorem qExp_cnt (w : List Bool) : qExp w = cntA w + 2 * cntB w := by
  induction w with
  | nil => simp [qExp, cntA, cntB]
  | cons c w ih => cases c <;> simp only [qExp, cntA, cntB, ih] <;> omega

/-- Entlang eines Pfads: 4^(a+b)·y ≤ 3^a·5^b·x (4·A(x) = 3x, 4·B(x) ≤ 5x). -/
theorem trace_ratio (w : List Bool) : ∀ {x y : ℕ}, Trace w x y →
    4 ^ (cntA w + cntB w) * y ≤ 3 ^ cntA w * 5 ^ cntB w * x := by
  induction w with
  | nil =>
    intro x y h
    simp only [Trace] at h
    subst h
    simp [cntA, cntB]
  | cons c w ih =>
    intro x z h
    obtain ⟨u, hs, hw⟩ := h
    have ihz := ih hw
    cases c with
    | true =>
      simp only [step, A] at hs
      simp only [cntA, cntB]
      calc 4 ^ (cntA w + 1 + cntB w) * z = 4 * (4 ^ (cntA w + cntB w) * z) := by ring
        _ ≤ 4 * (3 ^ cntA w * 5 ^ cntB w * u) := Nat.mul_le_mul_left 4 ihz
        _ = 3 ^ cntA w * 5 ^ cntB w * (4 * u) := by ring
        _ = 3 ^ (cntA w + 1) * 5 ^ cntB w * x := by rw [hs]; ring
    | false =>
      simp only [step, B] at hs
      have h45 : 4 * u ≤ 5 * x := by omega
      simp only [cntA, cntB]
      calc 4 ^ (cntA w + (cntB w + 1)) * z = 4 * (4 ^ (cntA w + cntB w) * z) := by ring
        _ ≤ 4 * (3 ^ cntA w * 5 ^ cntB w * u) := Nat.mul_le_mul_left 4 ihz
        _ = 3 ^ cntA w * 5 ^ cntB w * (4 * u) := by ring
        _ ≤ 3 ^ cntA w * 5 ^ cntB w * (5 * x) := Nat.mul_le_mul_left _ h45
        _ = 3 ^ cntA w * 5 ^ (cntB w + 1) * x := by ring

/-- Ein positiver geschlossener Umlauf mit B-Schritt hat weniger A- als B-Schritte. -/
theorem closed_cntA_lt {w : List Bool} {x : ℕ} (h : Trace w x x) (hx : 0 < x)
    (hb : 0 < cntB w) : cntA w < cntB w := by
  have hr := trace_ratio w h
  have hr' : 4 ^ (cntA w + cntB w) ≤ 3 ^ cntA w * 5 ^ cntB w :=
    Nat.le_of_mul_le_mul_right hr hx
  by_contra hc
  rw [not_lt] at hc
  obtain ⟨c, hcd⟩ := Nat.exists_eq_add_of_le hc
  rw [hcd] at hr'
  have h1 : (3:ℕ) ^ cntB w * 5 ^ cntB w < 4 ^ cntB w * 4 ^ cntB w := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_lt_pow_left (by norm_num) hb.ne'
  have h2 : (3:ℕ) ^ c ≤ 4 ^ c := Nat.pow_le_pow_left (by norm_num) c
  have h3 : 3 ^ cntB w * 5 ^ cntB w * 3 ^ c < 4 ^ cntB w * 4 ^ cntB w * 4 ^ c :=
    calc 3 ^ cntB w * 5 ^ cntB w * 3 ^ c ≤ 3 ^ cntB w * 5 ^ cntB w * 4 ^ c :=
          Nat.mul_le_mul_left _ h2
      _ < 4 ^ cntB w * 4 ^ cntB w * 4 ^ c := mul_lt_mul_of_pos_right h1 (by positivity)
  have e1 : (4:ℕ) ^ (cntB w + c + cntB w) = 4 ^ cntB w * 4 ^ cntB w * 4 ^ c := by ring
  have e2 : (3:ℕ) ^ (cntB w + c) * 5 ^ cntB w = 3 ^ cntB w * 5 ^ cntB w * 3 ^ c := by ring
  rw [e1, e2] at hr'
  exact absurd hr' (not_le.mpr h3)

/-! ### Zahlenlemmas -/

theorem e8p (a b : ℕ) :
    (8:ℕ) ^ (2 * a + 3 * b) = 4 ^ a * 4 ^ a * 4 ^ a * (8 ^ b * 8 ^ b * 8 ^ b) := by
  have h1 : (8:ℕ) ^ (2 * a) = 4 ^ a * 4 ^ a * 4 ^ a :=
    calc (8:ℕ) ^ (2 * a) = (8 ^ 2) ^ a := pow_mul 8 2 a
      _ = (4 ^ 3) ^ a := by norm_num
      _ = 4 ^ (3 * a) := (pow_mul 4 3 a).symm
      _ = 4 ^ a * 4 ^ a * 4 ^ a := by ring
  rw [pow_add, h1]
  ring

/-- Aus a < b: 4^a·9^b·9^b ≤ 8^b·8^b·8^b (324^b ≤ 512^b). -/
theorem small_side {a b : ℕ} (hab : a < b) :
    4 ^ a * (9 ^ b * 9 ^ b) ≤ 8 ^ b * 8 ^ b * 8 ^ b := by
  have h1 : (4:ℕ) ^ a ≤ 4 ^ b := Nat.pow_le_pow_right (by norm_num) hab.le
  calc 4 ^ a * (9 ^ b * 9 ^ b) ≤ 4 ^ b * (9 ^ b * 9 ^ b) := Nat.mul_le_mul_right _ h1
    _ = (4 * 9 * 9) ^ b := by rw [mul_pow, mul_pow]; ring
    _ ≤ (8 * 8 * 8) ^ b := Nat.pow_le_pow_left (by norm_num) b
    _ = 8 ^ b * 8 ^ b * 8 ^ b := by rw [mul_pow, mul_pow]

/-! ### Hauptsatz zwei Laufpaare -/

theorem noTwoPairCycle_weak (hW : QuarterGap 9) {i j k l x : ℕ}
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (h : Trace (pairW i j ++ pairW k l) x x) : False := by
  obtain ⟨hlt, hdY⟩ := two_pair_facts hi hj hk hl h
  obtain ⟨y, hy⟩ := trace_rotate h
  obtain ⟨_, hdY'⟩ := two_pair_facts hk hl hi hj hy
  rw [Nat.add_comm k i, Nat.add_comm l j] at hdY'
  obtain ⟨D, hD⟩ : ∃ D, D = 4 ^ (i + k) * 8 ^ (j + l) - 3 ^ (i + k) * 9 ^ (j + l) :=
    ⟨_, rfl⟩
  rw [← hD] at hdY hdY'
  -- Schritt 2
  have hY := pairY_lt i j k l
  have hY' := pairY_lt k l i j
  rw [Nat.add_comm k i] at hY'
  have hD1 := Nat.le_of_dvd (pairY_pos hk) hdY
  have hD2 := Nat.le_of_dvd (pairY_pos hi) hdY'
  have hsq : D * D < 4 ^ (i + k) * 4 ^ (i + k) * (9 ^ (j + l)) :=
    calc D * D < (9 ^ j * 4 ^ (i + k)) * (9 ^ l * 4 ^ (i + k)) :=
          mul_lt_mul'' (lt_of_le_of_lt hD1 hY) (lt_of_le_of_lt hD2 hY')
            (Nat.zero_le _) (Nat.zero_le _)
      _ = 4 ^ (i + k) * 4 ^ (i + k) * 9 ^ (j + l) := by ring
  -- Schritt 3
  have hB : false ∈ pairW i j ++ pairW k l := by
    simp [pairW]
    omega
  have hx := (closed_gap_pos h hB).2
  have hpw : pExp (pairW i j ++ pairW k l) = 2 * (i + k) + 3 * (j + l) := by
    rw [pExp_append, pExp_pair, pExp_pair]
    omega
  have hqw : qExp (pairW i j ++ pairW k l) = (i + k) + 2 * (j + l) := by
    rw [qExp_append, qExp_pair, qExp_pair]
    omega
  have hcA : cntA (pairW i j ++ pairW k l) = i + k := by
    have := pExp_cnt (pairW i j ++ pairW k l)
    have := qExp_cnt (pairW i j ++ pairW k l)
    omega
  have hcB : cntB (pairW i j ++ pairW k l) = j + l := by
    have := pExp_cnt (pairW i j ++ pairW k l)
    have := qExp_cnt (pairW i j ++ pairW k l)
    omega
  have hab := closed_cntA_lt h hx (by omega)
  rw [hcA, hcB] at hab
  -- Schritt 4
  have hp9 : 9 ≤ 2 * (i + k) + 3 * (j + l) := by omega
  have e2 : (2:ℕ) ^ (2 * (i + k) + 3 * (j + l)) = 4 ^ (i + k) * 8 ^ (j + l) := by
    rw [pow_add, pow_mul, pow_mul]
    norm_num
  have e3 : (3:ℕ) ^ ((i + k) + 2 * (j + l)) = 3 ^ (i + k) * 9 ^ (j + l) := by
    rw [pow_add, pow_mul]
    norm_num
  have hX : 3 ^ ((i + k) + 2 * (j + l)) < 2 ^ (2 * (i + k) + 3 * (j + l)) := by
    rw [e2, e3]
    exact hlt
  have hW' := hW _ _ hp9 hX
  rw [e8p, e2, e3, ← hD] at hW'
  have h4 : D ^ 4 < 8 ^ (2 * (i + k) + 3 * (j + l)) :=
    calc D ^ 4 = (D * D) ^ 2 := by ring
      _ < (4 ^ (i + k) * 4 ^ (i + k) * 9 ^ (j + l)) ^ 2 := Nat.pow_lt_pow_left hsq (by norm_num)
      _ = 4 ^ (i + k) * 4 ^ (i + k) * 4 ^ (i + k) *
            (4 ^ (i + k) * (9 ^ (j + l) * 9 ^ (j + l))) := by ring
      _ ≤ 4 ^ (i + k) * 4 ^ (i + k) * 4 ^ (i + k) *
            (8 ^ (j + l) * 8 ^ (j + l) * 8 ^ (j + l)) := Nat.mul_le_mul_left _ (small_side hab)
      _ = 8 ^ (2 * (i + k) + 3 * (j + l)) := (e8p _ _).symm
  rw [e8p] at h4
  exact absurd hW' (not_le.mpr h4)

/-- Dasselbe für jeden Startpunkt im Zyklus. -/
theorem noHCycle2_weak (hW : QuarterGap 9) {i j k l y : ℕ} {u v : List Bool}
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (hw : u ++ v = pairW i j ++ pairW k l) (h : Trace (v ++ u) y y) : False := by
  obtain ⟨x, hx⟩ := trace_rotate h
  rw [hw] at hx
  exact noTwoPairCycle_weak hW hi hj hk hl hx

/-! ### Gemeinsame Hypothese: QuarterGap ⇒ SixthGap -/

theorem quarter_to_sixth {p₀ : ℕ} (hQ : QuarterGap p₀) : SixthGap p₀ := by
  intro p q hp hq
  have h4 := hQ p q hp hq
  by_contra hc
  have hlt : (2 ^ p - 3 ^ q) ^ 6 < 9 ^ p := not_le.mp hc
  have hsq : ((2 ^ p - 3 ^ q) ^ 6) ^ 2 < (9 ^ p) ^ 2 := Nat.pow_lt_pow_left hlt (by norm_num)
  have e9 : ((9:ℕ) ^ p) ^ 2 = (9 ^ 2) ^ p := by rw [← pow_mul, ← pow_mul, mul_comm]
  have e8 : ((8:ℕ) ^ p) ^ 3 = (8 ^ 3) ^ p := by rw [← pow_mul, ← pow_mul, mul_comm]
  have hc1 : ((9:ℕ) ^ p) ^ 2 ≤ (8 ^ p) ^ 3 := by
    rw [e9, e8]
    exact Nat.pow_le_pow_left (by norm_num) p
  have hc2 : ((8:ℕ) ^ p) ^ 3 ≤ ((2 ^ p - 3 ^ q) ^ 4) ^ 3 := Nat.pow_le_pow_left h4 3
  have e6 : ((2 ^ p - 3 ^ q) ^ 4) ^ 3 = ((2 ^ p - 3 ^ q) ^ 6) ^ 2 := by ring
  rw [e6] at hc2
  omega

/-- Ein Laufpaar unter derselben Hypothese wie zwei Laufpaare. -/
theorem noHCycleAB_quarter (hW : QuarterGap 9) {a b y : ℕ} {u v : List Bool}
    (ha : 0 < a) (hb : 0 < b)
    (hw : u ++ v = wordAB a b) (h : Trace (v ++ u) y y) : False :=
  noHCycleAB_weak (quarter_to_sixth hW) ha hb hw h

end Collatz414
