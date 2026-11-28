module

public import Collatz.RationalOrbit

set_option linter.style.header false

/-!
# AP5: Asymptotische Existenz in der Familie w(u,v)

Zu jedem M₀ ∈ ℕ, S₀ > 0 und ε > 0 gibt es u, v mit

* mindestens M₀ Laufpaaren (Anzahl der A-Buchstaben 1 + u + v ≥ M₀),
* Steigung M = (3/4)^a (9/8)^b mit 0 < 1 − M < ε (statt 0 < Λ < ε mit M = e^(−Λ);
  ohne reelle Logarithmen formuliert),
* positivem rationalem Fixpunkt s ≥ S₀, dessen Umlauf sein eindeutiges Minimum am
  Schnitt 0 hat,
* primitivem Wort und global eindeutigem Fenster für jeden Radius r ≥ 4.

Beweisidee (rein rational, ohne Logarithmen und ohne Dirichlet aus Mathlib):

* `rr a b = 4^a 8^b / (3^a 9^b)`; rr a b ≠ 1 für a ≥ 1 (Parität).
* `bOf a`: größtes b mit rr a b > 1; dann liegt `xs a = rr a (bOf a)` in (1, 9/8).
* Schubfach über ⌊8N(xs a − 1)⌋ liefert a₁ < a₂ mit |xs a₂ − xs a₁| < 1/(8N).
  Für R = xs a₂ / xs a₁ ist R > 1 direkt die gesuchte Annäherung; für R < 1 wird
  xs a₁ · R^k bis knapp oberhalb von 1 abgesenkt.
* Ganzzahligkeit: rr a b > 1 ⇒ rr a b ≥ 1 + 1/(3^a 9^b); daraus a groß, 2a + 2 ≤ b < 3a.
* u = b − 2a − 2, v = 3a + 1 − b; C = runQ w 0 ≥ M/9, also s = C/(1 − M) groß.
-/

@[expose] public section

namespace Collatz414

/-! ### Hilfslemmata über ℕ -/

theorem pow_mul_comb (x y k a : ℕ) : x ^ a * y ^ (k * a) = (x * y ^ k) ^ a := by
  rw [pow_mul, ← mul_pow]

theorem four_eight_ne (a b : ℕ) (h : 1 ≤ a ∨ 1 ≤ b) : 4 ^ a * 8 ^ b ≠ 3 ^ a * 9 ^ b := by
  intro heq
  have e4 : Even (4 : ℕ) := ⟨2, rfl⟩
  have e8 : Even (8 : ℕ) := ⟨4, rfl⟩
  have o3 : Odd (3 : ℕ) := ⟨1, rfl⟩
  have o9 : Odd (9 : ℕ) := ⟨4, rfl⟩
  have he : Even (4 ^ a * 8 ^ b) := by
    rcases h with h | h
    · exact (Nat.even_pow.mpr ⟨e4, by omega⟩).mul_right _
    · exact (Nat.even_pow.mpr ⟨e8, by omega⟩).mul_left _
  have ho : Odd (3 ^ a * 9 ^ b) := (o3.pow).mul (o9.pow)
  rw [heq] at he
  exact (Nat.not_even_iff_odd.mpr ho) he

/-! ### Das Verhältnis rr a b = 4^a 8^b / (3^a 9^b) -/

/-- Kehrwert der Steigung eines Worts mit a A-Buchstaben und b B-Buchstaben. -/
def rr (a b : ℕ) : ℚ := (4 : ℚ) ^ a * 8 ^ b / (3 ^ a * 9 ^ b)

theorem rr_pos (a b : ℕ) : 0 < rr a b := by unfold rr; positivity

theorem rr_one_lt_iff (a b : ℕ) : 1 < rr a b ↔ 3 ^ a * 9 ^ b < 4 ^ a * 8 ^ b := by
  unfold rr
  rw [one_lt_div (by positivity)]
  constructor <;> intro h <;> exact_mod_cast h

theorem rr_mul (a b c d : ℕ) : rr (a + c) (b + d) = rr a b * rr c d := by
  unfold rr
  rw [div_mul_div_comm]
  congr 1 <;> ring

theorem rr_pow (d e k : ℕ) : rr (d * k) (e * k) = rr d e ^ k := by
  unfold rr
  rw [div_pow, mul_pow, mul_pow, pow_mul, pow_mul, pow_mul, pow_mul]

theorem rr_ne_one (a b : ℕ) (ha : 1 ≤ a) : rr a b ≠ 1 := by
  unfold rr
  rw [Ne, div_eq_one_iff_eq (by positivity)]
  intro h
  have h' : 4 ^ a * 8 ^ b = 3 ^ a * 9 ^ b := by exact_mod_cast h
  exact four_eight_ne a b (Or.inl ha) h'

/-- Ganzzahligkeit: rr a b > 1 erzwingt rr a b ≥ 1 + 1/(3^a 9^b). -/
theorem rr_gap (a b : ℕ) (h : 1 < rr a b) : 1 + 1 / ((3 : ℚ) ^ a * 9 ^ b) ≤ rr a b := by
  have hn : 3 ^ a * 9 ^ b + 1 ≤ 4 ^ a * 8 ^ b := (rr_one_lt_iff a b).mp h
  have hq : (3 : ℚ) ^ a * 9 ^ b + 1 ≤ 4 ^ a * 8 ^ b := by exact_mod_cast hn
  have hp : (0 : ℚ) < 3 ^ a * 9 ^ b := by positivity
  unfold rr
  calc 1 + 1 / ((3 : ℚ) ^ a * 9 ^ b) = (3 ^ a * 9 ^ b + 1) / (3 ^ a * 9 ^ b) := by
        rw [add_div, div_self (ne_of_gt hp)]
    _ ≤ 4 ^ a * 8 ^ b / (3 ^ a * 9 ^ b) := by gcongr

/-- rr a b > 1 erzwingt b < 3a, denn 4·8³ < 3·9³. -/
theorem rr_b_lt (a b : ℕ) (h : 1 < rr a b) : b < 3 * a := by
  have hn := (rr_one_lt_iff a b).mp h
  by_contra hle
  rw [not_lt] at hle
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc, pow_mul_comb, pow_mul_comb] at hn
  have : (4 * 8 ^ 3) ^ a * 8 ^ c ≤ (3 * 9 ^ 3) ^ a * 9 ^ c :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) a) (Nat.pow_le_pow_left (by norm_num) c)
  exact absurd hn (not_lt.mpr this)

/-- rr a b < 9/8 und a ≥ 5 erzwingen 2a + 2 ≤ b, denn 81·243⁵ ≤ 64·256⁵. -/
theorem rr_b_ge (a b : ℕ) (h : rr a b < 9 / 8) (ha : 5 ≤ a) : 2 * a + 2 ≤ b := by
  have hq : 8 * ((4 : ℚ) ^ a * 8 ^ b) < 9 * (3 ^ a * 9 ^ b) := by
    unfold rr at h
    rw [div_lt_iff₀ (by positivity)] at h
    linarith
  have hn : 8 * (4 ^ a * 8 ^ b) < 9 * (3 ^ a * 9 ^ b) := by exact_mod_cast hq
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨c, hc⟩ : ∃ c, b + c = 2 * a + 1 := ⟨2 * a + 1 - b, by omega⟩
  have hL : 4 ^ a * 8 ^ (2 * a + 1) = (4 * 8 ^ 2) ^ a * 8 := by
    rw [pow_add 8 (2 * a) 1, pow_one, ← mul_assoc, pow_mul_comb]
  have hR : 3 ^ a * 9 ^ (2 * a + 1) = (3 * 9 ^ 2) ^ a * 9 := by
    rw [pow_add 9 (2 * a) 1, pow_one, ← mul_assoc, pow_mul_comb]
  have s1 : 8 * (4 ^ a * 8 ^ b) * 8 ^ c ≤ 8 * (4 ^ a * 8 ^ b) * 9 ^ c :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) c)
  have s2 : 8 * (4 ^ a * 8 ^ b) * 9 ^ c < 9 * (3 ^ a * 9 ^ b) * 9 ^ c :=
    Nat.mul_lt_mul_of_pos_right hn (by positivity)
  have s3 : 8 * (4 ^ a * 8 ^ b) * 8 ^ c = 64 * (4 * 8 ^ 2) ^ a := by
    calc 8 * (4 ^ a * 8 ^ b) * 8 ^ c = 8 * (4 ^ a * 8 ^ (b + c)) := by rw [pow_add]; ring
      _ = 8 * ((4 * 8 ^ 2) ^ a * 8) := by rw [hc, hL]
      _ = 64 * (4 * 8 ^ 2) ^ a := by ring
  have s4 : 9 * (3 ^ a * 9 ^ b) * 9 ^ c = 81 * (3 * 9 ^ 2) ^ a := by
    calc 9 * (3 ^ a * 9 ^ b) * 9 ^ c = 9 * (3 ^ a * 9 ^ (b + c)) := by rw [pow_add]; ring
      _ = 9 * ((3 * 9 ^ 2) ^ a * 9) := by rw [hc, hR]
      _ = 81 * (3 * 9 ^ 2) ^ a := by ring
  have hlt2 := lt_of_le_of_lt s1 s2
  rw [s3, s4] at hlt2
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le ha
  have hfin : 81 * (3 * 9 ^ 2) ^ (5 + t) ≤ 64 * (4 * 8 ^ 2) ^ (5 + t) := by
    rw [pow_add (3 * 9 ^ 2) 5 t, pow_add (4 * 8 ^ 2) 5 t, ← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by norm_num) t)
  exact absurd hlt2 (not_lt.mpr hfin)

/-- rr a b < 1 + 1/(3^A₀ 9^(3A₀)) erzwingt a > A₀. -/
theorem rr_large (A0 a b : ℕ) (h1 : 1 < rr a b)
    (h2 : rr a b < 1 + 1 / ((3 : ℚ) ^ A0 * 9 ^ (3 * A0))) : A0 < a := by
  by_contra hle
  rw [not_lt] at hle
  have hb := rr_b_lt a b h1
  have hgap := rr_gap a b h1
  have hK : (3 : ℚ) ^ a * 9 ^ b ≤ 3 ^ A0 * 9 ^ (3 * A0) :=
    mul_le_mul (pow_le_pow_right₀ (by norm_num) hle) (pow_le_pow_right₀ (by norm_num) (by omega))
      (by positivity) (by positivity)
  have : 1 / ((3 : ℚ) ^ A0 * 9 ^ (3 * A0)) ≤ 1 / (3 ^ a * 9 ^ b) :=
    one_div_le_one_div_of_le (by positivity) hK
  linarith

/-! ### Das größte b zu gegebenem a -/

theorem bOf_ex (a : ℕ) : ∃ b, 4 ^ a * 8 ^ (b + 1) ≤ 3 ^ a * 9 ^ (b + 1) :=
  ⟨3 * a, by
    rw [pow_add, pow_add, pow_one, pow_one, ← mul_assoc, ← mul_assoc, pow_mul_comb,
      pow_mul_comb]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) a) (by norm_num)⟩

/-- Kleinstes b mit 4^a 8^(b+1) ≤ 3^a 9^(b+1), d. h. größtes b mit rr a b > 1. -/
def bOf (a : ℕ) : ℕ := Nat.find (bOf_ex a)

theorem bOf_upper (a : ℕ) : 4 ^ a * 8 ^ (bOf a + 1) < 3 ^ a * 9 ^ (bOf a + 1) :=
  lt_of_le_of_ne (Nat.find_spec (bOf_ex a)) (four_eight_ne _ _ (Or.inr (by omega)))

theorem bOf_lower (a : ℕ) (ha : 1 ≤ a) : 3 ^ a * 9 ^ bOf a < 4 ^ a * 8 ^ bOf a := by
  rcases Nat.eq_zero_or_pos (bOf a) with h | h
  · rw [h, pow_zero, pow_zero, mul_one, mul_one]
    exact Nat.pow_lt_pow_left (by norm_num) (by omega)
  · have h' : ¬ (4 ^ a * 8 ^ (bOf a - 1 + 1) ≤ 3 ^ a * 9 ^ (bOf a - 1 + 1)) :=
      Nat.find_min (bOf_ex a) (show bOf a - 1 < bOf a by omega)
    rw [Nat.sub_add_cancel h] at h'
    exact not_le.mp h'

theorem bOf_mono {a1 a2 : ℕ} (h : a1 ≤ a2) : bOf a1 ≤ bOf a2 := by
  unfold bOf
  apply Nat.find_mono
  intro b (hb : 4 ^ a2 * 8 ^ (b + 1) ≤ 3 ^ a2 * 9 ^ (b + 1))
  show 4 ^ a1 * 8 ^ (b + 1) ≤ 3 ^ a1 * 9 ^ (b + 1)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add 4 a1 d, pow_add 3 a1 d] at hb
  have h34 : 3 ^ d ≤ 4 ^ d := Nat.pow_le_pow_left (by norm_num) d
  have key : 4 ^ a1 * 8 ^ (b + 1) * 4 ^ d ≤ 3 ^ a1 * 9 ^ (b + 1) * 4 ^ d := by
    calc 4 ^ a1 * 8 ^ (b + 1) * 4 ^ d = 4 ^ a1 * 4 ^ d * 8 ^ (b + 1) := by ring
      _ ≤ 3 ^ a1 * 3 ^ d * 9 ^ (b + 1) := hb
      _ ≤ 3 ^ a1 * 4 ^ d * 9 ^ (b + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h34)
      _ = 3 ^ a1 * 9 ^ (b + 1) * 4 ^ d := by ring
  exact Nat.le_of_mul_le_mul_right key (by positivity)

/-- xs a = rr a (bOf a) ∈ (1, 9/8). -/
def xs (a : ℕ) : ℚ := rr a (bOf a)

theorem xs_gt (a : ℕ) (ha : 1 ≤ a) : 1 < xs a := (rr_one_lt_iff _ _).mpr (bOf_lower a ha)

theorem xs_lt (a : ℕ) : xs a < 9 / 8 := by
  have h : (4 : ℚ) ^ a * 8 ^ (bOf a + 1) < 3 ^ a * 9 ^ (bOf a + 1) := by
    exact_mod_cast bOf_upper a
  rw [pow_succ, pow_succ] at h
  unfold xs rr
  rw [div_lt_iff₀ (by positivity)]
  linarith

/-! ### Schubfach -/

/-- Fach von xs a bei Feinheit 1/(8N). -/
def box (N a : ℕ) : ℕ := ⌊(8 * (N : ℚ)) * (xs a - 1)⌋₊

theorem box_lt (N a : ℕ) : box N a < N + 1 := by
  unfold box
  rw [Nat.floor_lt' (by omega)]
  have hx := xs_lt a
  have h0 : (0 : ℚ) ≤ N := Nat.cast_nonneg N
  have := mul_nonneg h0 (by linarith : (0 : ℚ) ≤ 9 / 8 - xs a)
  push_cast
  linarith

theorem floor_close {p q : ℚ} (hq : 0 ≤ q) (h : ⌊p⌋₊ = ⌊q⌋₊) : p - q < 1 := by
  have h1 := Nat.lt_floor_add_one p
  have h2 := Nat.floor_le hq
  rw [h] at h1
  linarith

/-- Aus zwei nahen Werten xs a₁, xs a₂ entsteht eine einseitige Annäherung an 1. -/
theorem close_pair (N : ℕ) (η : ℚ) (hN1 : (1 : ℚ) ≤ N) (hNη : 1 < (N : ℚ) * η)
    (a1 a2 : ℕ) (ha1 : 1 ≤ a1) (h12 : a1 < a2)
    (hd1 : 8 * (N : ℚ) * (xs a2 - xs a1) < 1) (hd2 : 8 * (N : ℚ) * (xs a1 - xs a2) < 1) :
    ∃ a b, 1 < rr a b ∧ rr a b < 1 + η := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h12
  have hbm : bOf a1 ≤ bOf (a1 + d + 1) := bOf_mono (by omega)
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hbm
  have hx2 : xs (a1 + d + 1) = xs a1 * rr (d + 1) e := by
    unfold xs
    rw [he, show a1 + d + 1 = a1 + (d + 1) by omega, rr_mul]
  have hx1 := xs_gt a1 ha1
  have hx0 : 0 < xs a1 := by linarith
  have hN0 : (0 : ℚ) < N := by linarith
  have hRne : rr (d + 1) e ≠ 1 := rr_ne_one _ _ (by omega)
  rw [hx2] at hd1 hd2
  rcases lt_or_gt_of_ne hRne with hlt | hgt
  · -- R < 1: xs a₁ · R^k knapp oberhalb von 1
    have hR1 : 0 < 1 - rr (d + 1) e := by linarith
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hx0) hlt
    have hex : ∃ k, xs a1 * rr (d + 1) e ^ k < 1 :=
      ⟨n, calc xs a1 * rr (d + 1) e ^ n < xs a1 * (xs a1)⁻¹ := mul_lt_mul_of_pos_left hn hx0
        _ = 1 := mul_inv_cancel₀ (ne_of_gt hx0)⟩
    have hk0 : Nat.find hex ≠ 0 := by
      intro h0
      have hs := Nat.find_spec hex
      rw [h0, pow_zero, mul_one] at hs
      linarith
    obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hlow : ¬ (xs a1 * rr (d + 1) e ^ k < 1) := Nat.find_min hex (by omega)
    rw [not_lt] at hlow
    have hup : xs a1 * rr (d + 1) e ^ (k + 1) < 1 := by
      have := Nat.find_spec hex
      rwa [hk] at this
    have hXR : xs a1 * rr (d + 1) e ^ k * rr (d + 1) e < 1 := by
      rw [pow_succ, ← mul_assoc] at hup
      exact hup
    have hval : rr (a1 + (d + 1) * k) (bOf a1 + e * k) = xs a1 * rr (d + 1) e ^ k := by
      unfold xs
      rw [rr_mul, rr_pow]
    refine ⟨a1 + (d + 1) * k, bOf a1 + e * k, ?_, ?_⟩
    · rw [hval]
      exact lt_of_le_of_ne hlow (fun h => rr_ne_one _ _ (show 1 ≤ a1 + (d + 1) * k by omega)
        (hval.trans h.symm))
    · rw [hval]
      have hNR : (N : ℚ) * (1 - rr (d + 1) e) < 1 / 8 := by
        have := mul_nonneg (mul_nonneg hN0.le hR1.le) (by linarith : (0 : ℚ) ≤ xs a1 - 1)
        linarith
      have hR78 : 7 / 8 < rr (d + 1) e := by
        have := mul_nonneg (by linarith : (0 : ℚ) ≤ N - 1) hR1.le
        linarith
      have hXpos : 0 < xs a1 * rr (d + 1) e ^ k := by linarith
      have hX2 : xs a1 * rr (d + 1) e ^ k < 2 := by
        have := mul_pos hXpos (by linarith : (0 : ℚ) < rr (d + 1) e - 7 / 8)
        linarith
      have e1 := mul_pos hN0 (by linarith : (0 : ℚ) < 1 - xs a1 * rr (d + 1) e ^ k * rr (d + 1) e)
      have e2 := mul_pos (by linarith : (0 : ℚ) < 2 - xs a1 * rr (d + 1) e ^ k)
        (mul_pos hN0 hR1)
      have key : (N : ℚ) * (xs a1 * rr (d + 1) e ^ k - 1) < N * η := by linarith
      have := lt_of_mul_lt_mul_left key hN0.le
      linarith
  · -- R > 1: R selbst
    refine ⟨d + 1, e, hgt, ?_⟩
    have := mul_nonneg (mul_nonneg hN0.le (by linarith : (0 : ℚ) ≤ rr (d + 1) e - 1))
      (by linarith : (0 : ℚ) ≤ xs a1 - 1)
    have key : (N : ℚ) * (rr (d + 1) e - 1) < N * η := by linarith
    have := lt_of_mul_lt_mul_left key hN0.le
    linarith

/-- Einseitige Annäherung: zu jedem η > 0 gibt es a, b mit 1 < rr a b < 1 + η. -/
theorem exists_rr_close (η : ℚ) (hη : 0 < η) : ∃ a b, 1 < rr a b ∧ rr a b < 1 + η := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  have hNη : 1 < (N : ℚ) * η := by rwa [div_lt_iff₀ hη] at hN
  have hN0 : (0 : ℚ) < N := lt_trans (by positivity) hN
  have hNn : 0 < N := by exact_mod_cast hN0
  have hN1 : (1 : ℚ) ≤ N := Nat.one_le_cast.mpr hNn
  have hc : (Finset.range (N + 1)).card < (Finset.range (N + 2)).card := by
    simp only [Finset.card_range]
    omega
  have hf : ∀ i ∈ Finset.range (N + 2), box N (i + 1) ∈ Finset.range (N + 1) :=
    fun i _ => Finset.mem_range.mpr (box_lt N (i + 1))
  obtain ⟨i, _, j, _, hij, hb⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc (f := fun i => box N (i + 1)) hf
  have hb' : box N (i + 1) = box N (j + 1) := hb
  unfold box at hb'
  have hpi : 0 ≤ (8 * (N : ℚ)) * (xs (i + 1) - 1) :=
    mul_nonneg (by positivity) (by linarith [xs_gt (i + 1) (by omega)])
  have hpj : 0 ≤ (8 * (N : ℚ)) * (xs (j + 1) - 1) :=
    mul_nonneg (by positivity) (by linarith [xs_gt (j + 1) (by omega)])
  have c1 := floor_close hpj hb'
  have c2 := floor_close hpi hb'.symm
  rcases lt_or_gt_of_ne hij with h | h
  · exact close_pair N η hN1 hNη (i + 1) (j + 1) (by omega) (by omega) (by linarith)
      (by linarith)
  · exact close_pair N η hN1 hNη (j + 1) (i + 1) (by omega) (by omega) (by linarith)
      (by linarith)

/-! ### Steigung und Konstante von w(u,v) -/

theorem slopeQ_count (w : List Bool) :
    slopeQ w = (3 / 4 : ℚ) ^ (w.count true) * (9 / 8) ^ (w.count false) := by
  induction w with
  | nil => simp [slopeQ]
  | cons c w ih =>
    cases c with
    | true =>
      have h1 : (true :: w).count true = w.count true + 1 := by simp
      have h2 : (true :: w).count false = w.count false := by simp
      simp only [slopeQ]
      rw [h1, h2, ih]
      ring
    | false =>
      have h1 : (false :: w).count true = w.count true := by simp
      have h2 : (false :: w).count false = w.count false + 1 := by simp
      simp only [slopeQ]
      rw [h1, h2, ih]
      ring

theorem slope_le_nine_runQ (w : List Bool) : slopeQ (false :: w) ≤ 9 * runQ (false :: w) 0 := by
  simp only [slopeQ, runQ, stepQ]
  rw [runQ_affine w]
  have := runQ_nonneg w (le_refl (0 : ℚ))
  linarith

/-- C = runQ w(u,v) 0 ≥ M/9, da w(u,v) mit B beginnt. -/
theorem wfam_C_ge (u v : ℕ) : slopeQ (wfam u v) ≤ 9 * runQ (wfam u v) 0 := by
  rw [wfam, blkB, List.replicate_succ]
  simp only [List.cons_append]
  exact slope_le_nine_runQ _

/-! ### Hauptsatz AP5 -/

theorem wfam_asymptotic (M0 : ℕ) (S0 ε : ℚ) (hS0 : 0 < S0) (hε : 0 < ε) :
    ∃ u v : ℕ, M0 ≤ 1 + u + v ∧
      0 < 1 - slopeQ (wfam u v) ∧ 1 - slopeQ (wfam u v) < ε ∧
      ∃ s : ℚ, S0 ≤ s ∧ runQ (wfam u v) s = s ∧
        (∀ w₁ w₂, w₁ ++ w₂ = wfam u v → w₁ ≠ [] → w₂ ≠ [] → s < runQ w₁ s) ∧
        (∀ k, 0 < k → k < (wfam u v).length → (wfam u v).rotate k ≠ wfam u v) ∧
        (∀ k r, 4 ≤ r → k < (wfam u v).length → windowEq (wfam u v) k r → k = 0) := by
  -- Wahl von η
  obtain ⟨η, hη, hηε, hη8, hηS, hηK⟩ : ∃ η : ℚ, 0 < η ∧ η ≤ ε ∧ η ≤ 1 / 8 ∧
      η ≤ 1 / (18 * S0) ∧ η ≤ 1 / ((3 : ℚ) ^ (M0 + 5) * 9 ^ (3 * (M0 + 5))) :=
    ⟨min (min ε (1 / 8)) (min (1 / (18 * S0)) (1 / ((3 : ℚ) ^ (M0 + 5) * 9 ^ (3 * (M0 + 5))))),
      lt_min (lt_min hε (by norm_num)) (lt_min (div_pos one_pos (by linarith)) (by positivity)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨a, b, h1, h2⟩ := exists_rr_close η hη
  have ha : M0 + 5 < a := rr_large (M0 + 5) a b h1 (by linarith)
  have hb1 := rr_b_lt a b h1
  have hb2 := rr_b_ge a b (by linarith) (by omega)
  obtain ⟨u, v, hau, hbv⟩ : ∃ u v : ℕ, a = 1 + u + v ∧ b = 4 + 3 * u + 2 * v :=
    ⟨b - 2 * a - 2, 3 * a + 1 - b, by omega, by omega⟩
  refine ⟨u, v, by omega, ?_⟩
  have hA : (wfam u v).count true = a := by rw [wfam_a]; omega
  have hB : (wfam u v).count false = b := by rw [wfam_b]; omega
  have hM : slopeQ (wfam u v) = (3 / 4 : ℚ) ^ a * (9 / 8) ^ b := by rw [slopeQ_count, hA, hB]
  have hMr : slopeQ (wfam u v) * rr a b = 1 := by
    rw [hM]
    unfold rr
    rw [div_pow, div_pow, div_mul_div_comm, div_mul_div_comm,
      div_eq_one_iff_eq (by positivity)]
    ring
  have hMpos : 0 < slopeQ (wfam u v) := by rw [hM]; positivity
  have hM1 : slopeQ (wfam u v) < 1 := by
    have := mul_pos hMpos (sub_pos.mpr h1)
    linarith
  have h1M : 1 - slopeQ (wfam u v) < η := by
    have := mul_pos (sub_pos.mpr hM1) (sub_pos.mpr h1)
    linarith
  refine ⟨by linarith, by linarith, ?_⟩
  obtain ⟨s, _, hfix, _, hmin⟩ := wfam_rational_cycle u v hM1
  refine ⟨s, ?_, hfix, hmin, fun k hk0 hk => wfam_rotate_ne u v k hk0 hk,
    fun k r hr hk hw => wfam_window_unique u v k r hr hk hw⟩
  -- s ≥ S₀ aus C = s(1 − M) ≥ M/9
  have hC := wfam_C_ge u v
  have hsC : runQ (wfam u v) 0 = s * (1 - slopeQ (wfam u v)) := by
    have h := runQ_affine (wfam u v) s
    rw [hfix] at h
    linarith
  have hd : (1 - slopeQ (wfam u v)) * (18 * S0) < 1 := by
    have := lt_of_lt_of_le h1M hηS
    rwa [lt_div_iff₀ (by linarith)] at this
  by_contra hlt
  rw [not_le] at hlt
  have hδ : 0 < 1 - slopeQ (wfam u v) := by linarith
  have := mul_lt_mul_of_pos_right hlt hδ
  linarith

end Collatz414
