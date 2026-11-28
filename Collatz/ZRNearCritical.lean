module

public import Collatz.ZRExclusion
public import Collatz.Asymptotic

set_option linter.style.header false

/-!
# ZR-6: Fast kritische Normalformwörter mit d = 3 (ohne Hypothese)

Für d = n − 2m = 3 ist ρ = 3^q/2^p = (243/256)^n · (81/64)^b, also
1/ρ = R(n, b) = `zR n b` = 2^(8n+6b)/3^(5n+4b) = `rr n (2n + 2b)`.

* `zr6_ne`: R(n, b) ≠ 1 für n ≥ 1 (ganzzahlige Form der Irrationalität von
  α = log(256/243)/(2 log(9/8))).
* `zR_window`: 1 < R ≤ 101/100 erzwingt 4b < n ≤ 6b − 3 (ganzzahlige Form von 1/6 < α < 1/4;
  über 256⁴·64 < 243⁴·81 und 100·256⁵·64 > 101·243⁵·81).
* `zR_exists_odd`: Annäherung von oben mit ungeradem n — gerader Schritt (2a, b' − 2a) mit
  R = rr(a, b')² aus `exists_rr_close`, dann vom Startpaar (1, 1) aus bis knapp über 1.
* `zR_exists_coprime`: Kürzen durch gcd erhält Ungeradheit und Annäherung.
* `zr6_params`: zu allen K, N gibt es n ungerade, gcd(b, n) = 1, n ≥ N, 4b < n ≤ 6b − 3,
  M < D und K·(D − M) < D (D = 2^(8n+6b), M = 3^(5n+4b)), d. h. 0 < 1 − ρ < 1/K.
* `zr6_exists`: dazu m = (n − 3)/2 zulässig, d = 3, 2b V-Blöcke, kein UUU/VVV, und keine
  Rotation von nfWord n b m ist ein H-Zyklus.

Beweisgang nach dem ganzzahligen Existenzbeweis (ChatGPT, 28.11.2026), Schritt 1 ersetzt
durch `exists_rr_close` aus AP5. Ohne EllisonBound und RhinBound. Lokal vorab gebaut.
-/

@[expose] public section

namespace Collatz414

/-! ### Das Verhältnis R(n, b) = 2^(8n+6b) / 3^(5n+4b) -/

/-- R(n, b) = (256/243)^n · (64/81)^b = 1/ρ für das Normalformwort mit d = 3. -/
def zR (n b : ℕ) : ℚ := rr n (2 * n + 2 * b)

theorem zR_mul (n b n' b' : ℕ) : zR (n + n') (b + b') = zR n b * zR n' b' := by
  unfold zR
  rw [show 2 * (n + n') + 2 * (b + b') = (2 * n + 2 * b) + (2 * n' + 2 * b') by ring, rr_mul]

theorem zR_pow (n b k : ℕ) : zR (n * k) (b * k) = zR n b ^ k := by
  unfold zR
  rw [show 2 * (n * k) + 2 * (b * k) = (2 * n + 2 * b) * k by ring, rr_pow]

theorem zR_eq (n b : ℕ) : zR n b = (2 : ℚ) ^ (8 * n + 6 * b) / 3 ^ (5 * n + 4 * b) := by
  unfold zR rr
  congr 1
  · rw [show (4 : ℚ) = 2 ^ 2 by norm_num, show (8 : ℚ) = 2 ^ 3 by norm_num, ← pow_mul,
      ← pow_mul, ← pow_add]
    congr 1
    ring
  · rw [show (9 : ℚ) = 3 ^ 2 by norm_num, ← pow_mul, ← pow_add]
    congr 1
    ring

theorem zR_pos (n b : ℕ) : 0 < zR n b := rr_pos _ _

theorem zR_one_lt_iff (n b : ℕ) : 1 < zR n b ↔ 3 ^ (5 * n + 4 * b) < 2 ^ (8 * n + 6 * b) := by
  rw [zR_eq, one_lt_div (by positivity)]
  constructor <;> intro h <;> exact_mod_cast h

theorem zR_ne_one (n b : ℕ) (hn : 1 ≤ n) : zR n b ≠ 1 := rr_ne_one _ _ hn

theorem zR_41 : zR 4 1 < 1 := by rw [zR_eq]; norm_num
theorem zR_51 : 101 / 100 < zR 5 1 := by rw [zR_eq]; norm_num
theorem zR_61 : 1 ≤ zR 6 1 := by rw [zR_eq]; norm_num
theorem zR_10 : 1 ≤ zR 1 0 := by rw [zR_eq]; norm_num
theorem zR_01 : zR 0 1 ≤ 1 := by rw [zR_eq]; norm_num
theorem zR_11 : zR 1 1 < 1 := by rw [zR_eq]; norm_num
theorem zR_11' : 1 / 2 < zR 1 1 := by rw [zR_eq]; norm_num

theorem zR_c0 (c : ℕ) : 1 ≤ zR c 0 := by
  have := zR_pow 1 0 c
  rw [Nat.one_mul, Nat.zero_mul] at this
  rw [this]
  exact one_le_pow₀ zR_10

theorem zR_0c (c : ℕ) : zR 0 c ≤ 1 := by
  have := zR_pow 0 1 c
  rw [Nat.zero_mul, Nat.one_mul] at this
  rw [this]
  exact pow_le_one₀ (zR_pos 0 1).le zR_01

/-- zR wächst in n. -/
theorem zR_mono_n {n n' : ℕ} (b : ℕ) (h : n ≤ n') : zR n b ≤ zR n' b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  have := zR_mul n b c 0
  rw [Nat.add_zero] at this
  rw [this]
  exact le_mul_of_one_le_right (zR_pos n b).le (zR_c0 c)

/-- zR fällt in b. -/
theorem zR_anti_b (n : ℕ) {b b' : ℕ} (h : b ≤ b') : zR n b' ≤ zR n b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  have := zR_mul n b 0 c
  rw [Nat.add_zero] at this
  rw [this]
  exact mul_le_of_le_one_right (zR_pos n b).le (zR_0c c)

/-- Aus R > 1 folgt b < n. -/
theorem zR_b_lt {n b : ℕ} (h : 1 < zR n b) : b < n := by
  by_contra hle
  rw [not_lt] at hle
  have h1 : zR n b ≤ zR n n := zR_anti_b n hle
  have h2 : zR n n = zR 1 1 ^ n := by
    have := zR_pow 1 1 n
    rwa [Nat.one_mul] at this
  have h3 : zR 1 1 ^ n ≤ 1 := pow_le_one₀ (zR_pos 1 1).le zR_11.le
  linarith

/-- Fenster: 1 < R ≤ 101/100 erzwingt 4b < n und n + 3 ≤ 6b. -/
theorem zR_window {n b : ℕ} (h1 : 1 < zR n b) (h2 : zR n b ≤ 101 / 100) :
    4 * b < n ∧ n + 3 ≤ 6 * b := by
  constructor
  · by_contra hle
    rw [not_lt] at hle
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      have := zR_b_lt h1
      omega
    · have e1 : zR n b ≤ zR (4 * b) b := zR_mono_n b hle
      have e2 : zR (4 * b) b = zR 4 1 ^ b := by
        have := zR_pow 4 1 b
        rwa [Nat.one_mul] at this
      have e3 : zR 4 1 ^ b < 1 := pow_lt_one₀ (zR_pos 4 1).le zR_41 (by omega)
      linarith
  · by_contra hlt
    rw [not_le] at hlt
    rcases Nat.lt_or_ge b 2 with hb | hb
    · rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
      · have hn := zR_b_lt h1
        have : zR 1 0 ≤ zR n 0 := zR_mono_n 0 (by omega)
        have : zR 1 0 = 256 / 243 := by rw [zR_eq]; norm_num
        linarith
      · -- b = 1: wegen R > 1 gilt n ≥ 5
        have hn5 : 5 ≤ n := by
          by_contra h5
          rw [not_le] at h5
          have : zR n 1 ≤ zR 4 1 := zR_mono_n 1 (by omega)
          linarith [zR_41]
        have := zR_mono_n 1 hn5
        linarith [zR_51]
    · -- b ≥ 2, n ≥ 6b − 2
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hb
      have e1 : zR (6 * (2 + c) - 2) (2 + c) ≤ zR n (2 + c) := zR_mono_n _ (by omega)
      have e2 : zR (6 * (2 + c) - 2) (2 + c) = zR 10 2 * zR (6 * c) c := by
        rw [show 6 * (2 + c) - 2 = 10 + 6 * c by omega, zR_mul]
      have e3 : zR (6 * c) c = zR 6 1 ^ c := by
        have := zR_pow 6 1 c
        rwa [Nat.one_mul] at this
      have e4 : zR 10 2 = zR 5 1 ^ 2 := by
        have := zR_pow 5 1 2
        norm_num at this ⊢
        exact this
      have e5 : 1 ≤ zR 6 1 ^ c := one_le_pow₀ zR_61
      have e6 : zR 5 1 < zR 5 1 ^ 2 := by
        have := zR_51
        nlinarith
      have e7 : 0 < zR 10 2 := zR_pos _ _
      have : zR 10 2 ≤ zR 10 2 * zR (6 * c) c := by
        rw [e3]; exact le_mul_of_one_le_right e7.le e5
      linarith [zR_51]

/-! ### Annäherung von oben mit ungerader erster Koordinate -/

theorem zR_exists_odd (L : ℕ) (hL : 1 ≤ L) :
    ∃ n b, n % 2 = 1 ∧ 1 < zR n b ∧ zR n b < 1 + 1 / (L : ℚ) := by
  have hLq : (1 : ℚ) ≤ L := by exact_mod_cast hL
  set C : ℚ := 3 ^ 5 * 9 ^ (3 * 5) with hC
  have hC1 : (1 : ℚ) ≤ C := by rw [hC]; norm_num
  set η : ℚ := 1 / (3 * L * C) with hη
  have hη0 : 0 < η := by positivity
  have hηC : η ≤ 1 / C := by
    rw [hη]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hηL : 3 * η ≤ 1 / L := by
    rw [hη]
    have : 3 * (1 / (3 * (L : ℚ) * C)) = 1 / (L * C) := by field_simp
    rw [this]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hη1 : η ≤ 1 := le_trans hηC (by rw [div_le_one (by positivity)]; exact hC1)
  obtain ⟨a, b', h1, h2⟩ := exists_rr_close η hη0
  have ha : 5 < a := rr_large 5 a b' h1 (by linarith)
  have hb' : 2 * a + 2 ≤ b' := rr_b_ge a b' (by
    have : 1 / C ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by rw [hC]; norm_num)
    linarith) (by omega)
  -- gerader Schritt (e, f) = (2a, b' − 2a) mit t = rr(a, b')²
  set e := 2 * a with he
  set f := b' - 2 * a with hf
  have ht : zR e f = rr a b' ^ 2 := by
    unfold zR
    rw [show 2 * e + 2 * f = b' * 2 by omega, he, show 2 * a = a * 2 by ring, rr_pow]
  set t := zR e f with htdef
  have ht1 : 1 < t := by rw [ht]; nlinarith
  have htL : t < 1 + 1 / L := by
    rw [ht]
    have hr0 : 0 < rr a b' := rr_pos a b'
    nlinarith
  -- Folge s k = R(1 + e k, 1 + f k) = R(1,1) · t^k
  have hs : ∀ k, zR (1 + e * k) (1 + f * k) = zR 1 1 * t ^ k := by
    intro k
    rw [zR_mul, zR_pow]
  have hex : ∃ k, 1 < zR (1 + e * k) (1 + f * k) := by
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (t - 1))
    refine ⟨k, ?_⟩
    rw [hs]
    have hd : 0 < t - 1 := by linarith
    have hb := one_add_mul_le_pow (show (-2 : ℚ) ≤ t - 1 by linarith) k
    rw [add_sub_cancel] at hb
    have hk' : 1 < (k : ℚ) * (t - 1) := by rwa [div_lt_iff₀ hd] at hk
    have h11 := zR_11'
    nlinarith
  classical
  set k0 := Nat.find hex with hk0
  have hspec : 1 < zR (1 + e * k0) (1 + f * k0) := Nat.find_spec hex
  have hk0pos : k0 ≠ 0 := by
    intro h0
    rw [h0] at hspec
    simp only [Nat.mul_zero, Nat.add_zero] at hspec
    linarith [zR_11]
  have hprev : ¬ 1 < zR (1 + e * (k0 - 1)) (1 + f * (k0 - 1)) :=
    Nat.find_min hex (by omega)
  rw [not_lt, hs] at hprev
  have hodd : (1 + e * k0) % 2 = 1 := by
    rw [he, Nat.mul_assoc]
    omega
  refine ⟨1 + e * k0, 1 + f * k0, hodd, hspec, ?_⟩
  rw [hs]
  have : t ^ k0 = t ^ (k0 - 1) * t := by
    rw [← pow_succ]
    congr 1
    omega
  rw [this, ← mul_assoc]
  have ht0 : 0 < t := by linarith
  have := mul_le_mul_of_nonneg_right hprev ht0.le
  linarith

/-- Kürzen: zusätzlich gcd(b, n) = 1. -/
theorem zR_exists_coprime (L : ℕ) (hL : 1 ≤ L) :
    ∃ n b, n % 2 = 1 ∧ Nat.Coprime b n ∧ 1 < zR n b ∧ zR n b < 1 + 1 / (L : ℚ) := by
  obtain ⟨n0, b0, hodd, h1, h2⟩ := zR_exists_odd L hL
  set g := Nat.gcd n0 b0 with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hn0 : n0 = n0 / g * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left n0 b0)).symm
  have hb0 : b0 = b0 / g * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right n0 b0)).symm
  have hpow : zR n0 b0 = zR (n0 / g) (b0 / g) ^ g := by
    rw [← zR_pow, ← hn0, ← hb0]
  have hgt : 1 < zR (n0 / g) (b0 / g) := by
    by_contra hle
    rw [not_lt] at hle
    have := pow_le_one₀ (zR_pos _ _).le hle (n := g)
    linarith
  have hle : zR (n0 / g) (b0 / g) ≤ zR n0 b0 := by
    rw [hpow]
    exact le_self_pow₀ hgt.le (by omega)
  refine ⟨n0 / g, b0 / g, ?_, (Nat.coprime_div_gcd_div_gcd hg0).symm, hgt, by linarith⟩
  have : n0 % 2 = (n0 / g % 2) * (g % 2) % 2 := by
    conv_lhs => rw [hn0]
    exact Nat.mul_mod _ _ _
  rcases Nat.mod_two_eq_zero_or_one (n0 / g) with h | h
  · rw [h] at this; omega
  · exact h

/-! ### ZR-6: ganzzahlige Parameter -/

/-- ZR-6 (Parameter): Zu allen K, N gibt es n ungerade, gcd(b, n) = 1, n ≥ N,
4b < n ≤ 6b − 3, mit M = 3^(5n+4b) < D = 2^(8n+6b) und K·(D − M) < D, d. h. 0 < 1 − ρ < 1/K. -/
theorem zr6_params (K N : ℕ) :
    ∃ n b, n % 2 = 1 ∧ Nat.Coprime b n ∧ N ≤ n ∧ 4 * b < n ∧ n + 3 ≤ 6 * b ∧
      3 ^ (5 * n + 4 * b) < 2 ^ (8 * n + 6 * b) ∧
      K * (2 ^ (8 * n + 6 * b) - 3 ^ (5 * n + 4 * b)) < 2 ^ (8 * n + 6 * b) := by
  obtain ⟨L, hL⟩ : ∃ L, L = K + 100 + 2 ^ (14 * N) := ⟨_, rfl⟩
  have hLP : 2 ^ (14 * N) ≤ L := by rw [hL]; generalize 2 ^ (14 * N) = P; omega
  have hLK : K ≤ L := by rw [hL]; generalize 2 ^ (14 * N) = P; omega
  have hL1 : 100 ≤ L := by rw [hL]; generalize 2 ^ (14 * N) = P; omega
  obtain ⟨n, b, hodd, hcop, h1, h2⟩ := zR_exists_coprime L (by omega)
  have hL100 : (100 : ℚ) ≤ L := by exact_mod_cast hL1
  have h2' : zR n b ≤ 101 / 100 := by
    have : 1 / (L : ℚ) ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hL100
    linarith
  obtain ⟨hw1, hw2⟩ := zR_window h1 h2'
  have hMD := (zR_one_lt_iff n b).mp h1
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ (8 * n + 6 * b) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 3 ^ (5 * n + 4 * b) := ⟨_, rfl⟩
  rw [← hD, ← hM] at hMD
  have hkey : L * (D - M) < M := by
    have hq : (D : ℚ) / M < 1 + 1 / L := by
      rw [zR_eq] at h2
      rw [hD, hM]
      push_cast
      exact h2
    have hM0 : (0 : ℚ) < M := by rw [hM]; positivity
    have hL0 : (0 : ℚ) < L := by linarith
    rw [div_lt_iff₀ hM0] at hq
    have hq2 : (L : ℚ) * D < L * M + M := by
      have : (L : ℚ) * ((1 + 1 / L) * M) = L * M + M := by field_simp
      nlinarith
    have hn : L * D < L * M + M := by exact_mod_cast hq2
    have hs : L * (D - M) = L * D - L * M := Nat.mul_sub L D M
    have hmono : L * M ≤ L * D := Nat.mul_le_mul_left L hMD.le
    omega
  have hbn := zR_b_lt h1
  refine ⟨n, b, hodd, hcop, ?_, hw1, hw2, by rw [← hD, ← hM]; exact hMD, ?_⟩
  · have hDL : L < D := by
      have h0 : L ≤ L * (D - M) := Nat.le_mul_of_pos_right L (by omega)
      omega
    have hD14 : D < 2 ^ (14 * n) := by
      rw [hD]
      exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    have h14 : 2 ^ (14 * N) < 2 ^ (14 * n) := lt_of_le_of_lt hLP (lt_trans hDL hD14)
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h14
    omega
  · rw [← hD, ← hM]
    have : K * (D - M) ≤ L * (D - M) := Nat.mul_le_mul_right _ hLK
    omega

/-- „α irrational“ in ganzzahliger Form: R(n, b) = 1 ist für n ≥ 1 unmöglich. -/
theorem zr6_ne (n b : ℕ) (hn : 1 ≤ n) : 2 ^ (8 * n + 6 * b) ≠ 3 ^ (5 * n + 4 * b) := by
  intro h
  have h2 : 2 ^ (8 * n + 6 * b) % 2 = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
  have h3 : 3 ^ (5 * n + 4 * b) % 2 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  omega

/-- ZR-6: Zu allen K, N gibt es ein zulässiges Normalformwort mit d = n − 2m = 3,
n ≥ N, gcd(b, n) = 1, 4b < n ≤ 6b − 3 (also 2b V-Blöcke und 4b ≥ 2N/3 Wechsel),
fast kritischer Steigung 0 < 1 − ρ < 1/K (ρ = 3^q/2^p) und ohne UUU/VVV, von dem keine
Rotation ein H-Zyklus ist — ohne EllisonBound. -/
theorem zr6_exists (K N : ℕ) :
    ∃ n b, n % 2 = 1 ∧ Nat.Coprime b n ∧ N ≤ n ∧ 4 * b < n ∧ n + 3 ≤ 6 * b ∧
      b + 1 ≤ (n - 3) / 2 ∧ n ≤ (n - 3) / 2 + 3 * b ∧ n - 2 * ((n - 3) / 2) = 3 ∧
      pExp (nfWord n b ((n - 3) / 2)) = 8 * n + 6 * b ∧
      qExp (nfWord n b ((n - 3) / 2)) = 5 * n + 4 * b ∧
      3 ^ (5 * n + 4 * b) < 2 ^ (8 * n + 6 * b) ∧
      K * (2 ^ (8 * n + 6 * b) - 3 ^ (5 * n + 4 * b)) < 2 ^ (8 * n + 6 * b) ∧
      (nfBits n b ((n - 3) / 2)).count true = 2 * b ∧
      NoRun3 (nfBits n b ((n - 3) / 2)) ∧
      ∀ r s, ¬ Trace ((nfWord n b ((n - 3) / 2)).rotate r) s s := by
  obtain ⟨n, b, hodd, hcop, hN, hw1, hw2, hMD, hK⟩ := zr6_params K N
  have hb : 0 < b := by omega
  have hm1 : b + 1 ≤ (n - 3) / 2 := by omega
  have hm2 : 2 * ((n - 3) / 2) < n := by omega
  have hm3 : n ≤ (n - 3) / 2 + 3 * b := by omega
  obtain ⟨t0, -, ht0⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop (by omega)
  have P := params_of_inv hb hw1 hm1 hm2 ht0
  refine ⟨n, b, hodd, hcop, hN, hw1, hw2, hm1, hm3, by omega, by rw [P.p_word]; omega,
    by rw [P.q_word]; omega, hMD, hK, P.count_all, P.noRun3_iff.mpr hm3, fun r s => ?_⟩
  exact nf_no_cycle n b _ hb hw1 hm1 hm2 hcop (Or.inr (by omega)) r s

end Collatz414
