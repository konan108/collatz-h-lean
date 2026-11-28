module

public import Collatz.CycleEquation
public import Collatz.OrbitMinima
public import Collatz.MinimaResidue

set_option linter.style.header false

/-!
# Jeder positive H-Zyklus hat mindestens 568 Schritte (ohne Rhin)

Kurzzertifikat (Vorschlag ChatGPT, V3-Nachtrag 26.11.2026):
1. `escape_cert` (decide +kernel, in Blöcken): jede Bahn mit Start s ∈ [1, 2^14] wird
   undefiniert oder fällt binnen 10 Schritten unter s. Also ist ein Zyklusminimum s > 2^14.
2. `trace_prod_bound` (Produktform der Minimumschranke):
   2^p·y·(9s)^b ≤ 3^q·x·(9s+1)^b, falls alle Zustände ≥ s sind.
   Für einen Zyklus: 4^a·8^b·(9s)^b ≤ 3^a·9^b·(9s+1)^b.
3. Farey-Nachbarn (a, b) = (52, 127) und (113, 276) mit 276·52 − 113·127 = 1:
   * rechts: 3^52·9^127·(9s+1)^127 < 4^52·8^127·(9s)^127 für s > 2^14 ⇒ 127a < 52b;
   * links:  4^113·8^276 < 3^113·9^276 (d. h. 2^1054 < 3^665) mit Δ > 0 ⇒ 113b < 276a.
   Daraus a ≥ 165, b ≥ 403, also Länge a + b ≥ 568.
-/

@[expose] public section

namespace Collatz414

/-! ### 1. Endliche Abstiegsprüfung bis 2^14 -/

/-- `escapes s x f`: Von x aus wird die Bahn binnen f Schritten undefiniert oder < s. -/
def escapes (s : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | x, f + 1 =>
    match H x with
    | none => true
    | some y => decide (y < s) || escapes s y f

theorem escapes_sound (s : ℕ) : ∀ (f : ℕ) (x : ℕ → ℕ) (i : ℕ),
    (∀ n, H (x n) = some (x (n + 1))) → (∀ n, s ≤ x n) → escapes s (x i) f = true → False := by
  intro f
  induction f with
  | zero =>
    intro x i _ _ h
    simp [escapes] at h
  | succ f ih =>
    intro x i hx hmin h
    simp only [escapes] at h
    rw [hx i] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · have := hmin (i + 1)
      omega
    · exact ih x (i + 1) hx hmin h

-- 16384 Starts, je höchstens 10 Schritte (tatsächlich höchstens 6), vom Kern geprüft.
-- In Blöcke zu 1024 Starts geteilt, weil decide +kernel sonst an die Rekursionsgrenze stößt.
private theorem escBlock0 : ∀ t < 1024, 1 ≤ t → escapes t t 10 = true := by
  decide +kernel

private theorem escBlock1 : ∀ t < 1024, escapes (t + 1024) (t + 1024) 10 = true := by
  decide +kernel

private theorem escBlock2 : ∀ t < 1024, escapes (t + 2048) (t + 2048) 10 = true := by
  decide +kernel

private theorem escBlock3 : ∀ t < 1024, escapes (t + 3072) (t + 3072) 10 = true := by
  decide +kernel

private theorem escBlock4 : ∀ t < 1024, escapes (t + 4096) (t + 4096) 10 = true := by
  decide +kernel

private theorem escBlock5 : ∀ t < 1024, escapes (t + 5120) (t + 5120) 10 = true := by
  decide +kernel

private theorem escBlock6 : ∀ t < 1024, escapes (t + 6144) (t + 6144) 10 = true := by
  decide +kernel

private theorem escBlock7 : ∀ t < 1024, escapes (t + 7168) (t + 7168) 10 = true := by
  decide +kernel

private theorem escBlock8 : ∀ t < 1024, escapes (t + 8192) (t + 8192) 10 = true := by
  decide +kernel

private theorem escBlock9 : ∀ t < 1024, escapes (t + 9216) (t + 9216) 10 = true := by
  decide +kernel

private theorem escBlock10 : ∀ t < 1024, escapes (t + 10240) (t + 10240) 10 = true := by
  decide +kernel

private theorem escBlock11 : ∀ t < 1024, escapes (t + 11264) (t + 11264) 10 = true := by
  decide +kernel

private theorem escBlock12 : ∀ t < 1024, escapes (t + 12288) (t + 12288) 10 = true := by
  decide +kernel

private theorem escBlock13 : ∀ t < 1024, escapes (t + 13312) (t + 13312) 10 = true := by
  decide +kernel

private theorem escBlock14 : ∀ t < 1024, escapes (t + 14336) (t + 14336) 10 = true := by
  decide +kernel

private theorem escBlock15 : ∀ t < 1024, escapes (t + 15360) (t + 15360) 10 = true := by
  decide +kernel

private theorem escLast : escapes 16384 16384 10 = true := by
  decide +kernel

theorem escape_cert : ∀ s < 16385, 1 ≤ s → escapes s s 10 = true := by
  intro s hs h1
  have shift : ∀ c : ℕ, (∀ t < 1024, escapes (t + c) (t + c) 10 = true) →
      c ≤ s → s < c + 1024 → escapes s s 10 = true := by
    intro c hc hcs hsc
    have h := hc (s - c) (by omega)
    rwa [Nat.sub_add_cancel hcs] at h
  by_cases h0 : s < 1024
  · exact escBlock0 s h0 h1
  by_cases h1 : s < 2048
  · exact shift 1024 escBlock1 (by omega) (by omega)
  by_cases h2 : s < 3072
  · exact shift 2048 escBlock2 (by omega) (by omega)
  by_cases h3 : s < 4096
  · exact shift 3072 escBlock3 (by omega) (by omega)
  by_cases h4 : s < 5120
  · exact shift 4096 escBlock4 (by omega) (by omega)
  by_cases h5 : s < 6144
  · exact shift 5120 escBlock5 (by omega) (by omega)
  by_cases h6 : s < 7168
  · exact shift 6144 escBlock6 (by omega) (by omega)
  by_cases h7 : s < 8192
  · exact shift 7168 escBlock7 (by omega) (by omega)
  by_cases h8 : s < 9216
  · exact shift 8192 escBlock8 (by omega) (by omega)
  by_cases h9 : s < 10240
  · exact shift 9216 escBlock9 (by omega) (by omega)
  by_cases h10 : s < 11264
  · exact shift 10240 escBlock10 (by omega) (by omega)
  by_cases h11 : s < 12288
  · exact shift 11264 escBlock11 (by omega) (by omega)
  by_cases h12 : s < 13312
  · exact shift 12288 escBlock12 (by omega) (by omega)
  by_cases h13 : s < 14336
  · exact shift 13312 escBlock13 (by omega) (by omega)
  by_cases h14 : s < 15360
  · exact shift 14336 escBlock14 (by omega) (by omega)
  by_cases h15 : s < 16384
  · exact shift 15360 escBlock15 (by omega) (by omega)
  have e : s = 16384 := by omega
  rw [e]
  exact escLast

/-! ### 2. Produktform der Minimumschranke -/

theorem trace_prod_bound (s : ℕ) (w : List Bool) : ∀ {x y : ℕ}, Trace w x y →
    (∀ (w₁ w₂ : List Bool) (z : ℕ), w₁ ++ w₂ = w → Trace w₁ x z → s ≤ z) →
    2 ^ pExp w * y * (9 * s) ^ w.count false ≤ 3 ^ qExp w * x * (9 * s + 1) ^ w.count false := by
  induction w with
  | nil =>
    intro x y h _
    simp only [Trace] at h
    subst h
    simp [pExp, qExp]
  | cons c w ih =>
    intro x z h hs
    obtain ⟨u, hst, hw⟩ := h
    have hs' : ∀ (w₁ w₂ : List Bool) (t : ℕ), w₁ ++ w₂ = w → Trace w₁ u t → s ≤ t :=
      fun w₁ w₂ t heq ht => hs (c :: w₁) w₂ t (by rw [List.cons_append, heq]) ⟨u, hst, ht⟩
    have IH := ih hw hs'
    have hsx : s ≤ x := hs [] (c :: w) x (by simp) (by simp [Trace])
    cases c with
    | true =>
      simp only [step, A] at hst
      have hc : (true :: w).count false = w.count false := by simp
      rw [hc]
      simp only [pExp, qExp]
      calc 2 ^ (2 + pExp w) * z * (9 * s) ^ w.count false
          = 4 * (2 ^ pExp w * z * (9 * s) ^ w.count false) := by ring
        _ ≤ 4 * (3 ^ qExp w * u * (9 * s + 1) ^ w.count false) := Nat.mul_le_mul_left _ IH
        _ = 3 ^ qExp w * (4 * u) * (9 * s + 1) ^ w.count false := by ring
        _ = 3 ^ qExp w * (3 * x) * (9 * s + 1) ^ w.count false := by rw [hst]
        _ = 3 ^ (1 + qExp w) * x * (9 * s + 1) ^ w.count false := by ring
    | false =>
      simp only [step, B] at hst
      have hu8 : 8 * u = 9 * x + 1 := by omega
      have hc : (false :: w).count false = w.count false + 1 := by simp
      rw [hc]
      simp only [pExp, qExp]
      have hkey : 9 * s * (9 * x + 1) ≤ 9 * x * (9 * s + 1) := by nlinarith [hsx]
      calc 2 ^ (3 + pExp w) * z * (9 * s) ^ (w.count false + 1)
          = (8 * (9 * s)) * (2 ^ pExp w * z * (9 * s) ^ w.count false) := by ring
        _ ≤ (8 * (9 * s)) * (3 ^ qExp w * u * (9 * s + 1) ^ w.count false) :=
            Nat.mul_le_mul_left _ IH
        _ = 3 ^ qExp w * (9 * s + 1) ^ w.count false * (9 * s * (8 * u)) := by ring
        _ = 3 ^ qExp w * (9 * s + 1) ^ w.count false * (9 * s * (9 * x + 1)) := by rw [hu8]
        _ ≤ 3 ^ qExp w * (9 * s + 1) ^ w.count false * (9 * x * (9 * s + 1)) :=
            Nat.mul_le_mul_left _ hkey
        _ = 3 ^ (2 + qExp w) * x * (9 * s + 1) ^ (w.count false + 1) := by ring

theorem closed_prod_bound {w : List Bool} {s : ℕ} (hs : 0 < s) (h : Trace w s s)
    (hmin : ∀ (w₁ w₂ : List Bool) (z : ℕ), w₁ ++ w₂ = w → Trace w₁ s z → s ≤ z) :
    4 ^ w.count true * 8 ^ w.count false * (9 * s) ^ w.count false
      ≤ 3 ^ w.count true * 9 ^ w.count false * (9 * s + 1) ^ w.count false := by
  have h1 := trace_prod_bound s w h hmin
  rw [pExp_count, qExp_count, pow2_split, pow3_split] at h1
  have h2 : (4 ^ w.count true * 8 ^ w.count false * (9 * s) ^ w.count false) * s
      ≤ (3 ^ w.count true * 9 ^ w.count false * (9 * s + 1) ^ w.count false) * s := by
    calc (4 ^ w.count true * 8 ^ w.count false * (9 * s) ^ w.count false) * s
        = 4 ^ w.count true * 8 ^ w.count false * s * (9 * s) ^ w.count false := by ring
      _ ≤ 3 ^ w.count true * 9 ^ w.count false * s * (9 * s + 1) ^ w.count false := h1
      _ = (3 ^ w.count true * 9 ^ w.count false * (9 * s + 1) ^ w.count false) * s := by ring
  exact Nat.le_of_mul_le_mul_right h2 hs

/-! ### 3. Farey-Zertifikate -/

private theorem powLtN {x y n : ℕ} (h : x < y) (hn : 0 < n) : x ^ n < y ^ n := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hle : x ^ t ≤ y ^ t := Nat.pow_le_pow_left h.le t
  have hpos : 0 < y ^ t := pow_pos (by omega) t
  rw [pow_succ, pow_succ]
  nlinarith [hle, h, hpos, Nat.zero_le x]

/-- m ≤ n ⇒ u^m·v^n ≤ u^n·v^m, falls v ≤ u. -/
private theorem ratio_mono {u v m n : ℕ} (huv : v ≤ u) (h : m ≤ n) :
    u ^ m * v ^ n ≤ u ^ n * v ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have hd : v ^ d ≤ u ^ d := Nat.pow_le_pow_left huv d
  calc u ^ m * v ^ (m + d) = (u ^ m * v ^ m) * v ^ d := by ring
    _ ≤ (u ^ m * v ^ m) * u ^ d := Nat.mul_le_mul_left _ hd
    _ = u ^ (m + d) * v ^ m := by ring

theorem pow_prod2 (x y m n b : ℕ) : (x ^ m * y ^ n) ^ b = x ^ (m * b) * y ^ (n * b) := by
  rw [mul_pow, ← pow_mul, ← pow_mul]

theorem pow_prod3 (x y z m n k b : ℕ) :
    (x ^ m * y ^ n * z ^ k) ^ b = x ^ (m * b) * y ^ (n * b) * z ^ (k * b) := by
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]

/-- Rechter Nachbar, gültig für alle s > 2^14. -/
theorem right_cert {s : ℕ} (hs : 16384 < s) :
    3 ^ 52 * 9 ^ 127 * (9 * s + 1) ^ 127 < 4 ^ 52 * 8 ^ 127 * (9 * s) ^ 127 := by
  have base : 3 ^ 52 * 9 ^ 127 * (9 * 16384 + 1) ^ 127 < 4 ^ 52 * 8 ^ 127 * (9 * 16384) ^ 127 := by
    norm_num
  have hm : (9 * s + 1) * (9 * 16384) ≤ (9 * 16384 + 1) * (9 * s) := by omega
  have hm127 : (9 * s + 1) ^ 127 * (9 * 16384) ^ 127 ≤ (9 * 16384 + 1) ^ 127 * (9 * s) ^ 127 := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left hm 127
  have hpos : 0 < (9 * s) ^ 127 := by positivity
  have h3 : (3 ^ 52 * 9 ^ 127 * (9 * s + 1) ^ 127) * (9 * 16384) ^ 127
      < (4 ^ 52 * 8 ^ 127 * (9 * s) ^ 127) * (9 * 16384) ^ 127 := by
    calc (3 ^ 52 * 9 ^ 127 * (9 * s + 1) ^ 127) * (9 * 16384) ^ 127
        = (3 ^ 52 * 9 ^ 127) * ((9 * s + 1) ^ 127 * (9 * 16384) ^ 127) := by ring
      _ ≤ (3 ^ 52 * 9 ^ 127) * ((9 * 16384 + 1) ^ 127 * (9 * s) ^ 127) :=
          Nat.mul_le_mul_left _ hm127
      _ = (3 ^ 52 * 9 ^ 127 * (9 * 16384 + 1) ^ 127) * (9 * s) ^ 127 := by ring
      _ < (4 ^ 52 * 8 ^ 127 * (9 * 16384) ^ 127) * (9 * s) ^ 127 :=
          Nat.mul_lt_mul_of_pos_right base hpos
      _ = (4 ^ 52 * 8 ^ 127 * (9 * s) ^ 127) * (9 * 16384) ^ 127 := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

/-- Rechte Seite: Produktschranke + rechtes Zertifikat ⇒ 127a < 52b. -/
theorem right_window {a b s : ℕ} (hs : 16384 < s) (hb : 0 < b)
    (hP : 4 ^ a * 8 ^ b * (9 * s) ^ b ≤ 3 ^ a * 9 ^ b * (9 * s + 1) ^ b) : 127 * a < 52 * b := by
  by_contra hc
  rw [not_lt] at hc
  -- H1: Produktschranke hoch 127
  have H1 : 4 ^ (127 * a) * (8 ^ (127 * b) * (9 * s) ^ (127 * b))
      ≤ 3 ^ (127 * a) * (9 ^ (127 * b) * (9 * s + 1) ^ (127 * b)) := by
    have := Nat.pow_le_pow_left hP 127
    calc 4 ^ (127 * a) * (8 ^ (127 * b) * (9 * s) ^ (127 * b))
        = (4 ^ a * 8 ^ b * (9 * s) ^ b) ^ 127 := by ring
      _ ≤ (3 ^ a * 9 ^ b * (9 * s + 1) ^ b) ^ 127 := this
      _ = 3 ^ (127 * a) * (9 ^ (127 * b) * (9 * s + 1) ^ (127 * b)) := by ring
  -- H2: Zertifikat hoch b
  have H2 : 3 ^ (52 * b) * (9 ^ (127 * b) * (9 * s + 1) ^ (127 * b))
      < 4 ^ (52 * b) * (8 ^ (127 * b) * (9 * s) ^ (127 * b)) := by
    have h := powLtN (right_cert hs) hb
    rw [pow_prod3, pow_prod3] at h
    rw [← mul_assoc, ← mul_assoc]
    exact h
  -- H3: Verhältnis 4^m·3^n ≤ 4^n·3^m für m = 52b ≤ n = 127a
  have H3 := ratio_mono (u := 4) (v := 3) (by norm_num) hc
  set E := 8 ^ (127 * b) * (9 * s) ^ (127 * b)
  set F := 9 ^ (127 * b) * (9 * s + 1) ^ (127 * b)
  have hE : 0 < E := by positivity
  have k1 := Nat.mul_le_mul_left (3 ^ (52 * b)) H1
  have k2 := Nat.mul_lt_mul_of_pos_left H2 (show 0 < 3 ^ (127 * a) by positivity)
  have k3 := Nat.mul_le_mul_right E H3
  have : 3 ^ (52 * b) * (4 ^ (127 * a) * E) < 3 ^ (52 * b) * (4 ^ (127 * a) * E) := by
    calc 3 ^ (52 * b) * (4 ^ (127 * a) * E)
        ≤ 3 ^ (52 * b) * (3 ^ (127 * a) * F) := k1
      _ = 3 ^ (127 * a) * (3 ^ (52 * b) * F) := by ring
      _ < 3 ^ (127 * a) * (4 ^ (52 * b) * E) := k2
      _ = 4 ^ (52 * b) * 3 ^ (127 * a) * E := by ring
      _ ≤ 4 ^ (127 * a) * 3 ^ (52 * b) * E := k3
      _ = 3 ^ (52 * b) * (4 ^ (127 * a) * E) := by ring
  exact lt_irrefl _ this

set_option exponentiation.threshold 1000 in
/-- Linke Seite: Δ > 0 + linkes Zertifikat (2^1054 < 3^665) ⇒ 113b < 276a. -/
theorem left_window {a b : ℕ} (hΔ : 3 ^ a * 9 ^ b < 4 ^ a * 8 ^ b) : 113 * b < 276 * a := by
  by_contra hc
  rw [not_lt] at hc
  have cert : 4 ^ 113 * 8 ^ 276 < 3 ^ 113 * 9 ^ 276 := by norm_num
  -- H1: Δ > 0 hoch 113
  have H1 : 3 ^ (113 * a) * 9 ^ (113 * b) < 4 ^ (113 * a) * 8 ^ (113 * b) := by
    have := powLtN hΔ (by norm_num : 0 < 113)
    calc 3 ^ (113 * a) * 9 ^ (113 * b) = (3 ^ a * 9 ^ b) ^ 113 := by ring
      _ < (4 ^ a * 8 ^ b) ^ 113 := this
      _ = 4 ^ (113 * a) * 8 ^ (113 * b) := by ring
  -- H2: Zertifikat hoch a (nicht strikt genügt)
  have H2 : 4 ^ (113 * a) * 8 ^ (276 * a) ≤ 3 ^ (113 * a) * 9 ^ (276 * a) := by
    have h := Nat.pow_le_pow_left cert.le a
    rw [pow_prod2, pow_prod2] at h
    exact h
  -- H3: 9^m·8^n ≤ 9^n·8^m für m = 276a ≤ n = 113b
  have H3 := ratio_mono (u := 9) (v := 8) (by norm_num) hc
  set Y := 4 ^ (113 * a)
  set Z := 3 ^ (113 * a)
  have k1 := Nat.mul_le_mul_right (8 ^ (113 * b)) H2
  have k2 := Nat.mul_le_mul_left Z H3
  have k3 := Nat.mul_lt_mul_of_pos_right H1 (show 0 < 8 ^ (276 * a) by positivity)
  have : Y * 8 ^ (276 * a) * 8 ^ (113 * b) < Y * 8 ^ (276 * a) * 8 ^ (113 * b) := by
    calc Y * 8 ^ (276 * a) * 8 ^ (113 * b)
        ≤ Z * 9 ^ (276 * a) * 8 ^ (113 * b) := k1
      _ = Z * (9 ^ (276 * a) * 8 ^ (113 * b)) := by ring
      _ ≤ Z * (9 ^ (113 * b) * 8 ^ (276 * a)) := k2
      _ = Z * 9 ^ (113 * b) * 8 ^ (276 * a) := by ring
      _ < Y * 8 ^ (113 * b) * 8 ^ (276 * a) := k3
      _ = Y * 8 ^ (276 * a) * 8 ^ (113 * b) := by ring
  exact lt_irrefl _ this

/-! ### 4. Hauptsatz -/

theorem count_true_add_false (w : List Bool) : w.count true + w.count false = w.length := by
  induction w with
  | nil => rfl
  | cons c w ih => cases c <;> simp <;> omega

/-- Jeder positive H-Zyklus hat mindestens 568 Schritte: Ist x eine H-Bahn mit
Minimum x 0 ≥ 1 und Periode n > 0, dann gilt n ≥ 568. Ohne Rhin. -/
theorem cycle_length_ge_568 (x : ℕ → ℕ) (hx : ∀ n, H (x n) = some (x (n + 1)))
    (hmin : ∀ k, x 0 ≤ x k) (hpos : 1 ≤ x 0) (n : ℕ) (hn : 0 < n) (hper : x n = x 0) :
    568 ≤ n := by
  -- 1. Minimum > 2^14
  have hs : 16384 < x 0 := by
    by_contra hc
    rw [not_lt] at hc
    exact escapes_sound (x 0) 10 x 0 hx hmin (escape_cert (x 0) (by omega) hpos)
  -- 2. Zykluswort
  set w := fwdWord x 0 n with hw
  have htr : Trace w (x 0) (x 0) := by
    have h := fwd_trace x hx n 0
    rw [zero_add, hper] at h
    exact h
  have hmin' : ∀ (w₁ w₂ : List Bool) (z : ℕ), w₁ ++ w₂ = w → Trace w₁ (x 0) z → x 0 ≤ z := by
    intro w₁ w₂ z heq ht
    rw [fwd_prefix_state x hx w₁ w₂ 0 n z heq ht]
    exact hmin _
  have hB : false ∈ w := by
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    have hk := (min_first_step hpos (step_kind (hx 0)) (hmin 1)).1
    have e : fwdWord x 0 (n' + 1) = kind (x 0) :: fwdWord x (0 + 1) n' := rfl
    rw [hw, e, hk]
    simp
  -- 3. Fenster
  have hprod := closed_prod_bound (by omega) htr hmin'
  have hgap := (closed_gap_pos htr hB).1
  rw [pExp_count, qExp_count, pow2_split, pow3_split] at hgap
  have hb : 0 < w.count false := List.count_pos_iff.mpr hB
  have hR := right_window hs hb hprod
  have hL := left_window hgap
  have hlen : w.count true + w.count false = n := by
    rw [count_true_add_false, hw, fwd_length]
  omega

end Collatz414
