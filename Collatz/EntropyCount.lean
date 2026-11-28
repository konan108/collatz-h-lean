module

public import Collatz.MinBound
public import Collatz.Kraft

set_option linter.style.header false

/-!
# Zählschranken über Stopppräfixe (Forschungsfrage B, Resultate R1 und B-03)

Für X ≥ 1 und N mit 8X < 2^(N+1) (also N ≈ log₂ X + 3):

1. `survivor_count` (B-03, rationale Fassung): Höchstens (4/3)^N Zahlen s ≤ X besitzen ein
   H-Wort v mit X < 2^p(v) ≤ 8X.  Exponent log₂(4/3) ≈ 0,415 (statt δ ≈ 0,4057).
   Gewichte 9/16 und 27/64, also wt v = (3/4)^p(v).

2. `entropy_count` (R1, rationale Fassung): Höchstens 8·(5/4)^N Zahlen s ∈ (X/2, X] besitzen
   ein solches Wort, entlang dessen die Bahn nie unter s fällt.
   Exponent log₂(5/4) ≈ 0,3219 (statt δ_M ≈ 0,3209).
   Gekippte Gewichte 27/100 = (4/5)²(3/4)³ und 729/1000 = (4/5)³(9/8)³, Summe 999/1000;
   Kippparameter u = 3 ganzzahlig, daher keine reellen Exponenten.

Beweis: Stopppräfixe sind präfixfrei (`prefix_eq_of_stop`, via `trace_dvd`), Kraft-Ungleichung
(`kraft`), Untergrenze für jedes Gewicht. Für (2) liefert `trace_min_bound` die Drift
2^p ≤ 2·3^q (`trace_drift`), also wt v ≥ (4/5)^p / 8.
-/

@[expose] public section

namespace Collatz414

theorem four_mul_le_eight_pow (b : ℕ) : 4 * b ≤ 8 ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h1 : 0 < 8 ^ b := by positivity
    rw [pow_succ]
    omega

/-- Zwei Zahlen ≤ X, deren Wörter präfixvergleichbar sind und deren erster 2-adischer
Modul X übersteigt, sind gleich. -/
theorem prefix_eq_of_stop {X s t : ℕ} {v w : List Bool} {y z : ℕ}
    (hsX : s ≤ X) (htX : t ≤ X) (hX : X < 2 ^ pExp v)
    (hs : Trace v s y) (ht : Trace w t z) (hp : v <+: w) : s = t := by
  obtain ⟨r, hr⟩ := hp
  rw [← hr] at ht
  obtain ⟨z', ht', -⟩ := trace_append.mp ht
  have hd := trace_dvd hs ht'
  have hXz : (X : ℤ) < 2 ^ pExp v := by exact_mod_cast hX
  have hs0 : (0:ℤ) ≤ s := by positivity
  have ht0 : (0:ℤ) ≤ t := by positivity
  have hsXz : (s:ℤ) ≤ X := by exact_mod_cast hsX
  have htXz : (t:ℤ) ≤ X := by exact_mod_cast htX
  have habs : |(s:ℤ) - t| < 2 ^ pExp v := by
    rw [abs_lt]
    constructor <;> linarith
  have h0 := Int.eq_zero_of_abs_lt_dvd hd habs
  omega

/-- Driftungleichung: Fällt die Bahn entlang v nie unter s und ist die B-Zahl klein,
dann gilt 2^p ≤ 2·3^q, d. h. (4/3)^a·(8/9)^b ≤ 2. -/
theorem trace_drift (v : List Bool) {s y : ℕ} (hs : 1 ≤ s) (h : Trace v s y)
    (hmin : ∀ (w₁ w₂ : List Bool) (z : ℕ), w₁ ++ w₂ = v → Trace w₁ s z → s ≤ z)
    (hb : 2 * v.count false ≤ 9 * s + 1) : 2 ^ pExp v ≤ 2 * 3 ^ qExp v := by
  have hm := trace_min_bound s v h hmin
  have hsy : s ≤ y := hmin v [] y (by simp) h
  have hy : (0:ℤ) < y := by exact_mod_cast (show 0 < y by omega)
  have hsz : (s:ℤ) ≤ y := by exact_mod_cast hsy
  have hbz : (2:ℤ) * v.count false ≤ 9 * s + 1 := by exact_mod_cast hb
  have hP : (0:ℤ) < 2 ^ pExp v := by positivity
  have hQ : (0:ℤ) < 3 ^ qExp v := by positivity
  have hs0 : (0:ℤ) ≤ s := by positivity
  have hQs : ((9:ℤ) * s + 1) * 3 ^ qExp v * s ≤ ((9:ℤ) * s + 1) * 3 ^ qExp v * y :=
    mul_le_mul_of_nonneg_left hsz (by positivity)
  have h1 : (2:ℤ) ^ pExp v * (9 * s + 1 - v.count false) * y
      ≤ (9 * s + 1) * 3 ^ qExp v * y := by
    nlinarith [hm, hQs]
  have h2 : (2:ℤ) ^ pExp v * (9 * s + 1 - v.count false) ≤ (9 * s + 1) * 3 ^ qExp v :=
    le_of_mul_le_mul_right h1 hy
  have hPb : (2:ℤ) ^ pExp v * (2 * v.count false) ≤ 2 ^ pExp v * (9 * s + 1) :=
    mul_le_mul_of_nonneg_left hbz hP.le
  have h3 : (2:ℤ) ^ pExp v * (9 * s + 1) ≤ (2 * 3 ^ qExp v) * (9 * s + 1) := by
    nlinarith [h2, hPb]
  have h9 : (0:ℤ) < 9 * s + 1 := by positivity
  have h4 : (2:ℤ) ^ pExp v ≤ 2 * 3 ^ qExp v := le_of_mul_le_mul_right h3 h9
  exact_mod_cast h4

/-! ### Gewichte -/

theorem wt_survive (v : List Bool) : wt (9/16) (27/64) v = (3/4 : ℚ) ^ pExp v := by
  induction v with
  | nil => simp [wt, pExp]
  | cons c v ih =>
    cases c
    · simp only [wt, pExp, ih, pow_add]
      ring
    · simp only [wt, pExp, ih, pow_add]
      ring

theorem wt_tilt (v : List Bool) :
    wt (27/100) (729/1000) v * ((2:ℚ) ^ pExp v) ^ 3
      = (4/5 : ℚ) ^ pExp v * ((3:ℚ) ^ qExp v) ^ 3 := by
  induction v with
  | nil => simp [wt, pExp, qExp]
  | cons c v ih =>
    cases c
    · simp only [wt, pExp, qExp, pow_add]
      linear_combination (46656/125 : ℚ) * ih
    · simp only [wt, pExp, qExp, pow_add]
      linear_combination (432/25 : ℚ) * ih

/-! ### Gemeinsamer Schluss: Kraft + Untergrenze ⇒ Kardinalität -/

theorem card_le_of_kraft {S : Finset ℕ} {wA wB c : ℚ} {f : ℕ → List Bool}
    (hK : ∑ s ∈ S, wt wA wB (f s) ≤ 1) (hc : 0 < c)
    (hlow : ∀ s ∈ S, c ≤ wt wA wB (f s)) : (S.card : ℚ) ≤ 1 / c := by
  have h := Finset.card_nsmul_le_sum S (fun s => wt wA wB (f s)) c hlow
  rw [nsmul_eq_mul] at h
  rw [le_div_iff₀ hc]
  linarith

/-- Stellenverbrauch ≤ N aus 2^p ≤ 8X < 2^(N+1). -/
theorem pExp_le_of_bound {X N : ℕ} {v : List Bool} (hN : 8 * X < 2 ^ (N + 1))
    (h8 : 2 ^ pExp v ≤ 8 * X) : pExp v ≤ N := by
  by_contra hc
  have h : 2 ^ (N + 1) ≤ 2 ^ pExp v := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-! ### B-03: Vorwärts-Überlebende -/

theorem survivor_count (X N : ℕ) (hN : 8 * X < 2 ^ (N + 1)) (S : Finset ℕ)
    (hS : ∀ s ∈ S, s ≤ X ∧ ∃ (v : List Bool) (y : ℕ), Trace v s y ∧
      X < 2 ^ pExp v ∧ 2 ^ pExp v ≤ 8 * X) :
    (S.card : ℚ) ≤ (4/3) ^ N := by
  have hS' : ∀ s, ∃ (v : List Bool) (y : ℕ), s ∈ S →
      (Trace v s y ∧ X < 2 ^ pExp v ∧ 2 ^ pExp v ≤ 8 * X) := by
    intro s
    by_cases hs : s ∈ S
    · obtain ⟨-, v, y, h⟩ := hS s hs
      exact ⟨v, y, fun _ => h⟩
    · exact ⟨[], 0, fun h => absurd h hs⟩
  choose f g hfg using hS'
  have hpN : ∀ s ∈ S, pExp (f s) ≤ N := fun s hs => pExp_le_of_bound hN (hfg s hs).2.2
  have hlen : ∀ s ∈ S, (f s).length ≤ N := by
    intro s hs
    have h1 := pExp_ge (f s)
    have h2 := hpN s hs
    omega
  have hpf : ∀ s ∈ S, ∀ t ∈ S, f s <+: f t → s = t := by
    intro s hs t ht hp
    exact prefix_eq_of_stop (hS s hs).1 (hS t ht).1 (hfg s hs).2.1 (hfg s hs).1 (hfg t ht).1 hp
  have hK := kraft (wA := 9/16) (wB := 27/64) (by norm_num) (by norm_num) (by norm_num)
    N S f hlen hpf
  have hlow : ∀ s ∈ S, (3/4 : ℚ) ^ N ≤ wt (9/16) (27/64) (f s) := by
    intro s hs
    rw [wt_survive]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hpN s hs)
  have h := card_le_of_kraft hK (by positivity) hlow
  have e : (1:ℚ) / (3/4) ^ N = (4/3) ^ N := by
    rw [one_div, ← inv_pow]
    norm_num
  rw [e] at h
  exact h

/-! ### R1: Vorwärts-Bahnminima (Entropie-Stopppräfix-Lemma) -/

theorem entropy_count (X N : ℕ) (hN : 8 * X < 2 ^ (N + 1)) (S : Finset ℕ)
    (hS : ∀ s ∈ S, s ≤ X ∧ X < 2 * s ∧ ∃ (v : List Bool) (y : ℕ), Trace v s y ∧
      X < 2 ^ pExp v ∧ 2 ^ pExp v ≤ 8 * X ∧
      ∀ (w₁ w₂ : List Bool) (z : ℕ), w₁ ++ w₂ = v → Trace w₁ s z → s ≤ z) :
    (S.card : ℚ) ≤ 8 * (5/4) ^ N := by
  have hS' : ∀ s, ∃ (v : List Bool) (y : ℕ), s ∈ S → (Trace v s y ∧
      X < 2 ^ pExp v ∧ 2 ^ pExp v ≤ 8 * X ∧
      ∀ (w₁ w₂ : List Bool) (z : ℕ), w₁ ++ w₂ = v → Trace w₁ s z → s ≤ z) := by
    intro s
    by_cases hs : s ∈ S
    · obtain ⟨-, -, v, y, h⟩ := hS s hs
      exact ⟨v, y, fun _ => h⟩
    · exact ⟨[], 0, fun h => absurd h hs⟩
  choose f g hfg using hS'
  have hpN : ∀ s ∈ S, pExp (f s) ≤ N := fun s hs => pExp_le_of_bound hN (hfg s hs).2.2.1
  have hlen : ∀ s ∈ S, (f s).length ≤ N := by
    intro s hs
    have h1 := pExp_ge (f s)
    have h2 := hpN s hs
    omega
  have hpf : ∀ s ∈ S, ∀ t ∈ S, f s <+: f t → s = t := by
    intro s hs t ht hp
    exact prefix_eq_of_stop (hS s hs).1 (hS t ht).1 (hfg s hs).2.1 (hfg s hs).1 (hfg t ht).1 hp
  have hK := kraft (wA := 27/100) (wB := 729/1000) (by norm_num) (by norm_num) (by norm_num)
    N S f hlen hpf
  have hlow : ∀ s ∈ S, (4/5 : ℚ) ^ N / 8 ≤ wt (27/100) (729/1000) (f s) := by
    intro s hs
    have h2s := (hS s hs).2.1
    obtain ⟨htr, -, h8, hmin⟩ := hfg s hs
    -- die B-Zahl ist klein: 4b ≤ 8^b ≤ 2^p ≤ 8X < 16s
    have hsplit : 2 ^ pExp (f s) = 4 ^ (f s).count true * 8 ^ (f s).count false := by
      rw [pExp_count, pow2_split]
    have h8le : 8 ^ (f s).count false ≤ 2 ^ pExp (f s) := by
      rw [hsplit]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    have h4 := four_mul_le_eight_pow ((f s).count false)
    have hb : 2 * (f s).count false ≤ 9 * s + 1 := by omega
    have hd := trace_drift (f s) (by omega) htr hmin hb
    have hdq : (2:ℚ) ^ pExp (f s) ≤ 2 * 3 ^ qExp (f s) := by exact_mod_cast hd
    have hc : ((2:ℚ) ^ pExp (f s)) ^ 3 ≤ (2 * (3:ℚ) ^ qExp (f s)) ^ 3 := by gcongr
    have he := wt_tilt (f s)
    have hQ : (0:ℚ) < ((3:ℚ) ^ qExp (f s)) ^ 3 := by positivity
    have hw0 : 0 ≤ wt (27/100) (729/1000) (f s) := wt_nonneg (by norm_num) (by norm_num) _
    have hwc := mul_le_mul_of_nonneg_left hc hw0
    have h1 : (4/5 : ℚ) ^ pExp (f s) * ((3:ℚ) ^ qExp (f s)) ^ 3
        ≤ 8 * wt (27/100) (729/1000) (f s) * ((3:ℚ) ^ qExp (f s)) ^ 3 := by
      rw [← he]
      nlinarith [hwc]
    have hmain : (4/5 : ℚ) ^ pExp (f s) ≤ 8 * wt (27/100) (729/1000) (f s) :=
      le_of_mul_le_mul_right h1 hQ
    have hmono : (4/5 : ℚ) ^ N ≤ (4/5) ^ pExp (f s) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (hpN s hs)
    linarith
  have h := card_le_of_kraft hK (by positivity) hlow
  have e : (1:ℚ) / ((4/5) ^ N / 8) = 8 * (5/4) ^ N := by
    rw [one_div, inv_div, div_eq_mul_inv, ← inv_pow]
    norm_num
  rw [e] at h
  exact h

end Collatz414
