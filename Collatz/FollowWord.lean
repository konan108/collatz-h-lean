module

public import Collatz.ZRExclusion

set_option linter.style.header false

/-!
# Gemeinsames Folgewort als Abstandszertifikat; markierte P/Q-Familie

* AP1 `eq_of_common_follow`: Haben zwei ganzzahlige Spuren dasselbe Folgewort F, so sind
  ihre Startwerte modulo 2^p(F) kongruent (`trace_dvd`); bei Nat.dist x y < 2^p(F) gleich.
  Ohne Lückenhypothese, ohne geschlossene Spur.
* AP2 `height_bound` (unter `QuarterGap 9`): an jeder Blockgrenze x eines geschlossenen
  Umlaufs eines U/V-Blockworts mit n Blöcken gilt x^4 ≤ n^4 · 2^(p + 4⌈n/8⌉). Bausteine
  `slope8` (ρ^8 ≤ 2^n aus ρ(U) < 1, ρ(V)^8 < 2) und `num_bound`
  (2048·N ≤ 651·n·2^(p + ⌈n/8⌉), additive Konstanten 51/256 und 651/2048).
* AP3 `fq_b_ge`: für w(a, b, h) folgt aus Δ > 0, dass b ≥ 2a + 7 (über 3^53 > 2^84,
  3^342 > 2^542). Ohne Hypothese.
* Q-Fixpunktzertifikat `fq_Q_fix`: Q = UVU hat keinen ganzzahligen Fixpunkt
  (Q(x) = (3^17 x + 94339587)/2^27, Fixpunkt strikt zwischen 18 und 19). Ohne Hypothese.
* AP4/AP5 `fq_no_cycle_quarter`, `fq_no_cycle_ellison`: für
  w(a, b, h) = P^20 · T^h · P^(a−20) · Q^20 · T^12 · Q^(b−20) (P = VUV, Q = UVU, T = VU),
  a, b ≥ 20, h ∈ {8, 9, 10}, ist keine Rotation ein H-Zyklus. Vergleichsstelle: x unmittelbar
  nach T^12 und y = Q(x), gemeinsames Folgewort F = Q^(b−21).

`QuarterGap 9` bzw. `EllisonBound` bleibt sichtbare Satzhypothese. Keine Annahmen über ggT,
Primitivität, Drift oder Lage des Minimums. Lokal vorab gebaut.
-/

@[expose] public section

namespace Collatz414

/-! ### AP1: Gemeinsames Folgewort als Abstandszertifikat -/

/-- AP1: Zwei ganzzahlige Spuren mit demselben Folgewort F haben modulo 2^p(F)
kongruente Startwerte (`trace_dvd`); ist ihr Abstand kleiner, so sind sie gleich.
Ohne Lückenhypothese, ohne geschlossene Spur. -/
theorem eq_of_common_follow {F : List Bool} {x y u v : ℕ} (hx : Trace F x u) (hy : Trace F y v)
    (hlt : Nat.dist x y < 2 ^ pExp F) : x = y := by
  obtain ⟨k, hk⟩ := trace_dvd hx hy
  have hP : (0 : ℤ) < 2 ^ pExp F := by positivity
  have hd : ((Nat.dist x y : ℕ) : ℤ) < 2 ^ pExp F := by exact_mod_cast hlt
  unfold Nat.dist at hd
  rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
  · exfalso
    have h1 : (2 : ℤ) ^ pExp F * k ≤ -2 ^ pExp F := by nlinarith
    have hyx : x ≤ y := by
      have : (x : ℤ) ≤ y := by linarith
      exact_mod_cast this
    rw [Nat.sub_eq_zero_of_le hyx, Nat.zero_add, Nat.cast_sub hyx] at hd
    linarith
  · subst hk0
    have : (x : ℤ) = y := by linarith
    exact_mod_cast this
  · exfalso
    have h1 : (2 : ℤ) ^ pExp F ≤ 2 ^ pExp F * k := by nlinarith
    have hyx : y ≤ x := by
      have : (y : ℤ) ≤ x := by linarith
      exact_mod_cast this
    rw [Nat.sub_eq_zero_of_le hyx, Nat.add_zero, Nat.cast_sub hyx] at hd
    linarith

/-! ### AP2: Höhenschranke an jeder Blockgrenze -/

theorem ex_wpow (L : List Bool) (k : ℕ) : ex (wpow L k) = wpow (ex L) k := by
  induction k with
  | zero => rw [wpow_zero, wpow_zero]; rfl
  | succ k ih => rw [wpow_succ, ex_append, ih, wpow_succ]

theorem length_wpow (L : List Bool) (k : ℕ) : (wpow L k).length = k * L.length := by
  induction k with
  | zero => simp [wpow_zero]
  | succ k ih =>
    rw [wpow_succ, List.length_append, ih]
    ring

/-- Steigungsschranke für Blockwörter: ρ(w)^8 ≤ 2^n (aus ρ(U) < 1 und ρ(V)^8 < 2). -/
theorem slope8 (l : List Bool) : (3 ^ qExp (ex l)) ^ 8 ≤ 2 ^ (8 * pExp (ex l) + l.length) := by
  rw [pExp_ex, qExp_ex]
  have hv : l.count true ≤ l.length := List.count_le_length
  calc (3 ^ (5 * l.length + 2 * l.count true)) ^ 8
        = (3 ^ 40) ^ (l.length - l.count true) * (3 ^ 56) ^ l.count true := by
          rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
          congr 1
          omega
    _ ≤ (2 ^ 65) ^ (l.length - l.count true) * (2 ^ 89) ^ l.count true :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) _) (Nat.pow_le_pow_left (by norm_num) _)
    _ = 2 ^ (8 * (8 * l.length + 3 * l.count true) + l.length) := by
          rw [← pow_mul, ← pow_mul, ← pow_add]
          congr 1
          omega

theorem slope_le (l : List Bool) :
    3 ^ qExp (ex l) ≤ 2 ^ (pExp (ex l) + (l.length + 7) / 8) := by
  have h2 : 2 ^ (8 * pExp (ex l) + l.length) ≤ (2 ^ (pExp (ex l) + (l.length + 7) / 8)) ^ 8 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  exact (Nat.pow_le_pow_iff_left (by norm_num : 8 ≠ 0)).mp (le_trans (slope8 l) h2)

/-- Zählerschranke: 2048·N(w) ≤ 651·n·2^(p + ⌈n/8⌉) für jedes Blockwort mit n Blöcken. -/
theorem num_bound (l : List Bool) :
    2048 * Nw (ex l) ≤ 651 * l.length * 2 ^ (pExp (ex l) + (l.length + 7) / 8) := by
  induction l with
  | nil => simp [ex, Nw]
  | cons c l ih =>
    have hs := slope_le l
    have hblk : 2048 * Nw (if c then Vh else Uh) ≤ 651 * 2 ^ pExp (if c then Vh else Uh) := by
      cases c <;> decide
    change 2048 * Nw ((if c then Vh else Uh) ++ ex l) ≤
      651 * (l.length + 1) * 2 ^ (pExp ((if c then Vh else Uh) ++ ex l) + (l.length + 1 + 7) / 8)
    rw [numerator_append, pExp_append]
    generalize Nw (if c then Vh else Uh) = Nc at hblk ⊢
    generalize pExp (if c then Vh else Uh) = Pc at hblk ⊢
    have hE : (l.length + 7) / 8 ≤ (l.length + 1 + 7) / 8 := by omega
    calc 2048 * (3 ^ qExp (ex l) * Nc + 2 ^ Pc * Nw (ex l))
          = 3 ^ qExp (ex l) * (2048 * Nc) + 2 ^ Pc * (2048 * Nw (ex l)) := by ring
      _ ≤ 2 ^ (pExp (ex l) + (l.length + 7) / 8) * (651 * 2 ^ Pc) +
            2 ^ Pc * (651 * l.length * 2 ^ (pExp (ex l) + (l.length + 7) / 8)) :=
          Nat.add_le_add (Nat.mul_le_mul hs hblk) (Nat.mul_le_mul_left _ ih)
      _ = 651 * (l.length + 1) * 2 ^ (Pc + pExp (ex l) + (l.length + 7) / 8) := by ring
      _ ≤ 651 * (l.length + 1) * 2 ^ (Pc + pExp (ex l) + (l.length + 1 + 7) / 8) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- AP2: Unter `QuarterGap 9` gilt an jeder Blockgrenze x eines geschlossenen Umlaufs
x^4 ≤ n^4 · 2^(p + 4⌈n/8⌉) (n Blöcke, p Zweierexponent). -/
theorem height_bound (hQ : QuarterGap 9) {l : List Bool} (hl : l ≠ [])
    (hp : 9 ≤ pExp (ex l)) {x : ℕ} (h : Trace (ex l) x x) :
    x ^ 4 ≤ l.length ^ 4 * 2 ^ (pExp (ex l) + 4 * ((l.length + 7) / 8)) := by
  have hB : false ∈ ex l := by
    cases l with
    | nil => exact absurd rfl hl
    | cons c l => cases c <;> simp [ex, Uh, Vh]
  have hgap := (closed_gap_pos h hB).1
  have hq := hQ _ _ hp hgap
  have heq := closed_trace_equation h
  have heqN : x * (2 ^ pExp (ex l) - 3 ^ qExp (ex l)) = Nw (ex l) := by
    have : ((x * (2 ^ pExp (ex l) - 3 ^ qExp (ex l)) : ℕ) : ℤ) = Nw (ex l) := by
      rw [Nat.cast_mul, Nat.cast_sub hgap.le]
      push_cast
      exact heq
    exact_mod_cast this
  have hN := num_bound l
  generalize pExp (ex l) = p at hp hgap hq heqN hN ⊢
  generalize 2 ^ p - 3 ^ qExp (ex l) = D at hq heqN
  generalize Nw (ex l) = N at heqN hN
  generalize (l.length + 7) / 8 = E at hN ⊢
  have hN' : N ≤ l.length * 2 ^ (p + E) := by nlinarith
  have h1 : x ^ 4 * 2 ^ (3 * p) ≤ (l.length * 2 ^ (p + E)) ^ 4 := by
    calc x ^ 4 * 2 ^ (3 * p) = x ^ 4 * 8 ^ p := by rw [pow_mul]; norm_num
      _ ≤ x ^ 4 * D ^ 4 := Nat.mul_le_mul_left _ hq
      _ = N ^ 4 := by rw [← heqN, mul_pow]
      _ ≤ (l.length * 2 ^ (p + E)) ^ 4 := Nat.pow_le_pow_left hN' 4
  have h2 : (l.length * 2 ^ (p + E)) ^ 4 =
      l.length ^ 4 * 2 ^ (p + 4 * E) * 2 ^ (3 * p) := by
    rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add]
    congr 2
    ring
  rw [h2] at h1
  exact Nat.le_of_mul_le_mul_right h1 (by positivity)

/-! ### Die markierte P/Q-Familie -/

/-- P = VUV, Q = UVU, T = VU als Blockfolgen (true = V). -/
def fqP : List Bool := [true, false, true]
def fqQ : List Bool := [false, true, false]
def fqT : List Bool := [true, false]

/-- Blockfolge von w(a, b, h) = P^20 · T^h · P^(a−20) · Q^20 · T^12 · Q^(b−20). -/
def fqBits (a b h : ℕ) : List Bool :=
  wpow fqP 20 ++ wpow fqT h ++ wpow fqP (a - 20) ++ wpow fqQ 20 ++ wpow fqT 12 ++
    wpow fqQ (b - 20)

/-- Das H-Wort w(a, b, h). -/
def fqWord (a b h : ℕ) : List Bool := ex (fqBits a b h)

/-- Präfix bis einschließlich T^12. -/
def fqX (a h : ℕ) : List Bool :=
  wpow fqP 20 ++ wpow fqT h ++ wpow fqP (a - 20) ++ wpow fqQ 20 ++ wpow fqT 12

theorem fqBits_eq (a b h : ℕ) : fqBits a b h = fqX a h ++ wpow fqQ (b - 20) := rfl

theorem fqX_len (a h : ℕ) : (fqX a h).length = 3 * (a - 20) + 2 * h + 144 := by
  simp only [fqX, List.length_append, length_wpow]
  have h1 : fqP.length = 3 := rfl
  have h2 : fqQ.length = 3 := rfl
  have h3 : fqT.length = 2 := rfl
  rw [h1, h2, h3]
  omega

theorem fqX_count (a h : ℕ) : (fqX a h).count true = 2 * (a - 20) + h + 72 := by
  simp only [fqX, List.count_append, wpow_count]
  have h1 : fqP.count true = 2 := rfl
  have h2 : fqQ.count true = 1 := rfl
  have h3 : fqT.count true = 1 := rfl
  rw [h1, h2, h3]
  omega

/-- Q hat keinen ganzzahligen Fixpunkt: Q(x) = (3^17 x + 94339587)/2^27 und
18·(2^27 − 3^17) < 94339587 < 19·(2^27 − 3^17). Ohne Hypothese. -/
theorem fq_Q_fix (x : ℕ) : ¬ Trace (ex fqQ) x x := by
  intro h
  have e := trace_affine _ h
  have hp : pExp (ex fqQ) = 27 := by decide
  have hq : qExp (ex fqQ) = 17 := by decide
  have hN : Nw (ex fqQ) = 94339587 := by decide
  rw [hp, hq, hN] at e
  norm_num at e
  omega

set_option exponentiation.threshold 600 in
/-- AP3: Aus Δ > 0 folgt b ≥ 2a + 7 (über 3^53 > 2^84, 3^342 > 2^542, 3^17 < 2^27,
3^12 > 2^19). Ohne Hypothese. -/
theorem fq_b_ge {a b H : ℕ} (hH : 20 ≤ H)
    (hgap : 3 ^ (19 * a + 17 * b + 12 * H) < 2 ^ (30 * a + 27 * b + 19 * H)) :
    2 * a + 7 ≤ b := by
  by_contra hlt
  rw [not_le] at hlt
  set c := 2 * a + 6 - b with hc
  have e2 : 2 ^ (30 * a + 27 * b + 19 * H) * 2 ^ (27 * c) =
      (2 ^ 84) ^ a * 2 ^ 542 * (2 ^ 19) ^ (H - 20) := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  have e3 : 3 ^ (19 * a + 17 * b + 12 * H) * 3 ^ (17 * c) =
      (3 ^ 53) ^ a * 3 ^ 342 * (3 ^ 12) ^ (H - 20) := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  have i1 : (2 ^ 84) ^ a * 2 ^ 542 * (2 ^ 19) ^ (H - 20) <
      (3 ^ 53) ^ a * 3 ^ 342 * (3 ^ 12) ^ (H - 20) := by
    apply Nat.mul_lt_mul_of_lt_of_le
    · exact Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left (by norm_num) a) (by norm_num)
        (by positivity)
    · exact Nat.pow_le_pow_left (by norm_num) _
    · positivity
  have i2 : 3 ^ (17 * c) ≤ 2 ^ (27 * c) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) c
  have : 2 ^ (30 * a + 27 * b + 19 * H) * 2 ^ (27 * c) <
      3 ^ (19 * a + 17 * b + 12 * H) * 2 ^ (27 * c) := by
    rw [e2]
    calc _ < (3 ^ 53) ^ a * 3 ^ 342 * (3 ^ 12) ^ (H - 20) := i1
      _ = 3 ^ (19 * a + 17 * b + 12 * H) * 3 ^ (17 * c) := e3.symm
      _ ≤ 3 ^ (19 * a + 17 * b + 12 * H) * 2 ^ (27 * c) := Nat.mul_le_mul_left _ i2
  have := Nat.lt_of_mul_lt_mul_right this
  omega

theorem six_le_pow {b : ℕ} (hb : 5 ≤ b) : 6 * b ≤ 2 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih =>
    rw [pow_succ]
    have : 32 ≤ 2 ^ b := by
      calc 32 = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
    omega

theorem fq_len_count (a b h : ℕ) :
    (wpow fqQ (b - 20) ++ fqX a h).length = 3 * (b - 20) + 3 * (a - 20) + 2 * h + 144 ∧
    (wpow fqQ (b - 20) ++ fqX a h).count true = (b - 20) + 2 * (a - 20) + h + 72 := by
  rw [List.length_append, List.count_append, length_wpow, wpow_count, fqX_len, fqX_count]
  have h1 : fqQ.length = 3 := rfl
  have h2 : fqQ.count true = 1 := rfl
  rw [h1, h2]
  omega

/-- AP4/AP5: Unter `QuarterGap 9` ist für a, b ≥ 20 und h ∈ {8, 9, 10} keine Rotation von
w(a, b, h) ein H-Zyklus. Vergleichsstelle: x unmittelbar nach T^12 und y = Q(x); beide
haben das Folgewort F = Q^(b−21), also x ≡ y (mod 2^(27(b−21))), und die Höhenschranke
gibt x, y < 2^(27(b−21)); also x = y = Q(x), aber Q hat keinen ganzzahligen Fixpunkt. -/
theorem fq_no_cycle_quarter (hQ : QuarterGap 9) (a b h r s : ℕ) (ha : 20 ≤ a) (hb : 20 ≤ b)
    (hh : h = 8 ∨ h = 9 ∨ h = 10) : ¬ Trace ((fqWord a b h).rotate r) s s := by
  intro htr
  rw [List.rotate_eq_drop_append_take_mod] at htr
  obtain ⟨s0, hs0⟩ := trace_rotate htr
  rw [List.take_append_drop] at hs0
  -- Exponenten des ganzen Worts
  obtain ⟨hl1, hc1⟩ := fq_len_count a b h
  have hperm : fqBits a b h = fqX a h ++ wpow fqQ (b - 20) := fqBits_eq a b h
  have hlenW : (fqBits a b h).length = 3 * (b - 20) + 3 * (a - 20) + 2 * h + 144 := by
    rw [hperm, List.length_append]; rw [List.length_append] at hl1; omega
  have hcntW : (fqBits a b h).count true = (b - 20) + 2 * (a - 20) + h + 72 := by
    rw [hperm, List.count_append]; rw [List.count_append] at hc1; omega
  have hp : pExp (fqWord a b h) = 30 * a + 27 * b + 19 * (h + 12) := by
    unfold fqWord; rw [pExp_ex, hlenW, hcntW]; omega
  have hq : qExp (fqWord a b h) = 19 * a + 17 * b + 12 * (h + 12) := by
    unfold fqWord; rw [qExp_ex, hlenW, hcntW]; omega
  have hB : false ∈ fqWord a b h := by
    have e : wpow fqP 20 = fqP ++ wpow fqP 19 := wpow_succ fqP 19
    unfold fqWord fqBits
    rw [e]
    simp only [List.append_assoc, ex_append, List.mem_append]
    left
    decide
  have hgap := (closed_gap_pos hs0 hB).1
  rw [hp, hq] at hgap
  have hb2 := fq_b_ge (H := h + 12) (by omega) hgap
  -- Drehen an den Eingang der letzten Q-Strecke
  have hk : b - 20 = (b - 21) + 1 := by omega
  rw [fqWord, hperm, ex_append] at hs0
  obtain ⟨x, hx⟩ := trace_rotate hs0
  have e1 : ex (wpow fqQ (b - 20)) = ex (wpow fqQ (b - 21)) ++ ex fqQ := by
    rw [hk, wpow_succ', ex_append]
  have e2 : ex (wpow fqQ (b - 20)) = ex fqQ ++ ex (wpow fqQ (b - 21)) := by
    rw [hk, wpow_succ, ex_append]
  have hx1 : Trace (ex (wpow fqQ (b - 21)) ++ (ex fqQ ++ ex (fqX a h))) x x := by
    rw [← List.append_assoc, ← e1]; exact hx
  obtain ⟨z1, hF1, -⟩ := trace_append.mp hx1
  have hx2 : Trace (ex fqQ ++ (ex (wpow fqQ (b - 21)) ++ ex (fqX a h))) x x := by
    rw [← List.append_assoc, ← e2]; exact hx
  obtain ⟨y, hQy, hy⟩ := trace_append.mp hx2
  obtain ⟨z2, hF2, -⟩ := trace_append.mp hy
  have hyc : Trace ((ex (wpow fqQ (b - 21)) ++ ex (fqX a h)) ++ ex fqQ) y y :=
    trace_append.mpr ⟨x, hy, hQy⟩
  -- Blockfolgen der beiden Umläufe
  have hxl : Trace (ex (wpow fqQ (b - 20) ++ fqX a h)) x x := by rw [ex_append]; exact hx
  have hyl : Trace (ex (wpow fqQ (b - 21) ++ fqX a h ++ fqQ)) y y := by
    rw [ex_append, ex_append]; exact hyc
  have hl2 : (wpow fqQ (b - 21) ++ fqX a h ++ fqQ).length =
      3 * (b - 20) + 3 * (a - 20) + 2 * h + 144 := by
    rw [List.length_append, List.length_append, length_wpow, fqX_len]
    have : fqQ.length = 3 := rfl
    rw [this]; omega
  have hc2 : (wpow fqQ (b - 21) ++ fqX a h ++ fqQ).count true =
      (b - 20) + 2 * (a - 20) + h + 72 := by
    rw [List.count_append, List.count_append, wpow_count, fqX_count]
    have : fqQ.count true = 1 := rfl
    rw [this]; omega
  have hpF : pExp (ex (wpow fqQ (b - 21))) = 27 * (b - 21) := by
    rw [pExp_ex, length_wpow, wpow_count]
    have h1 : fqQ.length = 3 := rfl
    have h2 : fqQ.count true = 1 := rfl
    rw [h1, h2]; ring
  -- Höhenschranken
  set n := 3 * (b - 20) + 3 * (a - 20) + 2 * h + 144 with hn
  set K := 27 * (b - 21) with hK
  have hn6 : n ≤ 2 ^ b := le_trans (by omega) (six_le_pow (by omega : 5 ≤ b))
  have hn4 : n ^ 4 ≤ 2 ^ (4 * b) := by
    rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hn6 4
  have hexp : 4 * b + (8 * n + 3 * ((b - 20) + 2 * (a - 20) + h + 72)) + 4 * ((n + 7) / 8) <
      4 * K := by omega
  have key : ∀ (l : List Bool) (z : ℕ), l.length = n →
      l.count true = (b - 20) + 2 * (a - 20) + h + 72 → l ≠ [] → Trace (ex l) z z →
      z < 2 ^ K := by
    intro l z hlen hcnt hne hz
    have hp9 : 9 ≤ pExp (ex l) := by rw [pExp_ex, hlen, hcnt]; omega
    have hb := height_bound hQ hne hp9 hz
    rw [pExp_ex, hlen, hcnt] at hb
    have h4 : z ^ 4 < (2 ^ K) ^ 4 := by
      calc z ^ 4 ≤ n ^ 4 * 2 ^ (8 * n + 3 * ((b - 20) + 2 * (a - 20) + h + 72) +
            4 * ((n + 7) / 8)) := hb
        _ ≤ 2 ^ (4 * b) * 2 ^ (8 * n + 3 * ((b - 20) + 2 * (a - 20) + h + 72) +
            4 * ((n + 7) / 8)) := Nat.mul_le_mul_right _ hn4
        _ = 2 ^ (4 * b + (8 * n + 3 * ((b - 20) + 2 * (a - 20) + h + 72)) +
            4 * ((n + 7) / 8)) := by rw [← pow_add, ← Nat.add_assoc]
        _ < 2 ^ (4 * K) := Nat.pow_lt_pow_right (by norm_num) hexp
        _ = (2 ^ K) ^ 4 := by rw [← pow_mul, mul_comm]
    exact (Nat.pow_lt_pow_iff_left (by norm_num : 4 ≠ 0)).mp h4
  have hxK := key _ x (by rw [hl1]) hc1 (by intro h0; rw [h0] at hl1; simp at hl1) hxl
  have hyK := key _ y (by rw [hl2]) hc2 (by intro h0; rw [h0] at hl2; simp at hl2) hyl
  have hdist : Nat.dist x y < 2 ^ pExp (ex (wpow fqQ (b - 21))) := by
    rw [hpF]
    unfold Nat.dist
    omega
  have hxy := eq_of_common_follow hF1 hF2 hdist
  rw [← hxy] at hQy
  exact fq_Q_fix x hQy

/-- Korollar unter EllisonBound. -/
theorem fq_no_cycle_ellison (hE : EllisonBound) (a b h r s : ℕ) (ha : 20 ≤ a) (hb : 20 ≤ b)
    (hh : h = 8 ∨ h = 9 ∨ h = 10) : ¬ Trace ((fqWord a b h).rotate r) s s :=
  fq_no_cycle_quarter (ellison_quarter hE) a b h r s ha hb hh

end Collatz414
