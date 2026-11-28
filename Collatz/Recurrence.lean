module

public import Collatz.CycleEquation

set_option linter.style.header false

/-!
# Abstandssatz für gleiche beidseitige Umgebungen und frühe Wiederkehr

* `two_sided_dvd` (E1): Stehen vor zwei ganzzahligen Bahnwerten s, t dasselbe Wort U und
  danach dasselbe Wort V, dann teilt 3^q(U)·2^p(V) die Differenz t − s.
* `two_sided_gap`: Für s ≠ t folgt |t − s| ≥ 3^q(U)·2^p(V), für |U| = |V| = r also ≥ 12^r.
* `trace_growth78`: Jeder legale H-Schritt erfüllt 7·x' ≤ 8·x; entlang eines Worts W
  gilt 7^|W|·y ≤ 8^|W|·x.
* `no_early_repeat` (E2): Ist s ≤ 2^r (r ≥ 1), führt ein Wort W der Länge ≤ 12r von s zu
  einem größeren Wert t, und haben s und t dieselbe beidseitige Umgebung (U, V) mit
  |U| = |V| = r, dann ist das unmöglich. Am Zyklusminimum s heißt das: Das Fenster vom
  Radius r wiederholt sich innerhalb von 12r Schritten nicht.

Alle Aussagen betreffen ganzzahlige legale H-Traces. Keine Hypothese, kein native_decide.
-/

@[expose] public section

namespace Collatz414

/-- Gleiches Wort davor: 3^q(U) teilt die Differenz der Endwerte. -/
theorem trace_dvd_end {w : List Bool} {x y x' y' : ℕ}
    (hx : Trace w x x') (hy : Trace w y y') :
    (3:ℤ) ^ (qExp w) ∣ ((x' : ℤ) - y') := by
  have h := trace_diff w hx hy
  have hcop : IsCoprime ((3:ℤ) ^ (qExp w)) ((2:ℤ) ^ (pExp w)) :=
    IsCoprime.pow ⟨1, -1, by norm_num⟩
  have hd : (3:ℤ) ^ (qExp w) ∣ (2:ℤ) ^ (pExp w) * ((x' : ℤ) - y') :=
    ⟨(x : ℤ) - y, h⟩
  exact hcop.dvd_of_dvd_mul_left hd

/-- E1: gleiche beidseitige Umgebung ⇒ 3^q(U)·2^p(V) teilt t − s. -/
theorem two_sided_dvd {U V : List Bool} {y y' s t z z' : ℕ}
    (hU1 : Trace U y s) (hU2 : Trace U y' t) (hV1 : Trace V s z) (hV2 : Trace V t z') :
    (3:ℤ) ^ (qExp U) * 2 ^ (pExp V) ∣ ((t : ℤ) - s) := by
  have h3 := trace_dvd_end hU2 hU1
  have h2 := trace_dvd hV2 hV1
  have hcop : IsCoprime ((3:ℤ) ^ (qExp U)) ((2:ℤ) ^ (pExp V)) :=
    IsCoprime.pow ⟨1, -1, by norm_num⟩
  exact hcop.mul_dvd h3 h2

theorem qExp_ge (w : List Bool) : w.length ≤ qExp w := by
  induction w with
  | nil => simp [qExp]
  | cons s w ih =>
    cases s <;> simp [qExp] <;> omega

/-- Abstandsfassung: s < t mit gleicher Umgebung ⇒ t − s ≥ 3^|U|·4^|V|. -/
theorem two_sided_gap {U V : List Bool} {y y' s t z z' : ℕ}
    (hU1 : Trace U y s) (hU2 : Trace U y' t) (hV1 : Trace V s z) (hV2 : Trace V t z')
    (hst : s < t) : 3 ^ U.length * 4 ^ V.length ≤ t - s := by
  have hd := two_sided_dvd hU1 hU2 hV1 hV2
  have hpos : (0:ℤ) < (t : ℤ) - s := by
    have : (s : ℤ) < t := by exact_mod_cast hst
    linarith
  have hle := Int.le_of_dvd hpos hd
  have h3 : (3:ℕ) ^ U.length ≤ 3 ^ qExp U := Nat.pow_le_pow_right (by norm_num) (qExp_ge U)
  have h4 : (4:ℕ) ^ V.length ≤ 2 ^ pExp V := by
    calc (4:ℕ) ^ V.length = 2 ^ (2 * V.length) := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ pExp V := Nat.pow_le_pow_right (by norm_num) (pExp_ge V)
  have hN : 3 ^ qExp U * 2 ^ pExp V ≤ t - s := by
    have hz : (((3 ^ qExp U * 2 ^ pExp V : ℕ) : ℤ)) ≤ (((t - s : ℕ) : ℤ)) := by
      push_cast [Nat.cast_sub hst.le]
      exact hle
    exact_mod_cast hz
  calc 3 ^ U.length * 4 ^ V.length ≤ 3 ^ qExp U * 2 ^ pExp V := Nat.mul_le_mul h3 h4
    _ ≤ t - s := hN

/-- Jeder legale Schritt wächst höchstens um den Faktor 8/7; entlang W: 7^|W|·y ≤ 8^|W|·x. -/
theorem trace_growth78 (w : List Bool) : ∀ {x y : ℕ}, Trace w x y →
    7 ^ w.length * y ≤ 8 ^ w.length * x := by
  induction w with
  | nil =>
    intro x y h
    simp only [Trace] at h
    subst h
    simp
  | cons c w ih =>
    intro x z h
    obtain ⟨u, hs, hw⟩ := h
    have ihz := ih hw
    have hstep : 7 * u ≤ 8 * x := by
      cases c with
      | true =>
        simp only [step, A] at hs
        omega
      | false =>
        simp only [step, B] at hs
        omega
    rw [List.length_cons]
    calc 7 ^ (w.length + 1) * z = 7 * (7 ^ w.length * z) := by ring
      _ ≤ 7 * (8 ^ w.length * u) := Nat.mul_le_mul_left 7 ihz
      _ = 8 ^ w.length * (7 * u) := by ring
      _ ≤ 8 ^ w.length * (8 * x) := Nat.mul_le_mul_left _ hstep
      _ = 8 ^ (w.length + 1) * x := by ring

/-- E2: keine frühe Wiederkehr des Fensters an einem kleinen Wert s ≤ 2^r. -/
theorem no_early_repeat {U V W : List Bool} {r y y' s t z z' : ℕ}
    (hr : 1 ≤ r) (hUr : U.length = r) (hVr : V.length = r) (hs : s ≤ 2 ^ r)
    (hU1 : Trace U y s) (hU2 : Trace U y' t) (hV1 : Trace V s z) (hV2 : Trace V t z')
    (hW : Trace W s t) (hWlen : W.length ≤ 12 * r) (hst : s < t) : False := by
  -- Abstand: 12^r ≤ t − s
  have hgap := two_sided_gap hU1 hU2 hV1 hV2 hst
  rw [hUr, hVr] at hgap
  have e12 : (3:ℕ) ^ r * 4 ^ r = 12 ^ r := by rw [← mul_pow]; norm_num
  rw [e12] at hgap
  -- Wachstum: 7^(12r)·t ≤ 8^(12r)·s
  have hg := trace_growth78 W hW
  have hg' : 7 ^ (12 * r) * t ≤ 8 ^ (12 * r) * s := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hWlen
    have h78 : (7:ℕ) ^ k ≤ 8 ^ k := Nat.pow_le_pow_left (by norm_num) k
    calc 7 ^ (12 * r) * t = 7 ^ k * (7 ^ W.length * t) := by rw [hk, pow_add]; ring
      _ ≤ 8 ^ k * (8 ^ W.length * s) := Nat.mul_le_mul h78 hg
      _ = 8 ^ (12 * r) * s := by rw [hk, pow_add]; ring
  -- 8^12 < 6·7^12
  have hk : 8 ^ (12 * r) < 6 ^ r * 7 ^ (12 * r) := by
    have hb : (8:ℕ) ^ 12 < 6 * 7 ^ 12 := by norm_num
    have := Nat.pow_lt_pow_left hb (show r ≠ 0 by omega)
    calc 8 ^ (12 * r) = (8 ^ 12) ^ r := pow_mul 8 12 r
      _ < (6 * 7 ^ 12) ^ r := this
      _ = 6 ^ r * 7 ^ (12 * r) := by rw [mul_pow, ← pow_mul]
  -- Zusammen: 12^r + s < 6^r·s
  have hmain : 7 ^ (12 * r) * (12 ^ r + s) < 7 ^ (12 * r) * (6 ^ r * s) := by
    rcases Nat.eq_zero_or_pos s with h0 | hpos
    · subst h0
      have ht : t = 0 := by simpa using hg'
      omega
    · calc 7 ^ (12 * r) * (12 ^ r + s) ≤ 7 ^ (12 * r) * t :=
            Nat.mul_le_mul_left _ (by omega)
        _ ≤ 8 ^ (12 * r) * s := hg'
        _ < 6 ^ r * 7 ^ (12 * r) * s := Nat.mul_lt_mul_of_pos_right hk hpos
        _ = 7 ^ (12 * r) * (6 ^ r * s) := by ring
  have h1 : 12 ^ r + s < 6 ^ r * s := lt_of_mul_lt_mul_left hmain (Nat.zero_le _)
  -- 12^r = 6^r·2^r ≥ 6^r·s
  have e : (12:ℕ) ^ r = 6 ^ r * 2 ^ r := by rw [← mul_pow]; norm_num
  have h2 : 6 ^ r * s ≤ 12 ^ r := by
    rw [e]
    exact Nat.mul_le_mul_left _ hs
  omega

/-! ### Die Wortfamilie w(u,v) = B⁴A (B³A)^u (B²A)^v: Häufigkeiten -/

/-- Block B^k A. -/
def blkB (k : ℕ) : List Bool := List.replicate k false ++ [true]

/-- w(u,v) = B⁴A (B³A)^u (B²A)^v. -/
def wfam (u v : ℕ) : List Bool :=
  blkB 4 ++ (List.replicate u (blkB 3)).flatten ++ (List.replicate v (blkB 2)).flatten

theorem blkB_true (k : ℕ) : (blkB k).count true = 1 := by simp [blkB, List.count_replicate]

theorem blkB_false (k : ℕ) : (blkB k).count false = k := by simp [blkB]

theorem flat_true (n k : ℕ) : ((List.replicate n (blkB k)).flatten).count true = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, List.count_append, ih, blkB_true]
    omega

theorem flat_false (n k : ℕ) : ((List.replicate n (blkB k)).flatten).count false = k * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, List.count_append, ih, blkB_false]
    ring

theorem wfam_a (u v : ℕ) : (wfam u v).count true = 1 + u + v := by
  rw [wfam, List.count_append, List.count_append, blkB_true, flat_true, flat_true]

theorem wfam_b (u v : ℕ) : (wfam u v).count false = 4 + 3 * u + 2 * v := by
  rw [wfam, List.count_append, List.count_append, blkB_false, flat_false, flat_false]

/-- Stets 2a < b. -/
theorem wfam_two_a_lt_b (u v : ℕ) : 2 * (wfam u v).count true < (wfam u v).count false := by
  rw [wfam_a, wfam_b]
  omega

end Collatz414
