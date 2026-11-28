module

public import Collatz.CycleEquation
public import Collatz.RotBasis

set_option linter.style.header false

/-!
# Treppensumme und die Frage Q*

Ein H-Wort ist ein Gitterweg von (0,0) nach (p,q) mit den Schritten A = (2,1), B = (3,2).
Jeder B-Schritt mit Startpunkt (x,y) trägt 2^x·3^(q−y−2) bei; 3^(q−y−2) = 3^(qExp Rest),
wobei Rest das Teilwort nach diesem B ist.

* `stair_eq`, `nw_eq_stairSum`: N(w) ist genau diese Treppensumme.
* `StairQ` (Q*): keine Treppensumme eines Wegs mit mindestens einem B und 3^q < 2^p ist durch
  2^p − 3^q teilbar.
* `no_cycle_of_stairQ`: Q* ⇒ es gibt keinen positiven H-Zyklus (Z6 als sichtbare Hypothese).

* `trace_of_dvd`: Δ ∣ N(w), w mit B, 3^q < 2^p ⇒ Trace w s s für s = N(w)/Δ (die Werte
  x_k = N_k/Δ sind ganz, da Δ jeden Rotationszähler teilt; A: 4x' = 3x, B: 8x' = 9x + 1).
* `stairQ_of_noCycle`, `z6_iff_stairQ`: Z6 ⇔ Q*.

Lokal vorab gebaut.
-/

@[expose] public section

namespace Collatz414

/-- Treppensumme ab Abszisse x: B-Schritt bei x liefert 2^x·3^(qExp Rest). -/
def stair : ℕ → List Bool → ℕ
  | _, [] => 0
  | x, true :: w => stair (x + 2) w
  | x, false :: w => 2 ^ x * 3 ^ qExp w + stair (x + 3) w

/-- Treppensumme des Gitterwegs ab (0,0). -/
def stairSum (w : List Bool) : ℕ := stair 0 w

theorem stair_eq (w : List Bool) : ∀ x, stair x w = 2 ^ x * Nw w := by
  induction w with
  | nil => intro x; simp [stair, Nw]
  | cons c w ih =>
    intro x
    cases c
    · simp only [stair, Nw, ih]
      ring
    · simp only [stair, Nw, ih]
      ring

/-- Treppensummenformel: N(w) = Σ_B 2^x·3^(q−y−2). -/
theorem nw_eq_stairSum (w : List Bool) : Nw w = stairSum w := by
  rw [stairSum, stair_eq, pow_zero, one_mul]

/-- Q*: Für jeden Gitterweg mit mindestens einem B-Schritt und 3^q < 2^p ist die Treppensumme
nicht durch 2^p − 3^q teilbar. -/
def StairQ : Prop :=
  ∀ w : List Bool, false ∈ w → 3 ^ qExp w < 2 ^ pExp w →
    ¬ (2 ^ pExp w - 3 ^ qExp w) ∣ stairSum w

theorem nw_eq_zero_of_noB {w : List Bool} (h : false ∉ w) : Nw w = 0 := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    cases c
    · exact absurd List.mem_cons_self h
    · have h' : false ∉ w := fun hm => h (List.mem_cons_of_mem _ hm)
      simp [Nw, ih h']

theorem pExp_pos {w : List Bool} (hw : w ≠ []) : 0 < pExp w := by
  cases w with
  | nil => exact absurd rfl hw
  | cons c w =>
    cases c
    · simp only [pExp]
      omega
    · simp only [pExp]
      omega

/-- Q* ⇒ kein positiver H-Zyklus: für kein nichtleeres Wort w und kein s > 0 gilt Trace w s s. -/
theorem no_cycle_of_stairQ (hQ : StairQ) {w : List Bool} {s : ℕ} (hw : w ≠ []) (hs : 0 < s) :
    ¬ Trace w s s := by
  intro htr
  by_cases hB : false ∈ w
  · obtain ⟨hgap, -⟩ := closed_gap_pos htr hB
    apply hQ w hB hgap
    rw [← nw_eq_stairSum]
    have hdz := closed_trace_dvd htr
    have h' : ((2 ^ pExp w - 3 ^ qExp w : ℕ) : ℤ) ∣ (Nw w : ℤ) := by
      rwa [Nat.cast_sub hgap.le, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
    exact Int.natCast_dvd_natCast.mp h'
  · have h0 := closed_trace_equation htr
    rw [nw_eq_zero_of_noB hB, Nat.cast_zero] at h0
    have hsz : (s : ℤ) ≠ 0 := by exact_mod_cast hs.ne'
    have h1 : (2 : ℤ) ^ pExp w - 3 ^ qExp w = 0 := by
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h hsz
      · exact h
    have h2 : (2 : ℕ) ^ pExp w = 3 ^ qExp w := by
      have h3 : (2 : ℤ) ^ pExp w = 3 ^ qExp w := by linarith
      exact_mod_cast h3
    have hp := pExp_pos hw
    have e2 : 2 ^ pExp w % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 hp.ne')
    have e3 : 3 ^ qExp w % 2 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    omega

/-! ### Umkehrung: aus Δ ∣ N(w) ein legaler Umlauf -/

theorem qExp_pos {w : List Bool} (hw : w ≠ []) : 0 < qExp w := by
  cases w with
  | nil => exact absurd rfl hw
  | cons c w =>
    cases c
    · simp only [qExp]
      omega
    · simp only [qExp]
      omega

theorem nw_pos_of_B {w : List Bool} (hB : false ∈ w) : 0 < Nw w := by
  induction w with
  | nil => simp at hB
  | cons c w ih =>
    cases c
    · simp only [Nw]
      positivity
    · have h' : false ∈ w := by simpa using hB
      simp only [Nw]
      have := ih h'
      omega

theorem rot_succ (w : List Bool) (k : ℕ) (hk : k < w.length) :
    ∃ u, w.rotate k = w[k] :: u ∧ w.rotate (k + 1) = u ++ [w[k]] := by
  refine ⟨w.drop (k + 1) ++ w.take k, ?_, ?_⟩
  · rw [List.rotate_eq_drop_append_take hk.le, List.drop_eq_getElem_cons hk, List.cons_append]
  · rw [List.rotate_eq_drop_append_take hk, List.take_add_one, List.getElem?_eq_getElem hk]
    simp

/-- Aus Δ ∣ N(w) (w mit B, 3^q < 2^p) entsteht der legale Umlauf Trace w s s, s = N(w)/Δ. -/
theorem trace_of_dvd {w : List Bool} (hB : false ∈ w) (hgap : 3 ^ qExp w < 2 ^ pExp w)
    (hd : (2 ^ pExp w - 3 ^ qExp w) ∣ Nw w) :
    Trace w (Nw w / (2 ^ pExp w - 3 ^ qExp w)) (Nw w / (2 ^ pExp w - 3 ^ qExp w)) := by
  have hw : w ≠ [] := List.ne_nil_of_mem hB
  have hp := (pExp_pos hw).ne'
  have hq := (qExp_pos hw).ne'
  set D := 2 ^ pExp w - 3 ^ qExp w with hD
  have hDpos : 0 < D := Nat.sub_pos_of_lt hgap
  have hall : ∀ k, D ∣ Nw (w.rotate k) := fun k => (rot_dvd_iff w k hp hq hgap dvd_rfl).mpr hd
  set x : ℕ → ℕ := fun k => Nw (w.rotate k) / D with hxdef
  have hx : ∀ k, Nw (w.rotate k) = D * x k := fun k => (Nat.mul_div_cancel' (hall k)).symm
  have hstep : ∀ k (hk : k < w.length), step w[k] (x k) (x (k + 1)) := by
    intro k hk
    obtain ⟨u, h1, h2⟩ := rot_succ w k hk
    have e1 := hx k
    have e2 := hx (k + 1)
    rw [h1] at e1
    rw [h2] at e2
    cases hc : w[k]
    · rw [hc] at e1 e2
      have hs := stepB u
      have hpq : pExp (false :: u) = pExp w ∧ qExp (false :: u) = qExp w := by
        rw [← hc, ← h1]
        exact ⟨pExp_rotate w k, qExp_rotate w k⟩
      rw [hpq.1, hpq.2, e1, e2] at hs
      have h2p : 2 ^ pExp w = D + 3 ^ qExp w := by omega
      rw [h2p] at hs
      have key : D * (8 * x (k + 1)) = D * (9 * x k + 1) := by
        have : 8 * (D * x (k + 1)) = 9 * (D * x k) + D := by omega
        calc D * (8 * x (k + 1)) = 8 * (D * x (k + 1)) := by ring
          _ = 9 * (D * x k) + D := this
          _ = D * (9 * x k + 1) := by ring
      have h8 := Nat.eq_of_mul_eq_mul_left hDpos key
      change 8 * (x (k + 1) + 1) = 9 * (x k + 1)
      omega
    · rw [hc] at e1 e2
      have hs := stepA u
      rw [e1, e2] at hs
      have key : D * (4 * x (k + 1)) = D * (3 * x k) := by
        calc D * (4 * x (k + 1)) = 4 * (D * x (k + 1)) := by ring
          _ = 3 * (D * x k) := hs
          _ = D * (3 * x k) := by ring
      exact Nat.eq_of_mul_eq_mul_left hDpos key
  have hpre : ∀ k, k ≤ w.length → Trace (w.take k) (x 0) (x k) := by
    intro k
    induction k with
    | zero => intro _; simp [Trace]
    | succ k ih =>
      intro hk
      have hk' : k < w.length := by omega
      rw [List.take_add_one, List.getElem?_eq_getElem hk', Option.toList_some]
      exact trace_append.mpr ⟨x k, ih hk'.le, trace_single.mpr (hstep k hk')⟩
  have hfin := hpre w.length le_rfl
  rw [List.take_length] at hfin
  have h0 : x 0 = Nw w / D := by simp only [hxdef, List.rotate_zero]
  have hn : x w.length = Nw w / D := by simp only [hxdef, List.rotate_length]
  rw [h0, hn] at hfin
  exact hfin

/-- Z6 ⇒ Q*: gibt es keinen positiven H-Zyklus, so gilt StairQ. -/
theorem stairQ_of_noCycle
    (h : ∀ (w : List Bool) (s : ℕ), w ≠ [] → 0 < s → ¬ Trace w s s) : StairQ := by
  intro w hB hgap hd
  rw [← nw_eq_stairSum] at hd
  have hDpos : 0 < 2 ^ pExp w - 3 ^ qExp w := Nat.sub_pos_of_lt hgap
  apply h w _ (List.ne_nil_of_mem hB) _ (trace_of_dvd hB hgap hd)
  exact Nat.div_pos (Nat.le_of_dvd (nw_pos_of_B hB) hd) hDpos

/-- Z6 ⇔ Q*: kein positiver H-Zyklus genau dann, wenn keine Treppensumme durch Δ teilbar ist. -/
theorem z6_iff_stairQ :
    (∀ (w : List Bool) (s : ℕ), w ≠ [] → 0 < s → ¬ Trace w s s) ↔ StairQ :=
  ⟨stairQ_of_noCycle, fun hQ _ _ hw hs => no_cycle_of_stairQ hQ hw hs⟩

end Collatz414
