module

public import Collatz.ZRClassify
public import Collatz.HMap

set_option linter.style.header false

/-!
# Transfer zweier Rotations-Tausche auf das binäre Shortcut-Paritätswort (Issue #1)

Shortcut-Abbildung `sT x = x/2` (x gerade), `(3x+1)/2` (x ungerade); Paritätsbit 1 = ungerader
Schritt. Über z = 6x + 1 wird ein H-Schritt A zu `10` und ein H-Schritt B zu `110`, also
U = B²A zu `(110)²10` und V = B³A zu `(110)³10`.

**AP1 · Expansion und legale Spuren**
* `sT_A_branch`, `sT_B_branch`: beide legalen Zweige mit Zwischenparitäten und Endzustand.
* `sbits_trace`: Eine H-Spur w von x nach y ist eine Shortcut-Bahn von 6x+1 nach 6y+1 der
  Länge |sbits w| mit Paritätswort `sbits w`.
* `sbits_ex_length`, `sbits_ex_count`: p = 8n + 3j Buchstaben, q = 5n + 2j Einsen.
* `sbits_ex_rotate`: Blockrotation um t = Bitrotation um die Bitlänge der ersten t Blöcke.

**AP2 · Vier Fehlstellen und Shiftordnung**
* `sbits_UV_VU_diff`: UV und VU expandieren auf gleiche Länge 19 und unterscheiden sich genau an
  den 0-basierten Stellen 7 und 8, dort wird 01 zu 10.
* `TwoSwapRot.shortcut_four`: Für jedes `TwoSwapRot l t a e` (auch mit Tausch über den
  zyklischen Rand, a = n − 1 oder e = n − 1) hat die Buchstabenrotation um
  h = |sbits (ex ((l.rotate a).take t))| genau 4 Fehlstellen, es gilt h·q ≡ 2 (mod p) und
  p ≥ 38. Der Randfall wird durch Normierung auf a = 0 (`TwoSwapRot.rotate`, `sh_self`) und die
  Rotationsinvarianz der Fehlstellenzahl (`shiftMismatch_rotate`) erfasst.
* `gcd_dvd_two_of_mod`: aus h·q ≡ 2 (mod p) folgt ggT(h, p) ∣ 2.

**AP3 · Kleinste Periode**
* `period_reduction`: Für eine geschlossene Shortcut-Bahn z der Länge p ≥ 38 mit Paritätswort W,
  4 Fehlstellen bei h und h·q ≡ 2 (mod p): Mit n₀ = minimale Zustandsperiode von z,
  k = p/n₀ und h₀ = h mod n₀ gilt k ∣ 2, k · s(h₀) = 4, h₀ ≠ 0 und M = n₀/ggT(h₀,n₀) ≥ 10.
  Die Abbildung `sT` ist deterministisch; das Paritätswort der Länge n₀ ist das Paritätswort
  des Zyklus im Sinn von rStation 218 (dort als primitiv festgestellt). Ein separater
  Primitivitätsschritt über ℚ wird deshalb nicht gebraucht.
* `not_reach_one`: Eine geschlossene Bahn ab z ≥ 3 erreicht nie 1 (kein trivialer Zyklus).

**AP4 · Literaturparameter und Zyklusausschluss**
* `ShortcutShiftBound218`: rStation 218 v3, Korollar 3(c), wörtlich als `Prop`: Für das
  Shortcut-Paritätswort (gelesen bei der kleinsten Periode n) eines nichttrivialen Zyklus
  positiver ganzer Zahlen hat jede Verschiebung 0 < h < n mindestens min(24, M(h))
  Fehlstellen, M(h) = n / ggT(h, n).
* `two_swap_no_cycle_218`: Unter dieser Hypothese gibt es für **jede** Blockliste l mit
  `TwoSwapRot l t a e` (jede Blocklänge, jede V-Anzahl), jede Buchstabenrotation r und jeden
  Startwert s > 0 keine geschlossene H-Spur. Nur dieser Satz verwendet den Literaturparameter.

Keine neuen Axiome; die Literaturaussage erscheint nur als expliziter Parameter.
-/

@[expose] public section

namespace Collatz414

/-! ### AP1: Shortcut-Abbildung und Bitexpansion -/

/-- Shortcut-Abbildung von rStation 216/218: T₀(x) = x/2, T₁(x) = (3x+1)/2. -/
def sT (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

theorem sT_even {x : ℕ} (h : x % 2 = 0) : sT x = x / 2 := by simp [sT, h]

theorem sT_odd {x : ℕ} (h : x % 2 = 1) : sT x = (3 * x + 1) / 2 := by simp [sT, h]

/-- Paritätsbit des j-ten Bahnpunkts: true = ungerade. -/
def sBit (x j : ℕ) : Bool := decide (sT^[j] x % 2 = 1)

/-- Shortcut-Paritätswort der Länge n ab x. -/
def parityWord (x n : ℕ) : List Bool := (List.range n).map (sBit x)

/-- Shortcut-Paritätswort eines H-Schrittworts: A (true) ↦ 10, B (false) ↦ 110. -/
def sbits : List Bool → List Bool
  | [] => []
  | true :: w => true :: false :: sbits w
  | false :: w => true :: true :: false :: sbits w

theorem sbits_append (u v : List Bool) : sbits (u ++ v) = sbits u ++ sbits v := by
  induction u with
  | nil => rfl
  | cons c u ih => cases c <;> simp [sbits, ih]

theorem parityWord_length (x n : ℕ) : (parityWord x n).length = n := by simp [parityWord]

theorem parityWord_succ (x k : ℕ) :
    parityWord x (k + 1) = decide (x % 2 = 1) :: parityWord (sT x) k := by
  simp only [parityWord, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1

/-- Legaler Zweig A (4y = 3x): 6x+1 ungerade ↦ 9x+2 gerade ↦ 6y+1. -/
theorem sT_A_branch {x y : ℕ} (h : A x y) :
    (6 * x + 1) % 2 = 1 ∧ sT (6 * x + 1) = 9 * x + 2 ∧
      (9 * x + 2) % 2 = 0 ∧ sT (9 * x + 2) = 6 * y + 1 := by
  have hA : 4 * y = 3 * x := h
  refine ⟨by omega, ?_, by omega, ?_⟩
  · rw [sT_odd (by omega)]; omega
  · rw [sT_even (by omega)]; omega

/-- Legaler Zweig B (8(y+1) = 9(x+1)): 6x+1 ungerade ↦ 9x+2 ungerade ↦ (27x+7)/2 gerade
↦ 6y+1. -/
theorem sT_B_branch {x y : ℕ} (h : B x y) :
    (6 * x + 1) % 2 = 1 ∧ sT (6 * x + 1) = 9 * x + 2 ∧
      (9 * x + 2) % 2 = 1 ∧ sT (9 * x + 2) = (27 * x + 7) / 2 ∧
      (27 * x + 7) / 2 % 2 = 0 ∧ sT ((27 * x + 7) / 2) = 6 * y + 1 := by
  have hB : 8 * (y + 1) = 9 * (x + 1) := h
  refine ⟨by omega, ?_, by omega, ?_, by omega, ?_⟩
  · rw [sT_odd (by omega)]; omega
  · rw [sT_odd (by omega)]; omega
  · rw [sT_even (by omega)]; omega

/-- Transfer: Eine H-Spur w von x nach y ist eine Shortcut-Bahn von 6x+1 nach 6y+1 mit
Paritätswort `sbits w`. -/
theorem sbits_trace {w : List Bool} {x y : ℕ} (h : Trace w x y) :
    sT^[(sbits w).length] (6 * x + 1) = 6 * y + 1 ∧
      parityWord (6 * x + 1) (sbits w).length = sbits w := by
  induction w generalizing x with
  | nil =>
    have hxy : x = y := h
    subst hxy
    exact ⟨rfl, rfl⟩
  | cons c w ih =>
    obtain ⟨x', hs, hw⟩ := h
    obtain ⟨ih1, ih2⟩ := ih hw
    cases c
    · obtain ⟨p1, e1, p2, e2, p3, e3⟩ := sT_B_branch hs
      simp only [sbits, List.length_cons]
      refine ⟨?_, ?_⟩
      · rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
          Function.iterate_succ_apply, e1, e2, e3, ih1]
      · rw [parityWord_succ, parityWord_succ, parityWord_succ, e1, e2, e3, ih2]
        simp [p1, p2, p3]
    · obtain ⟨p1, e1, p2, e2⟩ := sT_A_branch hs
      simp only [sbits, List.length_cons]
      refine ⟨?_, ?_⟩
      · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, e1, e2, ih1]
      · rw [parityWord_succ, parityWord_succ, e1, e2, ih2]
        simp [p1, p2]

theorem sbits_Uh : sbits Uh = [true, true, false, true, true, false, true, false] := rfl

theorem sbits_Vh :
    sbits Vh = [true, true, false, true, true, false, true, true, false, true, false] := rfl

/-- Länge p = 8n + 3j (n Blöcke, j V-Blöcke). -/
theorem sbits_ex_length (l : List Bool) :
    (sbits (ex l)).length = 8 * l.length + 3 * l.count true := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    cases c
    · simp only [ex, Bool.false_eq_true, ↓reduceIte, sbits_append, List.length_append, ih,
        sbits_Uh, List.length_cons, List.count_cons]
      simp; omega
    · simp only [ex, ↓reduceIte, sbits_append, List.length_append, ih, sbits_Vh,
        List.length_cons, List.count_cons]
      simp; omega

/-- Anzahl der Einsen q = 5n + 2j. -/
theorem sbits_ex_count (l : List Bool) :
    (sbits (ex l)).count true = 5 * l.length + 2 * l.count true := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    cases c
    · simp only [ex, Bool.false_eq_true, ↓reduceIte, sbits_append, List.count_append, ih,
        sbits_Uh, List.length_cons, List.count_cons]
      simp; omega
    · simp only [ex, ↓reduceIte, sbits_append, List.count_append, ih, sbits_Vh,
        List.length_cons, List.count_cons]
      simp; omega

/-- Blocklinksrotation um t = Bitlinksrotation um die Bitlänge der ersten t Blöcke. -/
theorem sbits_ex_rotate (l : List Bool) {t : ℕ} (ht : t ≤ l.length) :
    (sbits (ex l)).rotate (sbits (ex (l.take t))).length = sbits (ex (l.rotate t)) := by
  have h1 : sbits (ex l) = sbits (ex (l.take t)) ++ sbits (ex (l.drop t)) := by
    rw [← sbits_append, ← ex_append, List.take_append_drop]
  rw [h1, List.rotate_append_length_eq, List.rotate_eq_drop_append_take ht, ex_append,
    sbits_append]

/-! ### Fehlstellen und Positionssumme -/

/-- Hamming-Abstand zweier Bitlisten (positionsweise). -/
def hdist : List Bool → List Bool → ℕ
  | a :: u, b :: v => (if a = b then 0 else 1) + hdist u v
  | _, _ => 0

theorem hdist_append {u₁ v₁ : List Bool} (h : u₁.length = v₁.length) (u₂ v₂ : List Bool) :
    hdist (u₁ ++ u₂) (v₁ ++ v₂) = hdist u₁ v₁ + hdist u₂ v₂ := by
  induction u₁ generalizing v₁ with
  | nil =>
    cases v₁ with
    | nil => simp [hdist]
    | cons _ _ => simp at h
  | cons a u ih =>
    cases v₁ with
    | nil => simp at h
    | cons b v =>
      simp only [List.cons_append, hdist]
      rw [ih (by simpa using h)]
      omega

theorem hdist_self (u : List Bool) : hdist u u = 0 := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [hdist, ih]

theorem hdist_parity {u v : List Bool} (h : u.length = v.length) :
    (hdist u v + u.count true + v.count true) % 2 = 0 := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => simp at h
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      have := ih (show u.length = v.length by simpa using h)
      cases a <;> cases b <;> simp [hdist] <;> omega

theorem hdist_eq_countP {u v : List Bool} (h : u.length = v.length) :
    hdist u v = (List.range u.length).countP (fun j => u.getD j false != v.getD j false) := by
  induction u generalizing v with
  | nil => rfl
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      simp only [List.length_cons] at h ⊢
      rw [List.range_succ_eq_map, List.countP_cons, List.countP_map, hdist,
        ih (by omega)]
      have e : (fun j => (a :: u).getD j false != (b :: v).getD j false) ∘ Nat.succ =
          (fun j => u.getD j false != v.getD j false) := by
        funext j
        simp
      rw [e]
      cases a <;> cases b <;> simp <;> omega

theorem hdist_rotate {u v : List Bool} (h : u.length = v.length) (c : ℕ) :
    hdist (u.rotate c) (v.rotate c) = hdist u v := by
  rw [List.rotate_eq_drop_append_take_mod, List.rotate_eq_drop_append_take_mod, ← h,
    hdist_append (by simp [h])]
  conv => rhs; rw [← List.take_append_drop (c % u.length) u,
    ← List.take_append_drop (c % u.length) v]
  rw [hdist_append (by simp [h])]
  omega

/-- Fehlstellenzahl s(h) = #{j mod n : w_j ≠ w_{j+h}} wie in rStation 218. -/
def shiftMismatch (w : List Bool) (h : ℕ) : ℕ :=
  (List.range w.length).countP
    (fun j => w.getD j false != w.getD ((j + h) % w.length) false)

theorem shiftMismatch_eq_hdist (w : List Bool) (h : ℕ) :
    shiftMismatch w h = hdist w (w.rotate h) := by
  rw [hdist_eq_countP (List.length_rotate w h).symm]
  unfold shiftMismatch
  apply List.countP_congr
  intro j hj
  rw [List.mem_range] at hj
  rw [getD_rot w h hj]

theorem shiftMismatch_rotate (w : List Bool) (c h : ℕ) :
    shiftMismatch (w.rotate c) h = shiftMismatch w h := by
  rw [shiftMismatch_eq_hdist, shiftMismatch_eq_hdist, List.rotate_rotate, Nat.add_comm,
    ← List.rotate_rotate, hdist_rotate (List.length_rotate w h).symm]

theorem shiftMismatch_zero (w : List Bool) : shiftMismatch w 0 = 0 := by
  rw [shiftMismatch_eq_hdist, List.rotate_zero, hdist_self]

/-- Die Fehlstellenzahl ist stets gerade. -/
theorem shiftMismatch_even (w : List Bool) (h : ℕ) : shiftMismatch w h % 2 = 0 := by
  have hp := hdist_parity (List.length_rotate w h).symm
  rw [(List.rotate_perm w h).count_eq] at hp
  rw [shiftMismatch_eq_hdist]
  omega

/-- Positionssumme der Einsen, Σ i · w_i. -/
def psum : List Bool → ℕ
  | [] => 0
  | _ :: w => psum w + w.count true

theorem psum_append (u v : List Bool) :
    psum (u ++ v) = psum u + u.length * v.count true + psum v := by
  induction u with
  | nil => simp [psum]
  | cons a u ih =>
    simp only [List.cons_append, psum, ih, List.count_append, List.length_cons]
    ring

/-- Rotation verschiebt die Positionssumme um −h·q (mod p), exakt:
S(PQ) + p·c(P) = S(QP) + |P|·q. -/
theorem psum_swap (P Q : List Bool) :
    psum (P ++ Q) + (P ++ Q).length * P.count true =
      psum (Q ++ P) + P.length * (P ++ Q).count true := by
  rw [psum_append, psum_append, List.length_append, List.count_append]
  ring

/-! ### AP2: Vier Fehlstellen -/

/-- Expansion von UV. -/
def sUV : List Bool := sbits (ex [false, true])

/-- Expansion von VU. -/
def sVU : List Bool := sbits (ex [true, false])

theorem sUV_length : sUV.length = 19 := by decide
theorem sVU_length : sVU.length = 19 := by decide
theorem sUV_count : sUV.count true = 12 := by decide
theorem sVU_count : sVU.count true = 12 := by decide
theorem sUV_psum : psum sUV = psum sVU + 1 := by decide
theorem hdist_UV_VU : hdist sUV sVU = 2 := by decide

/-- UV und VU unterscheiden sich genau an den 0-basierten Stellen 7 und 8; dort wird 01 zu 10. -/
theorem sbits_UV_VU_diff :
    (∀ i < 19, (sUV.getD i false ≠ sVU.getD i false ↔ i = 7 ∨ i = 8)) ∧
      sUV.getD 7 false = false ∧ sUV.getD 8 false = true ∧
      sVU.getD 7 false = true ∧ sVU.getD 8 false = false := by
  decide

namespace TwoSwapRot

variable {l : List Bool} {t e : ℕ}

/-- Normalform bei a = 0: l = UV·X·UV·Y und die Rotation ist VU·X·VU·Y. -/
theorem split0 (T : TwoSwapRot l t 0 e) :
    l = [false, true] ++ (l.drop 2).take (e - 2) ++ [false, true] ++ l.drop (e + 2) ∧
      l.rotate t = [true, false] ++ (l.drop 2).take (e - 2) ++ [true, false] ++
        l.drop (e + 2) := by
  have hla := T.la
  have hla1 := T.la1
  have hle := T.le
  have hle1 := T.le1
  have d1 := T.d1
  have d2 := T.d2
  have d3 := T.d3
  have hen := T.he
  have hn2 : 2 ≤ l.length := by
    by_contra hc
    have h1 : l.length = 1 := by omega
    rw [h1, Nat.mod_self] at hla1
    rw [hla] at hla1
    exact Bool.false_ne_true hla1
  have h1n : (0 + 1) % l.length = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1n] at hla1 d2
  have he1 : e + 1 ≠ l.length := fun h => d3 (by rw [h, Nat.mod_self])
  have he1n : (e + 1) % l.length = e + 1 := Nat.mod_eq_of_lt (by omega)
  rw [he1n] at hle1
  have he2 : 2 ≤ e := by omega
  have hrot : ∀ i < l.length, i ≠ 0 → i ≠ 1 → i ≠ e → i ≠ e + 1 →
      (l.rotate t).getD i false = l.getD i false := by
    intro i hi h0 h1 he he1'
    rw [T.rot i hi, h1n, he1n]
    simp [h0, h1, he, he1']
  have hlen : (l.rotate t).length = l.length := List.length_rotate l t
  have r0 : (l.rotate t).getD 0 false = true := by
    rw [T.rot 0 (by omega)]; simp
  have r1 : (l.rotate t).getD 1 false = false := by
    rw [T.rot 1 (by omega), h1n, he1n]
    have : (1 : ℕ) ≠ e := by omega
    simp [this]
  have re : (l.rotate t).getD e false = true := by
    rw [T.rot e hen]; simp
  have re1 : (l.rotate t).getD (e + 1) false = false := by
    rw [T.rot (e + 1) (by omega), h1n, he1n]
    simp
  have hmid : ((l.rotate t).drop 2).take (e - 2) = (l.drop 2).take (e - 2) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      simp only [List.length_take, List.length_drop] at h1 h2
      simp only [List.getElem_take, List.getElem_drop]
      rw [← getD_lt (l := l.rotate t) (i := 2 + i) (by omega),
        ← getD_lt (l := l) (i := 2 + i) (by omega)]
      exact hrot _ (by omega) (by omega) (by omega) (by omega) (by omega)
  have htail : (l.rotate t).drop (e + 2) = l.drop (e + 2) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      simp only [List.length_drop] at h1 h2
      simp only [List.getElem_drop]
      rw [← getD_lt (l := l.rotate t) (i := e + 2 + i) (by omega),
        ← getD_lt (l := l) (i := e + 2 + i) (by omega)]
      exact hrot _ (by omega) (by omega) (by omega) (by omega) (by omega)
  have hl2 : l.take 2 = [false, true] := by
    rw [take_two _ hn2, ← getD_lt (l := l) (i := 0) (by omega),
      ← getD_lt (l := l) (i := 1) (by omega), hla, hla1]
  have hle2 : (l.drop e).take 2 = [false, true] := by
    rw [take_two _ (by simp; omega), List.getElem_drop, List.getElem_drop,
      ← getD_lt (l := l) (i := e + 0) (by omega), ← getD_lt (l := l) (i := e + 1) (by omega),
      Nat.add_zero, hle, hle1]
  have hr2 : (l.rotate t).take 2 = [true, false] := by
    rw [take_two _ (by omega), ← getD_lt (l := l.rotate t) (i := 0) (by omega),
      ← getD_lt (l := l.rotate t) (i := 1) (by omega), r0, r1]
  have hre2 : ((l.rotate t).drop e).take 2 = [true, false] := by
    rw [take_two _ (by simp; omega), List.getElem_drop, List.getElem_drop,
      ← getD_lt (l := l.rotate t) (i := e + 0) (by omega),
      ← getD_lt (l := l.rotate t) (i := e + 1) (by omega), Nat.add_zero, re, re1]
  constructor
  · conv => lhs; rw [split4 l he2]
    rw [hl2, hle2]
  · conv => lhs; rw [split4 (l.rotate t) he2]
    rw [hr2, hre2, hmid, htail]

/-- AP2 bei a = 0: 4 Fehlstellen, h·q = p·c + 2, p ≥ 38. -/
theorem shortcut_four0 (T : TwoSwapRot l t 0 e) :
    shiftMismatch (sbits (ex l)) (sbits (ex (l.take t))).length = 4 ∧
      (∃ c, (sbits (ex (l.take t))).length * (sbits (ex l)).count true =
        (sbits (ex l)).length * c + 2) ∧
      38 ≤ (sbits (ex l)).length := by
  obtain ⟨hl, hr⟩ := T.split0
  set X := (l.drop 2).take (e - 2)
  set Y := l.drop (e + 2)
  have hW0 : sbits (ex l) = sUV ++ sbits (ex X) ++ sUV ++ sbits (ex Y) := by
    rw [hl]; simp only [ex_append, sbits_append, sUV]
  have hW1 : sbits (ex (l.rotate t)) = sVU ++ sbits (ex X) ++ sVU ++ sbits (ex Y) := by
    rw [hr]; simp only [ex_append, sbits_append, sVU]
  have hrot := sbits_ex_rotate l (t := t) T.ht.le
  refine ⟨?_, ?_, ?_⟩
  · rw [shiftMismatch_eq_hdist, hrot, hW0, hW1,
      hdist_append (by simp [sUV_length, sVU_length]),
      hdist_append (by simp [sUV_length, sVU_length]),
      hdist_append (by rw [sUV_length, sVU_length]),
      hdist_self, hdist_self, hdist_UV_VU]
  · -- Positionssumme: Tausch −2, Rotation −h·q
    have hsw : psum (sbits (ex l)) = psum (sbits (ex (l.rotate t))) + 2 := by
      rw [hW0, hW1]
      simp only [psum_append, List.length_append, sUV_length, sVU_length, sUV_count, sVU_count,
        sUV_psum]
      ring
    have hsplit : sbits (ex l) = sbits (ex (l.take t)) ++ sbits (ex (l.drop t)) := by
      rw [← sbits_append, ← ex_append, List.take_append_drop]
    have hrsplit : sbits (ex (l.rotate t)) =
        sbits (ex (l.drop t)) ++ sbits (ex (l.take t)) := by
      rw [List.rotate_eq_drop_append_take T.ht.le, ex_append, sbits_append]
    have key := psum_swap (sbits (ex (l.take t))) (sbits (ex (l.drop t)))
    rw [← hsplit, ← hrsplit] at key
    refine ⟨(sbits (ex (l.take t))).count true, ?_⟩
    omega
  · rw [hW0]
    simp [sUV_length]
    omega

/-- AP2 allgemein, einschließlich Tausch über den zyklischen Rand: Die Buchstabenrotation um
die Bitlänge der t Blöcke ab der Tauschstelle a hat genau 4 Fehlstellen, h·q ≡ 2 (mod p),
und p ≥ 38. -/
theorem shortcut_four {a : ℕ} (T : TwoSwapRot l t a e) :
    shiftMismatch (sbits (ex l)) (sbits (ex ((l.rotate a).take t))).length = 4 ∧
      (∃ c, (sbits (ex ((l.rotate a).take t))).length * (sbits (ex l)).count true =
        (sbits (ex l)).length * c + 2) ∧
      38 ≤ (sbits (ex l)).length := by
  have hn : 0 < l.length := by have := T.ha; omega
  have T' := T.rotate a
  rw [sh_self hn] at T'
  obtain ⟨h1, ⟨c, h2⟩, h3⟩ := T'.shortcut_four0
  have hrot := sbits_ex_rotate l (t := a) T.ha.le
  rw [← hrot] at h1 h2 h3
  rw [List.length_rotate, (List.rotate_perm _ _).count_eq] at h2
  rw [List.length_rotate] at h3
  rw [shiftMismatch_rotate] at h1
  exact ⟨h1, ⟨c, h2⟩, h3⟩

end TwoSwapRot

/-- Aus h·q = p·c + 2 folgt ggT(h, p) ∣ 2. -/
theorem gcd_dvd_two_of_mod {h q p c : ℕ} (hq : h * q = p * c + 2) : Nat.gcd h p ∣ 2 := by
  have g1 : Nat.gcd h p ∣ h * q := Dvd.dvd.mul_right (Nat.gcd_dvd_left h p) q
  have g2 : Nat.gcd h p ∣ p * c := Dvd.dvd.mul_right (Nat.gcd_dvd_right h p) c
  rw [hq] at g1
  exact (Nat.dvd_add_right g2).mp g1

/-! ### AP3: Kleinste Periode -/

theorem shiftMismatch_parityWord (z N h : ℕ) :
    shiftMismatch (parityWord z N) h =
      (List.range N).countP (fun j => sBit z j != sBit z ((j + h) % N)) := by
  unfold shiftMismatch
  rw [parityWord_length]
  apply List.countP_congr
  intro j hj
  rw [List.mem_range] at hj
  have hN : 0 < N := by omega
  unfold parityWord
  rw [getD_map_range _ hj, getD_map_range _ (Nat.mod_lt _ hN)]

theorem countP_range_periodic (F : ℕ → Bool) {m : ℕ} (hF : ∀ j, F (j + m) = F j) (k : ℕ) :
    (List.range (k * m)).countP F = k * (List.range m).countP F := by
  have hper : ∀ i j, F (i * m + j) = F j := by
    intro i
    induction i with
    | zero => intro j; simp
    | succ i ih =>
      intro j
      rw [Nat.succ_mul, show i * m + m + j = (i * m + j) + m by ring, hF, ih]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, List.range_add, List.countP_append, List.countP_map, ih, Nat.succ_mul]
    congr 1
    apply List.countP_congr
    intro j _
    simp [hper]

/-- Eine geschlossene Bahn ab z ≥ 3 erreicht nie 1: die Bahn von 1 ist {1, 2}. -/
theorem not_reach_one {z p : ℕ} (hz : sT^[p] z = z) (hp : 0 < p) (h3 : 3 ≤ z) (k : ℕ) :
    sT^[k] z ≠ 1 := by
  intro hk
  have h12 : ∀ j, sT^[j] 1 = 1 ∨ sT^[j] 1 = 2 := by
    intro j
    induction j with
    | zero => left; rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h <;> rw [h]
      · right; rfl
      · left; rfl
  have hper : Function.IsPeriodicPt sT (p * (k + 1)) z :=
    (show Function.IsPeriodicPt sT p z from hz).mul_const (k + 1)
  have hk' : k ≤ p * (k + 1) := by nlinarith
  have e : sT^[p * (k + 1)] z = sT^[p * (k + 1) - k] (sT^[k] z) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk']
  rw [hper.eq, hk] at e
  rcases h12 (p * (k + 1) - k) with h | h <;> omega

/-- AP3: Reduktion auf die kleinste Zustandsperiode n₀. Mit k = p/n₀ und h₀ = h mod n₀:
k ∣ 2, k · s(h₀) = 4, h₀ ≠ 0 und M = n₀ / ggT(h₀, n₀) ≥ 10. -/
theorem period_reduction {z p h c : ℕ} (hz : sT^[p] z = z) (hp : 38 ≤ p)
    (hmis : shiftMismatch (parityWord z p) h = 4)
    (hq : h * (parityWord z p).count true = p * c + 2) :
    0 < Function.minimalPeriod sT z ∧ Function.minimalPeriod sT z ∣ p ∧
      p / Function.minimalPeriod sT z ∣ 2 ∧
      p / Function.minimalPeriod sT z *
        shiftMismatch (parityWord z (Function.minimalPeriod sT z))
          (h % Function.minimalPeriod sT z) = 4 ∧
      h % Function.minimalPeriod sT z ≠ 0 ∧
      10 ≤ Function.minimalPeriod sT z /
        Nat.gcd (h % Function.minimalPeriod sT z) (Function.minimalPeriod sT z) := by
  set n₀ := Function.minimalPeriod sT z with hn₀
  have hper : Function.IsPeriodicPt sT p z := hz
  have hn0 : 0 < n₀ := hper.minimalPeriod_pos (by omega)
  have hdvd : n₀ ∣ p := hper.minimalPeriod_dvd
  obtain ⟨k, hk⟩ := hdvd
  have hkdiv : p / n₀ = k := by rw [hk, Nat.mul_div_cancel_left _ hn0]
  have hbit : ∀ j, sBit z j = sBit z (j % n₀) := by
    intro j
    unfold sBit
    rw [hn₀, Function.iterate_mod_minimalPeriod_eq]
  -- periodisches Prädikat
  set F : ℕ → Bool := fun j => sBit z (j % n₀) != sBit z ((j + h) % n₀) with hFdef
  have hFper : ∀ j, F (j + n₀) = F j := by
    intro j
    simp only [hFdef]
    rw [Nat.add_mod_right, show j + n₀ + h = j + h + n₀ by ring, Nat.add_mod_right]
  have hbig : shiftMismatch (parityWord z p) h = (List.range p).countP F := by
    rw [shiftMismatch_parityWord]
    apply List.countP_congr
    intro j _
    have : (j + h) % p % n₀ = (j + h) % n₀ := Nat.mod_mod_of_dvd _ ⟨k, hk⟩
    rw [hbit j, hbit ((j + h) % p), this]
  have hsmall : shiftMismatch (parityWord z n₀) (h % n₀) = (List.range n₀).countP F := by
    rw [shiftMismatch_parityWord]
    apply List.countP_congr
    intro j hj
    rw [List.mem_range] at hj
    rw [Nat.add_mod_mod, hbit j]
  have hprod : k * shiftMismatch (parityWord z n₀) (h % n₀) = 4 := by
    rw [hsmall, ← countP_range_periodic F hFper k, show k * n₀ = p by rw [hk, Nat.mul_comm],
      ← hbig, hmis]
  set s₀ := shiftMismatch (parityWord z n₀) (h % n₀) with hs₀
  have heven : s₀ % 2 = 0 := shiftMismatch_even _ _
  have hs4 : s₀ ≤ 4 := Nat.le_of_dvd (by norm_num) ⟨k, by rw [← hprod, Nat.mul_comm]⟩
  have hcase : (s₀ = 2 ∧ k = 2) ∨ (s₀ = 4 ∧ k = 1) := by
    interval_cases s₀ <;> omega
  have hh0 : h % n₀ ≠ 0 := by
    intro h0
    rw [h0, shiftMismatch_zero] at hs₀
    omega
  have hn19 : 19 ≤ n₀ := by
    rcases hcase with ⟨_, h2⟩ | ⟨_, h1⟩
    · rw [h2] at hk; omega
    · rw [h1] at hk; omega
  -- ggT(h₀, n₀) ∣ 2
  have hg2 : Nat.gcd (h % n₀) n₀ ∣ 2 := by
    rw [← Nat.gcd_rec n₀ h]
    have hgp : Nat.gcd n₀ h ∣ Nat.gcd h p := by
      rw [Nat.gcd_comm n₀ h]
      exact Nat.dvd_gcd (Nat.gcd_dvd_left h n₀)
        ((Nat.gcd_dvd_right h n₀).trans ⟨k, hk⟩)
    exact hgp.trans (gcd_dvd_two_of_mod hq)
  have hgn : Nat.gcd (h % n₀) n₀ ∣ n₀ := Nat.gcd_dvd_right (h % n₀) n₀
  set g := Nat.gcd (h % n₀) n₀ with hgdef
  have hg : g ≤ 2 := Nat.le_of_dvd (by norm_num) hg2
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hgn hn0
  obtain ⟨M, hM⟩ := hgn
  have hMdiv : n₀ / g = M := by
    rw [hM, Nat.mul_div_cancel_left _ hgpos]
  refine ⟨hn0, ⟨k, hk⟩, ?_, ?_, hh0, ?_⟩
  · rw [hkdiv]; rcases hcase with ⟨_, h2⟩ | ⟨_, h1⟩ <;> simp [*]
  · rw [hkdiv]; exact hprod
  · rw [hMdiv]
    interval_cases g <;> omega

/-! ### AP4: Literaturparameter rStation 218 v3, Korollar 3(c) -/

/-- **rStation 218 v3, Korollar 3(c)** (fourier_wren, 24.11.2026), ohne Verschärfung:
Ist x > 0 ein Punkt eines Zyklus der Shortcut-Abbildung mit kleinster Periode n (also das
Paritätswort des Zyklus der Länge n) und ist der Zyklus nichttrivial (1 liegt nicht auf der
Bahn), dann hat jede Verschiebung 0 < h < n mindestens min(24, M(h)) Fehlstellen, wobei
M(h) = n / ggT(h, n) die Ordnung von h in ℤ/n ist. Die Quelle beweist das mit Hercher/Bařina
(2^71) und zertifizierter Intervallarithmetik; hier ist es eine sichtbare Hypothese. -/
def ShortcutShiftBound218 : Prop :=
  ∀ x n : ℕ, 0 < x → 0 < n → sT^[n] x = x → (∀ k, 0 < k → k < n → sT^[k] x ≠ x) →
    (∀ k, sT^[k] x ≠ 1) →
    ∀ h, 0 < h → h < n → min 24 (n / Nat.gcd h n) ≤ shiftMismatch (parityWord x n) h

/-- Positive Startwerte bleiben entlang einer H-Spur positiv. -/
theorem trace_pos {w : List Bool} {x y : ℕ} (h : Trace w x y) (hx : 0 < x) : 0 < y := by
  induction w generalizing x with
  | nil =>
    have hxy : x = y := h
    omega
  | cons c w ih =>
    obtain ⟨x', hs, hw⟩ := h
    apply ih hw
    cases c
    · have hB : 8 * (x' + 1) = 9 * (x + 1) := hs
      omega
    · have hA : 4 * x' = 3 * x := hs
      omega

theorem trace_rotate_pos {u v : List Bool} {x : ℕ} (h : Trace (u ++ v) x x) (hx : 0 < x) :
    ∃ y, 0 < y ∧ Trace (v ++ u) y y := by
  obtain ⟨y, hu, hv⟩ := trace_append.mp h
  exact ⟨y, trace_pos hu hx, trace_append.mpr ⟨x, hv, hu⟩⟩

/-- **Hauptsatz (Issue #1).** Unter dem Literaturparameter `ShortcutShiftBound218` ist für jede
Blockliste l mit zwei disjunkten Rotations-Tauschen UV → VU (`TwoSwapRot l t a e`, beliebige
Blocklänge, beliebige V-Anzahl, Tausch auch über den zyklischen Rand), jede Buchstabenrotation r
und jeden Startwert s > 0 die rotierte Expansion keine geschlossene H-Spur. -/
theorem two_swap_no_cycle_218 (h218 : ShortcutShiftBound218) {l : List Bool} {t a e : ℕ}
    (T : TwoSwapRot l t a e) (r : ℕ) {s : ℕ} (hs : 0 < s) :
    ¬ Trace ((ex l).rotate r) s s := by
  intro htr
  -- zurück auf die unrotierte Expansion
  rw [List.rotate_eq_drop_append_take_mod] at htr
  obtain ⟨y, hy, hcyc⟩ := trace_rotate_pos htr hs
  rw [List.take_append_drop] at hcyc
  -- Shortcut-Bahn von z = 6y + 1
  obtain ⟨hz, hw⟩ := sbits_trace hcyc
  obtain ⟨hmis, ⟨c, hq⟩, hp⟩ := T.shortcut_four
  set W := sbits (ex l)
  set h := (sbits (ex ((l.rotate a).take t))).length
  rw [← hw] at hmis hq
  rw [parityWord_length] at hq
  obtain ⟨hn0, -, -, hprod, hh0, hM⟩ := period_reduction hz hp hmis hq
  set n₀ := Function.minimalPeriod sT (6 * y + 1)
  have hmin : ∀ k, 0 < k → k < n₀ → sT^[k] (6 * y + 1) ≠ 6 * y + 1 :=
    fun k hk hkn => Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod (by omega) hkn
  have hb := h218 (6 * y + 1) n₀ (by omega) hn0 (Function.isPeriodicPt_minimalPeriod _ _)
    hmin (not_reach_one hz (by omega) (by omega)) (h % n₀) (Nat.pos_of_ne_zero hh0)
    (Nat.mod_lt _ hn0)
  have hs4 : shiftMismatch (parityWord (6 * y + 1) n₀) (h % n₀) ≤ 4 := by
    rcases Nat.eq_zero_or_pos (W.length / n₀) with h0 | hpos
    · rw [h0] at hprod; omega
    · nlinarith
  omega

end Collatz414
