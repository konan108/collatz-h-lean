module

public import Mathlib
public import Collatz.HMap
public import Collatz.HeightPropFloor

set_option linter.style.header false

/-!
# Höhenfortpflanzung, Teil 5: von H-Zyklen (Trace-Wörtern) zu Blockfolgen

* `blocksWord P`: das Wort `B^k₀ A^l₀ B^k₁ A^l₁ …` zu einer Blockliste `P`.
* `bRun_iff_trace`, `aRun_iff_trace`: `BRun`/`ARun` sind `Trace` über `replicate`.
* `blocks_of_word`: ein Wort `false :: w'`, das auf `true` endet, ist ein Blockwort (`k ≥ 1`).
* `blocks_trace`: ein geschlossener Trace über einem Blockwort liefert Folgen `x y k l`.
* `no_cycle_blocks`: Ausschluss für Blockwörter unter `RhinBound1987` (Hypothese) und
  `hlong`/`hbig` (Voraussetzungen des Satzes).

Keine Axiome, kein sorry.
-/

@[expose] public section

namespace Collatz414

/-- Blockwort `B^k₀ A^l₀ B^k₁ A^l₁ …` (`false` = B, `true` = A). -/
def blocksWord : List (ℕ × ℕ) → List Bool
  | [] => []
  | p :: P => List.replicate p.1 false ++ List.replicate p.2 true ++ blocksWord P

/-- Das Wort endet auf `true` (A). -/
def endsT : List Bool → Prop
  | [] => False
  | [b] => b = true
  | _ :: c :: r => endsT (c :: r)

theorem endsT_cons {a : Bool} {w : List Bool} (h : endsT (a :: w)) :
    (w = [] ∧ a = true) ∨ endsT w := by
  cases w with
  | nil => left; exact ⟨rfl, by simpa [endsT] using h⟩
  | cons c r => right; simpa [endsT] using h

theorem bRun_iff_trace : ∀ (k x z : ℕ), BRun k x z ↔ Trace (List.replicate k false) x z
  | 0, x, z => by simp [BRun, Trace, eq_comm]
  | k + 1, x, z => by
    simp only [BRun, List.replicate_succ, Trace]
    constructor
    · rintro ⟨y, hy, hr⟩
      exact ⟨y, by show B x y; unfold B; omega, (bRun_iff_trace k y z).mp hr⟩
    · rintro ⟨y, hy, hr⟩
      have hy' : B x y := hy
      unfold B at hy'
      exact ⟨y, by omega, (bRun_iff_trace k y z).mpr hr⟩

theorem aRun_iff_trace : ∀ (l y z : ℕ), ARun l y z ↔ Trace (List.replicate l true) y z
  | 0, x, z => by simp [ARun, Trace, eq_comm]
  | l + 1, y, z => by
    simp only [ARun, List.replicate_succ, Trace]
    constructor
    · rintro ⟨x, hx, hr⟩
      exact ⟨x, hx, (aRun_iff_trace l x z).mp hr⟩
    · rintro ⟨x, hx, hr⟩
      exact ⟨x, hx, (aRun_iff_trace l x z).mpr hr⟩

/-- Zerlegung in Blöcke (zwei verschränkte Aussagen, starke Induktion über die Länge). -/
theorem blocks_aux : ∀ n (w : List Bool), w.length = n →
    (∀ k l : ℕ, 1 ≤ k → (w = [] ∨ endsT w) →
      ∃ P, (∀ p ∈ P, 1 ≤ p.1) ∧
        List.replicate k false ++ List.replicate l true ++ w = blocksWord P) ∧
    (∀ k : ℕ, 1 ≤ k → endsT w →
      ∃ P, (∀ p ∈ P, 1 ≤ p.1) ∧ List.replicate k false ++ w = blocksWord P) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw
    cases w with
    | nil =>
      refine ⟨fun k l hk _ => ⟨[(k, l)], ?_, ?_⟩, fun k hk he => absurd he (by simp [endsT])⟩
      · intro p hp
        simp only [List.mem_singleton] at hp
        subst hp
        exact hk
      · simp [blocksWord]
    | cons a w' =>
      have hlt : w'.length < n := by simp at hw; omega
      obtain ⟨ihT, ihU⟩ := ih w'.length hlt w' rfl
      cases a with
      | true =>
        refine ⟨fun k l hk hend => ?_, fun k hk he => ?_⟩
        · have hw' : w' = [] ∨ endsT w' := by
            rcases hend with h | h
            · exact absurd h (List.cons_ne_nil _ _)
            · rcases endsT_cons h with ⟨h1, _⟩ | h1
              · exact Or.inl h1
              · exact Or.inr h1
          obtain ⟨P, hv, he⟩ := ihT k (l + 1) hk hw'
          exact ⟨P, hv, by rw [← he]; simp [List.replicate_succ', List.append_assoc]⟩
        · have hw' : w' = [] ∨ endsT w' := by
            rcases endsT_cons he with ⟨h1, _⟩ | h1
            · exact Or.inl h1
            · exact Or.inr h1
          obtain ⟨P, hv, he'⟩ := ihT k 1 hk hw'
          exact ⟨P, hv, by rw [← he']; simp [List.append_assoc]⟩
      | false =>
        refine ⟨fun k l hk hend => ?_, fun k hk he => ?_⟩
        · have hend' : endsT w' := by
            rcases hend with h | h
            · exact absurd h (List.cons_ne_nil _ _)
            · rcases endsT_cons h with ⟨_, h2⟩ | h1
              · exact absurd h2 (by decide)
              · exact h1
          obtain ⟨P', hv, he'⟩ := ihU 1 le_rfl hend'
          refine ⟨(k, l) :: P', ?_, ?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · exact hk
            · exact hv p hp
          · show _ = List.replicate k false ++ List.replicate l true ++ blocksWord P'
            rw [← he']
            simp
        · have hend' : endsT w' := by
            rcases endsT_cons he with ⟨_, h2⟩ | h1
            · exact absurd h2 (by decide)
            · exact h1
          obtain ⟨P, hv, he'⟩ := ihU (k + 1) (by omega) hend'
          exact ⟨P, hv, by rw [← he']; simp [List.replicate_succ', List.append_assoc]⟩

theorem blocks_of_word (w' : List Bool) (h : endsT (false :: w')) :
    ∃ P : List (ℕ × ℕ), (∀ p ∈ P, 1 ≤ p.1) ∧ P ≠ [] ∧ false :: w' = blocksWord P := by
  have hend' : endsT w' := by
    rcases endsT_cons h with ⟨_, h2⟩ | h1
    · exact absurd h2 (by decide)
    · exact h1
  obtain ⟨P, hv, he⟩ := (blocks_aux _ w' rfl).2 1 le_rfl hend'
  refine ⟨P, hv, ?_, by simpa using he⟩
  rintro rfl
  simp [blocksWord] at he

/-- Ein geschlossener Trace über einem Blockwort liefert Folgen `x y k l`. -/
theorem blocks_trace : ∀ (P : List (ℕ × ℕ)), (∀ p ∈ P, 1 ≤ p.1) → ∀ s t : ℕ,
    Trace (blocksWord P) s t →
    ∃ x y k l : ℕ → ℕ, x 0 = s ∧ x P.length = t ∧
      ∀ i < P.length, k i = (P.getD i (0, 0)).1 ∧ l i = (P.getD i (0, 0)).2 ∧
        BRun (k i) (x i) (y i) ∧ ARun (l i) (y i) (x (i + 1))
  | [], _, s, t, h => by
    refine ⟨fun _ => s, fun _ => s, fun _ => 0, fun _ => 0, rfl, ?_, by simp⟩
    simpa [blocksWord, Trace] using h
  | p :: P, hv, s, t, h => by
    have h' : Trace (List.replicate p.1 false ++ List.replicate p.2 true ++ blocksWord P) s t := h
    obtain ⟨x1, h12, h3⟩ := trace_append.mp h'
    obtain ⟨y0, h1, h2⟩ := trace_append.mp h12
    obtain ⟨x', y', k', l', hx0, hxn, hall⟩ :=
      blocks_trace P (fun q hq => hv q (List.mem_cons_of_mem _ hq)) x1 t h3
    refine ⟨fun i => match i with | 0 => s | i + 1 => x' i,
      fun i => match i with | 0 => y0 | i + 1 => y' i,
      fun i => match i with | 0 => p.1 | i + 1 => k' i,
      fun i => match i with | 0 => p.2 | i + 1 => l' i, rfl, hxn, ?_⟩
    intro i hi
    cases i with
    | zero =>
      refine ⟨by simp, by simp, (bRun_iff_trace _ _ _).mpr h1, ?_⟩
      show ARun p.2 y0 (x' 0)
      rw [hx0]
      exact (aRun_iff_trace _ _ _).mpr h2
    | succ i =>
      obtain ⟨hk, hl, hb, ha⟩ := hall i (by simpa using hi)
      exact ⟨by simpa [List.getD_cons_succ] using hk, by simpa [List.getD_cons_succ] using hl,
        hb, ha⟩

theorem getD_mem {P : List (ℕ × ℕ)} {j : ℕ} (hj : j < P.length) : P.getD j (0, 0) ∈ P := by
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj

/-- Ausschluss für ein geschlossenes Blockwort `P` (`n = P.length` Blöcke).
`hlong`: jedes Tal liegt höchstens `h` Blöcke hinter einem Block mit `k ≥ K` (zyklisch). -/
theorem no_cycle_blocks (hR : RhinBound1987) (P : List (ℕ × ℕ)) (hP : P ≠ [])
    (hv : ∀ p ∈ P, 1 ≤ p.1) (s : ℕ) (hs : 0 < s) (hT : Trace (blocksWord P) s s)
    (K h : ℕ) (hK1 : 1 ≤ K) (hh : 1 ≤ h)
    (hlong : ∀ i < P.length, ∃ j d, d ≤ h ∧ K ≤ (P.getD (j % P.length) (0, 0)).1 ∧
      (j + d) % P.length = i)
    (hbig : (((2 * (2 * (∑ i ∈ Finset.range P.length, (P.getD i (0, 0)).1) +
        (∑ i ∈ Finset.range P.length, (P.getD i (0, 0)).2)) : ℕ) : ℝ) ^ (14.3 : ℝ))
      ≤ ((9 : ℝ) ^ K - 1) ^ ((Real.logb 4 3) ^ h)) : False := by
  have hn0 : 0 < P.length := by
    cases P with
    | nil => exact absurd rfl hP
    | cons => simp
  obtain ⟨x, y, k, l, hx0, hxn, hall⟩ := blocks_trace P hv s s hT
  have hpos : ∀ i, i ≤ P.length → 0 < x i := by
    intro i
    induction i with
    | zero => intro _; rw [hx0]; exact hs
    | succ i ih =>
      intro hi
      have hx := ih (by omega)
      obtain ⟨_, _, hb, ha⟩ := hall i (by omega)
      have hy : 0 < y i := lt_of_lt_of_le hx (bRun_le _ _ _ hb)
      have hm := aRun_mul _ _ _ ha
      rcases Nat.eq_zero_or_pos (x (i + 1)) with h0 | h0
      · have h3 : 0 < 3 ^ (l i) * y i := Nat.mul_pos (by positivity) hy
        rw [← hm, h0, mul_zero] at h3
        exact absurd h3 (lt_irrefl 0)
      · exact h0
  have hsk : ∑ i ∈ Finset.range P.length, k (i % P.length)
      = ∑ i ∈ Finset.range P.length, (P.getD i (0, 0)).1 := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' := Finset.mem_range.mp hi
    rw [Nat.mod_eq_of_lt hi']
    exact (hall i hi').1
  have hsl : ∑ i ∈ Finset.range P.length, l (i % P.length)
      = ∑ i ∈ Finset.range P.length, (P.getD i (0, 0)).2 := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' := Finset.mem_range.mp hi
    rw [Nat.mod_eq_of_lt hi']
    exact (hall i hi').2.1
  refine no_cycle_of_long_runs_q hR P.length hn0 (fun i => x (i % P.length))
    (fun i => y (i % P.length)) (fun i => k (i % P.length)) (fun i => l (i % P.length))
    ?_ ?_ ?_ ?_ ?_ K h hK1 hh ?_ ?_
  · intro i
    exact (hall (i % P.length) (Nat.mod_lt _ hn0)).2.2.1
  · intro i
    have hi := Nat.mod_lt i hn0
    obtain ⟨_, _, _, ha⟩ := hall (i % P.length) hi
    have e0 : (i + 1) % P.length = (i % P.length + 1) % P.length := (Nat.mod_add_mod i _ 1).symm
    have e : x ((i + 1) % P.length) = x (i % P.length + 1) := by
      rw [e0]
      by_cases hlt : i % P.length + 1 < P.length
      · rw [Nat.mod_eq_of_lt hlt]
      · have hq : i % P.length + 1 = P.length := by omega
        rw [hq, Nat.mod_self, hx0, hxn]
    show ARun (l (i % P.length)) (y (i % P.length)) (x ((i + 1) % P.length))
    rw [e]
    exact ha
  · intro i
    have hi := Nat.mod_lt i hn0
    have := (hall (i % P.length) hi).1
    have hm := hv _ (getD_mem hi)
    show 1 ≤ k (i % P.length)
    rw [this]
    exact hm
  · show x (P.length % P.length) = x (0 % P.length)
    simp
  · intro i
    exact hpos _ (Nat.mod_lt _ hn0).le
  · intro i hi
    obtain ⟨j, d, hd, hKj, hji⟩ := hlong i hi
    refine ⟨j, d, hd, ?_, ?_⟩
    · show K ≤ k (j % P.length)
      rw [(hall (j % P.length) (Nat.mod_lt _ hn0)).1]
      exact hKj
    · show x ((j + d) % P.length) = x (i % P.length)
      rw [hji, Nat.mod_eq_of_lt hi]
  · beta_reduce
    rw [hsk, hsl]
    exact hbig

end Collatz414
