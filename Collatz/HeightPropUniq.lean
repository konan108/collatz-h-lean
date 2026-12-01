module

public import Mathlib
public import Collatz.HeightPropBig

set_option linter.style.header false

/-!
# Höhenfortpflanzung, Teil 7: Eindeutigkeit der Blockdarstellung

* `blocksWord_inj`: `blocksWord` ist auf Blocklisten mit `k ≥ 1` und `l ≥ 1` injektiv.
* `cycle_word_blocks_pos`: wie `cycle_word_blocks`, aber mit `k, l ≥ 1` in jedem Block.
* `no_H_cycle_canon`: Endsatz, dessen `LongGap`-Voraussetzung nur noch für **kanonische**
  Blocklisten (`k, l ≥ 1`) verlangt wird.

Keine Axiome, kein sorry.
-/

@[expose] public section

namespace Collatz414

theorem rep_false_true_cancel {a a' : ℕ} {X X' : List Bool}
    (h : List.replicate a false ++ true :: X = List.replicate a' false ++ true :: X') :
    a = a' ∧ X = X' := by
  induction a generalizing a' with
  | zero =>
    cases a' with
    | zero => simpa using h
    | succ a' => simp [List.replicate_succ] at h
  | succ a ih =>
    cases a' with
    | zero => simp [List.replicate_succ] at h
    | succ a' =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := ih h
      exact ⟨by omega, h2⟩

theorem rep_true_cancel {b b' : ℕ} {R R' : List Bool}
    (hR : R = [] ∨ ∃ T, R = false :: T) (hR' : R' = [] ∨ ∃ T, R' = false :: T)
    (h : List.replicate b true ++ R = List.replicate b' true ++ R') : b = b' ∧ R = R' := by
  induction b generalizing b' with
  | zero =>
    cases b' with
    | zero => simpa using h
    | succ b' =>
      rcases hR with rfl | ⟨T, rfl⟩ <;> simp [List.replicate_succ] at h
  | succ b ih =>
    cases b' with
    | zero =>
      rcases hR' with rfl | ⟨T, rfl⟩ <;> simp [List.replicate_succ] at h
    | succ b' =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := ih h
      exact ⟨by omega, h2⟩

theorem block_cancel {a b a' b' : ℕ} {R R' : List Bool} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ha' : 1 ≤ a') (hb' : 1 ≤ b') (hR : R = [] ∨ ∃ T, R = false :: T)
    (hR' : R' = [] ∨ ∃ T, R' = false :: T)
    (h : List.replicate a false ++ List.replicate b true ++ R =
      List.replicate a' false ++ List.replicate b' true ++ R') :
    a = a' ∧ b = b' ∧ R = R' := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ c', b' = c' + 1 := ⟨b' - 1, by omega⟩
  have h' : List.replicate a false ++ true :: (List.replicate c true ++ R) =
      List.replicate a' false ++ true :: (List.replicate c' true ++ R') := by
    simpa [List.replicate_succ, List.append_assoc] using h
  obtain ⟨e1, e2⟩ := rep_false_true_cancel h'
  obtain ⟨e3, e4⟩ := rep_true_cancel hR hR' e2
  exact ⟨e1, by omega, e4⟩

theorem blocksWord_head (P : List (ℕ × ℕ)) (hv : ∀ p ∈ P, 1 ≤ p.1) :
    blocksWord P = [] ∨ ∃ T, blocksWord P = false :: T := by
  cases P with
  | nil => left; rfl
  | cons p P =>
    right
    obtain ⟨n, hn⟩ : ∃ n, p.1 = n + 1 := ⟨p.1 - 1, by have := hv p (by simp); omega⟩
    exact ⟨List.replicate n false ++ List.replicate p.2 true ++ blocksWord P,
      by simp [blocksWord, hn, List.replicate_succ]⟩

/-- `blocksWord` ist auf kanonischen Blocklisten (`k ≥ 1`, `l ≥ 1`) injektiv. -/
theorem blocksWord_inj : ∀ (P Q : List (ℕ × ℕ)), (∀ p ∈ P, 1 ≤ p.1 ∧ 1 ≤ p.2) →
    (∀ q ∈ Q, 1 ≤ q.1 ∧ 1 ≤ q.2) → blocksWord P = blocksWord Q → P = Q
  | [], [], _, _, _ => rfl
  | [], q :: Q, _, hQ, h => by
    exfalso
    have h1 := (hQ q (by simp)).1
    have := congrArg List.length h
    simp only [blocksWord, List.length_append, List.length_replicate, List.length_nil] at this
    omega
  | p :: P, [], hP, _, h => by
    exfalso
    have h1 := (hP p (by simp)).1
    have := congrArg List.length h
    simp only [blocksWord, List.length_append, List.length_replicate, List.length_nil] at this
    omega
  | p :: P, q :: Q, hP, hQ, h => by
    have hPh := blocksWord_head P (fun x hx => (hP x (List.mem_cons_of_mem _ hx)).1)
    have hQh := blocksWord_head Q (fun x hx => (hQ x (List.mem_cons_of_mem _ hx)).1)
    simp only [blocksWord] at h
    obtain ⟨e1, e2, e3⟩ := block_cancel (hP p (by simp)).1 (hP p (by simp)).2
      (hQ q (by simp)).1 (hQ q (by simp)).2 hPh hQh h
    have e4 := blocksWord_inj P Q (fun x hx => hP x (List.mem_cons_of_mem _ hx))
      (fun x hx => hQ x (List.mem_cons_of_mem _ hx)) e3
    rw [Prod.ext e1 e2, e4]

/-- Jeder geschlossene positive H-Pfad mit A und B hat eine Rotation als **kanonisches**
Blockwort. -/
theorem cycle_word_blocks_pos (w : List Bool) (s : ℕ) (hs : 0 < s) (hw : Trace w s s)
    (hT : true ∈ w) (hF : false ∈ w) :
    ∃ (u v : List Bool) (P : List (ℕ × ℕ)) (s' : ℕ), w = u ++ v ∧ P ≠ [] ∧
      (∀ p ∈ P, 1 ≤ p.1 ∧ 1 ≤ p.2) ∧ v ++ u = blocksWord P ∧ 0 < s' ∧
      Trace (blocksWord P) s' s' := by
  obtain ⟨u, v, hw', w', hvu, hend⟩ := rotate_word w hT hF
  obtain ⟨P, hv, hP, hPe⟩ := blocks_of_word_pos w' hend
  have h1 : Trace (u ++ v) s s := by rw [← hw']; exact hw
  obtain ⟨s', hu, hv'⟩ := trace_append.mp h1
  have hc : Trace (v ++ u) s' s' := trace_append.mpr ⟨s, hv', hu⟩
  refine ⟨u, v, P, s', hw', hP, hv, ?_, trace_pos u s s' hu hs, ?_⟩
  · rw [hvu]; exact hPe
  · rw [← hPe, ← hvu]; exact hc

/-- **Endsatz (kanonisch).** Wie `no_H_cycle_of_K0`, aber `LongGap` nur für Blocklisten mit
`k, l ≥ 1` verlangt. -/
theorem no_H_cycle_canon (hR : RhinBound1987) (w : List Bool) (s : ℕ) (hs : 0 < s)
    (hw : Trace w s s) (hT : true ∈ w) (hF : false ∈ w) (K h m : ℕ) (hK1 : 1 ≤ K)
    (hh : 1 ≤ h) (hm : 2 * (2 * w.count false + w.count true) ≤ 2 ^ m) (hK0 : K0 m h ≤ K)
    (hgap : ∀ (P : List (ℕ × ℕ)) (u v : List Bool), (∀ p ∈ P, 1 ≤ p.1 ∧ 1 ≤ p.2) →
      w = u ++ v → v ++ u = blocksWord P → LongGap P K h) : False := by
  obtain ⟨u, v, P, s', hw', hP, hv, hPe, hs', hTr⟩ := cycle_word_blocks_pos w s hs hw hT hF
  exact no_cycle_blocks hR P hP (fun p hp => (hv p hp).1) s' hs' hTr K h hK1 hh
    (hgap P u v hv hw' hPe)
    (bigEnough_of_K0 P K h _ m hK1 (blockQ_of_rot w u v P hw' hPe).le hm hK0)

end Collatz414
