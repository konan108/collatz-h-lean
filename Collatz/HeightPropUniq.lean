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

/-! ## Rotationen: Blockwort-Rotation ↔ Blocklisten-Rotation, `LongGap` rotationsinvariant -/

theorem blocksWord_append (A B : List (ℕ × ℕ)) :
    blocksWord (A ++ B) = blocksWord A ++ blocksWord B := by
  induction A with
  | nil => simp [blocksWord]
  | cons p A ih => simp [blocksWord, ih]

/-- Im Wort `B^k A^l` folgt nie ein `false` auf ein `true`. -/
theorem no_true_false (l : ℕ) : ∀ (k : ℕ) (x c : List Bool),
    List.replicate k false ++ List.replicate l true = x ++ c →
    x.getLast? = some true → c.head? = some false → False := by
  intro k
  induction k with
  | zero =>
    intro x c h hx hc
    rw [List.replicate_zero, List.nil_append] at h
    cases c with
    | nil => simp at hc
    | cons a c0 =>
      simp only [List.head?_cons, Option.some.injEq] at hc
      subst hc
      have hm : false ∈ List.replicate l true := by rw [h]; simp
      simp [List.mem_replicate] at hm
  | succ k ih =>
    intro x c h hx hc
    rw [List.replicate_succ, List.cons_append] at h
    cases x with
    | nil => simp at hx
    | cons a x' =>
      rw [List.cons_append, List.cons.injEq] at h
      obtain ⟨ha, h2⟩ := h
      subst ha
      cases x' with
      | nil => simp at hx
      | cons b x'' =>
        rw [List.getLast?_cons_cons] at hx
        exact ih _ c h2 hx hc

/-- Ein Schnitt `x | y` eines Blockworts mit `x` nicht auf B endend und `y` nicht mit A
beginnend liegt auf einer Blockgrenze. -/
theorem blocksWord_split : ∀ (P : List (ℕ × ℕ)) (x y : List Bool), blocksWord P = x ++ y →
    x.getLast? ≠ some false → y.head? ≠ some true →
    ∃ j, x = blocksWord (P.take j) ∧ y = blocksWord (P.drop j)
  | [], x, y, h, _, _ => by
    have h' : x = [] ∧ y = [] := by simpa [blocksWord] using h.symm
    exact ⟨0, by simp [h'.1, blocksWord], by simp [h'.2, blocksWord]⟩
  | p :: P, x, y, h, hxl, hyh => by
    by_cases hx0 : x = []
    · subst hx0
      exact ⟨0, by simp [blocksWord], by simpa using h.symm⟩
    simp only [blocksWord] at h
    rcases List.append_eq_append_iff.mp h with ⟨a', hx, hb⟩ | ⟨c', hR, hy⟩
    · have ha' : a'.getLast? ≠ some false := by
        intro hf; apply hxl; rw [hx, List.getLast?_append, hf]; rfl
      obtain ⟨j, e1, e2⟩ := blocksWord_split P a' y hb ha' hyh
      refine ⟨j + 1, ?_, ?_⟩
      · rw [hx, e1]; simp [blocksWord]
      · rw [List.drop_succ_cons]; exact e2
    · by_cases hc : c' = []
      · subst hc
        refine ⟨1, ?_, ?_⟩
        · rw [List.append_nil] at hR; rw [← hR]; simp [blocksWord]
        · rw [hy]; simp
      · obtain ⟨a, c0, rfl⟩ := List.exists_cons_of_ne_nil hc
        have ha : a = false := by
          cases a with
          | false => rfl
          | true => exfalso; apply hyh; rw [hy]; rfl
        subst ha
        have hxt : x.getLast? = some true := by
          cases hg : x.getLast? with
          | none => exact absurd (List.getLast?_eq_none_iff.mp hg) hx0
          | some b =>
            cases b with
            | false => exact absurd hg hxl
            | true => rfl
        exact (no_true_false p.2 p.1 x (false :: c0) hR hxt rfl).elim

theorem blocksWord_last (P : List (ℕ × ℕ)) (hv : ∀ p ∈ P, 1 ≤ p.1 ∧ 1 ≤ p.2) :
    (blocksWord P).getLast? ≠ some false := by
  induction P with
  | nil => simp [blocksWord]
  | cons p P ih =>
    have ih' := ih (fun q hq => hv q (List.mem_cons_of_mem _ hq))
    intro hf
    rw [blocksWord, List.getLast?_append] at hf
    cases hP' : (blocksWord P).getLast? with
    | some b =>
      rw [hP'] at hf
      have hb : b = false := by simpa using hf
      exact ih' (by rw [hP', hb])
    | none =>
      rw [hP'] at hf
      obtain ⟨n, hn⟩ : ∃ n, p.2 = n + 1 := ⟨p.2 - 1, by have := (hv p (by simp)).2; omega⟩
      rw [hn, List.replicate_succ'] at hf
      simp at hf

/-- Zwei kanonische Blocklisten, deren Blockwörter Rotationen voneinander sind, sind
Rotationen voneinander. -/
theorem rot_blocks (P Q : List (ℕ × ℕ)) (hPc : ∀ p ∈ P, 1 ≤ p.1 ∧ 1 ≤ p.2)
    (hQc : ∀ q ∈ Q, 1 ≤ q.1 ∧ 1 ≤ q.2) (x y : List Bool) (hP : blocksWord P = x ++ y)
    (hQ : blocksWord Q = y ++ x) : ∃ j, Q = P.drop j ++ P.take j := by
  have hxl : x.getLast? ≠ some false := by
    intro hf; apply blocksWord_last Q hQc; rw [hQ, List.getLast?_append, hf]; rfl
  have hyh : y.head? ≠ some true := by
    intro ht
    rcases blocksWord_head Q (fun q hq => (hQc q hq).1) with h | ⟨T, h⟩
    · rw [hQ, List.append_eq_nil_iff] at h; rw [h.1] at ht; simp at ht
    · rw [hQ] at h
      cases y with
      | nil => simp at ht
      | cons a y' =>
        simp only [List.head?_cons, Option.some.injEq] at ht
        simp only [List.cons_append, List.cons.injEq] at h
        rw [ht] at h; exact absurd h.1 (by decide)
  obtain ⟨j, e1, e2⟩ := blocksWord_split P x y hP hxl hyh
  refine ⟨j, blocksWord_inj Q _ hQc ?_ ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact hPc p (List.mem_of_mem_drop h)
    · exact hPc p (List.mem_of_mem_take h)
  · rw [blocksWord_append, ← e1, ← e2]; exact hQ

theorem blockGetD_rotate (P : List (ℕ × ℕ)) (hP : P ≠ []) (r i : ℕ) :
    (P.rotate r).getD (i % P.length) (0, 0) = P.getD ((i + r) % P.length) (0, 0) := by
  have hn : 0 < P.length := List.length_pos_of_ne_nil hP
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_rotate (Nat.mod_lt _ hn), Nat.mod_add_mod]

/-- `LongGap` ist rotationsinvariant. -/
theorem longGap_rotate (P : List (ℕ × ℕ)) (hP : P ≠ []) (K h r : ℕ) (hL : LongGap P K h) :
    LongGap (P.rotate r) K h := by
  unfold LongGap at *
  rw [List.length_rotate]
  intro i hi
  have hn : 0 < P.length := List.length_pos_of_ne_nil hP
  obtain ⟨m, hm⟩ : ∃ m, P.length = m + 1 := ⟨P.length - 1, by omega⟩
  obtain ⟨j, d, hd, hK, hjd⟩ := hL ((i + r) % P.length) (Nat.mod_lt _ hn)
  refine ⟨j + r * m, d, hd, ?_, ?_⟩
  · rw [blockGetD_rotate P hP, show j + r * m + r = j + r * P.length by rw [hm]; ring,
      Nat.add_mul_mod_self_right]
    exact hK
  · have h1 : (j + r * m + d + r) % P.length = (i + r) % P.length := by
      rw [show j + r * m + d + r = (j + d) + r * P.length by rw [hm]; ring,
        Nat.add_mul_mod_self_right, hjd]
    have h2 : (j + r * m + d) % P.length = i % P.length := Nat.ModEq.add_right_cancel' r h1
    rw [h2, Nat.mod_eq_of_lt hi]

theorem longGap_dropTake (P : List (ℕ × ℕ)) (hP : P ≠ []) (K h j : ℕ) (hL : LongGap P K h) :
    LongGap (P.drop j ++ P.take j) K h := by
  by_cases hj : j ≤ P.length
  · rw [← List.rotate_eq_drop_append_take hj]; exact longGap_rotate P hP K h j hL
  · rw [List.drop_eq_nil_of_le (by omega), List.take_of_length_le (by omega), List.nil_append]
    exact hL

/-- **Endsatz (Wortform).** Es genügt `LongGap` für **eine** kanonische Blockdarstellung
`P0` einer Rotation von `w`; alle anderen sind Rotationen davon. -/
theorem no_H_cycle_word (hR : RhinBound1987) (w : List Bool) (s : ℕ) (hs : 0 < s)
    (hw : Trace w s s) (hT : true ∈ w) (hF : false ∈ w) (K h m : ℕ) (hK1 : 1 ≤ K)
    (hh : 1 ≤ h) (hm : 2 * (2 * w.count false + w.count true) ≤ 2 ^ m) (hK0 : K0 m h ≤ K)
    (P0 : List (ℕ × ℕ)) (hP0c : ∀ p ∈ P0, 1 ≤ p.1 ∧ 1 ≤ p.2) (u0 v0 : List Bool)
    (hw0 : w = u0 ++ v0) (h0 : v0 ++ u0 = blocksWord P0) (hgap : LongGap P0 K h) : False := by
  have hTm : true ∈ v0 ++ u0 := by
    rw [hw0] at hT; rw [List.mem_append] at hT ⊢; tauto
  have hpos : 0 < (v0 ++ u0).length := List.length_pos_of_mem hTm
  have hP0 : P0 ≠ [] := by
    rintro rfl; rw [h0] at hTm; simp [blocksWord] at hTm
  refine no_H_cycle_canon hR w s hs hw hT hF K h m hK1 hh hm hK0 ?_
  intro P u v hPc hu hvu
  have hrot : v ++ u = (v0 ++ u0).rotate (v0.length + u.length) := by
    rw [← List.rotate_rotate, List.rotate_append_length_eq, ← hw0, hu,
      List.rotate_append_length_eq]
  set k := (v0.length + u.length) % (v0 ++ u0).length with hk
  have hkle : k ≤ (v0 ++ u0).length := (Nat.mod_lt _ hpos).le
  have hvu' : v ++ u = (v0 ++ u0).drop k ++ (v0 ++ u0).take k := by
    rw [hrot, ← List.rotate_mod, ← hk, List.rotate_eq_drop_append_take hkle]
  obtain ⟨j, hj⟩ := rot_blocks P0 P hP0c hPc ((v0 ++ u0).take k) ((v0 ++ u0).drop k)
    (by rw [← h0, List.take_append_drop]) (by rw [← hvu, hvu'])
  rw [hj]
  exact longGap_dropTake P0 hP0 K h j hgap

end Collatz414
