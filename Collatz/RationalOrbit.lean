module

public import Collatz.Family

set_option linter.style.header false

/-!
# AP4: Positiver rationaler Umlauf von w(u,v) mit eindeutigem Minimum am Schnitt 0

Die affinen Zweige werden über ℚ fortgesetzt: A(x) = 3x/4, B(x) = (9x+1)/8 (`stepQ`),
`runQ w x` läuft das Wort w von links nach rechts ab.

* `runQ_affine`: runQ w x = M·x + C mit M = `slopeQ w`, C = runQ w 0.
* `runQ_blkB`: F_k(x) = runQ (B^k A) x = (3/4)·((9/8)^k·(x+1) − 1);
  F₂(x) = (243x + 51)/256 mit Fixpunkt 51/13.
* `wfam_rational_min`: Ist s > 0 ein Fixpunkt von runQ (w(u,v)), dann gilt v ≥ 1 und jeder
  echte, nichtleere Präfix führt s auf einen Wert > s. Der Schnitt 0 ist also das
  eindeutige Minimum des Umlaufs.
* `wfam_rational_cycle`: Aus M < 1 folgt die Existenz eines solchen positiven Fixpunkts
  s = C/(1 − M).

Betrifft rationale affine Umläufe (keine Legalitäts- oder Ganzzahligkeitsbedingung).
-/

@[expose] public section

namespace Collatz414

/-- Affine Fortsetzung eines H-Schritts über ℚ. -/
def stepQ : Bool → ℚ → ℚ
  | true, x => 3 * x / 4
  | false, x => (9 * x + 1) / 8

/-- Ablauf eines Worts über ℚ. -/
def runQ : List Bool → ℚ → ℚ
  | [], x => x
  | c :: w, x => runQ w (stepQ c x)

/-- Steigung der affinen Wortabbildung. -/
def slopeQ : List Bool → ℚ
  | [] => 1
  | true :: w => 3 / 4 * slopeQ w
  | false :: w => 9 / 8 * slopeQ w

theorem runQ_append (u v : List Bool) (x : ℚ) : runQ (u ++ v) x = runQ v (runQ u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons c u ih => simp only [List.cons_append, runQ, ih]

theorem runQ_affine (w : List Bool) : ∀ x : ℚ, runQ w x = slopeQ w * x + runQ w 0 := by
  induction w with
  | nil => intro x; simp [runQ, slopeQ]
  | cons c w ih =>
    intro x
    cases c with
    | true =>
      simp only [runQ, stepQ, slopeQ]
      rw [ih (3 * x / 4), ih (3 * 0 / 4)]
      ring
    | false =>
      simp only [runQ, stepQ, slopeQ]
      rw [ih ((9 * x + 1) / 8), ih ((9 * 0 + 1) / 8)]
      ring

theorem stepQ_pos (c : Bool) {x : ℚ} (hx : 0 < x) : 0 < stepQ c x := by
  cases c <;> simp only [stepQ] <;> positivity

theorem stepQ_nonneg (c : Bool) {x : ℚ} (hx : 0 ≤ x) : 0 ≤ stepQ c x := by
  cases c <;> simp only [stepQ] <;> positivity

theorem runQ_pos (w : List Bool) : ∀ {x : ℚ}, 0 < x → 0 < runQ w x := by
  induction w with
  | nil => intro x hx; exact hx
  | cons c w ih => intro x hx; exact ih (stepQ_pos c hx)

theorem runQ_nonneg (w : List Bool) : ∀ {x : ℚ}, 0 ≤ x → 0 ≤ runQ w x := by
  induction w with
  | nil => intro x hx; exact hx
  | cons c w ih => intro x hx; exact ih (stepQ_nonneg c hx)

theorem runQ_repB (k : ℕ) : ∀ x : ℚ,
    runQ (List.replicate k false) x = (9 / 8) ^ k * (x + 1) - 1 := by
  induction k with
  | zero => intro x; simp [runQ]
  | succ k ih =>
    intro x
    rw [List.replicate_succ]
    simp only [runQ, stepQ]
    rw [ih]
    ring

theorem runQ_blkB (k : ℕ) (x : ℚ) :
    runQ (blkB k) x = 3 / 4 * ((9 / 8) ^ k * (x + 1) - 1) := by
  rw [blkB, runQ_append, runQ_repB]
  simp only [runQ, stepQ]
  ring

theorem runQ_blkB2 (x : ℚ) : runQ (blkB 2) x = (243 * x + 51) / 256 := by
  rw [runQ_blkB]
  ring

theorem runQ_flat (b : List Bool) : ∀ (n : ℕ) (x : ℚ),
    runQ ((List.replicate n b).flatten) x = (runQ b)^[n] x := by
  intro n
  induction n with
  | zero => intro x; simp [runQ]
  | succ n ih =>
    intro x
    rw [List.replicate_succ, List.flatten_cons, runQ_append, ih,
      Function.iterate_succ_apply]

/-! ### Monotonie der Blöcke -/

theorem blk4_gt {x : ℚ} (hx : 0 ≤ x) : x < runQ (blkB 4) x := by
  rw [runQ_blkB]
  norm_num
  linarith

theorem blk3_gt {x : ℚ} (hx : 0 ≤ x) : x < runQ (blkB 3) x := by
  rw [runQ_blkB]
  norm_num
  linarith

theorem iterate_ge (f : ℚ → ℚ) (hf : ∀ x, 0 ≤ x → x ≤ f x) :
    ∀ (n : ℕ) (x : ℚ), 0 ≤ x → x ≤ f^[n] x := by
  intro n
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    rw [Function.iterate_succ_apply]
    have h1 := hf x hx
    exact le_trans h1 (ih (f x) (le_trans hx h1))

theorem blk2_iter (n : ℕ) : ∀ x : ℚ,
    (runQ (blkB 2))^[n] x - 51 / 13 = (243 / 256) ^ n * (x - 51 / 13) := by
  induction n with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    rw [Function.iterate_succ_apply, ih, runQ_blkB2]
    ring

theorem lam_pow_lt (i n : ℕ) (h : i < n) : ((243:ℚ) / 256) ^ n < (243 / 256) ^ i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hp := pow_pos (show (0:ℚ) < 243 / 256 by norm_num) n
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
    · calc ((243:ℚ) / 256) ^ (n + 1) = (243 / 256) ^ n * (243 / 256) := pow_succ _ _
        _ < (243 / 256) ^ n := by nlinarith
        _ < (243 / 256) ^ i := ih h'
    · subst h'
      rw [pow_succ]
      nlinarith

/-! ### Präfixe oberhalb von s -/

/-- Alle nichtleeren Präfixe von w führen x auf einen Wert > s. -/
def AllAbove (s : ℚ) (w : List Bool) (x : ℚ) : Prop :=
  ∀ w₁ w₂, w₁ ++ w₂ = w → w₁ ≠ [] → s < runQ w₁ x

theorem allAbove_nil (s x : ℚ) : AllAbove s [] x := by
  intro w₁ w₂ h hne
  exact absurd (List.append_eq_nil_iff.mp h).1 hne

theorem allAbove_append {s x : ℚ} {p q : List Bool} (hp : AllAbove s p x)
    (hq : AllAbove s q (runQ p x)) : AllAbove s (p ++ q) x := by
  intro w₁ w₂ h hne
  rcases List.append_eq_append_iff.mp h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · exact hp w₁ a' h1.symm hne
  · rw [h1, runQ_append]
    cases c' with
    | nil =>
      have hpne : p ≠ [] := by
        intro hp0
        apply hne
        rw [h1, hp0]
        rfl
      have := hp p [] (by simp) hpne
      simpa [runQ] using this
    | cons a t => exact hq (a :: t) w₂ h2.symm (by simp)

theorem allAbove_single {s y : ℚ} {c : Bool} (h : s < stepQ c y) : AllAbove s [c] y := by
  intro w₁ w₂ hw hne
  cases w₁ with
  | nil => exact absurd rfl hne
  | cons a t =>
    simp only [List.cons_append, List.cons.injEq, List.append_eq_nil_iff] at hw
    obtain ⟨rfl, rfl, rfl⟩ := hw
    simpa [runQ] using h

theorem allAbove_repB {s : ℚ} : ∀ (k : ℕ) {z : ℚ}, s ≤ z → 0 ≤ z →
    AllAbove s (List.replicate k false) z := by
  intro k
  induction k with
  | zero => intro z _ _; exact allAbove_nil s z
  | succ k ih =>
    intro z hz hz0
    have hstep : z < stepQ false z := by simp only [stepQ]; linarith
    rw [List.replicate_succ, show false :: List.replicate k false =
      [false] ++ List.replicate k false from rfl]
    exact allAbove_append (allAbove_single (lt_of_le_of_lt hz hstep))
      (by simpa [runQ] using ih (le_trans hz hstep.le) (stepQ_nonneg false hz0))

theorem allAbove_blk {s z : ℚ} (k : ℕ) (hz : s ≤ z) (hz0 : 0 ≤ z)
    (hF : s < runQ (blkB k) z) : AllAbove s (blkB k) z := by
  rw [blkB]
  refine allAbove_append (allAbove_repB k hz hz0) (allAbove_single ?_)
  rw [blkB, runQ_append] at hF
  simpa [runQ] using hF

theorem allAbove_flat {s : ℚ} (b : List Bool)
    (hb : ∀ z, s ≤ z → 0 ≤ z → s < runQ b z → AllAbove s b z)
    (hnn : ∀ z, 0 ≤ z → 0 ≤ runQ b z) :
    ∀ (n : ℕ) (z : ℚ), s ≤ z → 0 ≤ z → (∀ i < n, s < (runQ b)^[i + 1] z) →
      AllAbove s ((List.replicate n b).flatten) z := by
  intro n
  induction n with
  | zero => intro z _ _ _; simpa using allAbove_nil s z
  | succ n ih =>
    intro z hz hz0 h
    rw [List.replicate_succ, List.flatten_cons]
    have h0 : s < runQ b z := by simpa using h 0 (by omega)
    refine allAbove_append (hb z hz hz0 h0) (ih (runQ b z) h0.le (hnn z hz0) ?_)
    intro i hi
    have := h (i + 1) (by omega)
    rwa [Function.iterate_succ_apply] at this

theorem proper_blk2 {s z : ℚ} (hz : s < z) (hz0 : 0 ≤ z) :
    ∀ w₁ w₂, w₁ ++ w₂ = blkB 2 → w₁ ≠ [] → w₂ ≠ [] → s < runQ w₁ z := by
  intro w₁ w₂ h hne hne2
  rw [blkB] at h
  rcases List.append_eq_append_iff.mp h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · exact allAbove_repB 2 hz.le hz0 w₁ a' h1.symm hne
  · cases c' with
    | nil =>
      exact allAbove_repB 2 hz.le hz0 w₁ [] (by rw [h1]; simp) hne
    | cons a t =>
      have hl := congrArg List.length h2
      simp only [List.length_cons, List.length_nil, List.cons_append, List.length_append] at hl
      exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hne2

/-! ### Hauptsatz AP4 -/

theorem wfam_rational_min (u v : ℕ) {s : ℚ} (hs : 0 < s) (hfix : runQ (wfam u v) s = s) :
    1 ≤ v ∧ ∀ w₁ w₂, w₁ ++ w₂ = wfam u v → w₁ ≠ [] → w₂ ≠ [] → s < runQ w₁ s := by
  have hw : runQ (wfam u v) s =
      (runQ (blkB 2))^[v] ((runQ (blkB 3))^[u] (runQ (blkB 4) s)) := by
    rw [wfam, runQ_append, runQ_append, runQ_flat, runQ_flat]
  have h1 : s < runQ (blkB 4) s := blk4_gt hs.le
  have hy : runQ (blkB 4) s ≤ (runQ (blkB 3))^[u] (runQ (blkB 4) s) :=
    iterate_ge _ (fun x hx => (blk3_gt hx).le) u _ (le_trans hs.le h1.le)
  set y := (runQ (blkB 3))^[u] (runQ (blkB 4) s) with hydef
  have hsy : s < y := lt_of_lt_of_le h1 hy
  have hfix' : (runQ (blkB 2))^[v] y = s := by rw [← hw]; exact hfix
  -- v ≥ 1
  have hv : 1 ≤ v := by
    by_contra hv0
    have h0 : v = 0 := by omega
    rw [h0, Function.iterate_zero_apply] at hfix'
    exact absurd hfix' (ne_of_gt hsy)
  -- y liegt oberhalb von 51/13
  have hsv := blk2_iter v y
  rw [hfix'] at hsv
  have hg : 0 < y - 51 / 13 := by
    by_contra hg
    rw [not_lt] at hg
    have hl : ((243:ℚ) / 256) ^ v ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hl0 : (0:ℚ) ≤ (243 / 256) ^ v := by positivity
    have : (243 / 256) ^ v * (y - 51 / 13) ≥ y - 51 / 13 := by nlinarith
    linarith
  -- Werte der F₂-Phase
  have hdec : ∀ i < v, s < (runQ (blkB 2))^[i] y := by
    intro i hi
    have hi' := blk2_iter i y
    have hlt := lam_pow_lt i v hi
    nlinarith
  -- Zerlegung w = W' ++ blkB 2
  obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
  have hsplit : wfam u (v' + 1) = (blkB 4 ++ (List.replicate u (blkB 3)).flatten ++
      (List.replicate v' (blkB 2)).flatten) ++ blkB 2 := by
    rw [wfam, List.replicate_succ', List.flatten_append]
    simp
  have hW' : AllAbove s (blkB 4 ++ (List.replicate u (blkB 3)).flatten ++
      (List.replicate v' (blkB 2)).flatten) s := by
    refine allAbove_append (allAbove_append (allAbove_blk 4 le_rfl hs.le h1) ?_) ?_
    · refine allAbove_flat (blkB 3) (fun z hz hz0 hF => allAbove_blk 3 hz hz0 hF)
        (fun z hz0 => runQ_nonneg _ hz0) u _ h1.le (le_trans hs.le h1.le) ?_
      intro i _
      have := iterate_ge _ (fun x hx => (blk3_gt hx).le) (i + 1) _ (le_trans hs.le h1.le)
      exact lt_of_lt_of_le h1 this
    · rw [runQ_append, runQ_flat]
      refine allAbove_flat (blkB 2) (fun z hz hz0 hF => allAbove_blk 2 hz hz0 hF)
        (fun z hz0 => runQ_nonneg _ hz0) v' _ hsy.le (le_trans hs.le hsy.le) ?_
      intro i hi
      exact hdec (i + 1) (by omega)
  have hzlast : s < runQ (blkB 4 ++ (List.replicate u (blkB 3)).flatten ++
      (List.replicate v' (blkB 2)).flatten) s := by
    rw [runQ_append, runQ_append, runQ_flat, runQ_flat]
    exact hdec v' (by omega)
  refine ⟨hv, ?_⟩
  intro w₁ w₂ h hne hne2
  rw [hsplit] at h
  rcases List.append_eq_append_iff.mp h with ⟨a', h1', h2'⟩ | ⟨c', h1', h2'⟩
  · exact hW' w₁ a' h1'.symm hne
  · rw [h1', runQ_append]
    cases c' with
    | nil =>
      simpa [runQ] using hzlast
    | cons a t =>
      exact proper_blk2 hzlast (runQ_nonneg _ hs.le) (a :: t) w₂ h2'.symm (by simp) hne2

/-- Unter M < 1 existiert der positive rationale Umlauf; sein Minimum liegt eindeutig am
Schnitt 0. -/
theorem wfam_rational_cycle (u v : ℕ) (hM : slopeQ (wfam u v) < 1) :
    ∃ s : ℚ, 0 < s ∧ runQ (wfam u v) s = s ∧ 1 ≤ v ∧
      ∀ w₁ w₂, w₁ ++ w₂ = wfam u v → w₁ ≠ [] → w₂ ≠ [] → s < runQ w₁ s := by
  have hC : 0 < runQ (wfam u v) 0 := by
    rw [wfam, blkB, List.replicate_succ]
    simp only [List.cons_append, runQ, stepQ]
    exact runQ_pos _ (by norm_num)
  have h1M : 0 < 1 - slopeQ (wfam u v) := by linarith
  have hne : 1 - slopeQ (wfam u v) ≠ 0 := ne_of_gt h1M
  refine ⟨runQ (wfam u v) 0 / (1 - slopeQ (wfam u v)), div_pos hC h1M, ?_, ?_⟩
  · rw [runQ_affine (wfam u v) (runQ (wfam u v) 0 / (1 - slopeQ (wfam u v)))]
    field_simp
    ring
  · have hfix : runQ (wfam u v) (runQ (wfam u v) 0 / (1 - slopeQ (wfam u v))) =
        runQ (wfam u v) 0 / (1 - slopeQ (wfam u v)) := by
      rw [runQ_affine (wfam u v) (runQ (wfam u v) 0 / (1 - slopeQ (wfam u v)))]
      field_simp
      ring
    exact wfam_rational_min u v (div_pos hC h1M) hfix

end Collatz414
