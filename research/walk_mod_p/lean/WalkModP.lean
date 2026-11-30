module

public import CollatzLean.Binomial
public import Mathlib.Tactic.Linarith
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.GCongr

@[expose] public section

namespace WalkModP
open Finset Collatz

/-- The endpoint and weight together determine the word on a fixed length. -/
theorem beta_injective_on_weight {u v : List Bool}
    (hl : u.length = v.length) (hk : ones u = ones v) (hb : beta u = beta v) : u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons a u ih =>
    cases v with
    | nil => simp at hl
    | cons b v =>
      have hodd (w : List Bool) : (3 : ℤ) ^ ones w % 2 = 1 := by
        generalize ones w = k
        induction k with
        | zero => decide
        | succ k ih => rw [pow_succ]; omega
      cases a <;> cases b
      · simp only [beta, bit, Bool.false_eq_true, ↓reduceIte, Int.zero_mul, Int.zero_add] at hb
        congr 1
        apply ih (by simpa using hl) (by simpa [ones_cons] using hk)
        omega
      · simp [beta, bit] at hb
        have := hodd v
        omega
      · simp [beta, bit] at hb
        have := hodd u
        omega
      · have he : ones u = ones v := by simpa [ones_cons] using hk
        simp [beta, bit, he] at hb
        congr 1
        exact ih (by simpa using hl) he (by omega)

/-- Bernoulli mass of an event in the k-slice, without division by an atom.
    This holds for every endpoint event, in particular for beta modulo p. -/
theorem slice_mass (n k : ℕ) (g : ℝ) (event : List Bool → Prop) [DecidablePred event] :
    (∑ w ∈ (words n k).filter event, g ^ ones w * (1-g) ^ (n-ones w)) =
      (((words n k).filter event).card : ℝ) * (g^k * (1-g)^(n-k)) := by
  calc
    _ = ∑ _w ∈ (words n k).filter event, g^k * (1-g)^(n-k) := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [(mem_words.mp (Finset.mem_filter.mp hw).1).2]
    _ = _ := by simp

/-- A1 support test: any concentrated set of words gives a small set of endpoints.
    'close' is the upper event inequality implied by TV at most eps. -/
theorem support_test {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β)
    (mass : Finset β → ℝ) (p eps tail : ℝ) (hp : 0 < p)
    (concentrated : 1 - tail ≤ mass (s.image f))
    (close : ∀ t, mass t ≤ (t.card : ℝ)/p + eps) :
    1 - tail - (s.card : ℝ)/p ≤ eps := by
  have hc : ((s.image f).card : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast Finset.card_image_le
  have h := (close (s.image f)).trans (add_le_add (div_le_div_of_nonneg_right hc hp.le) (le_refl eps))
  linarith


/-- The binomial expectation, evaluated directly by adjoining independent bits. -/
noncomputable def countMean (g : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | n+1, f => (1-g)*countMean g n f + g*countMean g n (fun k => f (k+1))

theorem countMean_mono {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1) (n : ℕ)
    {f h : ℕ → ℝ} (hle : ∀ k, f k ≤ h k) : countMean g n f ≤ countMean g n h := by
  induction n generalizing f h with
  | zero => exact hle 0
  | succ n ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (ih hle) (sub_nonneg.mpr hg'))
      (mul_le_mul_of_nonneg_left (ih (fun k => hle (k+1))) hg)

theorem countMean_mul (g c : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    countMean g n (fun k => c*f k) = c*countMean g n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [countMean]
    rw [ih f, ih (fun k => f (k+1))]
    ring

theorem countMean_square (g s : ℝ) (n : ℕ) :
    countMean g n (fun k => ((k:ℝ)-s)^2) = (n:ℝ)*g*(1-g)+((n:ℝ)*g-s)^2 := by
  induction n generalizing s with
  | zero => simp [countMean]
  | succ n ih =>
    have shift : (fun k : ℕ => (((k+1 : ℕ):ℝ)-s)^2) = (fun k : ℕ => ((k:ℝ)-(s-1))^2) := by
      funext k; push_cast; ring
    simp only [countMean]
    rw [shift, ih s, ih (s-1)]
    push_cast
    ring

/-- Chebyshev for the actual binomial word-count recursion. -/
theorem countMean_tail {g t : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1) (ht : 0 < t) (n : ℕ) :
    t^2 * countMean g n (fun k => if t ≤ |(k:ℝ)-(n:ℝ)*g| then 1 else 0)
      ≤ (n:ℝ)*g*(1-g) := by
  rw [← countMean_mul]
  calc
    _ ≤ countMean g n (fun k => ((k:ℝ)-(n:ℝ)*g)^2) := by
      apply countMean_mono hg hg'
      intro k
      split_ifs with h
      · simp only [mul_one]
        calc
          _ ≤ |(k:ℝ)-(n:ℝ)*g|^2 := by gcongr
          _ = _ := sq_abs _
      · simp [sq_nonneg]
    _ = _ := by rw [countMean_square]; ring


/-- Product probability of a particular chronological word. -/
noncomputable def probWord (g : ℝ) : List Bool → ℝ
  | [] => 1
  | false :: w => (1-g)*probWord g w
  | true :: w => g*probWord g w

theorem probWord_nonneg {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1) (w : List Bool) :
    0 ≤ probWord g w := by
  induction w with
  | nil => exact zero_le_one
  | cons b w ih => cases b <;> exact mul_nonneg (by linarith) ih

theorem countMean_words (g : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    (∑ w ∈ allWords n, probWord g w * f (ones w)) = countMean g n f := by
  induction n generalizing f with
  | zero => simp [allWords, countMean, probWord, ones]
  | succ n ih =>
    rw [allWords_succ, Finset.sum_image]
    · rw [Finset.sum_product, Fintype.sum_bool]
      simp only [probWord, ones_cons, Bool.false_eq_true, ↓reduceIte, zero_add,
        mul_assoc, ← Finset.mul_sum, countMean]
      rw [ih f]
      have h := ih (fun k => f (k+1))
      simp only [Nat.add_comm 1] at *
      rw [h, add_comm]
    · intro a _ b _ hab
      exact Prod.ext (List.cons.inj hab).1 (List.cons.inj hab).2

theorem probWord_total (g : ℝ) (n : ℕ) : (∑ w ∈ allWords n, probWord g w) = 1 := by
  have h := countMean_words g n (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  clear h
  induction n with
  | zero => rfl
  | succ n ih => simp [countMean, ih]

/-- Explicit endpoint event lower bound. The word floor on the central count
    band is supplied as q; changing q changes the bound but not the event.
    The conclusion is a lower bound on TV in its event formulation. -/
theorem finite_entropy_test {β : Type*} [DecidableEq β] (endpoint : List Bool → β)
    (n : ℕ) (g t q p eps : ℝ) (hg : 0 ≤ g) (hg' : g ≤ 1)
    (ht : 0 < t) (hq : 0 < q) (hp : 0 < p)
    (floorMass : ∀ w ∈ allWords n, |(ones w:ℝ)-(n:ℝ)*g| < t → q ≤ probWord g w)
    (close : ∀ u : Finset β,
      (∑ w ∈ allWords n, if endpoint w ∈ u then probWord g w else 0) ≤
        (u.card:ℝ)/p + eps) :
    1 - ((n:ℝ)*g*(1-g))/t^2 - (1/q)/p ≤ eps := by
  classical
  let s := (allWords n).filter (fun w => |(ones w:ℝ)-(n:ℝ)*g| < t)
  have total := probWord_total g n
  have card : (s.card:ℝ)*q ≤ 1 := by
    calc
      _ = ∑ _w ∈ s, q := by simp
      _ ≤ ∑ w ∈ s, probWord g w := Finset.sum_le_sum (fun w hw =>
        floorMass w (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw).2)
      _ ≤ ∑ w ∈ allWords n, probWord g w :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
          (fun w _ _ => probWord_nonneg hg hg' w)
      _ = _ := total
  have htail := countMean_tail hg hg' ht n
  rw [← countMean_words] at htail
  have hmass : (∑ w ∈ allWords n, probWord g w *
      (if t ≤ |(ones w:ℝ)-(n:ℝ)*g| then 1 else 0)) ≤
      ((n:ℝ)*g*(1-g))/t^2 := (le_div_iff₀ (sq_pos_of_pos ht)).2 (by linarith)
  have split : 1 ≤ (∑ w ∈ allWords n, probWord g w *
      (if t ≤ |(ones w:ℝ)-(n:ℝ)*g| then 1 else 0)) +
      ∑ w ∈ allWords n, if endpoint w ∈ s.image endpoint then probWord g w else 0 := by
    rw [← total, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro w hw
    by_cases h : t ≤ |(ones w:ℝ)-(n:ℝ)*g|
    · split_ifs <;> simp_all [probWord_nonneg hg hg' w]
    · have hm : endpoint w ∈ s.image endpoint :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hw, lt_of_not_ge h⟩)
      simp [h, hm]
  have imageCard : ((s.image endpoint).card:ℝ) ≤ (s.card:ℝ) := by exact_mod_cast Finset.card_image_le
  have upper := div_le_div_of_nonneg_right (imageCard.trans ((le_div_iff₀ hq).2 card)) hp.le
  have fit := close (s.image endpoint)
  linarith


theorem probWord_eq (g : ℝ) (w : List Bool) :
    probWord g w = g^(ones w) * (1-g)^(w.length - ones w) := by
  induction w with
  | nil => simp [probWord, ones]
  | cons b w ih =>
    have h : ones w ≤ w.length := List.count_le_length ..
    cases b
    · have hn : w.length+1 - ones w = w.length - ones w + 1 := by omega
      simp [probWord, ones_cons, hn, ih, pow_succ]
      ring
    · simp [probWord, ones_cons, Nat.add_comm 1, ih, pow_succ]
      ring

/-- Finite form of the Bernoulli entropic lower bound, using natural logs. -/
theorem entropy_lower {β : Type*} [DecidableEq β] (endpoint : List Bool → β)
    (n : ℕ) (g t p eps : ℝ) (hg : 0 < g) (hg' : g < 1) (ht : 0 < t) (hp : 0 < p)
    (close : ∀ u : Finset β,
      (∑ w ∈ allWords n, if endpoint w ∈ u then probWord g w else 0) ≤
        (u.card:ℝ)/p + eps) :
    1 - ((n:ℝ)*g*(1-g))/t^2 -
      (1/Real.exp ((n:ℝ)*(g*Real.log g + (1-g)*Real.log (1-g)) -
        t*|Real.log g - Real.log (1-g)|))/p ≤ eps := by
  apply finite_entropy_test endpoint n g t _ p eps hg.le hg'.le ht (Real.exp_pos _) hp _ close
  intro w hw hc
  have hg0 : 0 < 1-g := sub_pos.mpr hg'
  have hl := mem_allWords.mp hw
  have hk : ones w ≤ w.length := List.count_le_length ..
  have hwpos : 0 < probWord g w := by rw [probWord_eq]; positivity
  have hpLog : Real.log (probWord g w) =
      (ones w:ℝ)*Real.log g + ((n:ℝ)-(ones w:ℝ))*Real.log (1-g) := by
    rw [probWord_eq, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Nat.cast_sub hk, hl]
  rw [← Real.exp_log hwpos]
  apply Real.exp_le_exp.mpr
  rw [hpLog]
  have hb := mul_le_mul_of_nonneg_right hc.le (abs_nonneg (Real.log g - Real.log (1-g)))
  rw [← abs_mul] at hb
  have hlow := (abs_le.mp hb).1
  linarith

/-- Conditional probability of an arbitrary word event given the exact weight. -/
theorem conditional_slice (n k : ℕ) (_hk : k ≤ n) (g : ℝ) (hg : 0 < g) (hg' : g < 1)
    (event : List Bool → Prop) [DecidablePred event] :
    (∑ w ∈ (words n k).filter event, probWord g w) /
      (∑ w ∈ words n k, probWord g w) =
      (((words n k).filter event).card : ℝ) / (n.choose k : ℝ) := by
  have point (w : List Bool) (hw : w ∈ words n k) :
      probWord g w = g^k * (1-g)^(n-k) := by
    rw [probWord_eq, (mem_words.mp hw).1, (mem_words.mp hw).2]
  have num := Finset.sum_congr (s₁ := (words n k).filter event) rfl
    (fun w hw => point w (Finset.mem_filter.mp hw).1)
  have den := Finset.sum_congr (s₁ := words n k) rfl point
  rw [num, den]
  simp only [Finset.sum_const, nsmul_eq_mul, card_words]
  have hpos : 0 < 1-g := sub_pos.mpr hg'
  have hne : g^k * (1-g)^(n-k) ≠ 0 := by positivity
  exact mul_div_mul_right _ _ hne

end WalkModP
