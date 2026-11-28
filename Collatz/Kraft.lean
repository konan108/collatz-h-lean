module

public import Mathlib

set_option linter.style.header false

/-!
# Gewichtete Kraft-Ungleichung für präfixfreie Wortfamilien

`wt wA wB v` = wA^(#A in v) · wB^(#B in v)  (A = `true`, B = `false`).

`kraft`: Ist f eine Familie von Wörtern, indiziert durch eine endliche Menge S, mit
f s Präfix von f t ⇒ s = t (präfixfrei und injektiv), und gilt wA + wB ≤ 1, dann ist
  ∑_{s ∈ S} wt (f s) ≤ 1.
Beweis: Induktion über die maximale Wortlänge, Aufteilung nach dem ersten Buchstaben.
-/

@[expose] public section

namespace Collatz414

/-- Gewicht eines Wortes: Faktor wA pro A (`true`), wB pro B (`false`). -/
def wt (wA wB : ℚ) : List Bool → ℚ
  | [] => 1
  | true :: v => wA * wt wA wB v
  | false :: v => wB * wt wA wB v

theorem wt_nonneg {wA wB : ℚ} (hA : 0 ≤ wA) (hB : 0 ≤ wB) : ∀ v, 0 ≤ wt wA wB v
  | [] => by simp [wt]
  | true :: v => by
    simp only [wt]
    exact mul_nonneg hA (wt_nonneg hA hB v)
  | false :: v => by
    simp only [wt]
    exact mul_nonneg hB (wt_nonneg hA hB v)

theorem prefix_of_tail {u v : List Bool} (hu : u ≠ []) (hv : v ≠ []) (hh : u.head? = v.head?)
    (h : u.tail <+: v.tail) : u <+: v := by
  cases u with
  | nil => exact absurd rfl hu
  | cons a u =>
    cases v with
    | nil => exact absurd rfl hv
    | cons b v =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      obtain ⟨r, hr⟩ := h
      simp only [List.tail_cons] at hr
      exact ⟨r, by rw [List.cons_append, hr]⟩

theorem head_false {u : List Bool} (hu : u ≠ []) (h : ¬ u.head? = some true) :
    u.head? = some false := by
  cases u with
  | nil => exact absurd rfl hu
  | cons a u => cases a <;> simp_all

/-- Enthält die Familie das leere Wort, dann besteht sie nur aus diesem. -/
theorem sum_le_one_of_nil {wA wB : ℚ} (S : Finset ℕ) (f : ℕ → List Bool)
    (hpf : ∀ s ∈ S, ∀ t ∈ S, f s <+: f t → s = t) {s₀ : ℕ} (hs₀ : s₀ ∈ S) (h0 : f s₀ = []) :
    ∑ s ∈ S, wt wA wB (f s) ≤ 1 := by
  have hS : S = {s₀} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨hs₀, fun t ht => ?_⟩
    have hp : f s₀ <+: f t := by
      rw [h0]
      exact ⟨f t, List.nil_append _⟩
    exact (hpf s₀ hs₀ t ht hp).symm
  rw [hS, Finset.sum_singleton, h0]
  simp [wt]

theorem kraft {wA wB : ℚ} (hA : 0 ≤ wA) (hB : 0 ≤ wB) (hAB : wA + wB ≤ 1) :
    ∀ (n : ℕ) (S : Finset ℕ) (f : ℕ → List Bool),
      (∀ s ∈ S, (f s).length ≤ n) →
      (∀ s ∈ S, ∀ t ∈ S, f s <+: f t → s = t) →
      ∑ s ∈ S, wt wA wB (f s) ≤ 1 := by
  intro n
  induction n with
  | zero =>
    intro S f hlen hpf
    rcases S.eq_empty_or_nonempty with hS | ⟨s₀, hs₀⟩
    · simp [hS]
    · have h0 : f s₀ = [] := by
        have hl := hlen s₀ hs₀
        cases h : f s₀ with
        | nil => rfl
        | cons c w =>
          rw [h] at hl
          simp at hl
      exact sum_le_one_of_nil S f hpf hs₀ h0
  | succ n ih =>
    intro S f hlen hpf
    by_cases hnil : ∃ s₀ ∈ S, f s₀ = []
    · obtain ⟨s₀, hs₀, h0⟩ := hnil
      exact sum_le_one_of_nil S f hpf hs₀ h0
    · have hne : ∀ s ∈ S, f s ≠ [] := fun s hs he => hnil ⟨s, hs, he⟩
      have hsplit : (∑ s ∈ S.filter (fun s => (f s).head? = some true), wt wA wB (f s))
          + (∑ s ∈ S.filter (fun s => ¬ (f s).head? = some true), wt wA wB (f s))
          = ∑ s ∈ S, wt wA wB (f s) :=
        Finset.sum_filter_add_sum_filter_not _ _ _
      -- Wörter, die mit A beginnen
      have hT : (∑ s ∈ S.filter (fun s => (f s).head? = some true), wt wA wB (f s))
          = wA * ∑ s ∈ S.filter (fun s => (f s).head? = some true), wt wA wB (f s).tail := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s hs
        have hs' := Finset.mem_filter.mp hs
        cases h : f s with
        | nil => exact absurd h (hne s hs'.1)
        | cons c w =>
          have hc : c = true := by
            have hh := hs'.2
            rw [h] at hh
            simpa using hh
          subst hc
          simp [wt]
      -- Wörter, die mit B beginnen
      have hF : (∑ s ∈ S.filter (fun s => ¬ (f s).head? = some true), wt wA wB (f s))
          = wB * ∑ s ∈ S.filter (fun s => ¬ (f s).head? = some true), wt wA wB (f s).tail := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s hs
        have hs' := Finset.mem_filter.mp hs
        cases h : f s with
        | nil => exact absurd h (hne s hs'.1)
        | cons c w =>
          have hc : c = false := by
            have hh := hs'.2
            rw [h] at hh
            simpa using hh
          subst hc
          simp [wt]
      have hlenT : ∀ s ∈ S.filter (fun s => (f s).head? = some true),
          ((fun s => (f s).tail) s).length ≤ n := by
        intro s hs
        have hl := hlen s (Finset.mem_filter.mp hs).1
        simp only [List.length_tail]
        omega
      have hlenF : ∀ s ∈ S.filter (fun s => ¬ (f s).head? = some true),
          ((fun s => (f s).tail) s).length ≤ n := by
        intro s hs
        have hl := hlen s (Finset.mem_filter.mp hs).1
        simp only [List.length_tail]
        omega
      have hpfT : ∀ s ∈ S.filter (fun s => (f s).head? = some true),
          ∀ t ∈ S.filter (fun s => (f s).head? = some true),
          (fun s => (f s).tail) s <+: (fun s => (f s).tail) t → s = t := by
        intro s hs t ht hp
        have hs' := Finset.mem_filter.mp hs
        have ht' := Finset.mem_filter.mp ht
        apply hpf s hs'.1 t ht'.1
        exact prefix_of_tail (hne s hs'.1) (hne t ht'.1) (by rw [hs'.2, ht'.2]) hp
      have hpfF : ∀ s ∈ S.filter (fun s => ¬ (f s).head? = some true),
          ∀ t ∈ S.filter (fun s => ¬ (f s).head? = some true),
          (fun s => (f s).tail) s <+: (fun s => (f s).tail) t → s = t := by
        intro s hs t ht hp
        have hs' := Finset.mem_filter.mp hs
        have ht' := Finset.mem_filter.mp ht
        apply hpf s hs'.1 t ht'.1
        refine prefix_of_tail (hne s hs'.1) (hne t ht'.1) ?_ hp
        rw [head_false (hne s hs'.1) hs'.2, head_false (hne t ht'.1) ht'.2]
      have h1 : ∑ s ∈ S.filter (fun s => (f s).head? = some true), wt wA wB (f s).tail ≤ 1 :=
        ih _ (fun s => (f s).tail) hlenT hpfT
      have h2 : ∑ s ∈ S.filter (fun s => ¬ (f s).head? = some true), wt wA wB (f s).tail ≤ 1 :=
        ih _ (fun s => (f s).tail) hlenF hpfF
      rw [← hsplit, hT, hF]
      nlinarith [mul_le_mul_of_nonneg_left h1 hA, mul_le_mul_of_nonneg_left h2 hB]

end Collatz414
