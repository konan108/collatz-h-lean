module

public import Collatz.Recurrence

set_option linter.style.header false

/-!
# AP3: Kombinatorik der Wortfamilie w(u,v) = B⁴A (B³A)^u (B²A)^v

Buchstaben werden zyklisch über `List.getD` mit Index modulo n = |w| gelesen
(A = `true`, B = `false`).

* `wfam_length`: n = 5 + 4u + 3v.
* `wfam_getD`: Buchstabe an Position i < n ist A genau dann, wenn i = 4, oder
  5 ≤ i < 5 + 4u und (i − 5) mod 4 = 3, oder 5 + 4u ≤ i und (i − 5 − 4u) mod 3 = 2.
* `markedCut w k`: vor dem Schnitt k steht A, danach BBBB (zyklisch).
* `wfam_marked_zero`, `wfam_marked_unique`: Der markierte Schnitt ist genau k = 0.
* `wfam_rotate_ne`: Keine nichttriviale Rotation lässt w fest (Primitivität).
* `wfam_window_unique`: Für r ≥ 4 stimmt das Fenster vom Radius r an keinem Schnitt
  0 < k < n mit dem Fenster am Schnitt 0 überein.

Reine Wortkombinatorik, für alle u, v ∈ ℕ einschließlich 0.
-/

@[expose] public section

namespace Collatz414

/-! ### Hilfslemmas zu `getD` -/

theorem getD_app_left : ∀ (l l' : List Bool) (i : ℕ), i < l.length →
    (l ++ l').getD i false = l.getD i false
  | [], _, _, h => absurd h (by simp)
  | _ :: _, _, 0, _ => by simp
  | _ :: l, l', i + 1, h => by
    simp only [List.cons_append, List.getD_cons_succ]
    exact getD_app_left l l' i (by simp at h; omega)

theorem getD_app_right : ∀ (l l' : List Bool) (i : ℕ), l.length ≤ i →
    (l ++ l').getD i false = l'.getD (i - l.length) false
  | [], _, _, _ => by simp
  | _ :: _, _, 0, h => absurd h (by simp)
  | _ :: l, l', i + 1, h => by
    simp only [List.cons_append, List.getD_cons_succ, List.length_cons]
    rw [show i + 1 - (l.length + 1) = i - l.length by omega]
    exact getD_app_right l l' i (by simp at h; omega)

theorem rep_false_getD : ∀ (k i : ℕ), (List.replicate k false).getD i false = false
  | 0, _ => by simp
  | _ + 1, 0 => by simp [List.replicate_succ]
  | k + 1, i + 1 => by
    simp only [List.replicate_succ, List.getD_cons_succ]
    exact rep_false_getD k i

theorem blkB_length (k : ℕ) : (blkB k).length = k + 1 := by simp [blkB]

theorem blkB4_len : (blkB 4).length = 5 := by simp [blkB]
theorem blkB3_len : (blkB 3).length = 4 := by simp [blkB]
theorem blkB2_len : (blkB 2).length = 3 := by simp [blkB]

theorem blkB_getD (k j : ℕ) (h : j ≤ k) : (blkB k).getD j false = decide (j = k) := by
  by_cases hj : j < k
  · rw [blkB, getD_app_left _ _ _ (by simp; omega), rep_false_getD]
    exact (decide_eq_false (by omega)).symm
  · have e : j = k := by omega
    subst e
    rw [blkB, getD_app_right _ _ _ (by simp)]
    simp

theorem flat_length (b : List Bool) : ∀ n, ((List.replicate n b).flatten).length = n * b.length
  | 0 => by simp
  | n + 1 => by
    rw [List.replicate_succ, List.flatten_cons, List.length_append, flat_length b n,
      Nat.succ_mul]
    ring

theorem flat_getD (b : List Bool) (hb : 0 < b.length) : ∀ n i, i < n * b.length →
    ((List.replicate n b).flatten).getD i false = b.getD (i % b.length) false
  | 0, _, h => absurd h (by simp)
  | n + 1, i, h => by
    rw [List.replicate_succ, List.flatten_cons]
    by_cases hi : i < b.length
    · rw [getD_app_left _ _ _ hi, Nat.mod_eq_of_lt hi]
    · have hs : (n + 1) * b.length = n * b.length + b.length := Nat.succ_mul n _
      rw [getD_app_right _ _ _ (by omega),
        flat_getD b hb n (i - b.length) (by omega), ← Nat.mod_eq_sub_mod (by omega)]

/-! ### Buchstabenformel -/

theorem wfam_length (u v : ℕ) : (wfam u v).length = 5 + 4 * u + 3 * v := by
  simp only [wfam, List.length_append, flat_length, blkB4_len, blkB3_len, blkB2_len]
  ring

/-- Buchstabe an Position i (i < n): A genau an den Blockenden. -/
def wl (u _v i : ℕ) : Bool :=
  decide (i = 4 ∨ (5 ≤ i ∧ i < 5 + 4 * u ∧ (i - 5) % 4 = 3) ∨
    (5 + 4 * u ≤ i ∧ (i - (5 + 4 * u)) % 3 = 2))

theorem wfam_getD (u v i : ℕ) (hi : i < 5 + 4 * u + 3 * v) :
    (wfam u v).getD i false = wl u v i := by
  have lX : ((List.replicate u (blkB 3)).flatten).length = 4 * u := by
    rw [flat_length, blkB3_len]
    ring
  have lFX : (blkB 4 ++ (List.replicate u (blkB 3)).flatten).length = 5 + 4 * u := by
    rw [List.length_append, blkB4_len, lX]
  unfold wfam wl
  by_cases h1 : i < 5 + 4 * u
  · rw [getD_app_left _ _ _ (by rw [lFX]; exact h1)]
    by_cases h0 : i < 5
    · rw [getD_app_left _ _ _ (by rw [blkB4_len]; exact h0), blkB_getD 4 i (by omega)]
      exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
    · rw [getD_app_right _ _ _ (by rw [blkB4_len]; omega), blkB4_len,
        flat_getD _ (by rw [blkB3_len]; omega) u (i - 5) (by rw [blkB3_len]; omega),
        blkB3_len, blkB_getD 3 _ (by omega)]
      exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
  · rw [getD_app_right _ _ _ (by rw [lFX]; omega), lFX,
      flat_getD _ (by rw [blkB2_len]; omega) v (i - (5 + 4 * u))
        (by rw [blkB2_len]; omega),
      blkB2_len, blkB_getD 2 _ (by omega)]
    exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩

/-! ### Der markierte Schnitt -/

/-- Am Schnitt k steht zyklisch A davor und BBBB danach. -/
def markedCut (w : List Bool) (k : ℕ) : Prop :=
  w.getD ((k + w.length - 1) % w.length) false = true ∧
    ∀ t < 4, w.getD ((k + t) % w.length) false = false

theorem wfam_marked_zero (u v : ℕ) : markedCut (wfam u v) 0 := by
  unfold markedCut
  rw [wfam_length]
  refine ⟨?_, ?_⟩
  · rw [Nat.mod_eq_of_lt (by omega), wfam_getD u v _ (by omega), wl, decide_eq_true_iff]
    omega
  · intro t ht
    rw [Nat.mod_eq_of_lt (by omega), wfam_getD u v _ (by omega), wl, decide_eq_false_iff_not]
    omega

theorem wfam_marked_unique (u v k : ℕ) (hk : k < (wfam u v).length)
    (hm : markedCut (wfam u v) k) : k = 0 := by
  unfold markedCut at hm
  rw [wfam_length] at hm hk
  obtain ⟨hA, hB⟩ := hm
  by_contra hk0
  have hP : (k - 1 = 4 ∨ (5 ≤ k - 1 ∧ k - 1 < 5 + 4 * u ∧ (k - 1 - 5) % 4 = 3) ∨
      (5 + 4 * u ≤ k - 1 ∧ (k - 1 - (5 + 4 * u)) % 3 = 2)) := by
    have e : (k + (5 + 4 * u + 3 * v) - 1) % (5 + 4 * u + 3 * v) = k - 1 := by
      rw [show k + (5 + 4 * u + 3 * v) - 1 = (k - 1) + (5 + 4 * u + 3 * v) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [e, wfam_getD u v _ (by omega), wl, decide_eq_true_iff] at hA
    exact hA
  have hF : ∀ t < 4, k + t < 5 + 4 * u + 3 * v →
      ¬ (k + t = 4 ∨ (5 ≤ k + t ∧ k + t < 5 + 4 * u ∧ (k + t - 5) % 4 = 3) ∨
        (5 + 4 * u ≤ k + t ∧ (k + t - (5 + 4 * u)) % 3 = 2)) := by
    intro t ht hlt
    have h := hB t ht
    rw [Nat.mod_eq_of_lt hlt, wfam_getD u v _ hlt, wl, decide_eq_false_iff_not] at h
    exact h
  have hF2 := hF 2 (by norm_num)
  have hF3 := hF 3 (by norm_num)
  rcases Nat.eq_zero_or_pos u with hu | hu <;> rcases Nat.eq_zero_or_pos v with hv | hv <;>
    omega

/-! ### Primitivität -/

theorem getD_rotate (l : List Bool) (k i : ℕ) (hi : i < l.length) :
    (l.rotate k).getD i false = l.getD ((i + k) % l.length) false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_rotate hi]

/-- Keine nichttriviale Rotation lässt w(u,v) fest. -/
theorem wfam_rotate_ne (u v k : ℕ) (hk0 : 0 < k) (hk : k < (wfam u v).length) :
    (wfam u v).rotate k ≠ wfam u v := by
  intro heq
  have hn : 5 ≤ (wfam u v).length := by rw [wfam_length]; omega
  have hm0 := wfam_marked_zero u v
  rw [← heq] at hm0
  have hmk : markedCut (wfam u v) k := by
    unfold markedCut at hm0 ⊢
    obtain ⟨hA, hB⟩ := hm0
    rw [List.length_rotate] at hA hB
    refine ⟨?_, ?_⟩
    · rw [getD_rotate _ _ _ (Nat.mod_lt _ (by omega))] at hA
      have e : (k + (wfam u v).length - 1) % (wfam u v).length =
          ((0 + (wfam u v).length - 1) % (wfam u v).length + k) % (wfam u v).length := by
        rw [Nat.mod_add_mod]
        congr 1
        omega
      rw [e]
      exact hA
    · intro t ht
      have h := hB t ht
      rw [getD_rotate _ _ _ (Nat.mod_lt _ (by omega))] at h
      have e : (k + t) % (wfam u v).length =
          ((0 + t) % (wfam u v).length + k) % (wfam u v).length := by
        rw [Nat.mod_add_mod]
        congr 1
        omega
      rw [e]
      exact h
  exact absurd (wfam_marked_unique u v k hk hmk) (by omega)

/-! ### Eindeutigkeit des Minimumfensters -/

/-- Fenster vom Radius r an den Schnitten k und 0 stimmen überein (Indizes um n·(r+1)
verschoben, damit keine natürliche Subtraktion abschneidet). -/
def windowEq (w : List Bool) (k r : ℕ) : Prop :=
  ∀ t < 2 * r, w.getD ((k + w.length * (r + 1) - r + t) % w.length) false =
    w.getD ((w.length * (r + 1) - r + t) % w.length) false

theorem wfam_window_unique (u v k r : ℕ) (hr : 4 ≤ r) (hk : k < (wfam u v).length)
    (hw : windowEq (wfam u v) k r) : k = 0 := by
  unfold windowEq at hw
  have hn : 5 ≤ (wfam u v).length := by rw [wfam_length]; omega
  have hm0 := wfam_marked_zero u v
  have hs : (wfam u v).length * (r + 1) = (wfam u v).length * r + (wfam u v).length := by
    ring
  have hrn : r ≤ (wfam u v).length * r := Nat.le_mul_of_pos_left r (by omega)
  apply wfam_marked_unique u v k hk
  unfold markedCut at hm0 ⊢
  obtain ⟨hA0, hB0⟩ := hm0
  refine ⟨?_, ?_⟩
  · have h := hw (r - 1) (by omega)
    rw [show k + (wfam u v).length * (r + 1) - r + (r - 1) =
        (k + (wfam u v).length - 1) + (wfam u v).length * r by omega,
      show (wfam u v).length * (r + 1) - r + (r - 1) =
        (0 + (wfam u v).length - 1) + (wfam u v).length * r by omega,
      Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at h
    rw [h]
    exact hA0
  · intro t ht
    have h := hw (r + t) (by omega)
    rw [show k + (wfam u v).length * (r + 1) - r + (r + t) =
        (k + t) + (wfam u v).length * (r + 1) by omega,
      show (wfam u v).length * (r + 1) - r + (r + t) =
        (0 + t) + (wfam u v).length * (r + 1) by omega,
      Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at h
    rw [h]
    exact hB0 t ht

end Collatz414
