module

public import Collatz.Termination

set_option linter.style.header false

/-!
# A6: Conjecture 4.14 ⇔ alle positiven H-Bahnen sind endlich

Yolcu–Aaronson–Heule (arXiv:2105.14697v3, Abschnitt 4.5) formulieren:

* Conjecture 4.14: Jede nicht konvergente C-Bahn enthält ein n ≡ 5 oder n ≡ 7 (mod 8),
  mit C(n) = n/2 (n gerade), C(n) = 3n + 1 (n ungerade).
* „Conjecture 4.14 is equivalent to the convergence of the function H“ (Gleichung (10)),
  ohne ausgeschriebenen Beweis.

Hier wird diese Äquivalenz bewiesen. Die Brücke ist n ↦ 8n + 1:

* A-Schritt (n ≡ 0 mod 4):  8n+1 → 24n+4 → 12n+2 → 6n+1 = 8·(3n/4) + 1
* B-Schritt (n ≡ 7 mod 8):  8n+1 → 24n+4 → 12n+2 → 6n+1 → 18n+4 → 9n+2 = 8·((9n+1)/8) + 1

Die Restklassen dabei sind 1, 4, 2/6, 1 bzw. 1, 4, 6, 3, 2, 1 (mod 8); 5 und 7 kommen nie vor.
Umgekehrt erreicht eine nicht konvergente C-Bahn, die 5 und 7 (mod 8) meidet, ein ungerades
Glied 8k + 1, und von dort an erzwingt das Meiden genau die H-Schritte (k ≡ 1, 2 mod 4 und
k ≡ 3 mod 8 führen in die Klassen 5 oder 7).

* `Conj414`: die Vermutung wörtlich über die Iterierten C^[i] n.
* `conj414_iff_H_terminates`: Conj414 ⇔ ∀ s > 0, ¬ Survives s.
* `conj414_iff_no_forward_minimum`: Conj414 ⇔ es gibt kein positives Vorwärtsminimum.
-/

@[expose] public section

namespace Collatz414

/-! ### Die Collatz-Funktion C -/

/-- C(n) = n/2 für gerade n, 3n + 1 für ungerade n. -/
def C (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

theorem C_even (m : ℕ) (h : m % 2 = 0) : C m = m / 2 := by
  unfold C
  simp [h]

theorem C_odd (m : ℕ) (h : m % 2 = 1) : C m = 3 * m + 1 := by
  unfold C
  simp [h]

theorem C_pos (m : ℕ) (h : 0 < m) : 0 < C m := by
  unfold C
  split <;> omega

/-- Conjecture 4.14 (Yolcu–Aaronson–Heule): Jede positive C-Bahn, die 1 nie erreicht,
enthält ein Glied ≡ 5 oder ≡ 7 (mod 8). -/
def Conj414 : Prop :=
  ∀ n : ℕ, 0 < n → (∀ i, C^[i] n ≠ 1) → ∃ i, C^[i] n % 8 = 5 ∨ C^[i] n % 8 = 7

/-! ### Hilfslemmata zu Survives -/

theorem survives_next {n n' : ℕ} (hs : Survives n) (h : H n = some n') : Survives n' := by
  obtain ⟨x, hx0, hx⟩ := hs
  refine ⟨fun i => x (i + 1), ?_, fun i => hx (i + 1)⟩
  have h0 := hx 0
  rw [hx0, h] at h0
  exact (Option.some.inj h0).symm

theorem survives_has_next {n : ℕ} (hs : Survives n) : ∃ n', H n = some n' := by
  obtain ⟨x, hx0, hx⟩ := hs
  exact ⟨x 1, by rw [← hx0]; exact hx 0⟩

/-- Ein unter H abgeschlossenes Prädikat liefert unendliche Bahnen. -/
theorem survives_of_closed {P : ℕ → Prop} (h : ∀ m, P m → ∃ m', H m = some m' ∧ P m')
    {n : ℕ} (hn : P n) : Survives n := by
  classical
  let f : {m // P m} → {m // P m} := fun m =>
    ⟨Classical.choose (h m.val m.property), (Classical.choose_spec (h m.val m.property)).2⟩
  refine ⟨fun k => (f^[k] ⟨n, hn⟩).val, rfl, fun k => ?_⟩
  change H (f^[k] ⟨n, hn⟩).val = some (f^[k + 1] ⟨n, hn⟩).val
  rw [Function.iterate_succ_apply']
  exact (Classical.choose_spec (h _ (f^[k] ⟨n, hn⟩).property)).1

/-! ### Richtung 1: unendliche H-Bahn ⇒ C-Bahn ohne 1, 5, 7 -/

/-- Die Glieder der C-Bahn von 8n + 1 entlang einer unendlichen H-Bahn. -/
def Q (m : ℕ) : Prop :=
  ∃ n, 0 < n ∧ Survives n ∧ (m = 8 * n + 1 ∨ m = 24 * n + 4 ∨ m = 12 * n + 2 ∨
    (n % 8 = 7 ∧ (m = 6 * n + 1 ∨ m = 18 * n + 4)))

theorem Q_good {m : ℕ} (h : Q m) : m ≠ 1 ∧ m % 8 ≠ 5 ∧ m % 8 ≠ 7 := by
  obtain ⟨n, hn, -, h⟩ := h
  omega

theorem Q_step {m : ℕ} (h : Q m) : Q (C m) := by
  obtain ⟨n, hn, hs, h⟩ := h
  obtain ⟨n', hn'⟩ := survives_has_next hs
  rcases h with rfl | rfl | rfl | ⟨h7, rfl | rfl⟩
  · refine ⟨n, hn, hs, Or.inr (Or.inl ?_)⟩
    rw [C_odd (8 * n + 1) (by omega)]
    omega
  · refine ⟨n, hn, hs, Or.inr (Or.inr (Or.inl ?_))⟩
    rw [C_even (24 * n + 4) (by omega)]
    omega
  · have e : C (12 * n + 2) = 6 * n + 1 := by
      rw [C_even (12 * n + 2) (by omega)]
      omega
    rw [e]
    rcases H_eq_some_iff.mp hn' with hA | hB
    · obtain ⟨h4, rfl⟩ := A_iff.mp hA
      exact ⟨3 * n / 4, by omega, survives_next hs hn', Or.inl (by omega)⟩
    · obtain ⟨h7, -⟩ := B_iff.mp hB
      exact ⟨n, hn, hs, Or.inr (Or.inr (Or.inr ⟨h7, Or.inl rfl⟩))⟩
  · refine ⟨n, hn, hs, Or.inr (Or.inr (Or.inr ⟨h7, Or.inr ?_⟩))⟩
    rw [C_odd (6 * n + 1) (by omega)]
    omega
  · have e : C (18 * n + 4) = 9 * n + 2 := by
      rw [C_even (18 * n + 4) (by omega)]
      omega
    rw [e]
    have h4 : n % 4 ≠ 0 := by omega
    have hH : H n = some ((9 * n + 1) / 8) := by
      unfold H
      simp [h4, h7]
    exact ⟨(9 * n + 1) / 8, by omega, survives_next hs hH, Or.inl (by omega)⟩

/-! ### Richtung 2: C-Bahn ohne 1, 5, 7 ⇒ unendliche H-Bahn -/

/-- Fallunterscheidung nach k mod 8 (omega allein ist hier unvollständig). -/
theorem mod8_split (k : ℕ) : ∃ q r, r < 8 ∧ k = 8 * q + r :=
  ⟨k / 8, k % 8, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod k 8).symm⟩

theorem mod_six (k : ℕ) (h5 : (6 * k + 1) % 8 ≠ 5) (h7 : (6 * k + 1) % 8 ≠ 7) :
    k % 4 = 0 ∨ k % 4 = 3 := by
  obtain ⟨q, r, hr, rfl⟩ := mod8_split k
  interval_cases r <;> omega

theorem mod_nine (k : ℕ) (h3 : k % 4 = 3) (h5 : (9 * k + 2) % 8 ≠ 5) : k % 8 = 7 := by
  obtain ⟨q, r, hr, rfl⟩ := mod8_split k
  interval_cases r <;> omega

theorem exists_odd_term {c : ℕ → ℕ} (hpos : ∀ i, 0 < c i) (hc : ∀ i, c (i + 1) = C (c i)) :
    ∃ j, c j % 2 = 1 := by
  by_contra h
  have h' : ∀ i, c i % 2 = 0 := fun i => by
    have := not_exists.mp h i
    omega
  have key : ∀ i, c i + i ≤ c 0 := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      have h1 := hc i
      rw [C_even (c i) (h' i)] at h1
      have := hpos i
      omega
  have h1 := key (c 0)
  have h2 := hpos (c 0)
  omega

theorem anchor_exists {c : ℕ → ℕ} (hpos : ∀ i, 0 < c i) (hc : ∀ i, c (i + 1) = C (c i))
    (hav : ∀ i, c i % 8 ≠ 5 ∧ c i % 8 ≠ 7) : ∃ j k, c j = 8 * k + 1 := by
  obtain ⟨j, hodd⟩ := exists_odd_term hpos hc
  have a0 := hav j
  by_cases h1 : c j % 8 = 1
  · exact ⟨j, c j / 8, by omega⟩
  · have e1 := hc j
    rw [C_odd (c j) hodd] at e1
    have e2 := hc (j + 1)
    rw [e1, C_even (3 * c j + 1) (by omega)] at e2
    have a2 := hav (j + 1 + 1)
    exact ⟨j + 1 + 1, c (j + 1 + 1) / 8, by omega⟩

theorem anchor_step {c : ℕ → ℕ} (hc : ∀ i, c (i + 1) = C (c i))
    (hav : ∀ i, c i % 8 ≠ 5 ∧ c i % 8 ≠ 7) {j k : ℕ} (hj : c j = 8 * k + 1) :
    ∃ k', H k = some k' ∧ ∃ j', c j' = 8 * k' + 1 := by
  have h1 : c (j + 1) = 24 * k + 4 := by
    rw [hc j, hj, C_odd (8 * k + 1) (by omega)]
    omega
  have h2 : c (j + 1 + 1) = 12 * k + 2 := by
    rw [hc (j + 1), h1, C_even (24 * k + 4) (by omega)]
    omega
  have h3 : c (j + 1 + 1 + 1) = 6 * k + 1 := by
    rw [hc (j + 1 + 1), h2, C_even (12 * k + 2) (by omega)]
    omega
  have a3 := hav (j + 1 + 1 + 1)
  rw [h3] at a3
  rcases mod_six k a3.1 a3.2 with h4 | h4
  · refine ⟨3 * k / 4, ?_, j + 1 + 1 + 1, ?_⟩
    · unfold H
      simp [h4]
    · rw [h3]
      omega
  · have h5 : c (j + 1 + 1 + 1 + 1) = 18 * k + 4 := by
      rw [hc (j + 1 + 1 + 1), h3, C_odd (6 * k + 1) (by omega)]
      omega
    have h6 : c (j + 1 + 1 + 1 + 1 + 1) = 9 * k + 2 := by
      rw [hc (j + 1 + 1 + 1 + 1), h5, C_even (18 * k + 4) (by omega)]
      omega
    have a6 := hav (j + 1 + 1 + 1 + 1 + 1)
    rw [h6] at a6
    have h7 : k % 8 = 7 := mod_nine k h4 a6.1
    have h4' : k % 4 ≠ 0 := by omega
    refine ⟨(9 * k + 1) / 8, ?_, j + 1 + 1 + 1 + 1 + 1, ?_⟩
    · unfold H
      simp [h4', h7]
    · rw [h6]
      omega

/-! ### Hauptsatz A6 -/

theorem conj414_iff_H_terminates : Conj414 ↔ ∀ s, 0 < s → ¬ Survives s := by
  constructor
  · intro hconj s hs hsurv
    have hQ : ∀ i, Q (C^[i] (8 * s + 1)) := by
      intro i
      induction i with
      | zero => exact ⟨s, hs, hsurv, Or.inl rfl⟩
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        exact Q_step ih
    obtain ⟨i, hi⟩ := hconj (8 * s + 1) (by omega) (fun i => (Q_good (hQ i)).1)
    have := (Q_good (hQ i)).2
    omega
  · intro hno n hn hne
    by_contra hcon
    have hav : ∀ i, C^[i] n % 8 ≠ 5 ∧ C^[i] n % 8 ≠ 7 := fun i =>
      ⟨fun h => hcon ⟨i, Or.inl h⟩, fun h => hcon ⟨i, Or.inr h⟩⟩
    have hc : ∀ i, C^[i + 1] n = C (C^[i] n) := fun i => Function.iterate_succ_apply' C i n
    have hpos : ∀ i, 0 < C^[i] n := by
      intro i
      induction i with
      | zero => simpa using hn
      | succ i ih =>
        rw [hc i]
        exact C_pos _ ih
    obtain ⟨j, k, hj⟩ := anchor_exists (c := fun i => C^[i] n) hpos hc hav
    have hj0 : C^[j] n = 8 * k + 1 := hj
    have hP : ∀ m, (0 < m ∧ ∃ j, C^[j] n = 8 * m + 1) →
        ∃ m', H m = some m' ∧ (0 < m' ∧ ∃ j, C^[j] n = 8 * m' + 1) := by
      rintro m ⟨-, j, hj⟩
      obtain ⟨m', hH, j', hj'⟩ := anchor_step (c := fun i => C^[i] n) hc hav hj
      have hj'' : C^[j'] n = 8 * m' + 1 := hj'
      have := hne j'
      exact ⟨m', hH, by omega, j', hj''⟩
    have hk : 0 < k := by
      have := hne j
      omega
    exact hno k hk (survives_of_closed hP ⟨hk, j, hj0⟩)

theorem conj414_iff_no_forward_minimum : Conj414 ↔ ∀ m, 0 < m → ¬ ForwardMin m :=
  conj414_iff_H_terminates.trans termination_iff_no_forward_minimum

end Collatz414
