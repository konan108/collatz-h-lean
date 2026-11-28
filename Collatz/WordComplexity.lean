module

public import Collatz.HMap

set_option linter.style.header false

/-!
# Wortkomplexität divergenter H-Bahnen

Für eine unendliche H-Bahn x₀, x₁, … ohne wiederholten Zustand gilt:
Ist 4^L · 8^N ≥ (x₀ + 1) · 9^N, dann sind die Schrittwörter der Länge L an den
Startpositionen 0, …, N paarweise verschieden. Daraus folgt
liminf P(L)/L ≥ ln 4 / ln(9/8) ≈ 11,77 für die Zahl P(L) verschiedener Wörter.

Bausteine:
* `trace_diff`: zwei Pfade mit demselben Wort W erfüllen 2^p (x' − y') = 3^q (x − y).
* `step_growth`: H(x) + 1 ≤ 9/8 · (x + 1), ganzzahlig 8·(H x + 1) ≤ 9·(x + 1).
* `words_distinct`: die endliche Fassung.

Keine externe Annahme, kein `native_decide`.
-/

@[expose] public section

namespace Collatz414

/-! ### Exponenten eines Schrittworts -/

/-- p(W) = 2·#A + 3·#B. -/
def pExp : List Bool → ℕ
  | [] => 0
  | true :: w => 2 + pExp w
  | false :: w => 3 + pExp w

/-- q(W) = #A + 2·#B. -/
def qExp : List Bool → ℕ
  | [] => 0
  | true :: w => 1 + qExp w
  | false :: w => 2 + qExp w

theorem pExp_ge (w : List Bool) : 2 * w.length ≤ pExp w := by
  induction w with
  | nil => simp [pExp]
  | cons s w ih =>
    cases s <;> simp [pExp] <;> omega

/-! ### Zwei Pfade mit demselben Wort -/

theorem trace_diff (w : List Bool) : ∀ {x y x' y' : ℕ}, Trace w x x' → Trace w y y' →
    (2:ℤ) ^ (pExp w) * ((x' : ℤ) - y') = 3 ^ (qExp w) * ((x : ℤ) - y) := by
  induction w with
  | nil =>
    intro x y x' y' hx hy
    simp only [Trace] at hx hy
    subst hx
    subst hy
    simp [pExp, qExp]
  | cons s w ih =>
    intro x y x' y' hx hy
    obtain ⟨u, hu, hx⟩ := hx
    obtain ⟨u', hu', hy⟩ := hy
    have h := ih hx hy
    cases s with
    | true =>
      simp only [step, A] at hu hu'
      have h1 : (4:ℤ) * u = 3 * x := by exact_mod_cast hu
      have h2 : (4:ℤ) * u' = 3 * y := by exact_mod_cast hu'
      simp only [pExp, qExp]
      linear_combination 4 * h + (3:ℤ) ^ (qExp w) * (h1 - h2)
    | false =>
      simp only [step, B] at hu hu'
      have h1 : (8:ℤ) * (u + 1) = 9 * (x + 1) := by exact_mod_cast hu
      have h2 : (8:ℤ) * (u' + 1) = 9 * (y + 1) := by exact_mod_cast hu'
      simp only [pExp, qExp]
      linear_combination 8 * h + (3:ℤ) ^ (qExp w) * (h1 - h2)

/-- Gleiches Wort von x und y aus ⇒ 2^p ∣ x − y. -/
theorem trace_dvd {w : List Bool} {x y x' y' : ℕ}
    (hx : Trace w x x') (hy : Trace w y y') :
    (2:ℤ) ^ (pExp w) ∣ ((x : ℤ) - y) := by
  have h := trace_diff w hx hy
  have hcop : IsCoprime ((2:ℤ) ^ (pExp w)) ((3:ℤ) ^ (qExp w)) :=
    IsCoprime.pow ⟨-1, 1, by norm_num⟩
  have hd : (2:ℤ) ^ (pExp w) ∣ (3:ℤ) ^ (qExp w) * ((x : ℤ) - y) :=
    ⟨(x' : ℤ) - y', h.symm⟩
  exact hcop.dvd_of_dvd_mul_left hd

/-! ### Bahnen und ihre Schrittwörter -/

/-- Art des H-Schritts von n aus: `true` = A (n ≡ 0 mod 4), `false` = B. -/
def kind (n : ℕ) : Bool := decide (n % 4 = 0)

theorem step_kind {y z : ℕ} (h : H y = some z) : step (kind y) y z := by
  rcases H_eq_some_iff.mp h with hA | hB
  · have hm : y % 4 = 0 := A_mod hA
    have hk : kind y = true := by simp [kind, hm]
    rw [hk]
    exact hA
  · have hm : y % 8 = 7 := B_mod hB
    have hk : kind y = false := by
      simp [kind]
      omega
    rw [hk]
    exact hB

/-- Das Schrittwort der Länge L ab Position i. -/
def orbitWord (x : ℕ → ℕ) (i L : ℕ) : List Bool :=
  (List.range L).map (fun k => kind (x (i + k)))

theorem orbitWord_length (x : ℕ → ℕ) (i L : ℕ) : (orbitWord x i L).length = L := by
  simp [orbitWord]

theorem orbit_trace (x : ℕ → ℕ) (hx : ∀ n, H (x n) = some (x (n + 1))) (i : ℕ) :
    ∀ L, Trace (orbitWord x i L) (x i) (x (i + L)) := by
  intro L
  induction L with
  | zero => simp [orbitWord, Trace]
  | succ L ih =>
    have e : orbitWord x i (L + 1) = orbitWord x i L ++ [kind (x (i + L))] := by
      simp [orbitWord, List.range_succ]
    rw [e, show i + (L + 1) = i + L + 1 by omega]
    exact trace_append.mpr ⟨x (i + L), ih, trace_single.mpr (step_kind (hx (i + L)))⟩

/-! ### Wachstum -/

theorem step_growth {y z : ℕ} (h : H y = some z) : 8 * (z + 1) ≤ 9 * (y + 1) := by
  rcases H_eq_some_iff.mp h with hA | hB
  · unfold A at hA
    omega
  · unfold B at hB
    omega

theorem orbit_growth (x : ℕ → ℕ) (hx : ∀ n, H (x n) = some (x (n + 1))) :
    ∀ n, 8 ^ n * (x n + 1) ≤ 9 ^ n * (x 0 + 1) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    calc 8 ^ (n + 1) * (x (n + 1) + 1) = 8 ^ n * (8 * (x (n + 1) + 1)) := by ring
      _ ≤ 8 ^ n * (9 * (x n + 1)) := Nat.mul_le_mul_left _ (step_growth (hx n))
      _ = 9 * (8 ^ n * (x n + 1)) := by ring
      _ ≤ 9 * (9 ^ n * (x 0 + 1)) := Nat.mul_le_mul_left _ ih
      _ = 9 ^ (n + 1) * (x 0 + 1) := by ring

theorem orbit_growth_le (x : ℕ → ℕ) (hx : ∀ n, H (x n) = some (x (n + 1)))
    {k N : ℕ} (hk : k ≤ N) : 8 ^ N * (x k + 1) ≤ 9 ^ N * (x 0 + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hg := orbit_growth x hx k
  have h89 : 8 ^ d ≤ 9 ^ d := Nat.pow_le_pow_left (by decide) d
  calc 8 ^ (k + d) * (x k + 1) = 8 ^ d * (8 ^ k * (x k + 1)) := by ring
    _ ≤ 8 ^ d * (9 ^ k * (x 0 + 1)) := Nat.mul_le_mul_left _ hg
    _ ≤ 9 ^ d * (9 ^ k * (x 0 + 1)) := Nat.mul_le_mul_right _ h89
    _ = 9 ^ (k + d) * (x 0 + 1) := by ring

/-! ### Hauptsatz (endliche Fassung) -/

/-- Auf einer unendlichen H-Bahn ohne wiederholten Zustand sind die Schrittwörter der
Länge L an den Positionen 0, …, N paarweise verschieden, sobald
(x₀ + 1) · 9^N ≤ 4^L · 8^N. -/
theorem words_distinct (x : ℕ → ℕ) (hx : ∀ n, H (x n) = some (x (n + 1)))
    (hinj : Function.Injective x) {L N : ℕ}
    (hcond : (x 0 + 1) * 9 ^ N ≤ 4 ^ L * 8 ^ N)
    {i j : ℕ} (hij : i < j) (hj : j ≤ N) :
    orbitWord x i L ≠ orbitWord x j L := by
  intro heq
  -- gleiche Wörter ⇒ 2^p ∣ x_i − x_j
  have ti := orbit_trace x hx i L
  have tj := orbit_trace x hx j L
  rw [heq] at ti
  have hdvd := trace_dvd ti tj
  set w := orbitWord x j L with hw
  -- 4^L ≤ 2^p
  have hp : 2 * L ≤ pExp w := by
    have := pExp_ge w
    rw [hw, orbitWord_length] at this
    exact this
  have h4 : (4:ℕ) ^ L ≤ 2 ^ (pExp w) := by
    have e4 : (4:ℕ) ^ L = 2 ^ (2 * L) := by
      rw [pow_mul]
      norm_num
    rw [e4]
    exact Nat.pow_le_pow_right (by norm_num) hp
  have h4z : (4:ℤ) ^ L ≤ 2 ^ (pExp w) := by exact_mod_cast h4
  -- verschiedene Zustände ⇒ |x_i − x_j| ≥ 2^p ≥ 4^L
  obtain ⟨k, hk⟩ := hdvd
  have hne : x i ≠ x j := fun h => (Nat.ne_of_lt hij) (hinj h)
  have hk0 : k ≠ 0 := by
    rintro rfl
    apply hne
    have : (x i : ℤ) = x j := by linarith [hk]
    exact_mod_cast this
  have habs : (2:ℤ) ^ (pExp w) ≤ |(x i : ℤ) - x j| := by
    rw [hk, abs_mul, abs_of_pos (pow_pos (by norm_num : (0:ℤ) < 2) (pExp w))]
    have := Int.one_le_abs hk0
    nlinarith [pow_pos (by norm_num : (0:ℤ) < 2) (pExp w)]
  -- Wachstum ⇒ x_i + 1 ≤ 4^L und x_j + 1 ≤ 4^L
  have hbound : ∀ k, k ≤ N → x k + 1 ≤ 4 ^ L := by
    intro k hk
    have hg := orbit_growth_le x hx hk
    have h8 : 8 ^ N * (x k + 1) ≤ 8 ^ N * 4 ^ L := by
      calc 8 ^ N * (x k + 1) ≤ 9 ^ N * (x 0 + 1) := hg
        _ = (x 0 + 1) * 9 ^ N := by ring
        _ ≤ 4 ^ L * 8 ^ N := hcond
        _ = 8 ^ N * 4 ^ L := by ring
    exact Nat.le_of_mul_le_mul_left h8 (by positivity)
  have hi' : (x i : ℤ) + 1 ≤ 4 ^ L := by exact_mod_cast hbound i (by omega)
  have hj' : (x j : ℤ) + 1 ≤ 4 ^ L := by exact_mod_cast hbound j hj
  have hxi : (0:ℤ) ≤ x i := by positivity
  have hxj : (0:ℤ) ≤ x j := by positivity
  have hlt : |(x i : ℤ) - x j| < 4 ^ L :=
    abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  linarith

end Collatz414
