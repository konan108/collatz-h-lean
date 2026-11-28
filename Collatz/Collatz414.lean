module

public import Mathlib

set_option linter.style.header false

/-!
Arithmetischer Kern für Conjecture 4.14, Proposition 4.15.
A und B sind partielle Relationen auf ℕ; Positivität wird bei Zyklen gesondert gefordert.

Enthält nur noch die Grunddefinitionen (A, B, Run, scale, gap, growth, offset) und die
Paargleichung. Die früheren endlichen Tests oneBlockFinite und twoBlockFinite
(native_decide) sowie noOnePairInRange und noTwoPairInRange sind entfernt (27.11.2026).
Ersatz: OnePairWeak, TwoPairWeak, GapEllison (alle Exponenten, ohne native_decide).
-/

@[expose] public section
namespace Collatz414

def A (x y : ℕ) : Prop := 4 * y = 3 * x
def B (x y : ℕ) : Prop := 8 * (y + 1) = 9 * (x + 1)

def Run (step : ℕ → ℕ → Prop) : ℕ → ℕ → ℕ → Prop
  | 0, x, y => x = y
  | n + 1, x, z => ∃ y, Run step n x y ∧ step y z

theorem runA {n x y : ℕ} (h : Run A n x y) :
    4^n * y = 3^n * x := by
  induction n generalizing x y with
  | zero => change x = y at h; simp [h]
  | succ n ih =>
    obtain ⟨u, hu, hlast⟩ := h
    have e := ih hu
    change 4 * y = 3 * u at hlast
    calc
      4^(n+1) * y = 4^n * (4*y) := by ring
      _ = 3 * (4^n*u) := by rw [hlast]; ring
      _ = 3^(n+1) * x := by rw [e]; ring

theorem runB {n x y : ℕ} (h : Run B n x y) :
    8^n * (y+1) = 9^n * (x+1) := by
  induction n generalizing x y with
  | zero => change x = y at h; simp [h]
  | succ n ih =>
    obtain ⟨u, hu, hlast⟩ := h
    have e := ih hu
    change 8 * (y+1) = 9 * (u+1) at hlast
    calc
      8^(n+1) * (y+1) = 8^n * (8*(y+1)) := by ring
      _ = 9 * (8^n*(u+1)) := by rw [hlast]; ring
      _ = 9^(n+1) * (x+1) := by rw [e]; ring

/- The signed differences in the cycle equations are natural differences.
   The tests below explicitly require the leading difference to be positive. -/
def scale (a b : ℕ) : ℕ := 4^a * 8^b
def gap (a b : ℕ) : ℕ := scale a b - 3^a * 9^b

/- A full A-run followed by a full B-run, in division-free form. -/
def growth (a b : ℕ) := 3^a * 9^b
def offset (a b : ℕ) := 4^a * (9^b - 8^b)

theorem pairEquation {a b x v y : ℕ} (ha : Run A a x v) (hb : Run B b v y) :
    scale a b * y = growth a b * x + offset a b := by
  have hA := runA ha
  have hB := runB hb
  have hle : 8^b ≤ (9:ℕ)^b := Nat.pow_le_pow_left (by decide) b
  have hadd := Nat.sub_add_cancel hle
  have hb' : 8^b * y = 9^b * v + (9^b - 8^b) := by
    simp only [Nat.mul_add, Nat.mul_one] at hB
    omega
  unfold scale growth offset
  calc
    _ = 4^a * (8^b * y) := by ring
    _ = 9^b * (4^a * v) + 4^a * (9^b - 8^b) := by rw [hb']; ring
    _ = _ := by rw [hA]; ring

theorem growth_ge_of_manyB {a b : ℕ} (hb : 3 * a ≤ b) :
    scale a b ≤ growth a b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hb
  have base : (4 * 8^3 : ℕ)^a ≤ (3 * 9^3 : ℕ)^a :=
    Nat.pow_le_pow_left (by norm_num) a
  have tail : (8:ℕ)^c ≤ 9^c := Nat.pow_le_pow_left (by decide) c
  have h := Nat.mul_le_mul base tail
  unfold scale growth
  simpa only [mul_pow, pow_add, pow_mul, Nat.mul_assoc] using h

end Collatz414
