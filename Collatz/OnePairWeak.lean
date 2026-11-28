module

public import Collatz.OnePairComplete

set_option linter.style.header false

/-!
# Ein Blockpaar ohne Rhin: Reduktion auf eine schwache Lückenschranke

Satz: Es gibt keinen positiven H-Zyklus mit Wort A^a B^b (a, b > 0), sofern für
p ≥ 9 die schwache Lückenschranke `SixthGap 9` gilt:

  3^q < 2^p  ⇒  9^p ≤ (2^p − 3^q)^6,   d. h.  2^p − 3^q ≥ 2^(0,528·p).

Das ist erheblich schwächer als Rhins Ungleichung (`RhinBound`) und wird ebenfalls nur
als ausdrückliche Hypothese übergeben (kein Axiom). Numerisch gilt sie für alle p ≥ 9
(geprüft bis p = 4000).

Beweisgang (g = gap a b = 4^a·8^b − 3^a·9^b > 0, Zyklus ⇒ g ∣ 4^a·(9^b − 8^b)):
1. g ungerade ⇒ g ∣ 9^b − 8^b.
2. 8^b·(4^a − 3^a) = 3^a·(9^b − 8^b) + g ⇒ g ∣ 8^b·(4^a − 3^a) ⇒ g ∣ 4^a − 3^a.
3. g < 4^a und g < 9^b ⇒ g^6 < 64^a·729^b ≤ 9^(2a+3b) = 9^p.
4. Widerspruch zu `SixthGap 9` für p ≥ 9; die drei Paare mit p < 9 per Rechnung.

Keine endliche Prüfung mit `native_decide`, kein Logarithmus.
-/

@[expose] public section

namespace Collatz414

/-- Schwache Lückenschranke: 2^p − 3^q ≥ 9^(p/6) für alle p ≥ p₀ mit 3^q < 2^p. -/
def SixthGap (p₀ : ℕ) : Prop :=
  ∀ p q : ℕ, p₀ ≤ p → 3 ^ q < 2 ^ p → 9 ^ p ≤ (2 ^ p - 3 ^ q) ^ 6

private theorem eightLtNine4 {l : ℕ} (hl : 0 < l) : (8:ℕ) ^ l < 9 ^ l :=
  Nat.pow_lt_pow_left (by norm_num) (Nat.pos_iff_ne_zero.mp hl)

/-- gap ist ungerade. -/
theorem gap_odd {a b : ℕ} (ha : 0 < a) (hd : 0 < gap a b) : gap a b % 2 = 1 := by
  have hE : (4 ^ a * 8 ^ b) % 2 = 0 := by
    have : Even (4 ^ a * 8 ^ b) := (Nat.even_pow.mpr ⟨⟨2, rfl⟩, ha.ne'⟩).mul_right _
    exact Nat.even_iff.mp this
  have hO : (3 ^ a * 9 ^ b) % 2 = 1 := by
    have : Odd (3 ^ a * 9 ^ b) := (Odd.pow ⟨1, rfl⟩).mul (Odd.pow ⟨4, rfl⟩)
    exact Nat.odd_iff.mp this
  have hd' := hd
  unfold gap scale at hd' ⊢
  omega

theorem gap_coprime_two_pow {a b : ℕ} (ha : 0 < a) (hd : 0 < gap a b) (k : ℕ) :
    Nat.Coprime (gap a b) (2 ^ k) := by
  have h2 : Nat.Coprime (gap a b) 2 :=
    (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      (by have := gap_odd ha hd; omega)))
  exact Nat.Coprime.pow_right _ h2

/-- Schritte 1 und 2: gap teilt 9^b − 8^b und 4^a − 3^a. -/
theorem gap_dvd_pair {a b x : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hg : gap a b * x = offset a b) (hd : 0 < gap a b) :
    gap a b ∣ 9 ^ b - 8 ^ b ∧ gap a b ∣ 4 ^ a - 3 ^ a := by
  have e4 : (4:ℕ) ^ a = 2 ^ (2 * a) := by rw [pow_mul]; norm_num
  have e8 : (8:ℕ) ^ b = 2 ^ (3 * b) := by rw [pow_mul]; norm_num
  -- Schritt 1
  have hdvd : gap a b ∣ 4 ^ a * (9 ^ b - 8 ^ b) := ⟨x, hg.symm⟩
  have h1 : gap a b ∣ 9 ^ b - 8 ^ b := by
    have hc := gap_coprime_two_pow ha hd (2 * a)
    rw [← e4] at hc
    exact Nat.Coprime.dvd_of_dvd_mul_left hc hdvd
  refine ⟨h1, ?_⟩
  -- Schritt 2 (ganzzahlig)
  have h89 := eightLtNine4 hb
  have h34 : (3:ℕ) ^ a ≤ 4 ^ a := Nat.pow_le_pow_left (by norm_num) a
  have hle : 3 ^ a * 9 ^ b ≤ 4 ^ a * 8 ^ b := by
    have hd' := hd
    unfold gap scale at hd'
    omega
  have hG : ((gap a b : ℕ) : ℤ) = (4:ℤ) ^ a * 8 ^ b - 3 ^ a * 9 ^ b := by
    unfold gap scale
    rw [Nat.cast_sub hle]
    push_cast
    ring
  have h1z : ((gap a b : ℕ) : ℤ) ∣ (((9 ^ b - 8 ^ b : ℕ) : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr h1
  rw [Nat.cast_sub h89.le] at h1z
  push_cast at h1z
  have hkey : (8:ℤ) ^ b * (4 ^ a - 3 ^ a) = 3 ^ a * (9 ^ b - 8 ^ b) + (gap a b : ℤ) := by
    rw [hG]
    ring
  have h2z : ((gap a b : ℕ) : ℤ) ∣ (((8 ^ b * (4 ^ a - 3 ^ a) : ℕ) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub h34]
    push_cast
    rw [hkey]
    exact dvd_add (dvd_mul_of_dvd_right h1z _) (dvd_refl _)
  have h2 : gap a b ∣ 8 ^ b * (4 ^ a - 3 ^ a) := Int.natCast_dvd_natCast.mp h2z
  have hc := gap_coprime_two_pow ha hd (3 * b)
  rw [← e8] at hc
  exact Nat.Coprime.dvd_of_dvd_mul_left hc h2

/-- Schritt 3: gap^6 < 9^(2a+3b). -/
theorem gap_sixth_lt {a b x : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hg : gap a b * x = offset a b) (hd : 0 < gap a b) :
    gap a b ^ 6 < 9 ^ (2 * a + 3 * b) := by
  obtain ⟨h1, h2⟩ := gap_dvd_pair ha hb hg hd
  have h89 := eightLtNine4 hb
  have h34 : (3:ℕ) ^ a < 4 ^ a := Nat.pow_lt_pow_left (by norm_num) (Nat.pos_iff_ne_zero.mp ha)
  have hA : gap a b < 4 ^ a := by
    have := Nat.le_of_dvd (by omega) h2
    have : 0 < (3:ℕ) ^ a := by positivity
    omega
  have hB : gap a b < 9 ^ b := by
    have := Nat.le_of_dvd (by omega) h1
    have : 0 < (8:ℕ) ^ b := by positivity
    omega
  have hsq : gap a b * gap a b < 4 ^ a * 9 ^ b :=
    calc gap a b * gap a b < 4 ^ a * gap a b := mul_lt_mul_of_pos_right hA hd
      _ ≤ 4 ^ a * 9 ^ b := Nat.mul_le_mul_left _ hB.le
  have hcube : (gap a b * gap a b) ^ 3 < (4 ^ a * 9 ^ b) ^ 3 :=
    Nat.pow_lt_pow_left hsq (by norm_num)
  have e6 : gap a b ^ 6 = (gap a b * gap a b) ^ 3 := by ring
  have eR : ((4:ℕ) ^ a * 9 ^ b) ^ 3 = 64 ^ a * 729 ^ b := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm a 3, mul_comm b 3, pow_mul, pow_mul]
    norm_num
  have h6481 : (64:ℕ) ^ a ≤ 81 ^ a := Nat.pow_le_pow_left (by norm_num) a
  have e9 : (9:ℕ) ^ (2 * a + 3 * b) = 81 ^ a * 729 ^ b := by
    rw [pow_add, pow_mul, pow_mul]
    norm_num
  rw [e6, e9]
  calc (gap a b * gap a b) ^ 3 < 64 ^ a * 729 ^ b := by rw [← eR]; exact hcube
    _ ≤ 81 ^ a * 729 ^ b := Nat.mul_le_mul_right _ h6481

/-- Kein Zyklus A^a B^b mit a, b > 0 unter der schwachen Lückenschranke. -/
theorem noOnePairCycle_weak (hW : SixthGap 9) {a b x v : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h₁ : Run A a x v) (h₂ : Run B b v x) : False := by
  obtain ⟨hg, hd, _⟩ := onePairFacts ha hb h₁ h₂
  by_cases hp : 2 * a + 3 * b < 9
  · have hA : a < 4 := by omega
    have hB : b < 3 := by omega
    interval_cases a <;> interval_cases b <;>
      first
      | omega
      | (norm_num [gap, scale, offset] at hg; omega)
  · rw [not_lt] at hp
    have hlt := gap_sixth_lt ha hb hg hd
    have e2p : (2:ℕ) ^ (2 * a + 3 * b) = 4 ^ a * 8 ^ b := by
      rw [pow_add, pow_mul, pow_mul]
      norm_num
    have e3q : (3:ℕ) ^ (a + 2 * b) = 3 ^ a * 9 ^ b := by
      rw [pow_add, pow_mul]
      norm_num
    have hgap : gap a b = 2 ^ (2 * a + 3 * b) - 3 ^ (a + 2 * b) := by
      rw [e2p, e3q]
      rfl
    have hX : (3:ℕ) ^ (a + 2 * b) < 2 ^ (2 * a + 3 * b) := by
      have hd' := hd
      unfold gap scale at hd'
      rw [e2p, e3q]
      omega
    have hW' := hW (2 * a + 3 * b) (a + 2 * b) hp hX
    rw [← hgap] at hW'
    exact absurd hW' (not_le.mpr hlt)

/-- Dasselbe direkt für H und für beliebigen Startpunkt im Zyklus. -/
theorem noHCycleAB_weak (hW : SixthGap 9) {a b y : ℕ} {u v : List Bool}
    (ha : 0 < a) (hb : 0 < b)
    (hw : u ++ v = wordAB a b) (h : Trace (v ++ u) y y) : False := by
  obtain ⟨x, hx⟩ := trace_rotate h
  rw [hw] at hx
  unfold wordAB at hx
  obtain ⟨w, h₁, h₂⟩ := trace_append.mp hx
  exact noOnePairCycle_weak hW ha hb ((run_iff_trace true).mpr h₁)
    ((run_iff_trace false).mpr h₂)

end Collatz414
