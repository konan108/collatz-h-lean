# Lean-Auftrag: Modul `Collatz.BlockBound` (für den lokalen Claude-Code-Agenten)

Ziel: Satz 1 des Papers „more than 1000 ascending blocks“ formal beweisen, **ohne Hypothesen**.
Rhin, V(X) und das Kettenbruch-Zertifikat bleiben extern (nicht formalisieren).

Bausteine im Repo nutzen: `trace_affine` (2^p·y = 3^q·x + N), `MaxBound.trace_growth`
(8^b(y+1) ≤ 9^b(x+1)), `B_block_dvd`/`B_block_le` (8^j ∣ x+1, 8^j ≤ x+1),
`A_block_dvd`/`A_block_le`, `MinBound.closed_min_bound` (als Vorlage für Lemma 1).

## Zu beweisende Aussagen (natürliche Zahlen, wo möglich)

1. **Lemma 0** `cycle_min_is_block_start`: Ist s Minimum eines geschlossenen Trace, dann ist
   der Schritt aus s ein B und der Schritt in s ein A (Rotation dorthin wie im Blocktausch-Plan).

2. **Blockarithmetik** `B_run_shape`: Für einen B-Lauf der Länge l von x nach y gilt
   `8^l ∣ x+1` und `8^l * (y+1) = 9^l * (x+1)` (Gleichheit, nicht nur ≤).
   A-Lauf der Länge j von y nach x': `4^j ∣ y` und `4^j * x' = 3^j * y`, also `x' < y` für j ≥ 1.

3. **Lemma 1** `closed_block_min_bound` (Ganzzahlform):
   Für einen geschlossenen Trace mit k Blöcken und jeder unteren Schranke s aller Blockstarts:
   `(2^p - 3^q) * (s+1) < k * 2^p`.
   Beweisidee: 3^q/2^p = ∏(1 - t_i), t_i = (y_i - x_i)/((x_i+1) y_i) < 1/(x_i+1);
   divisionsfrei z. B. per Induktion über Blöcke mit der Weierstraß-Ungleichung
   `1 - ∏(1-t_i) ≤ Σ t_i` in ℚ und anschließendem Ausmultiplizieren.

4. **Lemma 2** `block_growth_log`:
   `Real.log (x'+1) ≤ (1 + λ) * Real.log (x+1)` mit `λ = Real.log (9/8) / Real.log 8`,
   aus `x' ≤ y`, `8^l*(y+1) = 9^l*(x+1)` und `8^l ≤ x+1`.

5. **Satz 1** `cycle_length_bound`: Mit `b = Σ l_i` und `S_k = Σ_{i<k} (1+λ)^i`:
   `(b : ℝ) * Real.log 8 ≤ S_k * Real.log (m+1)` und
   `p = c1 * b + 2*δ/Real.log(4/3)` (reine Algebra aus p = 2a+3b, q = a+2b).

## Abnahme
- `lake build Collatz.BlockBound` fehlerfrei, `#print axioms cycle_length_bound` nur
  Standardaxiome (propext, Classical.choice, Quot.sound).
- Prüfsteine: der rationale Zyklus 4/5 → 3/5 darf Lemma 1 nicht verletzen (Lemma 1 gilt für
  positive reelle Fixpunkte; Lemma 2 braucht die Ganzzahligkeit von u_i ≥ 1).
- Commits mit eigener Identität (Hygiene-CI).
