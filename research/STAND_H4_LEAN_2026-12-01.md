# Stand H4 in Lean (01.12.2026, main ab 65d31a2)

Alle Sätze: CI grün, Axiome nur propext, Classical.choice, Quot.sound, kein sorry.
Einzige sichtbare Hypothese: `RhinBound1987` (Rhin 1987, Formel (7), nicht bewiesen).

## Dateien und Sätze
- `HeightProp.lean`: H1–H3 (`bRun_lower`, `aRun_rpow_le`, `valley_chain`).
- `HeightPropH4.lean`: `valley_after_long_run`, Produktformel, `cycle_valley_bound`
  (Talschranke nur für `i < n`).
- `HeightPropBridge.lean`: `cycle_nat_bound` (natürliche Folgen mit `BRun`/`ARun`).
- `HeightPropFloor.lean`:
  - `valley_floor`, `valley_at_long_run`, `valley_floor0`: Tal `≥ (9^K−1)^(α^h)` für alle
    Abstände `0 ≤ d ≤ h` (`h ≥ 1`) nach einem B-Lauf der Länge `≥ K`.
  - `cycle_long_run_bound(_M)`: `(9^K−1)^(α^h) < M^13.3·n` bzw. `< M^14.3`.
  - `cycleM_le_two_q`, `two_le_cycleM`: `M ≤ 2q`, `M ≥ 2` automatisch, `q = 2Σk + Σl`.
  - `no_cycle_of_long_runs(_q)`: Ausschluss, falls `(2q)^14.3 ≤ (9^K−1)^(α^h)`.
- `HeightPropCycle.lean` (Brücke Wort → Blöcke):
  - `blocksWord`, `blocks_of_word`, `blocks_trace`, `no_cycle_blocks`.
  - `rotate_word`, `cycle_word_blocks`, `trace_pos`.
  - **Endsatz `no_H_cycle_of_long_runs`**: positiver geschlossener H-Pfad `w` mit A und B
    existiert nicht, wenn jede Blockrotation `LongGap P K h` und `BigEnough P K h` erfüllt.

## K-Tabelle für `BigEnough` (kleinstes K, M ≤ 2q, Python-Rechnung, nicht in Lean)
| q | h=1 | h=2 | h=3 | h=4 |
|---|---|---|---|---|
| 10^3 | 63 | 79 | 100 | 126 |
| 10^6 | 120 | 151 | 190 | 240 |
| 10^9 | 176 | 222 | 281 | 354 |
| 10^12 | 233 | 294 | 371 | 468 |

## Offen
- Rechenlemma: `BigEnough` aus `K`, `q` und `h` (Real.logb-Abschätzung), bisher nur numerisch.
- Kombinatorik: für welche Wortklassen gilt `LongGap` (Paper-Aussage, Besetzung prüfen).
- Fall beschränkter Läufe: research/Z6_WIEDERHOLUNGSARME_TALWERTE_2026-12-01.md.
- Rhin-Hypothese bleibt Hypothese; Neuheitsprüfung der Kombination steht aus.
