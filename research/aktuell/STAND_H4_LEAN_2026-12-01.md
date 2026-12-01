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

- `HeightPropBig.lean` (Rechenlemma, Branch bigenough):
  - `logb_four_three_ge`: `α ≥ 42/53`; `big_of_bounds`, `bigEnough_of_bounds` (ganzzahlige Bedingung
    `143·b·p·53^h ≤ 10·a·E·42^h` aus `(2Q)^a ≤ 2^b`, `2^E ≤ (9^K−1)^p`).
  - `K0 m h = ⌈143·m·53^h/(30·42^h)⌉`, `bigEnough_of_K0`: `blockQ P ≤ Q`, `2Q ≤ 2^m`, `K ≥ K0` ⇒ `BigEnough`
    (grob, ca. 5–7 % über der Tabelle, z. B. q = 10^6, h = 2: 160 statt 151).
  - `bigEnough_q{3,6,9,12}_h{1..4}`: ganze Tabelle exakt in Lean (`decide +kernel`).
  - `no_H_cycle_of_K0`: Endsatz mit `2·(2·#B + #A) ≤ 2^m`, `K0 m h ≤ K`; offen bleibt nur `LongGap`.

- `HeightPropBig.lean` (Forts.): `longGap_of_all_long`, `no_H_cycle_of_all_long` (alle B-Läufe ≥ K).
- `HeightPropUniq.lean`:
  - `blocks_of_word_pos` (in HeightPropCycle): Blöcke mit `k, l ≥ 1`; `blocksWord_inj` auf solchen Listen.
  - `blocksWord_split`, `rot_blocks`: Rotation des Blockworts ⇒ Rotation der Blockliste (`drop j ++ take j`).
  - `longGap_rotate`, `longGap_dropTake`: `LongGap` rotationsinvariant.
  - **`no_H_cycle_word`**: Ausschluss, wenn `2·(2·#B + #A) ≤ 2^m`, `K ≥ K0 m h` und `LongGap P0 K h`
    für **eine** kanonische Blockdarstellung `P0` einer Rotation von `w`.
- `HeightPropGap.lean` (Dichotomie):
  - `not_longGap_window`, `longGap_or_short_window`: entweder `LongGap` oder ein Fenster aus `h+1`
    aufeinanderfolgenden Blöcken mit lauter `k < K` (kurzes Fenster).
  - `longGap_exists_long`, `six_m_le_K0` (`6·m ≤ K0 m h` für `h ≥ 1`), `longGap_K0_long_run`:
    `LongGap` verlangt einen B-Lauf `≥ 6·m`, also etwa `6·log₂` der Wortlänge.
  - **`H_cycle_has_short_window`**: Kontraposition von `no_H_cycle_word` — jeder verbleibende
    Zykluskandidat hat in seiner kanonischen Blockdarstellung ein kurzes Fenster.

## K-Tabelle für `BigEnough` (kleinstes K, M ≤ 2q; seit HeightPropBig in Lean bestätigt)
| q | h=1 | h=2 | h=3 | h=4 |
|---|---|---|---|---|
| 10^3 | 63 | 79 | 100 | 126 |
| 10^6 | 120 | 151 | 190 | 240 |
| 10^9 | 176 | 222 | 281 | 354 |
| 10^12 | 233 | 294 | 371 | 468 |

## Offen
- Rechenlemma `BigEnough`: erledigt (HeightPropBig.lean).
- Dichotomie `LongGap` / beschränkte Läufe: erledigt (HeightPropGap.lean). `LongGap` deckt nur Kandidaten
  mit B-Läufen `≥ 6·log₂ |w|` in jedem Fenster ab; der typische Kandidat (mittlerer B-Lauf ≈ 2,44 je
  A-Lauf) fällt in den Fall beschränkter Läufe.
- Fall beschränkter Läufe (Kern): Talschranke für Fenster mit lauter `k < K` und geringer Wiederholung,
  die mindestens wie `r^14.3` wächst. Diophantische Frage (kleine Reste `−N(V)/M_V mod 2^p`), keine
  Kombinatorik; numerisch nur für K = 3, h ≤ 6 untersucht: research/aktuell/Z6_WIEDERHOLUNGSARME_TALWERTE_2026-12-01.md.
- Rhin-Hypothese bleibt Hypothese.

## Neuheitsprüfung und Veröffentlichung (02.12.2026)
- Neuheitsprüfung abgeschlossen: research/aktuell/NEUHEITSPRUEFUNG_ERGEBNIS_H4_2026-12-02.md (Auftrag:
  research/aktuell/NEUHEITSPRUEFUNG_AUFTRAG_H4_2026-12-02.md). Engster Vorläufer auf rStation: Papers 71 und 77
  (Schema „Talschranke + Rhin ⇒ Zyklusausschluss“, dort mit angenommener Talschranke). Neu nach
  Stichwort- und Volltextvergleich: bewiesene Talschranke nach langem B-Lauf (A, schwächer als
  die Annahme in 71/77), Abdeckung C, Dichotomie D, Lean-Kette E. „Neu“ heißt hier „nicht gefunden“.
- Einschätzung: kein eigenes Paper. Veröffentlicht ist stattdessen die Forumsnotiz
  https://rstation.ai/r/collatz/posts/148 (Quelle: paper/forum-note-valley-floor-2026-12-02.md).
- Nicht verifiziert (aus der Sitzung nicht erreichbar): arXiv 2201.00406 (Hercher) und der
  Lean-Zulip-Thread „Conditional no-cycle proof for Collatz“ (Merle); vor einem Paper direkt prüfen.
- Wartet auf: Reaktion der Autoren von 71/77 auf Beitrag 148; danach entscheiden, ob ein Paper lohnt.
