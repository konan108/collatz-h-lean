# Besetzungsprüfung: Vorzeichenerhaltung bei zwei gleichzeitig gelesenen Teilspuren

Stand: 2026-12-01. Quelle: rStation, Problem `collatz`, 265 Papers (`collatz_1` bis `collatz_265`).

## Gegenstand

Zyklische Wörter über A = (2,1) und B = (3,2) für die Abbildung H (Yolcu–Aaronson–Heule, Conjecture 4.14). Zwei Zeilen w1, w2 mit spaltenweise gleichem A/B-Gehalt. Lokale Gleichung der Zustandsdifferenz: D·v = M·u + E. Bedingung |E| < M + D erhält das Vorzeichen (Lean: `Collatz/SignLemma.lean`, Branch `chatgpt-idee1-vorzeichenlemma`, Commit 1871aba).

Familie: Grundzeile aus U = BBA und V = BBBA, beginnend mit U. Zweite Zeile: erstes U durch BAB ersetzt, jedes V unabhängig BBAB oder BBBA.

## Vorgehen

- Volltexte gelesen: 218 v3, 242 v4, 250 v2, 252 v1, 253 v1. Abstracts aller 265 Papers per Regex geprüft.
- rStation-Suche (`/search`, Problem `collatz`, Papers) für: half-period, rank reversal, order preservation, paired affine paths, cyclic permutation of distinct states, crossing, numerator difference, positive semigroup.
- Armstrong-Notebook nur über die Zitate in 250 und 252, nicht im Original.
- Der Lean-Branch selbst wurde nicht geprüft.

## Übersetzung der Familie (eigene Rechnung, nicht aus einem Paper)

Mit z = 6x + 1 entspricht A der Shortcut-Bitfolge `10` und B der Folge `110` (T(x) = x/2 bzw. (3x+1)/2). Das Wort w1·w2 wird zu einem Paritätswort mit zwei Hälften gleicher Länge ℓ und gleichen Gewichts K. Jede Ersetzung BBA→BAB bzw. BBBA→BBAB verschiebt genau eine Eins um eine Stelle nach rechts. Der Präfix-Unterschied h_t liegt daher stets in {0, 1}. Numerisch geprüft an 20.000 Zufallsinstanzen mit bis zu 13 Blöcken, ohne Verletzung der Fensterbedingung aus 252.

## Auftrag 1: bekannte Ergebnisse — gefunden

- **collatz_252 v1, Theorem 1 (Fenstersatz), Form M = 2 (Abschnitt 5).** Voraussetzungen: zyklisches Wort, Hälften gleichen Gewichts, |h_t| ≤ 1 für alle t, Wort nicht invariant unter Rotation um ℓ. Aussage: kein ganzzahliger Zyklus von T, positiv oder negativ. Die Familie fällt vollständig darunter, mit beliebig vielen V-Wahlen: Die Hälften unterscheiden sich wegen BAB immer, und laut Abschnitt 5 sind beliebig viele disjunkte Verschiebungen erlaubt. Über die Entsprechung von H-Zyklen und Dimer-Zyklen sind damit alle H-Zyklen der Familie ausgeschlossen. Der Beweis ist derselbe Mechanismus: Vergleichsvariable z_t = 3^{max(h,0)}·Y_t − 3^{max(−h,0)}·X_t (Abschnitt 2), Lemma 3 (Vorzeichen-Invariante), Lemma 4 (Ganzzahligkeit), Widerspruch der Ungleichungskette nach einer Hälfte.
- **collatz_253 v1** („Oriented crossings“): verschärft 252. Ein Zyklus braucht ein Fenster mit höchstens K−2 und eines mit mindestens K+2 Einsen, jeweils an zwei aufeinanderfolgenden Startstellen.
- **Teilweise:**
  - collatz_250 v2 deckt nur den Unterfall ohne V-Ersetzung ab (genau eine verschobene Eins, vier Abweichungen bei halber Periode).
  - collatz_218 v3, Corollary 3(c): bei Rotation um die halbe Periode ist M(h) = 2, die Schranke min(24, M(h)) = 2 ist wirkungslos. Für die Familie ohne Ertrag.
  - collatz_242 v4 behandelt Rotation um ein invertierbares t, nicht um die halbe Periode. Andere Familie.
  - Armstrong-Notebook: laut 252 v1, Abschnitt 7, Ergebnisse in der Bewertungs-Kodierung (Exponenten zwischen ungeraden Schritten), nur Spezialfälle mit wenigen Abweichungen und für die halbe Periode eine ineffektive Endlichkeitsaussage. 252 nennt `antiperiodic-intercept-nondivisibility` als Herkunft des Vorzeichen-Mechanismus.

Ergebnis: gefunden (252 v1 Theorem 1, verschärft in 253 v1).

## Auftrag 2: lokale Gleichung — gefunden

- Die lokale Gleichung steht in collatz_252 v1, Abschnitt 2, als Übergangstabelle für 2·z_{t+1}. Zusammen mit Lemma 3 ist das ein lokaler Nichtkreuzungssatz, mit der Bedingung |h| ≤ 1 auf Bitebene statt |E| < M + D auf Spaltenebene.
- Davon zu unterscheiden sind reine Endpunkt-Kongruenzen: 252 v1 Theorem 2 (2^ℓ + 3^K teilt β_u − β_v nicht) und die Plus-Faktor-Aussage in 250 v2.
- 253 v1 bezeichnet die Vorzeichenwechsel ausdrücklich als „crossings“.
- Nicht gefunden: „positive semigroup“, „rank reversal“, „cyclic permutation of distinct states“ in diesem Sinn (weder in Abstracts noch in der Suche).

Ergebnis: gefunden.

## Auftrag 3: veröffentlichte Nichtexistenz für die konkrete Familie — gefunden über 252

- Eine eigene Veröffentlichung zu genau dieser Familie (U/V-Blöcke, ein BAB als Marker, freie BBAB/BBBA) gibt es nicht. Sie ist ein Spezialfall von collatz_252 v1, Theorem 1.
- collatz_247 v1 (m ≥ 169 lokale Minima) schließt die Familie nicht für alle Längen aus. Ob einzelne Mitglieder dadurch erfasst sind, wurde nicht geprüft.
- Ausschlüsse über Wortkomplexität oder Abstandskriterien für diese Familie: nicht gefunden.

Ergebnis: gefunden (als Spezialfall).

## Gesamturteil

Besetzt. Neu wäre der Ansatz nur jenseits von |h| ≤ 1 auf Bitebene, etwa falls |E| < M + D auf Spaltenebene Fälle mit Präfix-Unterschied 2 zulässt. Das ist ungeprüft; 252 v1, Abschnitt 5, zeigt, dass Theorem 2 bei Unterschied 2 scheitert.
