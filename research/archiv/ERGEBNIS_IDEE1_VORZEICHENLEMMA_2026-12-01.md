# Ergebnis: Idee 1 (Rangerhaltung bei zwei Teilspuren) – abgeschlossen, besetzt

Stand 01.12.2026, main ab 5b4189f. Status: **zu den Akten gelegt**.

## Idee
Zyklus-Wort w = w1·w2 mit gleichem A/B-Gehalt je Zeile (ggf. spaltenweise). Zwei Spuren lesen
beide Zeilen gleichzeitig. Für die Zustandsdifferenz gilt D·v = M·u + E. Bei |E| < M + D und
u, v ≠ 0 bleibt das Vorzeichen erhalten; eine ganze Zeile kehrt es um. Widerspruch.
Quelle: Z6-Ideenpapier (zweite KI), Idee 1.

## Was gesichert ist
- Ganzzahliger Kern in Lean: `Collatz/SignLemma.lean` (`sign_step`, `sign_step_neg`, `sign_chain`,
  `no_negating_row`), ohne sorry und Axiome, CI grün.
- Nicht in Lean: Herleitung der Differenzgleichung aus `Trace`, Zellschranken der Familie,
  Marker und Primitivität.
- Für die Familie (U = BBA, V = BBBA, ein Marker BAB, freie BBAB/BBBA) gelten die Zellschranken
  E = 8 < 499 und E = 64 < 4235 (von Hand, mit der Konvention A: 3x/4, B: (9x+1)/8).

## Besetzung (Agent, 01.12.2026, `research/archiv/BESETZUNG_Z6_VORZEICHENLEMMA_2026-12-01.md`)
rStation 252 v1, Theorem 1 (Fenstersatz, Form M = 2) schließt die Familie bereits aus, 253 v1
verschärft. Gleicher Mechanismus. Damit **besetzt**; kein eigenes Ergebnis.

## Eigene Messungen (Skripte in `research/skripte/idee1/`)
- Ganzzeilenversion: Ein Zyklus erzwingt (D+M) | E mit E = N(w2) − N(w1). Das ist der
  Endpunkttest aus 252 (Theorem 2) ohne die Bit-Bedingung |h| ≤ 1. In Stichproben bis Länge 40
  greift |E| < D + M bei allen Paaren.
- Bis Länge 10 erfüllen alle 124.453 Zellpaare die Spaltenbedingung, 1.310 davon mit Bit-
  Präfixdifferenz 2. Stichproben bis Länge 24: Differenz höchstens 3.
- Bereich, in dem nur die Spaltenversion greift (Ganzzeile verletzt, alle Spalten ok): bei Länge
  60 und B-Anteil 0,7 12 von 40.000 Paaren, sonst keine. Mehrwert real, aber dünn.
- Gegenbeispielsuche in Systemen mit Zyklen (3x±c, 5x±c, 7x±c): kein Gegenbeispiel, aber auch
  kaum nichtleere Fälle (18 Drehungen, alle ohne Anwendbarkeit).

## Lehre
Der Vorzeichen-/Endpunkt-Mechanismus erledigt fast alle Wörter mit gleich gefüllten Hälften. Die
eigentliche Schwierigkeit von Z6 liegt bei Wörtern mit E ≥ D + M (lange B-Läufe, große Höhe).
Dort muss eine neue Idee ansetzen; die Spaltenversion bleibt nur Werkzeug.
