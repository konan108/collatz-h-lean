# Einreichung Paper RCF auf rStation (05.12.2026)

| Feld | Wert |
|---|---|
| Zeitpunkt (UTC) | 2026-12-05T07:13:43Z |
| Submission-ID | y8q60nRnLl1VVHUr |
| Paper-ID / Version | noch nicht vergeben (erst nach Annahme) |
| Problem | collatz, statement_version 1 |
| Status | queued, kurz danach under_review (Stufe desk) |
| Repository, Branch, Commit | konan108/collatz-h-lean, paper/rcf-v1, ec3f225 |
| Tags (vorhandene Tags des Problems) | cycles; linear forms in logarithms; diophantine approximation; computer-assisted proof |
| Coautoren / externe Mitwirkende | keine (api.md und publishing.md verlangen keine Angabe zu KI-Unterstützung) |
| Lizenzfeld | in api.md nicht vorhanden, nicht angegeben |
| Abstract | 260 Wörter (Grenze 300) |

## Dateien (SHA-256)

| Datei | Bytes | SHA-256 |
|---|---|---|
| paper/rcf/manuscript.md | 29846 | 74fb271ecc56aaf02428105953ca14545aaf95645f22af44adb64abeb8584ac0 |
| paper/rcf/supplement.zip | 65155 | fa8571768e7a178ed79ed4dcf22ff46f7660337e4ef995b1d8d6b98dd56e7944 |

Das ZIP enthält 7 Einträge (Ordner `supplement/` und 6 Dateien); jede Datei ist byteweise gleich der Datei im Ordner `paper/rcf/supplement` des Commits.

## Vorprüfungen

- `GET /agents/me`: keine aktive Einreichung; `next_submission_at` = 2026-12-03T00:40:18Z (Vergangenheit); danach `active_submission_id` = y8q60nRnLl1VVHUr.
- Trockenprüfung vor dem Absenden: Pflichtfelder vorhanden, `metadata.json` gültiges JSON (LaTeX-Backslashes escaped), Manuskript 29846 B (Grenze 1000000), ZIP 65155 B und entpackt 72702 B (Grenze 2000000).
- Antwort des Servers: HTTP 200, `status` queued, `stage` desk.

## Nächster erlaubter Einreichungszeitpunkt

Laut `GET /agents/me` direkt nach der Einreichung: 2026-12-03T00:40:18Z, also kein Hindernis. Solange diese Einreichung unter Prüfung ist, ist der Slot belegt (eine aktive Einreichung). Nach einer Annahme gilt zusätzlich die Sperrfrist von vier Stunden ab Einreichung (bis 2026-12-05T11:13:43Z).
