# Namen und Begriffe fürs Paper (Entwurf, 04.12.2026)

Ziel: Paper zur Talschranke nach langen B-Läufen, Rhin-bedingtem Ausschluss run-reicher H-Zyklen
und (falls die Zahlenprüfung trägt) der Massenbilanz mit "Schatten" langer Läufe.
Stand: Vorschlag, nichts davon ist veröffentlicht.

| Intern | Vorschlag fürs Paper | Hinweis |
|---|---|---|
| H-Abbildung | two-branch map H (Yolcu–Aaronson–Heule) | Zuschreibung statt Kürzel |
| `StairQ` | stair-sum non-divisibility (SD) | Δ ∣ N(w) für kein Wort; "divisibility" allein würde die Aussage verdrehen |
| Tal, `valley_floor` | run-conditioned floor | 71/77 nennen Talwerte "valleys" und nehmen sie nur an; im Text auf 71/77 verweisen. Vor dem Schreiben an 71/77 belegen, dass die Talwerte dort nur angenommen werden |
| `LongGap` | (K,h)-run-rich word | jedes Fenster aus h+1 Blöcken hat einen B-Lauf ≥ K |
| kurzes Fenster | run-poor window | h+1 Blöcke mit lauter k < K |
| `BigEnough` | size condition (Sz) | Ungleichung, kein Begriff; Kürzel (Sz) statt (S), damit es nicht mit (SD) verwechselt wird |
| `RhinBound1987` | Rhin's bound, used as assumption (R) | einzige externe Annahme. Rhin 1987 ist bewiesen, nur nicht in Lean formalisiert; im Text so sagen, nicht "hypothesis" |
| Dichotomie | run dichotomy | run-rich oder run-poor window. Gilt per Definition: nur als Bemerkung, nicht als Lemma mit eigenem Gewicht |
| Abdeckung (Kandidat 1) | h-shadow of long runs | Blöcke bis h nach einem langen Lauf |
| Massenbilanz | reciprocal mass inequality | 9Λ < Σ 1/x_i über B-Starts |
| Blöcke B^k A^l | blocks (run pairs) | |

## Titelvorschläge
**Empfehlung (Titel 2, gestrafft):**
Run-Conditioned Floors and a Rhin-Conditional Exclusion of Run-Rich Cycles of the Two-Branch Collatz Map
- "Lean-verified" gehört in den Abstract: Im Titel weckt es die Erwartung, dass alles formalisiert ist, Rhin eingeschlossen.
- "Two-Branch Collatz Map" statt "Collatz Map H", passend zur Tabelle.

Weitere Varianten:
1. Long Runs Cast Shadows: A Reciprocal-Mass Criterion for Positive Cycles of the Two-Branch Collatz Map (erst, wenn die Schattenbilanz trägt)
2. (Ausgangsfassung) Run-Conditioned Floors and a Lean-Verified Rhin-Conditional Exclusion of Run-Rich Cycles of the Collatz Map H
3. ~~Proven Valley Floors for Dimer Cycles: From Assumed to Verified Lower Bounds~~ verworfen: greift 71/77 schon im Titel an, und "Dimer" ist ein interner Begriff

## Vorbehalte
- Neuheitsprüfung vom 02.12.: "nicht gefunden", nicht "neu"; Hercher (arXiv 2201.00406), Merle (Zulip), Zenodo nicht geprüft.
- Paper 71 hat dasselbe Schema "Talschranke + Rhin"; Abgrenzung muss im Text stehen.
- Titel 1 erst, wenn die Zahlenprüfung zur Schattenbilanz trägt.
