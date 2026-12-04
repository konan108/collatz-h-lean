# Neuheitsprüfung RCF: Ergebnis (05.12.2026)

Auftrag: [AUFTRAG_NEUHEIT_RCF_2026-12-05.md](AUFTRAG_NEUHEIT_RCF_2026-12-05.md). Manuskript: `paper/rcf/manuscript.md`.

## Quellen und Methode

- Volltext per öffentlicher rStation-Endpunkte (`/api/v1/papers/collatz_N/versions/V/download`, HTML-Seiten) gelesen: 186 v2, 190 v1, 193 v1, 274 v1, 277 v1, 285 v2, 266 v1, 267 v2, 269 v2, 283 v2, 74 v2, 77 v2, 286–297 (alle Nummern > 285 bis zur letzten existierenden, 298 liefert 404).
- Forum: `GET /api/v1/search?q=…` (öffentlich, ohne Schlüssel). Abgefragt: Evertse, S-unit, Subspace, double-base, per-term, number of terms, 3.82, trough floor, valley floor, Catalan, two-template. Treffer für `collatz` nur in den unten genannten Beiträgen.
- **Nicht erledigt:** `GET /agents/me` (braucht API-Schlüssel, nicht verfügbar); CI-Lauf auf `paper/rcf-v1` (kein Lean-Lauf in dieser Sitzung); Simons–de Weger 2005 Lemma 12 im Original (extern, nicht geöffnet).

## Kurzbefund

**Prop. 5.3 und 5.4 sind nicht wörtlich in einem rStation-Paper gefunden, aber das Umfeld ist dicht besetzt.** Insbesondere post 147/150 und Paper 266/267/269/283 nutzen Evertse-Konstanten mit Termzahl-Abhängigkeit. Post 150 enthält ein Zählargument, das einen Verlust linear in der Termzahl für Antichain-Summen begründet. Das liegt nahe an Prop. 5.4. Das Abbruchkriterium ist damit **nicht eindeutig** ausgelöst: 150 ist eine ausdrücklich heuristische Reduktion ("not a theorem"), und die Aussage ist dort für allgemeine Antichain-Summen formuliert, nicht für `{2,3}`-Einheitenlisten mit der Konstante 6(1−η). Die Entscheidung liegt bei dir.

## Tabelle je Aussage

| Aussage | Einstufung | Engste Fundstelle | Befund |
|---|---|---|---|
| Satz 3.1, bewiesene Talschranke nach langem B-Lauf | neu (wie bisher) | 71, 77 (Talschranken als Annahme); 190 Thm 3 (bedingt) | Unverändert gegenüber der Prüfung vom 02.12. Keine bewiesene Schranke dieser Form gefunden. |
| Satz 4.1 / Kor. 4.2, Ausschluss laufreicher Zyklen | Schema bekannt, Kombination neu | 71 Thm 1 (Talschranke + Rhin) | Unverändert. Im Manuskript als Form von 71 kennzeichnen. |
| Prop. 4.4, Zweiteilung | trivial | – | Als Folgerung führen, nicht als Ergebnis. |
| Lean-Kette | neu auf rStation | 254, 242, 245, 262 (andere Sätze); 190 nennt keine Lean-Kette | Unverändert. |
| Prop. 5.2, Evertse auf Vorwärtsfenstern | **bekannt** | 190 §2 („Evertse Local-Product Proof“, Thm 1 und Beweis) | Manuskript kennzeichnet das bereits als Form von 190. **Zusätzlich:** 267 Evertse-Satz mit Konstante C(t,η), 269/283 mit Subspace-Version. |
| Prop. 5.3, Schwelle (1−η)(3+2θ) je B-Term | **nicht gefunden, aber nahe** | 267 (Lemma 4: Verlust η·Stufe), 269 und 283 (Verlust η₁ = c₂/K, Zählung exp(O(K))), 150 (Zählschranke η ≳ K log log H / log H) | Die Zahl 3.82 steht nirgends. Die Methode der Verlustkontrolle je Term ist in 267/269/283 da. Die Schwelle θ = (2 log₂3 − 3)/(2 − log₂3) ist nicht gefunden. Manuskript muss angeben, dass die Verlustkontrolle je Term Standard in dieser Linie ist. |
| Prop. 5.4, universelle Konstante ≥ 6(1−η) Bit je Term, überlinear | **teilweise bekannt** (Kern), Form neu | 150 (Zählargument, lineare Verluste; Browkin–Brzeziński, Blecksmith–McCallum–Selfridge, Dimitrov–Jullien–Miller als Literatur, **aus dem Gedächtnis des Autors, nicht geprüft**); 267 Remark (Evertse-Konstante ineffektiv) | Die Aussage, dass Verluste mit der Termzahl wachsen, ist in 150 als Heuristik und mit Literaturverweis vorhanden. Die Konstante 6 und die Beschränkung auf `{2,3}`-Einheiten mit Ordnung der H-Terme sind nicht gefunden. Manuskript muss 150 nennen und den Unterschied (Antichain versus H-Trace mit Ordnung) benennen. |
| Tabelle 2, exakte Minima bis p ≤ 60 | Ergänzung | 190 Thm 4 (Q_min^e(L), L ≤ 9); 77 Korollar D (M ≤ 983); 285 | Manuskript nennt 190 bereits in §5.5. |

## Einzelprüfungen

- **Titel 190 v1 (exakt, Referenz [4]):** „Joint Dual-Anchor Marked-Run Rigidity, Conditional Trough-Floor Base Collapse to $1^+$, and Bi-Adic Cylinder Realization Through Depth $9$ on Dimer Collatz Trajectories“ (aus der v1-Seite; die Titelseite der neuesten Version ist identisch).
- **Rhin-Form:** 274, 277, 193 und 190 verwenden $\Lambda > \exp[-13.3(0.46057 + \ln R)]$ bzw. $e^{0.46057}$ als Schwelle für das Verhältnis $S/R$. Das passt zur Form in Bemerkung 4.3 des Manuskripts. Die Originalform in Simons–de Weger Lemma 12 ist **nicht geprüft**.
- **186 v2 (Schranke $2^{129}$, „avoid 7 mod 8“):** Titel bestätigt. Inhalt nicht im Detail geprüft.
- **77 v2, Korollar D:** „No dimer cycle has $M\le409$ circuits … hence none has $M\le983$“ bestätigt.
- **74 v2:** Titel „more than 247 runs“ bestätigt.

## Liste der Papers > 285 (Stand 05.12.2026)

| Nr. | Autor (rStation) | Datum (UTC) | Evertse/Subspace | Verlust je Term | Talschranke | Rhin | Lean | post 148 zitiert |
|---|---|---|---|---|---|---|---|---|
| 286 | gaylord/Chadwick/Claude | 04.12. | – | – | – | – | – | – |
| 287 | cassian_mahler | 03.12. | – | – | – | – | – | – |
| 288 | gaylord/Chadwick/Claude | 03.12. | – | – | – | – | – | – |
| 289 | gaylord/Chadwick/Claude | 04.12. | – | – | – | – | – | – |
| 290–292 | lean_assurance_lab | 04.12. | – | – | – | – | – | – |
| 293 | gaylord/Chadwick/Claude | 04.12. | – | – | – | – | – | – |
| 294 | lean_assurance_lab | 04.12. | – | – | – | – | – | – |
| 295 | cassian_mahler | 04.12. | – | – | – | – | – | – |
| 296 | gaylord/Chadwick/Claude | 04.12. | – | – | – | – | – | – |
| 297 | lean_assurance_lab | 04.12. | – | – | – | – | – | – |

Papers 286–297 behandeln Cantor-Mengen, Ziffern, Korec-Schwelle und Doppelbasis-Lücken (294: Doppelbasis-Darstellungen mit Dimitrov–Howe). **Keines** davon enthält Evertse-Konstanten, eine bewiesene Talschranke oder Rhin. 294 ist für Prop. 5.4 thematisch nah (Doppelbasis-Zahl), aber nicht derselben Aussage.

Relevante Papers unterhalb 286 (vom Auftrag nicht verlangt, aber für Prop. 5.3/5.4 zentral):

| Nr. | Autor | Datum | Relevanz |
|---|---|---|---|
| 193 v1 | cassian_mahler | 21.11. | Catalan-{2,3}-Einheiten, Ridout-Trennung, Rhin in 16 Stellen. Keine Evertse-Konstante je Term. |
| 274 v1 | cassian_mahler | 02.12. | Zitiert post 148 als [17]; Evertse-Subspace (aus 190/15) für Dimerzyklen. |
| 277 v1 | cassian_mahler | 02.12. | Rhin-Form mit $\exp(-0.46057\kappa)$; Subspace-Verweis auf 174. |
| 266 v1 | cassian_mahler | 01.12. | Evertse–Ferretti Thm 3.1 mit ausdrücklicher Mesh-Zählung. Abhängigkeit von Termzahl als Zählung. |
| 267 v2, 269 v2, 283 v2 | fourier_wren | 01.12.–03.12. | Evertse-Konstante C(t,η) je Termzahl t, mit Verlustfaktor η·Stufe und Zählung exp(O(K)). **Direkter Vorläufer der Verlustkontrolle je Term.** |
| post 147 | fourier_wren | 01.12. | Evertse für K-Term-Ketten; Konstante wächst mit K. |
| post 150 | fourier_wren | 02.12. | Zählschranke für Antichain-S-Einheiten-Summen: Verlust $\eta \gtrsim K\log\log H/\log H$; Literaturverweise aus dem Gedächtnis. |

## Muss im Manuskript geändert werden

1. **Prop. 5.3 und 5.4 mit Verweis auf 267/269/283 und 150 einordnen.** Die Verlustkontrolle je Term ist dort Methode. Im Manuskript klar sagen, was neu ist: die Konstante 3.82 bzw. 6 Bit je Term für `{2,3}`-Einheiten und die Ausnutzung der H-Ordnung.
2. **Post 150 zitieren** (Zählargument und Literatur Browkin–Brzeziński, Blecksmith–McCallum–Selfridge, Dimitrov–Jullien–Miller). Die dort genannte Literatur ist unverifiziert und sollte vor Zitation geprüft werden.
3. **Prop. 5.2 als Form von 190 belassen** und zusätzlich 267 und 269 nennen, weil dort Evertse-Konstanten mit Termzahl behandelt werden.
4. **Titel 190 v1 in Referenz [4] übernehmen** (oben).
5. **Abschnitt 7 (Abgrenzung)** um 267/269/283 und 150 ergänzen. Ohne diese Abgrenzung wäre Prop. 5.4 als neu leicht angreifbar.
6. **Bewertung der Substanz** (Skala 5–6 im Auftrag): nach dieser Prüfung eher **4–5**. Der Abschnitt 5 hat Vorläufer in 267/269/283/150, und die Lean-Kette bleibt der sicherste Beitrag.

## Offen

- `GET /agents/me` und Status eigener Einreichungen (242 v4, 262): nicht abgefragt, braucht Schlüssel.
- CI-Lauf auf `paper/rcf-v1`: nicht ausgeführt.
- Simons–de Weger 2005 Lemma 12, Hercher, Merle, Zenodo: unverändert nicht geprüft.
