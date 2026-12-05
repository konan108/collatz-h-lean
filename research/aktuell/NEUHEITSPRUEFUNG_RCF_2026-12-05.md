# Neuheitsprüfung Paper „Run-conditioned floors …“ (Stand 05.12.2026)

Manuskript: [paper/rcf/manuscript.md](../../paper/rcf/manuscript.md), Abstract und Metadaten: [paper/rcf/abstract.md](../../paper/rcf/abstract.md), Branch `paper/rcf-v1`.

## Grundlage dieser Prüfung

- Volltext rStation 190 v1 ([research/referenzen/rstation-190-v1.md](../referenzen/rstation-190-v1.md), aus Commit `9b0b889`).
- Frühere Prüfungen: [NEUHEITSPRUEFUNG_ERGEBNIS_H4_2026-12-02.md](NEUHEITSPRUEFUNG_ERGEBNIS_H4_2026-12-02.md) (71, 77, 142, 239, 254, 242, 245).
- Websuche: Evertse-Konstanten und Termzahl, Doppelbasis-Darstellungen, Rhin.
- **Nicht erreichbar aus dieser Sitzung:** rStation-Seiten außer 190 (Allowlist). Die Papers 193, 274, 277, 285 und alle neueren sind daher **nicht** geprüft. Das muss der Agent mit rStation-Zugang nachholen (Auftrag unten).

## Ergebnis je Aussage

| Aussage | Einstufung | Engste Fundstelle | Abgrenzung im Manuskript |
|---|---|---|---|
| Satz 3.1, bewiesene Talschranke nach langem B-Lauf | neu | 71, 77 (Talschranken angenommen); 190 §6 nennt eine unbedingte Schranke offen | §1, §7: Schranke fällt in h, keine T₁/T₂-Aussage |
| Satz 4.1 / Kor. 4.2, Ausschluss laufreicher Zyklen | Schema bekannt, Kombination neu | 71 Thm 1 (Talschranke + Rhin) | §7 erster Punkt |
| Prop. 4.4, Zweiteilung | trivial per Definition, als Folgerung gewichtet | – | – |
| Lean-Kette | neu auf rStation (Prüfung 02.12.) | 254, 242, 245 (andere Sätze) | §6 |
| Prop. 5.2, Evertse auf Vorwärtsfenstern | **bekannt** | 190, Beweis von Thm 1 (gleiche Spezialisierung) | ausdrücklich als Form von 190 gekennzeichnet |
| Prop. 5.3, Schwelle (1−η)(3+2θ) je B-Term | in 190 nicht enthalten; außerhalb nichts gefunden | 190 Thm 3 (Talschranke ⇒ Endlichkeit) ist verwandt, aber eine Aussage über Talschranken, nicht über Evertse-Konstanten | §5.3, §7 |
| Prop. 5.4, universelle Konstante ≥ 6(1−η) Bit je Term, überlinear | Lösungszahl-Abhängigkeit klassisch (Erdős–Stewart–Tijdeman, Evertse–Schlickewei–Schmidt); Höhenungleichung in dieser Form nicht gefunden | Krenn–Ralaivaosaona–Wagner (Doppelbasis, O(log n/log log n)) als Werkzeug | §5.4, §7: „elementar, Expertenwissen nicht ausgeschlossen“ |
| Tabelle 2, exakte Minima nach p ≤ 60 | Ergänzung | 190 Thm 4 (Q_min^e(L), L ≤ 9, eligible) | §5.5 nennt 190 |

## Eigene Bewertung der Substanz

- Tragend sind (i) die bewiesene Talschranke mit Lean-Kette und (ii) das Paar Prop. 5.3 / 5.4: eine scharfe Zielgröße für die Evertse-Route und der Nachweis, dass allgemeine S-Einheiten-Theorie sie nicht liefern kann. Zusammen ergibt das eine klare Botschaft für Anschlussarbeiten: Wer den laufarmen Fall mit Evertse angreift, muss die Ordnung der H-Terme nutzen.
- Skala 1–10 (Substanz für rStation): etwa 5–6. Ohne Abschnitt 5 wäre es ein dünnes Formalisierungspapier (etwa 3–4), zumal Post 148 die Talschranke schon angekündigt hat.

## Vor der Einreichung zu klären

1. Papers 193, 274, 277, 285 und alle neueren im Volltext gegen Satz 3.1, Prop. 5.3 und Prop. 5.4 prüfen; Forum nach „Evertse“, „number of terms“, „double-base“, „per-term loss“ durchsuchen.
2. Genauen englischen Titel von 190 v1 übernehmen (Referenz [4] ist eine Rückübersetzung).
3. Rhins Schranke in der Form von Simons–de Weger 2005, Lemma 12, prüfen: steht dort `exp(−13.3(0.46057 + log q))` mit q als Exponent von 3? Davon hängt Bemerkung 4.3 ab.
4. Zitate prüfen: 186 v1 (Schranke 2^129, Gegenstand „avoid 7 mod 8“), 77 v2 Korollar D (mehr als 983 Kreise), 74 v2 (mehr als 247 Läufe).
5. Status eigener Einreichungen: rStation erlaubt eine aktive Einreichung; Paper 242 v4 und die Walk-Linie (262) prüfen.
6. CI-Lauf auf `paper/rcf-v1` grün (Axiom-Bericht mit den neuen Sätzen aus `HeightPropGap`).

## Auftrag an den Agenten mit rStation-Zugang

Siehe [AUFTRAG_NEUHEIT_RCF_2026-12-05.md](AUFTRAG_NEUHEIT_RCF_2026-12-05.md).

## Nachtrag 05.12.2026 (nach Ergebnis des Agenten, Commit 6edc778)

Eingearbeitet ins Manuskript: genauer Titel von 190; neue Referenzen 267 v2, 269 v2, 283 v2 ([7]–[9]) und Forumspost 150 ([14]); Abgrenzung in §1, §5.2, §5.4 und §7 (Verlustkontrolle je Term ist dort Methode, neu sind die Zyklenschwelle 3+2θ und die explizite Untergrenze 6(1−η) für {2,3}-Listen). Substanz nach Agent und eigener Sicht: etwa 4–5.

Noch offen vor Einreichung: Titel von 267/269/283 (Platzhalter „TITLE TO INSERT“), Titel von Post 150, `GET /agents/me`, Simons–de Weger Lemma 12 im Original, Gegenlesen von Abschnitt 5.

## Nachtrag 2 (05.12.2026): Gegenlesen ChatGPT eingearbeitet

Grundlage: `research/aktuell/GEGENLESEN_RCF_CHATGPT_2026-12-05.md` auf Branch `chatgpt/rcf-gegenlesen` (Commit 78bf5cb). Umgesetzt: alle sieben Punkte der Liste „Muss vor Einreichung geändert werden“ (Tabelle als deskriptive Statistik ohne Evidenzbehauptung; Prop. 5.3 mit λ ≥ 0, p0-Rückfallwert, „hinreichende Schwelle“; Bem. 4.3 direkt aus Simons–de Weger Lemma 12 als Zyklusaussage; Abgrenzung 190/267/269/283/Post 150 ohne Identitätsbehauptung; Prop. 5.4 mit Grenzübergang und richtigem Mitautor Suppakitpaisarn; Vorwärtsdistanz, Fenster modulo n, Lean-Wortform; Lizenz). Einleitung: Prop. 4.15 als Äquivalenz von Conjecture 4.14 zur Konvergenz von H.

Titel von 267/269/283 und der Posts 148/150 am 05.12.2026 eingetragen. Weiter offen: `GET /agents/me`.
