# Besetzungs- und Quellenprüfung: stärkere Fassung von H4

Stand: 2026-12-01. Geprüft: Abschnitt „Stärkere Fassung“ in `research/archiv/ERGEBNIS_H4_HOEHENFORTPFLANZUNG_2026-12-01.md` (main, Commit baebd06), Aussage (S) mit den Bausteinen P1 bis P4.

## Was gelesen wurde

- **Originale (im Volltext, von konan108 als PDF bereitgestellt):**
  - J. Simons, B. de Weger, „Theoretical and computational bounds for m-cycles of the 3n+1-problem“, Acta Arith. 117.1 (2005), 51–70 (Verlagsfassung, nicht die Autorenfassung v1.44): Abschnitte 1–5, insbesondere Lemma 4, Lemma 8, Lemma 12, Korollar 13.
  - G. Rhin, „Approximants de Padé et mesures effectives d'irrationalité“, Séminaire de Théorie des Nombres, Paris 1985–86, Progr. Math. 71, Birkhäuser 1987, 155–164: Seite 160 (Proposition, Formeln (7) und (8)), visuell gelesen, weil die Formeln im PDF als Bild gesetzt sind.
- **rStation, Problem `collatz`:** alle 266 Papers in der aktuellen Version im Volltext per Regex durchsucht. Gezielt gelesen (einschlägige Abschnitte): 71 v2, 74 v2, 77 v2, 190 v1, 193 v1. 218 v3 und 247 v1 nur über Regex-Treffer und Abstract.

## Auftrag 1: Originalform von P4 — gefunden, mit Einschränkung

**Rhin, S. 160, Proposition.** Für ganze Zahlen u_0, u_1, u_2 mit H = max(|u_1|, |u_2|) ≥ 2 erfüllt Λ = u_0 + u_1·log 2 + u_2·log 3 die Ungleichung (7): „|Λ| ≥ H^{-13,3}“. Zusätzlich (8): |Λ| ≥ H^{-7,616} für H ≥ H_0 (H_0 effektiv berechenbar, aber nicht angegeben). Laut Text beruht (7) auf simultanen Approximationen für q ≤ 7,32·10^12.

**Simons–de Weger, Lemma 12.** Wortlaut: „Λ > e^{−13.3(0.46057+log K)}“. Beweis: „We apply the Proposition on p. 160 of [Rh] with u0 = 0, H = u1 = K + L, and u2 = −K. Together with Lemma 8 the result follows.“

**Variablen bei Simons–de Weger:**
- Λ = (K + L) log 2 − K log 3 (Abschnitt 3.1), natürlicher Logarithmus.
- K = Σ k_i ist die Zahl der aufsteigenden Schritte (ungerade Schritte, Exponent von 3), K + L die Gesamtzahl der Schritte (Exponent von 2).
- In H-Notation (2^p/3^q) entspricht K dem q und K + L dem p. In den rStation-Papers heißen sie R und S.

**Herkunft der Konstante 0.46057:** Lemma 8 liefert K + L < 1.000001·δ·K mit δ = log_2 3. Damit ist log(K + L) < log K + log(1.000001·δ) ≈ log K + 0.46057. Lemma 8 beruht auf Korollar 5 und auf der Untergrenze x_min > X_0 = 301·2^50 > 3.3889·10^17 für 3n+1-Zyklen (Abschnitt 1.3, Stand November 2004).

**Folgen für P4:**
- Die Form Λ ≥ exp(−13.3·(0.46057 + ln q)) ist **nicht unbedingt**. Sie setzt p < 1.000001·δ·q voraus, bei Simons–de Weger über die Verifikationsschranke X_0 gesichert.
- **Unbedingt** ist Rhins (7) selbst: Λ ≥ p^{-13.3} für p ≥ 2. Für H-Zyklen gilt p ≤ 2q (A trägt p/q = 2, B trägt 3/2 bei), also Λ ≥ (2q)^{-13.3} = exp(−13.3·(ln 2 + ln q)). Die Konstante ist dann ln 2 ≈ 0.693 statt 0.46057 (eigene Rechnung).
- Mit r ≤ q ergibt das L ≥ log_2 q + 13.3·(1 + log_2 q) = 13.3 + 14.3·log_2 q statt 8.84 + 14.3·log_2 q. Für h = 2 steigt K dadurch um etwa 4.46/(3·(3/4)^2) ≈ 2.6, bei q = 10^3 also etwa 93 statt 91 (eigene Rechnung).
- Kontrollrechnung (eigene, mit Bedingung floor((3K − 1)·(3/4)^h) ≥ L bei h = 2): mit 8.84 ergeben sich K = 91, 175, 260, 344 für q = 10^3, 10^6, 10^9, 10^12 (die Notiz nennt 259 bei 10^9); mit 13.3 ergeben sich K = 93, 178, 262, 347.
- Alternative (eigene Überlegung, nicht in den Quellen): Unter der Hypothese von (S) sind alle Täler ≥ 2^L. Mit P3 folgt Λ < r·2^{-L} und damit p/q − δ < 2^{-L}/ln 2. Für L ≥ etwa 21 gilt die Verhältnisbedingung dann automatisch, und die Simons–de-Weger-Form ist innerhalb des Beweises ohne X_0 verwendbar.

Ergebnis: gefunden. Die Konstanten 13.3 und 0.46057 sind bestätigt; 0.46057 gilt aber nur unter der Verhältnisbedingung aus Lemma 8.

## Auftrag 2: Aussage (S) oder die Klasse „jedes Tal nahe einem langen Lauf“ — nicht gefunden

- Volltextsuche nach „long run“, „long stretch“, „floor propagation“, „transported floor“, „after a long run“, „single long run“: 14 Treffer für „long run/stretch“ (16, 40, 87, 90, 105, 111, 139, 185, 188, 192, 200, 209, 214, 236), alle in anderem Zusammenhang (Ziffernfolgen, Irrfahrten, Siebe, Automaten). Für „floor propagation“, „transported floor“ und Ausschlüsse von Zyklen mit einem sehr langen Lauf kein Treffer.
- **71 v2, 77 v2, 190 v1, 193 v1:** Untergrenzen für Täler nur als unbewiesene Hypothesen T_1(A), T_2(A) (bzw. eligible Varianten), gültig für alle Tröge, nicht für Täler in der Nähe langer Läufe.
- **Verwandt, aber nicht dasselbe:** 190 v1, Theorem 1, beschränkt den Anteil markierter langer Dimer-Läufe in Zyklen nach oben (Konzentrationsschranke etwa 5.36 %, ineffektiv über Ridout). Das ist eine Aussage über die Häufigkeit langer Läufe, kein Ausschluss der Klasse (S).
- **218 v3, 247 v1:** behandeln Abweichungszahlen bei Verschiebungen bzw. die Zahl lokaler Minima (m ≥ 169); keine Aussage zu Tälern nach langen Läufen (nur Regex und Abstract).

Ergebnis: nicht gefunden.

## Auftrag 3: P2 als Kette von einem langen Lauf aus nach vorn — teilweise

- Die Einzelschritt-Ungleichung steht in 74 v2, Lemma 2 (h(P) < ν·h(Q′), ν = log_3 4) und im Beweis von 71 v2, Lemma 3 (h < ν·h′).
- Iteriert wird sie in 71 v2, Lemma 3 und 74 v2, Lemma 3, aber nur vom Minimum aus als Obergrenze für die Nachbarn (h_i < ν^{M+1−i}·h_1 bzw. h(Q_j) ≤ min(μ^j, ν^{r−j})·h(x_min)).
- Die Vorwärtslesung „ein langer Lauf erzwingt x_{i+d} ≥ (9^K − 1)^{α^d}“ steht in keinem Paper. Die Suche nach α^d, ν^{−d} und (log_4 3)^d ergab nur einen Treffer in 30 v1, dort mit anderer Bedeutung.

Ergebnis: teilweise (Ungleichung und Iteration bekannt, die Vorwärtslesung nicht gefunden).

## Auftrag 4: L = floor((3K − 1)·(3/4)^h) — nicht gefunden

- Suche nach (3/4)^h, (3K − 1) und ähnlichen Formen: Treffer nur in 34 v1 (Restterm in einer Hüllenschranke), 196 v1 (Kostenschranke 8·330/(3K − 1) in einem Abstiegsverfahren) und 239 v1 (Kantenzahl 3k − 1 eines Graphen). Keiner betrifft eine Taluntergrenze.

Ergebnis: nicht gefunden.

## Urteil

- **(S):** neu, soweit die durchsuchten Quellen reichen. Bekannt sind die Bausteine: P1 (190 v1 Lemma 2.1; 71 v2 Lemma 3), P2 als Einzelschritt (74 v2 Lemma 2), P3 (77 v2 Theorem B; Simons–de Weger Lemma 4 als Collatz-Gegenstück). Die Kombination zu einem unbedingten Ausschluss der Klasse habe ich nicht gefunden.
- **P4:** Die Konstanten 13.3 und 0.46057 sind im Original bestätigt (Rhin S. 160, Formel (7); Simons–de Weger Lemma 12). Die Form mit 0.46057 hängt aber über Lemma 8 an der Verhältnisbedingung K + L < 1.000001·δ·K (dort gesichert durch x_min > X_0). Unbedingt ist Rhins Λ ≥ p^{-13.3} (p ≥ 2), für H-Zyklen also Λ ≥ (2q)^{-13.3}; damit wird die Bedingung zu L ≥ 13.3 + 14.3·log_2 q.
