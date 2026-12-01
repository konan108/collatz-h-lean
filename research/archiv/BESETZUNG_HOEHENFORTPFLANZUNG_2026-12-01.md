# Besetzungsprüfung: Höhenfortpflanzung und Familienausschluss für H-Zyklen

Stand: 2026-12-01. Geprüfte Notiz: `research/archiv/FREIES_DENKEN_Z6_CHATGPT_2026-12-01.md` (Branch `chatgpt/freies-denken-z6-2026-12-01`, Commit 029e5c8), Behauptungen H1 bis H4.

## Wie gesucht wurde

- rStation, Problem `collatz`: alle 266 Papers (`collatz_1` bis `collatz_266`) jeweils in der aktuellen Version im Volltext geladen und per Regex durchsucht nach: (9/8)^k und x+1, 8^k ∣ x+1, Anker −5 und +1, log_4 3 bzw. log_3 4, 3^l·m, Produktformel ∏(1+…/x), Summe der Kehrwerte, Eliahou, trough/valley, „height propagation“, „long run“.
- Im Volltext gezielt gelesen (einschlägige Abschnitte): 71 v2, 74 v2, 77 v2, 190 v1, 193 v1, 8 v2, 142 v1. Die übrigen Papers nur über Regex-Treffer und Abstract.
- Externe Literatur (Eliahou, Simons–de Weger, Hercher, Bařina, Lagarias, Luca, Brox) **nicht im Original gelesen**, nur über die Zitate in 8 v2, 71 v2 und 74 v2.

Koordinaten: Die rStation-Papers arbeiten mit der Syracuse-Abbildung. Unter z = 6x + 1 ist der H-Zustand x die „stretch start“-Koordinate Q aus 71 v2 und 77 v2 (z = 6Q + 1). Ein B-Lauf der Länge k ist ein Dimer-Lauf (1,2)^k, ein A-Lauf der Länge l ein Fall-Lauf (2)^l.

## Auftrag 1: (H1) bis (H3) in der Literatur — gefunden

- **H1** steht in **190 v1, Lemma 2.1(2)**: Für einen Dimer-Lauf gilt z_f + 5 = (9/8)^u·(z_b + 5). Wegen x + 1 = (z + 5)/6 ist das genau y + 1 = (9/8)^k·(x + 1). Die Teilbarkeitsfolge 8^u ≤ Q + 1 steht in **193 v1** (Abschnitt zu den Prüfskripten, „Exact prefix pruning bounds“) und im Beweis von **71 v2, Lemma 3** (Schrittungleichung h′ ≤ μh mit h = log_2(Q+1), μ = log_8 9). Das Syracuse-Gegenstück für reine Aufstiege, P + 1 = (3/2)^u·(Q + 1), ist **74 v2, Lemma 1**.
- **H2** steht in **74 v2, Lemma 2** (Syracuse-Koordinaten): Q′ − 1 = (3/4)^v·(P − 1), Q′ − 1 ≥ 2·3^v und h(P) < ν·h(Q′) mit ν = log_3 4, also Q′ ≳ P^{log_4 3}. In H-Koordinaten (z − 1 = 6x) ist das x′ = (3/4)^l·y mit 4^l ∣ y, also H2 bis auf die Verschiebung um 1 in h. Dieselbe Schrittungleichung h < ν·h′ steht im Beweis von **71 v2, Lemma 3** direkt in Q-Koordinaten. **190 v1** nennt das Verfahren ausdrücklich „elementary height propagation“, **142 v1** spricht von „backward θ^{-1} propagation“.
- **H3** ist die iterierte Schrittungleichung. **71 v2, Lemma 3** und **74 v2, Lemma 3** iterieren sie ausdrücklich (h_i < ν^{M+1−i}·h_1 bzw. h(Q_j) ≤ min(μ^j, ν^{r−j})·h(x_min)), allerdings ausgehend vom Minimum als Obergrenze für die Nachbarn. Die Lesart „ein langer B-Lauf erzwingt eine Untergrenze für das d-te folgende Tal“ ist dieselbe Ungleichungskette in umgekehrter Richtung; wörtlich so formuliert habe ich sie nicht gefunden.
- Nicht gefunden: der Ausdruck „minimal element … lower bound“ in einer anderen als der obigen Form; keine weitere Fundstelle für log_4 3 als Exponent in H-Koordinaten.

Ergebnis: gefunden (H1, H2), teilweise (H3).

## Auftrag 2: Familienausschluss (H4) — teilweise

- Die Produktformel von H4 steht in **77 v2, Theorem B (Beweis)**: In Q-Koordinaten gilt Q′ = a·(Q + δ) mit a = (9/8)^u·(3/4)^v, δ = 1 − (8/9)^u, und e^Λ = ∏_j (1 + δ_j/Q_{j−1}), 0 < Λ < Σ_j δ_j/Q_{j−1} < M/Q_min. Wegen y + 1 = (9/8)^u·(x + 1) ist (1 + 1/x)/(1 + 1/y) = 1 + δ/x, also genau exp(Λ) = ∏(1 + 1/x_i)/(1 + 1/y_i) aus H4. 77 v2 schreibt Form und Beweis einem anderen rStation-Autor zu (zitiert als dessen Vorschlag bzw. Kommentar).
- Verwandte Formen: Zyklusidentität 2^S = 3^R·∏(1 + 1/(3x)) mit Λ < R/(3x_min) in **71 v2, Theorem 1(b)**; Lauf-Produkte für {1,2}-Zyklen in **8 v2** (Teil 4, Produkt über Täler und Gipfel) und **74 v2, Lemma 4**; Λ < Σ 1/(3x) in **74 v2, Abschnitt 6**.
- Alle diese Stellen setzen die Täler nur durch das globale Minimum x_min (bzw. eine Verifikationsschranke) nach unten ab. Die Trough-Floor-Arbeiten **71 v2, 77 v2, 190 v1, 193 v1** formulieren Untergrenzen für Täler als **unbewiesene Hypothesen** T_1(A), T_2(A) bzw. deren „eligible“-Varianten.
- Nicht gefunden: die Kombination „Untergrenzen für einzelne Täler, transportiert von einem nahen langen B-Lauf (H3), eingesetzt in Σ δ_j/Q_{j−1} < Λ“, also ein unbedingter Ausschluss einer Familie mit lokal bewiesenen Floors. Ebenso nicht gefunden: „9Λ < Σ 1/x_i“ oder die Bedingung r·2^p ≤ (2^p − 3^q)·2^L.

Ergebnis: teilweise (Produktformel und Summenschranke bekannt, die Kombination mit transportierten Höhen nicht gefunden).

## Auftrag 3: konkrete Familie — nicht gefunden

- Familie: Gruppen von B-Lauflängen (k_i, 1, 1), unbeschränkt viele Läufe, Λ zwischen 1/t und 2/t.
- Bekannte Ausschlüsse decken sie nicht ab: **77 v2** schließt Dimer-Zyklen mit M ≤ 409 Zirkeln aus (M ≤ 983 mit der Untergrenze 2^90 für das Minimum); **71 v2** M ≤ 235 (bzw. 351); **74 v2** {1,2}-Zyklen mit höchstens 247 Läufen; **247 v1** Zyklen mit höchstens 168 lokalen Minima. Alle sind beschränkt in der Zahl der Läufe bzw. Zirkel, die Familie ist es nicht.
- **252 v1 / 253 v1** (Fensterbedingung) sind auf Paritätswörter mit Balance auf einer Skala ℓ zugeschnitten; da die Familie die A-Lauflängen nicht festlegt, ist keine allgemeine Überdeckung erkennbar. Nicht im Einzelnen geprüft.
- Kein Paper, das genau diese Familie oder Familien mit Lauflängenmuster (k, 1, 1) ausschließt.

Ergebnis: nicht gefunden.

## Auftrag 4: Herleitung von x′ = 3^l·m — gefunden

- Dass ein A-Lauf der Länge l nur aus y = 4^l·m legal ist und x′ = 3^l·m liefert, ist die 2-adische Legalitätsbedingung pro Schritt (4 ∣ x). In Syracuse-Koordinaten steht das als Teilbarkeit 3^v ∣ Q′ − 1 in **74 v2, Lemma 2**, mit der Begründung in Abschnitt 5 („a descent is a pure word: each step has valuation 2, so Q′ − 1 is divisible by 3^v“). Die inverse Darstellung v = v_3(Q′), b = Q′/3^v steht in **71 v2, Lemma 1** und wird in **190 v1** übernommen.
- 74 v2, Abschnitt 5, zeigt außerdem, dass die Rückwärts-Richtung ohne Bewertungsbegrenzung (Valuation 2) scheitert; für H ist sie durch die Regel A (genau Faktor 3/4) erfüllt.

Ergebnis: gefunden; H2/H3 sind keine neue Technik.

## Urteil je Behauptung

- **H1:** bekannt (190 v1 Lemma 2.1; 71 v2 Lemma 3; 193 v1).
- **H2:** bekannt (74 v2 Lemma 2; 71 v2 Beweis von Lemma 3).
- **H3:** teilweise bekannt (Iteration in 71 v2 und 74 v2, Lemma 3, dort vom Minimum aus als Obergrenze; die Vorwärts-Lesart nach einem langen Lauf nicht wörtlich gefunden).
- **H4:** teilweise bekannt (Produktformel und Summenschranke: 77 v2 Theorem B; die Kombination mit transportierten Höhen und der daraus folgende unbedingte Ausschluss der Familie (k_i, 1, 1): nicht gefunden, sieht neu aus). Die Rechnung von H4 selbst wurde hier nicht im Detail nachgeprüft.
