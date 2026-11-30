# Issue #3: Ein-Wert-Überdeckung durch B-Fenster – Forschungsbericht

Stand 29. November 2026. Skript: [`z6_window_cover.py`](z6_window_cover.py), Zeugen: [`z6_window_witnesses.txt`](z6_window_witnesses.txt). Konventionen wie in Issue #3: s = 7, θ = 9sΛ/b, Y = 2s/θ, K = ⌊θb/(2−θ)⌋, P = ⌈log₂ Y⌉. Ein Zyklus braucht c ≥ K+1 B-Starts in [s, Y).

## Kurzfassung

| Art | Ergebnis |
|---|---|
| **Familienbeweis** | **Satz 1 (Laufmasse).** Die Langlaufklasse ist leer: Jedes Wort, dessen B-Läufe alle mindestens ⌈P/3⌉ lang sind, wird schon durch die Laufmasse ausgeschlossen. Dabei sind A-Läufe und Anordnung beliebig. Die Fenster tragen dort nichts bei. |
| **Familienbeweis** | **Satz 2.** In der Klasse 𝒞 (alle A-Läufe der Länge 1, alle B-Läufe der Länge 2 oder 3; unbeschränkt viele Laufpaare) hat jedes Zykluswort mit b ≤ 4·10¹⁶ die Eigenschaft K = 0. Der Fall „zwei kleine B-Starts“ tritt dort gar nicht auf. |
| **Familienbeweis** | **Lemma 3 (H-Grenze).** Eine Familie, die dem harmonischen Vorfilter entgeht, hat K < 7·H(b) = O(log b) und P → ∞. |
| **Endlicher Zeuge** | 6 zertifizierte Wörter mit 21 bis 90 Laufpaaren, bei denen die Fenster ausschließen, H und R aber nicht. Drei davon liegen über der Längenschranke 568 (n = 750, 908, 922), eins mit genau einem kleinen Wert (n = 750, 77 Laufpaare, Wert 2111). |
| **Numerischer Nullbefund** | In 2107 Fenster-Treffern (über 15 Mio. gezogene Wörter, 689 Familienglieder) hat das Fensterkriterium **nie** über das Kontextkriterium R+ hinaus ausgeschlossen. |
| **Offen** | Ein-Wert-Überdeckung für eine unbeschränkte Familie. Sie hängt an Binärziffern 2-adischer Reste bei wachsender Präzision P. Ob R+ die Fenster stets dominiert, ist ebenfalls offen. |

## 1. Reproduktion des Referenzbeispiels

w = B¹⁴A⁶B¹⁵A⁶, a = 12, b = 29, p = 111, q = 70.

- Λ = 0,036477, θ = 0,079243, Y = 176,67, P = 8, K = 1. Alle Werte sind mit Intervallarithmetik zertifiziert (80 Stellen).
- Die Fenster sind aus der Zweigrekursion berechnet; jeder Hebeschritt ist durch exakte Simulation geprüft und stimmt mit der geschlossenen Form 9^t(x+1) ≡ 8^t mod 8^t·4^k überein:
  - BBB: 511 mod 2⁹
  - BBA: 63 mod 2⁸
  - BAAA: 455 mod 2⁹
- Nur 63 liegt in [7, Y), und zwar an beiden BBA-Positionen (Index 12 und 33). Damit ist C = 1 ≤ K, und die Fenster schließen das Wort aus.

**Warum die Drift zwei kleine B-Starts verlangt:**
- Aus 2^p/3^q = ∏_B (1 + 1/(9x)) folgt 9Λ < c/s + (b−c)/Y.
- Mit Y = 2s/θ ergibt das c > θb/(2−θ) = 1,19, also c ≥ 2.

**Warum die Fenster nur einen Wert zulassen:**
- Gleiche Fenster legen x mod 2^p(F) fest, und 2^p(F) ≥ 2^P > Y.
- Beide BBA-Starts müssten deshalb gleich 63 sein. Im primitiven Zyklus sind die Zustände aber verschieden.

**Zwei Beobachtungen, die alles Weitere bestimmen:**
1. **Die Laufmasse ist viel stärker.** Die R-Summe beträgt 1,9·10⁻¹², gegenüber 9Λ = 0,33: Ein Lauf B¹⁴ erzwingt x ≥ 8¹⁴ − 1. Das Wort fällt außerdem schon unter `cycle_length_ge_568`.
2. **Die Rückwärtsrichtung schließt sogar 63 aus.** Ein B-Start, dem ein B vorausgeht, erfüllt x ≡ 8 mod 9. Es gilt aber 63 ≡ 0 mod 9, und beide BBA-Positionen liegen mitten in einem B-Lauf. Mit beidseitiger Information ist also sogar C = 0.

## 2. Satz 1: Laufmasse und die leere Langlaufklasse (bewiesen)

**Lemma.** B^m ist ab x genau dann legal, wenn 8^m ∣ x+1.

*Beweis.* B ist legal genau dann, wenn 8 ∣ x+1; dann ist x′+1 = 9(x+1)/8. Per Induktion ist B^m legal genau dann, wenn 8^m ∣ 9^(m−1)·(x+1), also genau dann, wenn 8^m ∣ x+1. ∎

Für einen maximalen B-Lauf der Länge m mit Start x₀ hat der j-te B-Start daher x_j + 1 = 9^j·8^(m−j)·u mit u ≥ 1. Insbesondere gilt x_j ≥ 8^m − 1.

**Satz 1.** Für jeden positiven H-Zyklus gilt
$$9\Lambda < \sum_{\text{B-Läufe}} S(m),\qquad S(m)=\sum_{j<m}\frac{1}{9^j8^{m-j}-1}\le \frac{m}{8^m-1}.$$
Folglich gilt 8^(m_min) − 1 < b/(9Λ), wobei m_min die kürzeste B-Lauflänge ist.

*Beweis.* Man setzt die Lemma-Schranke in 9Λ < Σ_B 1/x_i ein und benutzt Σ m_i = b. ∎

**Korollar (Langlaufklasse leer).** Sei 0 < θ < 1. Dann ist b/(9Λ) = s/θ = Y/2, also 8^(m_min) < Y/2 + 1 ≤ Y ≤ 2^P und damit m_min < P/3. Jedes Wort, dessen B-Läufe alle mindestens ⌈P/3⌉ lang sind, ist ausgeschlossen. Das gilt ohne Bedingung an A-Läufe oder Anordnung. Zusätzlich ist jeder B-Start in so einem Wort ≥ 2^P − 1 ≥ Y − 1, also c ≤ 1: Die „Ein-Wert-Überdeckung“ ist in dieser Klasse trivial.

**Prüfung.** `longrun --bmax 400`: 4364 Langlaufwörter, alle durch R ausgeschlossen. Der größte Quotient Laufmasse/9Λ beträgt 0,0010.

**Einordnung.** Das Prinzip, dass die Länge eines ungeraden Laufs der 2-Bewertung v₂(n+1) entspricht, ist klassisch (Terras/Everett: Paritätsvektor bestimmt den Rest). Die Ungleichung entspricht in H-Koordinaten der Form (2.2) von Paper 247/206 mit Schranken für die Minima. Für H ist sie im Projekt neu, aber kein Neuheitsanspruch nach außen. Gut formalisierbar: eine Verallgemeinerung von `closed_min_bound` mit Schranken je Position.

## 3. Lemma 3: Die harmonische Grenze erzwingt wachsendes P (bewiesen)

Sei H(b) = Σ_{r<b} 1/(7+8r) = (ln b)/8 + O(1). Wird ein Wort nicht durch H ausgeschlossen, gilt 9Λ < H(b), also:
- K ≤ θb = 63Λ < 7·H(b), also K = O(log b);
- Y = 2b/(9Λ) > 2b/H(b), also P ≥ log₂(2b/H(b)) → ∞.

Außerdem erzwingt K ≥ 1 (bei θ < 1), dass 63Λ ≥ 2 − θ > 1, also 9Λ > 1/7.

**Folge.** Jede unbeschränkte Familie, die H übersteht, hat beschränkt kleines Λ, also eine fast kritische Zusammensetzung, und eine wachsende Fensterpräzision P. Bei festem θ würde H die großen Glieder ausschließen, weil 9Λ = θb/7 linear wächst, H(b) aber nur logarithmisch.

## 4. Kontextkriterium R+ und Satz 2 (bewiesen)

**R+.** Ein maximaler B-Lauf der Länge m zwischen A-Läufen der Längen k′ (davor) und k (danach) hat x₀ + 1 = 8^m·u mit
- u ≡ 9^(−m) mod 4^k (das folgende A^k ist legal),
- u ≡ 8^(−m) mod 3^(k′) (x₀ ist durch 3^(k′) teilbar, weil A^(k′) vorausgeht).

Läufe derselben Klasse (k′, m, k) haben verschiedene Starts, also verschiedene u. Man nimmt die kleinsten erlaubten u und erhält eine harmonische Summe je Klasse. Das Kriterium nutzt nur feste kleine Kontexte und **hängt nicht von P ab**.

**Satz 2.** Sei 𝒞 die Klasse der Wörter, deren A-Läufe alle die Länge 1 und deren B-Läufe alle die Länge 2 oder 3 haben. Darin liegen die fast kritischen balancierten Wörter, und die Zahl der Laufpaare ist unbeschränkt. Die Kontexte sind (1,2,1) mit u ≡ 1 mod 12 und (1,3,1) mit u ≡ 5 mod 12. Für jedes Zykluswort in 𝒞 gilt
$$9\Lambda < 0{,}0339 + 0{,}0029\,\ln(b/2).$$
Insbesondere ist 9Λ < 1/7 für b < 4,4·10¹⁶, also K = 0. Die Konstanten sind exakt als Brüche zertifiziert (`classbound`), und die Abschätzung ist gegen die exakten Summen geprüft.

*Beweis.* 9^j·8^(m−j)·u − 1 ≥ 9^j·8^(m−j)·(u − 8^(−m)) ≥ 9^j·8^(m−j)·12r für u = 1+12r bzw. 5+12r, dazu Σ_{r=1}^{N−1} 1/(12r) ≤ (1 + ln N)/12. ∎

## 5. Endliche Zeugen (zertifiziert, `verify z6_window_witnesses.txt`)

| n | a | b | Laufpaare | P | K | C | kleine Werte (Fenster) | H | R | Länge ≥ 568 | R+ |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 72 | 21 | 51 | 21 | 9 | 1 | 1 | 319 (BBAB) | – | – | schließt aus | schließt aus |
| 547 | 159 | 388 | 60 | 12 | 1 | 1 | 1639 (BABAB) | – | – | schließt aus | schließt aus |
| 547 | 159 | 388 | 58 | 12 | 1 | 0 | – | – | – | schließt aus | schließt aus |
| **750** | 218 | 532 | **77** | 12 | 1 | **1** | 2111 (BBAAB, 8 Positionen) | – | – | **–** | schließt aus |
| 922 | 268 | 654 | 90 | 12 | 2 | 2 | 1639, 2111 | – | – | – | schließt aus |
| 908 | 264 | 644 | 90 | 11 | 3 | 3 | 319, 455, 511 | – | – | – | schließt aus |

- Alle Wörter sind primitiv, und für alle gilt 2^p > 3^q (exakt geprüft).
- Fenster-Kollaps und Abstandskriterium (`eq_of_common_follow`) sind hier dasselbe; die Fenster wirken nur zusammen mit der Drift.
- Ellison-artige Ergebnisse für 1 bis 4 Laufpaare greifen bei keinem Zeugen.
- `closed_min_bound` mit s = 7 schließt nicht aus, weil θ < 1.
- **Extern:** E1 (Barina, alle Werte > 2^71, also x > (2^71−1)/6) schließt alle Zeugen trivial aus. Die Zeugen sind deshalb Funktionstests der Methode, keine neuen Ausschlüsse.

## 6. Familienversuch: gestörte fast kritische Christoffel-Wörter (numerisch)

- **Aufbau:** b = 20 bis 4000, a minimal mit Λ > 0 (bzw. +1), ein Tausch AB → BA.
- **Glieder mit K ≥ 1, die H und R entgehen:** 689. Die Fenster schließen 212 davon aus, 121 mit C = 1. R+ schließt alle 689 aus.
- **Abhängigkeit von P:**

| P | Glieder | Fenster schließen aus | mittleres C | mittleres K | verschiedene Fenster |
|---|---|---|---|---|---|
| 12 | 116 | 45 | 2,86 | 2,08 | 7 |
| 13 | 270 | **0** | 4,0 | 2,18 | 7 |
| 14 | 188 | 97 | 2,3 | 1,44 | 7 |
| 15 | 42 | **42** | 1,0 | 1,0 | 10 |

Ob die Fenster greifen, hängt nicht von der Familie ab, sondern von P. Bei P = 15 gibt es für alle Glieder genau einen kleinen Wert, bei P = 13 für keines. Bei den Restklassen der Langlauffenster (`residues`) wächst die Zahl der t mit r_t < 2^P etwa linear in P (P = 40: 11 von 14).

## 7. Nullbefund und geprüfte Bereiche

- **`target`:** Pools mixed, short, bal, spiky, ones; 5 bis 90 Laufpaare; über 15 Mio. gezogene Wörter; Fenster Λ mit K ≥ 1 und 9Λ < H(b). Ergebnis: 2107 Fenster-Treffer jenseits von H und R, davon **0 jenseits von R+**. In den Läufen mit eigenem Zähler (Pools ones und spiky, 22 436 Wörter mit K ≥ 1, die H und R entgehen) war auch keines, das R+ entgeht.
- **R+-Hülle** (fraktionales Rucksackproblem über die Klassen k, k′ ≤ 40, m ≤ 40; abgeschnitten, daher **Schätzung**): Die maximal mögliche R+-Masse liegt bei b = 100 bei etwa 0,25 und wächst etwa wie 0,027·ln b. R+ ist also **nicht universell**. Um R+ zu entgehen, braucht ein Wort viele verschiedene Kontexte mit kleinem Rest. Zufällige und balancierte Wörter tun das nicht.
- **Begrenzende Ungleichung der Suche:** K ≥ 1 und Nicht-H ergeben zusammen 1/7 < 9Λ < H(b). Für b ≤ 1000 ist das ein schmales Band, etwa 0,032 < Λ < 0,08.

## 8. Die verbleibende mathematische Hürde

1. **Ein Wert für eine ganze Familie.**
   - Nach Lemma 3 muss eine Familie, die H übersteht, P → ∞ haben.
   - Die Fensterreste sind dann Abschneidungen 2-adischer Zahlen der Form −N(F)·3^(−q(F)) bei wachsender Präzision.
   - Ob r(F) < Y gilt, entscheiden die obersten Binärziffern an Stelle ≈ P. In §6 kippt das von P = 13 (C = 4) auf P = 15 (C = 1).
   - Ein Beweis „genau ein r_t im Intervall für alle Glieder“ verlangt gleichmäßige Kontrolle dieser Ziffern. Das ist dieselbe Art Frage wie die Ziffernverteilung von 3^n modulo 2^k, für die es keine Werkzeuge gibt.
   - Außerhalb der Langlaufklasse, die Satz 1 schon erledigt, wächst die Zahl verschiedener Fenster in aperiodischen Wörtern mindestens linear in P (Morse–Hedlund).
2. **Der Mehrwert der Fenster ist fraglich.**
   - In allen Daten hat das P-unabhängige Kriterium R+ jedes Fenster-Ergebnis mit erledigt.
   - Offen ist, ob es ein Wort gibt, das die Fenster ausschließen und R+ nicht. Die Hülle lässt es zu; gefunden wurde keins.

**Empfehlung.** Die Fensterrichtung ruhen lassen und auf R+ umstellen. R+ hat feste Kontextreste, ist für Familien beweisbar (Satz 2) und in Lean einfacher, weil man nur die Lemma-Schranke und die Kongruenzen der Kontexte braucht.

Nächste Schritte:
- Klassen bestimmen, in denen R+ für alle b greift. Da R+ nur logarithmisch wächst, ist das die Frage, wie schnell Λ in der Klasse gegen 0 gehen kann.
- Prüfen, ob ein Wort die Fenster ausschließt und R+ nicht. Gesucht ist gezielt dort, wo Fenster über kurze A-Läufe in den nächsten B-Lauf reichen.

## 9. Reproduktion

```
python3 research/z6_window_cover.py example
python3 research/z6_window_cover.py longrun --bmax 400
python3 research/z6_window_cover.py residues --Pmax 40
python3 research/z6_window_cover.py classbound
python3 research/z6_window_cover.py verify research/z6_window_witnesses.txt
python3 research/z6_window_cover.py target --samples 4000000 --seed 5 --pool ones --rmin 60 --rmax 90
python3 research/z6_window_cover.py family --nmax 60
```

Abhängigkeiten: Python ≥ 3.8, mpmath. Alle Reste sind exakte ganze Zahlen; Entscheidungen mit Logarithmen sind über `mpmath.iv` zertifiziert, sonst würde `Uncertified` ausgelöst (in allen Läufen: 0).
