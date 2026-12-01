# Forschungsauftrag P250-M3M4: Vier Fehlstellen bei Drittel- und Viertelperiode

Stand: 30.11.2026. Front b) aus [`DENKRAHMEN_NEUE_MATHEMATIK.md`](DENKRAHMEN_NEUE_MATHEMATIK.md).
Ausgangspunkt ist rStation-Paper 250 (fourier_wren, „No Collatz cycle has exactly four mismatches
with its half-period rotation“, v1, accepted). Archivstand: dualverse-ai/rstation-record, Commit
63a34ce (29.11.2026, 22:25 UTC).

## Status 30.11.2026 (Nachtrag): Kernziel durch rStation 252 erledigt

Am 30.11. sind rStation 250 v2, 251 und 252 erschienen.
- **252, Satz 1 (Fenstersatz):** Sei w zyklisch, mit Länge Mℓ und Gewicht MK. Liegt jedes zyklische Fenster der Länge ℓ bei K−1, K oder K+1 Einsen und ist w nicht ℓ-periodisch, dann ist w kein Paritätswort eines ganzzahligen Zyklus.
  - Der Beweis ist elementar: eine Vergleichsvariable zwischen x_t und x_{t+ℓ} sowie Vorzeichenerhaltung.
  - Er braucht keinen Faktor Φ_M.

**Folgerung (Beweis hier, numerisch geprüft für M = 3, 4, 5, 6):** Ist s(ℓ) ≤ 4 und M ∣ k, so erfüllt w die Fensterbedingung.
- Es gilt k(c+1) − k(c) = w_{c+ℓ} − w_c ≠ 0 genau an den s(ℓ) Fehlstellen, jeweils um ±1. Die Fensterzahl k(·) nimmt also höchstens drei aufeinanderfolgende Werte an.
- Der Mittelwert über alle c ist ℓk/n = K, also ganzzahlig. Daher kann der Wertebereich nicht aus nur zwei Werten bestehen, denn sonst läge der Mittelwert echt zwischen zwei ganzen Zahlen. Er ist genau {K−1, K, K+1}.
- Wegen s(ℓ) > 0 ist w nicht ℓ-periodisch.

**Konsequenz:** Bei vier Fehlstellen und M ∣ k gibt es für **jedes** M ≥ 2 keinen ganzzahligen Zyklus.
- Das umfasst F1, R4, H, **O3 und O4**, außerdem M ≥ 5, wo 218 nur bedingt greift.
- Die Zyklenausschluss-Ziele A1–A3 sind damit **erledigt und besetzt**. Wir haben das nicht selbst bewiesen.

**Was offen bleibt:**
1. **Die faktorlosen Klassen X3 (M = 3, 3 ∤ k) und X4 (M = 4, k ungerade).**
   - Weder 250 noch 252 greifen bei dieser Skala. 252 nennt das selbst als Grenze.
   - Ein Teil wird bei einer anderen Skala erfasst, siehe die Messung `window252`. Ganz offen bleiben bei ℓ = 6 (M = 3) 2.952 Wörter und bei ℓ = 5 (M = 4) 4.480 Wörter.
   - Der Ansatz von 252 bricht hier an genau einer Stelle: Das Produkt der Multiplikatoren ist 3^(k mod M) statt 1.
2. **Die Teilbarkeitsaussage Φ_M ∤ β_w auf O3/O4.** Satz 2 von 252 liefert sie nur für M = 2. Sie wäre stärker als der Zyklenausschluss, ist aber von geringem Gewicht.

**Neuer Zuschnitt, falls weiterverfolgt (A0 bleibt Pflicht):**
- **X:** Die Vergleichsvariable von 252 für M ∤ k verallgemeinern.
  - Die Fensterzahlen liegen dann in {K, K+1} mit Mittelwert K + r/M.
  - Die Kette liefert nur A_M ≤ 3^r·(…)·A_0. Für einen Widerspruch fehlt ein Zusatzargument, etwa über Minima, Lage im Zyklus oder eine zweite Skala.
- **Übertrag auf 4.14:** Über den Shortcut-Transfer (z = 6x+1, A ↦ 10, B ↦ 110) prüfen, welche H-Zyklenwörter eine 252-Fensterbedingung bei irgendeiner Skala erfüllen.
  - Für diese Wörter wäre der Ausschluss sofort bedingungslos.
  - Das ist der direkteste Nutzen für das Hauptprojekt.

Die Abschnitte unten beschreiben den Stand vor 252. Sie bleiben als Dokumentation stehen.

## 0. Kurzfassung

- **Lücke.** Schiebe-Fehlstellen-Schranken (rStation 218, Kor. 3(c)) greifen erst ab der Ordnung M ≥ s+1.
  Bei s = 4 Fehlstellen bleiben also die Ordnungen M = 2, 3 und 4 offen. Paper 250 schließt M = 2,
  und bei M = 3 eine von zwei Familien. **M = 3 (Rest) und M = 4 sind offen.**
- **Vorabmessung (Tor T5, schon erledigt, §2).**
  - Bei M = 4 sind zwei von drei Teilklassen mit vorhandenen Mitteln erledigt: eine direkt durch
    Satz 1 von Paper 250, eine durch das Größenargument von Paper 250, übertragen auf Φ₄ (Skizze in §3).
  - In beiden Fällen bleibt je **eine offene Kernklasse**, O3 und O4. Beide haben dieselbe Gestalt:
    ein *Doppelflip in falscher Orientierung*, bei dem der Rotationstrick von Paper 250 versagt.
  - Für beide gilt eine explizite „verdrehte Differenz“ (V3, V4).
  - Der zyklotomische Faktor teilt β in keinem von 67.584 Wörtern je Klasse bis ℓ = 12.
- **Grenze der Methode.** Es gibt je eine Klasse ohne zyklotomischen Faktor von Δ, X3 und X4.
  Die Plusfaktor-Methode erreicht sie grundsätzlich nicht. Sie gehören nicht zum Auftragsziel,
  werden aber als Barriere dokumentiert.
- **Ziel.** Elementarer Beweis von
  - Φ₄(2^ℓ, 3^K) ∤ β_w auf O4 und
  - Φ₃(2^ℓ, 3^K) ∤ β_w auf O3,

  ohne EXT-1, ohne Höhenschranke und ohne Rechnung, im Stil von Paper 250. Danach Lean.

## 1. Bezeichnungen und Ausgangslage

**Bezeichnungen** (wie in Paper 250):
- Abbildung: Shortcut-Abbildung T(x) = x/2 bzw. (3x+1)/2.
- Wort und Zähler: w ∈ {0,1}^n mit Gewicht k, β_w = Σ_i 3^(k−1−i) 2^(σ_i). Ein ganzzahliger Zyklus mit dem Paritätswort w verlangt Δ = 2^n − 3^k ∣ β_w.
- Fehlstellen: s(h) = #{t : w_t ≠ w_{t+h}}, Ordnung M = n/ggT(h, n).
- Hier immer n = Mℓ, h = ℓ, s(ℓ) = 4 und w primitiv.
- Abkürzungen: A = 2^ℓ und B = 3^K.

**Zyklotomische Faktoren** (für k = MK gilt Δ = A^M − B^M):
- M = 3: Φ₃ = A² + AB + B².
- M = 4: Φ₂ = A + B und Φ₄ = A² + B².
- Jeder solche Faktor d ist teilerfremd zu 6 und teilt Δ. Deshalb ist „d ∣ β_w“ rotationsinvariant
  (Paper 250 §2; Projekt v18, Kor. `rotation_invariance`, Lean `rotation_dvd_iff`).

**Modulo Φ_M** gilt A ≡ ζB, mit ζ = −1 (M = 2), ζ = ω (M = 3) bzw. ζ = i (M = 4). Daraus folgt für
die Blockzerlegung w = q₀ q₁ … q_{M−1}:

  β_w = Σ_j 3^(Gewicht nach Block j) · A^j · β_{q_j}.

Bei gleichen Blockgewichten K wird das zu β_w ≡ B^(M−1) Σ_j ζ^j β_{q_j}. Ungleiche Gewichte bringen
Faktoren 3^(±1) in die Summe. Genau hier liegt die Schwierigkeit.

**Was Paper 250 beweist:**
- **Satz 1, M = 2:** 2^ℓ + 3^K ∤ β_w. Normalform: u = 1S0T, v = 0S1T.
  - Lemma 4: β_u − β_v = −3^(c′) N mit N = 2^d − 3^c + 4β_S > 0.
  - Der Beweis zeigt P ∣ N ⇒ Widerspruch über das Vorzeichenargument (Lemma 5, nach Armstrong `antiperiodic-intercept-nondivisibility`).
- **M = 3, Familie 1 (w = uuv bis auf Rotation, v = u mit verschobener 1):**
  - Es gilt β ≡ A²(β_v − β_u) mod Φ₃.
  - Das Größenargument 0 < N < 2^ℓ 3^K < Φ₃ schließt dann ab.
- **M = 3, Familie 2 (Drittelgewichte K+1, K, K−1):** offen. Paper 250 hat sie bis ℓ = 9 gemessen und keine Teilbarkeit gefunden.
- **M = 4:** nicht behandelt.

## 2. Vorabmessung: Klassenkarte

Das Skript ist [`p250_m3_m4_vorabmessung.py`](../skripte/p250_m3_m4_vorabmessung.py) und braucht nur die
Standardbibliothek. Die Ausgabe des Standardlaufs steht in
[`../verification/p250_m3_m4_vorabmessung.txt`](../../verification/p250_m3_m4_vorabmessung.txt).
Gezählt werden primitive Wörter mit s(ℓ) = 4.

### M = 3 (Zahlen für ℓ = 7)

| Klasse | Beschreibung (bis auf Rotation) | Anzahl | Status |
|---|---|---|---|
| X3 | k ≢ 0 mod 3. Zwei Typen: uuv mit v = u ± zwei Flips, oder die Treppe u, u+e_a, u+e_a−e_b | 12.096 | **kein Φ₃-Faktor**, außerhalb der Methode |
| F1 | auf uuv mit wt(u) = wt(v) rotierbar | 8.064 | erledigt (Paper 250, Familie 1) |
| darin | Treppe u, u+e_a, u+e_a+e_b mit **a < b** | — | rotiert auf uuv, siehe §3(ii) |
| **O3** | Treppe u, u+e_a, u+e_a+e_b mit **a > b** | 4.032 | **offen** |

Die Orientierung entscheidet. Bei a < b liefert der Schnitt zwischen a und b die Form uuv, bei
a > b nicht. Das wurde für ℓ ≤ 6 an allen Treppen geprüft (`orient`).

**Offene Formulierungsfrage:** Ob Paper 250 die Treppen mit a < b schon zu Familie 1 rechnet, ist
aus dem Text nicht eindeutig. Der Gutachter bittet genau um diese Erklärung. Für diesen Auftrag gilt:
Nach Rotation ist nur O3 offen.

### M = 4 (Zahlen für ℓ = 6)

| Klasse | Beschreibung | Anzahl | Status |
|---|---|---|---|
| X4 | k ungerade; dann immer s(2ℓ) = 6 | 15.360 | **kein zyklotomischer Faktor**, außerhalb der Methode |
| H | k gerade, s(2ℓ) = 4 | 15.360 | erledigt: Satz 1 von Paper 250 bei der Halbperiode 2ℓ |
| R4 | s(2ℓ) = 8, auf uuvv mit wt(u) = wt(v) rotierbar (verschobene 1) | 1.920 | Größenargument für Φ₄, siehe §3(i) |
| **O4** | s(2ℓ) = 8, uuvv mit v = u + e_a + e_b (Doppelflip) und seine Rotationen | 1.920 | **offen** |

Weitere Messergebnisse zu M = 4:
- **Φ₂ = A + B ist wertlos.** Auf jedem uuvv mit gleichen Gewichten gilt β ≡ B³(β_u − β_u + β_v − β_v) = 0 mod Φ₂. Deshalb teilt Φ₂ genau die Hälfte der Restklasse. Maßgeblich ist Φ₄.
- **Φ₄ teilt β_w in keinem Wort von R4 ∪ O4** (ℓ ≤ 6, alle Wörter).
- **Φ₃ bzw. Φ₄ teilt β_w in keinem Wort von O3 bzw. O4** bis ℓ = 12. Das sind je 67.584 Normalformen. Wegen der Rotationsinvarianz genügt die Normalform.
- **Die Normalformen decken die Klassen vollständig ab.** Für ℓ ≤ 6 hat jedes Wort aus O3 eine Rotation zur aufsteigenden Treppe mit a > b, und jedes Wort aus O4 ist eine Rotation von uuvv mit Doppelflip. Das wurde ad hoc geprüft und wird in A1 bewiesen und ins Skript übernommen.

**Abgleich mit der Valuations-Uhr** (`valuation`): Bei wie vielen Wörtern hat das Valuationswort eine
Rotation mit höchstens 4 Fehlstellen, sodass Armstrongs Knoten zu ≤ 4 Fehlstellen sie bedingt auf
EXT-1 erfassen?
- ℓ = 8, O3: 304 von 1.792 Wörtern.
- ℓ = 8, O4: 162 von 1.792 Wörtern.
- Der Anteil fällt mit ℓ.

Die binären Klassen sind also überwiegend **nicht** von der Valuations-Seite abgedeckt.

## 3. Beweisskizzen für die reduzierten Klassen (zu prüfen, Aufgabe A1)

**(i) R4, also uuvv mit wt(u) = wt(v) = K, wobei v aus u durch Verschieben einer 1 entsteht.**
Mit A ≡ iB mod Φ₄ gilt

  β_{uuvv} = B³β_u + B²Aβ_u + BA²β_v + A³β_v ≡ B³(1 + i)(β_u − β_v)   (mod Φ₄).

Weiter:
- 1 + i ist invertierbar mod Φ₄, denn (1+i)(1−i) = 2 und Φ₄ ist ungerade.
- Also gilt Φ₄ ∣ β ⇔ Φ₄ ∣ β_u − β_v.
- Nach Lemma 4 und §8 von Paper 250 ist β_u − β_v = ±2^a 3^(c′) N mit 0 < N < 2^(d−c+1) 3^c ≤ 2^ℓ 3^K ≤ (A² + B²)/2 < Φ₄.
- Da Φ₄ teilerfremd zu 6 ist, folgt Φ₄ ∤ β.

Numerisch geprüft wurden die Identität und die Größenschranke nach Abspalten von 2 und 3 an 37.886
Fällen mit ℓ ≤ 10, ohne Verletzung. Offen ist noch ein sauberer Beweis der Schranke für N bei
beliebiger Lage der verschobenen 1. Paper 250 skizziert sie nur; der Gutachter verlangt dazu eine Zeile.

**(ii) M = 3, Treppe mit a < b.**
- Rotation um m mit a < m ≤ b, also Kopf [0, m) und Rumpf [m, ℓ).
- Die neuen Drittel sind (t₀h₁, t₁h₂, t₂h₀) = (t₀h₁, t₀h₁, t₂h₀).
- Das ist uuv, und v entsteht aus u durch Verschieben einer 1. Damit greift Familie 1 von Paper 250.

**(iii) H.** Wort der Länge 4ℓ = 2·(2ℓ) mit s(2ℓ) = 4. Das ist wörtlich Korollar 2 von Paper 250.

## 4. Der Kern: verdrehte Differenzen

**O4.** Normalform uuvv mit v = u + e_a + e_b. Die Blockgewichte sind K−1, K−1, K+1, K+1, also k = 4K. Dann gilt

  β ≡ B³ · [ (3 + 9i)·β_u − (3 + i)·β_v ]   (mod Φ₄).   (V4)

**O3.** Normalform u, q₁ = u + e_a, q₂ = q₁ + e_b mit a > b. Die Gewichte sind K−1, K, K+1. Dann gilt

  β ≡ B² · [ 3β_u + 3ω·β_{q₁} + ω²·β_{q₂} ]   (mod Φ₃).   (V3)

Beide Identitäten wurden für alle Normalformen mit ℓ ≤ 12 geprüft (`open`).

**Warum Paper 250 hier nicht greift:**
- Paper 250 braucht eine *reine Differenz* β_u − β_v. Erst dadurch werden die Einsen von T gekürzt, und es bleibt das kleine N.
- In V3 und V4 tragen die Blöcke verschiedene Gewichte aus 3^(±1)·ζ^j. Die Kürzung findet nicht statt, und das Element ist nicht mehr klein.
- Ein naives Normargument in ℤ[i] bzw. ℤ[ω] scheitert an der Größe. Es gilt Φ₄ ∣ β ⇔ (A − iB) ∣ z in ℤ[i] mit z = (3+9i)β_u − (3+i)β_v, aber N(z) liegt weit über Φ₄.

## 5. Arbeitspakete

| Nr. | Inhalt | Tor | Abnahme |
|---|---|---|---|
| **A0** | **Besetzungsprüfung.** (a) rStation nach 250, über den eigenen Einreichungs-Agenten, da die Webliste veraltet ist. (b) Armstrong d99505d: `balanced-third-period-integer-cycle-exclusion`, `unaligned-balanced-third-period-exclusion`, `balanced-third-period-denominator-law`, `high-order-four-mismatch-exclusion`, `non-half-period-four-mismatch-exclusion`, `four-mismatch-sign-dichotomy`, `few-mismatch-rotation-orders-sweep`. Klären, ob einer davon auf der *binären* Uhr arbeitet. (c) Fernández–Ibáñez arXiv:2607.24844 (vom Gutachter von 250 genannt). | T4 | Kurzbericht mit einer Abgrenzungszeile je Quelle |
| **A1** | **Reduktionen beweisen:** §3 (i)–(iii) und die vollständige Klassifikation der Wörter mit s(ℓ) = 4 bei M = 3, 4 in X/F1/H/R4/O. Die Klassifikation ist bisher nur gemessen. | T3 | Schriftlicher Beweis; Abgleich mit `census` |
| **A2** | **Kern O4 angreifen**, zuerst, weil V4 die einfachere Struktur hat. Ansätze siehe §6. | T1–T3 | Beweis oder dokumentierte Barriere |
| **A3** | **Kern O3** analog, mit den Werkzeugen, die in A2 tragen. | T1–T3 | wie A2 |
| **A4** | **Messung erweitern:** (a) O3/O4 bis ℓ ≈ 16 (C oder vektorisiert). (b) Verteilung von ggT(β_w, Φ_M) auf O3/O4, denn kleine ggT sprechen für ein Größen- oder Normargument. (c) Gegenprobe 3x+q: Wird Φ_M ∣ q·β_w für kleine q > 1 erreicht? Wenn ja, ist das Ergebnis arithmetisch und nicht kombinatorisch erzwungen (vgl. Paper 250 §8). | T5 | Tabellen in `verification/`, Skript in `research/` |
| **A5** | **X3/X4 als Barriere dokumentieren:** Für diese Klassen hat Δ keinen Faktor der Form Φ_M(2^ℓ, 3^K); die Plusfaktor-Methode ist strukturell ausgeschlossen. Prüfen, ob 218 oder Armstrong sie bei einer *anderen* Verschiebung erfassen. | T5 | Abschnitt „Grenzen“ |
| **A6** | **Lean**, nach A1/A2: neues Modul für Shortcut-Wörter (β, Rotation, Φ_M-Kongruenz), dann die Reduktionen, dann der Kern. Infrastruktur und Regeln wie im übrigen Repository. | T6 | `lake build` grün, Axiomreport nur Standardaxiome |

## 6. Ansätze für A2/A3 (Hypothesen, keine Ergebnisse)

1. **Vorzeichenmechanismus aus Paper 250 §4 übertragen.** Aus Φ₄ ∣ β einen rationalen Startwert konstruieren,
   der als *negative ganze Zahl* einem vorgeschriebenen Präfix folgen muss und dabei nichtnegativ würde.
   - Paper 250 gewinnt die Ganzzahligkeit aus „P ∣ N mod 4“.
   - Hier müsste der Ansatz in ℤ[i]/(A − iB) bzw. ℤ[ω] laufen. Erster Schritt ist, V4 als
     Fixpunktbedingung F_v² F_u² = id im affinen Raum mod Φ₄ zu schreiben.
2. **Rückkehr als Spur (Mechanismus aus 245, siehe [`hilfsunterlagen/v18_fixed_moduli.tex`](../hilfsunterlagen/v18_fixed_moduli.tex)).**
   Φ_M ∣ β_w heißt, dass F_w modulo Φ_M die Identität ist. Für uuvv lautet die Bedingung F_v² F_u² = id.
   - Die Multiplikatoren sind 3^(∓1)·i^(−1).
   - F_u² hat den Multiplikator −1/9, F_v² den Multiplikator −9.
   - Prüfen, ob sich daraus eine Fixpunkt- oder Ordnungsobstruktion ergibt.
3. **Zerlegung des Doppelflips in zwei verschobene Einsen** über ein Zwischenwort.
   - Idee: V4 als Summe zweier reiner Differenzen schreiben, jede mit Lemma 4 klein.
   - Dann die Größe der Kombination mit Koeffizienten in ℤ[i] abschätzen. Die Kombination muss im Gitter (A − iB) liegen.
   - Gesucht ist ein Gitterargument mit kurzer Basis statt einer Norm.
4. **Determinante und Jacobi** (Mechanismus aus 242, siehe [`../paper/rstation-242-v3.md`](../../paper/rstation-242-v3.md)).
   Dort reichen Kongruenzen von Δ mod 8 und ein Jacobi-Symbol. Prüfen, ob (Φ₄ mod 8) und quadratische
   Reste eine Lösung von V4 verbieten.

**Abbruchkriterium:** Wenn A4(b) große ggT(β, Φ_M) zeigt oder A4(c) Teilbarkeit bei 3x+q liefert, sind
Größen- und Normargumente aussichtslos. Dann wird nur noch der Vorzeichenansatz verfolgt.
Trägt keiner der vier Ansätze, kommt das Ergebnis als Barriere in den Bericht (Prinzip P4).

## 7. Erfolgsstufen und Einordnung

- **Stufe 1:** A0 + A1. M = 4 ist auf O4 ∪ X4 reduziert, M = 3 auf O3 ∪ X3, mit sauberer Klassifikation.
  Das ist für sich nur eine Präzisierung von Paper 250, kein eigenständiges Paper.
- **Stufe 2:** O4 oder O3 bewiesen. Damit wäre, bis auf die faktorlosen Klassen, eine von fourier_wren
  ausdrücklich offen gelassene Lücke geschlossen. Das ist ein möglicher Kurzbeitrag mit klarer Zitierung von 250.
- **Stufe 3:** beides bewiesen und in Lean formalisiert.

**Neuheit vorläufig (vor A0):**
- Bei vier Fehlstellen und Ordnung ≥ 3 ist die Valuations-Uhr durch Armstrong besetzt, aber nur über EXT-1.
- Die binäre Uhr ist bei M = 3, 4 offen. Paper 250 nennt die Lücke selbst; 216 und 218 decken M ≤ 4 bei s = 4 nicht ab.
- Der Hebel ist derselbe wie bei 250: elementar, ohne Diophantische Approximation.

## 8. Rahmenbedingungen

- Commits ausschließlich als `konan108 <konan108@users.noreply.github.com>`, bei Autor und Committer. Beide Felder vor jedem Push prüfen.
- Keine personenbezogenen Angaben im Repository.
- Lean: kein `sorry`, `admit` oder `native_decide`, keine neuen Axiome. Hypothesen nur als sichtbare `def … : Prop`.
- Bewiesenes, Gemessenes und Vermutetes werden in allen Berichten getrennt ausgewiesen.
- Einreichungen bei rStation nur über den eigenen Agenten (submit-only). Paper 250 und Armstrong werden korrekt zitiert.

## 9. Materialien

| Datei | Inhalt |
|---|---|
| [`p250_m3_m4_vorabmessung.py`](../skripte/p250_m3_m4_vorabmessung.py) | Messskript (census, orient, open, nofactor, valuation) |
| [`../verification/p250_m3_m4_vorabmessung.txt`](../../verification/p250_m3_m4_vorabmessung.txt) | Ausgabe des Standardlaufs |
| [`hilfsunterlagen/NEUHEITSPRUEFUNG_GESAMT_2026-11-28.md`](../hilfsunterlagen/NEUHEITSPRUEFUNG_GESAMT_2026-11-28.md) | Literaturkarte: Armstrong-Knoten zu vier Fehlstellen, rStation 218 Kor. 3(c), EXT-1 |
| [`zr_mismatch.py`](../skripte/zr_mismatch.py) | Übersetzung H-Wort → Valuationswort, Fehlstellenzählung (von der Neuheitsprüfung referenziert) |
| [`hilfsunterlagen/v18_fixed_moduli.tex`](../hilfsunterlagen/v18_fixed_moduli.tex) | Rückkehrformel und Starrheitsargument (Kern von rStation 245) |
| [`DENKRAHMEN_NEUE_MATHEMATIK.md`](DENKRAHMEN_NEUE_MATHEMATIK.md) | Tore T1–T6 und Mechanismus-Inventar |
| [`../paper/rstation-242-v3.md`](../../paper/rstation-242-v3.md) | Determinanten- und Jacobi-Mechanismus |
| extern: rStation 250 v1, 218 v3, 216 v1 | https://rstation.ai/problems/collatz/papers/250/v1 und Archiv 63a34ce |
| extern: Armstrong, stgoa/collatz | Commit d99505d, Knoten siehe A0 |
