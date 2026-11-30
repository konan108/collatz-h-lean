# Möglicher Beweispfad für Z6

<<<<<<< HEAD
Stand 29. November 2026. Forschungsplan für den Ausschluss positiver ganzzahliger H-Zyklen. Die Divergenzfrage D4 ist ein separates Beweisziel.

## 1. Ziel und gesicherter Stand

Für ein H-Wort w sei Δ = 2^p − 3^q und N(w) sein affiner Zähler. Nach `z6_iff_stairQ` genügt und erfordert Z6, für jedes Wort mit mindestens einem B und Δ > 0 die Teilbarkeit Δ ∣ N(w) auszuschließen. Es genügt, einen hypothetischen Zyklus in seiner kleinsten Periode zu betrachten. Seine Zustände sind dann paarweise verschieden. [Lean-Reduktion](../Collatz/StairSum.lean)

Für U = B²A und V = B³A schließt `two_swap_no_cycle_odd_length` bei ungerader Blocklänge jede Buchstabenrotation aus, sofern eine Blockrotation genau zwei disjunkte gleichgerichtete Tausche UV → VU erzeugt. Für alle Blocklängen liefert `two_swap_no_cycle_218` denselben Ausschluss mit der expliziten Hypothese `ShortcutShiftBound218`. Der Transfer erzeugt vier binäre Fehlstellen und auf der kleinsten Zustandsperiode eine Shiftordnung von mindestens zehn. Diese Erweiterung liegt zum angegebenen Stand im offenen PR #2 mit erfolgreicher CI. Ihr Nutzen für den Beweispfad ist ein erledigter Fall. Beliebige H-Wörter können andere Läufe und viele Fehlstellen bei jeder relevanten Rotation haben. [Direkter Beweis](../Collatz/ZROddLength.lean) · [PR #2](https://github.com/konan108/collatz-h-lean/pull/2) · [Paper 218 v3, Korollar 3(c)](https://rstation.ai/problems/collatz/papers/218/v3)

## 2. Die Anregung aus Paper 247 auf H übertragen

Paper 247, §7, verbindet die erforderliche Summe von Beiträgen kleiner Minima mit Schranken an deren Lage. Die Zahl 168 zählt lokale Minima auf der Shortcut-Uhr. Bei H entspricht A dem Bitwort 10 und B dem Bitwort 110. Jedes H-Zeichen erzeugt genau einen lokalen Shortcut-Minimalpunkt am Blockanfang. Die Übergänge 0→1 markieren die Grenzen eindeutig. Auf kleinster Periode zählt man daher H-Buchstaben. H-Laufpaare und Dimer-Circuits sind andere Zählgrößen. Die Schranke von Paper 247 liefert hier keine Verbesserung gegenüber der im Projekt dokumentierten Mindestlänge 568. Übertragen werden soll die Methode aus §7. [Paper 247 v1](https://rstation.ai/problems/collatz/papers/247/v1) · [Projektübersicht](../README.md)

### Exakte Identität und notwendige Verteilung kleiner Zustände

Sei x_i der positive H-Zustand unmittelbar vor Zeichen i und b die Zahl der B-Schritte. Dann ist z_i = 6x_i+1 das zugehörige lokale Shortcut-Minimum. Setze Λ = log(2^p/3^q) > 0. Aus A(x)/x = 3/4 und B(x)/x = (9/8)(1+1/(9x)) folgt durch Multiplikation um den Zyklus
=======
Stand 29. November 2026, überarbeitet nach Prüfung. Forschungsplan für den Ausschluss positiver ganzzahliger H-Zyklen. Die Divergenzfrage D4 ist ein separates Beweisziel.

## 1. Ziel und gesicherter Stand

Für ein H-Wort w sei Δ = 2^p − 3^q und N(w) sein affiner Zähler (gleich der Treppensumme, `nw_eq_stairSum`). Nach `z6_iff_stairQ` ist Z6 äquivalent zu StairQ: Für kein Wort mit mindestens einem B und 3^q < 2^p gilt Δ ∣ N(w). [Lean-Reduktion](../Collatz/StairSum.lean)

Es genügt, einen hypothetischen Zyklus in seiner kleinsten Periode zu betrachten; seine Zustände sind dann paarweise verschieden. Das ist elementar, für H aber nicht in Lean formuliert. Für die Shortcut-Abbildung steht es in `period_reduction` (über `Function.minimalPeriod`, PR #2).

Für U = B²A und V = B³A schließt `two_swap_no_cycle_odd_length` bei ungerader Blocklänge jede Buchstabenrotation aus, sofern eine Blockrotation genau zwei disjunkte gleichgerichtete Tausche UV → VU erzeugt. Für alle Blocklängen liefert `two_swap_no_cycle_218` denselben Ausschluss mit der expliziten Hypothese `ShortcutShiftBound218`. Der Transfer erzeugt vier binäre Fehlstellen und auf der kleinsten Zustandsperiode eine Shiftordnung von mindestens zehn. Diese Erweiterung liegt zum angegebenen Stand im offenen PR #2 mit erfolgreicher CI. Für den Beweispfad ist sie ein erledigter Fall. Beliebige H-Wörter können andere Läufe und viele Fehlstellen bei jeder relevanten Rotation haben. [Direkter Beweis](../Collatz/ZROddLength.lean) · [PR #2](https://github.com/konan108/collatz-h-lean/pull/2) · [Paper 218 v3, Korollar 3(c)](https://rstation.ai/problems/collatz/papers/218/v3)

## 2. Die Anregung aus Paper 247 auf H übertragen

**Zählgröße.** Paper 247 zählt lokale Minima der Shortcut-Bahn. Ein Block läuft dort von einem Minimum zum nächsten: ein ungerader Lauf aus κ ungeraden Schritten, dann mindestens ein gerader Schritt. Über z = 6x + 1 wird A zu 10 und B zu 110.

- Jedes H-Zeichen ist genau ein solcher Block: κ = 1 bzw. 2, genau ein gerader Schritt.
- Nachgerechnet:
  - A: 6x+1 < 9x+2 > 6y+1.
  - B: 6x+1 < 9x+2 < (27x+7)/2 > 6y+1.
  - Der Vorgänger jedes z ist 2z.
- Die strikten lokalen Minima liegen also genau an den Zeichenanfängen; die Übergänge 0→1 markieren sie eindeutig.
- Mit a A-Schritten und b B-Schritten gilt p = 2a+3b und q = a+2b, also a = 2p − 3q, b = 2q − p und m = a + b = p − q.

H-Zyklen sind damit genau die Shortcut-Zyklen mit κ ∈ {1, 2} und genau einem geraden Schritt pro Block. Die Schranke von 247 (m ≥ 169) bringt gegenüber `cycle_length_ge_568` nichts. Übertragen werden soll die Methode aus §7. [Paper 247 v1](https://rstation.ai/problems/collatz/papers/247/v1) · [Projektübersicht](../README.md)

### Exakte Identität und notwendige Verteilung kleiner Zustände

Sei x_i der positive H-Zustand unmittelbar vor Zeichen i. Dann ist z_i = 6x_i+1 das zugehörige lokale Shortcut-Minimum. Setze Λ = log(2^p/3^q) > 0. Aus A(x)/x = 3/4 und B(x)/x = (9/8)(1+1/(9x)) folgt durch Multiplikation um den Zyklus
>>>>>>> abe99941d4ad66f140c83f4166ede2e669d401d5

$$
2^p/3^q = \prod_{i:w_i=B}(1+1/(9x_i)),\qquad
9\Lambda < \sum_{i:w_i=B}1/x_i .
$$

<<<<<<< HEAD
Die strikte Ungleichung folgt aus log(1+u)<u für u>0. Damit tragen in H-Koordinaten nur die B-Starts zur Korrektur der Drift bei. Für jede bewiesene untere Schranke s für alle B-Starts und jede Schwelle Y>s sei c die Zahl der B-Starts unter Y. Dann gilt notwendig
=======
Die strikte Ungleichung folgt aus log(1+u) < u für u > 0. Das ist die H-Fassung von 247 (2.2), 0 < Λ < Σ_t 1/n_t, und sie ist schärfer:

- A-Starts tragen keine Masse.
- Ein B-Start trägt 1/(9x_i) statt rund 1/(6x_i).

**Lean-Gegenstück.** Für c = 0 (nur die untere Schranke s) ist die Ungleichung bewiesen, ohne Hypothese und divisionsfrei: `closed_min_bound`, (9s+1)·Δ ≤ b·2^p, also 1 − 3^q/2^p ≤ b/(9s+1). [MinBound.lean](../Collatz/MinBound.lean)

**Untere Schranke s.** E1 (Barina, extern) gibt z_i > 2^71, also x_i > (2^71 − 1)/6 ≈ 2^68,4. Für eine Formalisierung ist das wie `ShortcutShiftBound218` als sichtbare Hypothese zu führen.

**Schwellenform.** Sei c die Zahl der B-Starts unter einer Schwelle Y > s. Dann gilt notwendig
>>>>>>> abe99941d4ad66f140c83f4166ede2e669d401d5

$$
9\Lambda < c/s+(b-c)/Y .
$$

<<<<<<< HEAD
Sobald die rechte Seite bei c=k−1 höchstens 9Λ ist, benötigt der Zyklus mindestens k solche kleinen B-Starts. Alle B-Starts sind zudem 7 modulo 8. Verschiedenheit im primitiven Zyklus erzwingt Abstand mindestens acht zwischen ihren sortierten Werten. Diese Folgerungen sind elementar. Ein neuer Ausschluss braucht eine unabhängig schärfere obere Schranke.

## 3. Nächster prüfbarer Schritt

1. **Obere Schranke aus der tatsächlichen Reihenfolge.** Für jeden B-Start ein zyklisches Fenster F wählen, das dort beginnt. Die Legalität legt den Start in einer Restklasse modulo 2^p(F) fest: Der nächste Zweig fixiert zwei bzw. drei weitere Bits, da der Zählerkoeffizient des bisherigen Präfixes ungerade ist. Für eine gemeinsame Fensterlänge in Bits gegebenenfalls die Klassen auf ein gemeinsames Modul verfeinern. Die zulässigen ganzen Werte in [s,Y) bestimmen. Mehrfach vorkommende Fenster dürfen denselben Wert im primitiven Zyklus höchstens einmal belegen.
2. **Unabhängig zählen.** Einen bipartiten Graphen aus B-Positionen und ihren zulässigen kleinen Werten bilden. Die Größe eines maximalen Matchings ist eine obere Schranke C für c. Für einen Beweis genügt jedes nachprüfbare obere Zertifikat, etwa eine Knotenüberdeckung der Größe C. Ergibt sich C/s+(b−C)/Y ≤ 9Λ mit 0≤C≤b, ist das Wort ausgeschlossen. Die exakte Produktform erlaubt auch rationale Vergleiche ohne numerische Logarithmen. Bereits vorhandene Minimumschranken nach ihrer Richtung und ihren Voraussetzungen prüfen. [MinBound.lean](../Collatz/MinBound.lean)
3. **Gegenprobe vor Formalisierung.** Auf primitiven positiv driftlückenbehafteten Wörtern gleicher Zusammensetzung die Schwelle, die Fenster und den Vergleich mit der bloßen Restklasse 7 modulo 8 protokollieren. Besonders aussagekräftig sind Wörter außerhalb der Zwei-Tausch-Familie. Die Schranken müssen allein aus Wort, Legalität und belegten externen oder internen Voraussetzungen folgen. Den exakten rationalen Umlauf nur als Kontrolle verwenden. Ein Unterschied im Matching allein ist noch kein Zyklusausschluss.
4. **Erstes mathematisches Etappenziel.** Eine durch ihre Laufanordnung definierte, unbeschränkte Wortfamilie angeben, für die die erforderliche Anzahl kleiner B-Starts die mögliche Anzahl nachweislich übersteigt. Parametervoraussetzungen, untere Zustandsschranke und alle numerischen Zertifikate offenlegen. Erst nach einem solchen Nachweis lohnt die Lean-Formalisierung des Familienausschlusses.

## 4. Offener Schritt zum allgemeinen Satz

Für Z6 müsste jedes verbleibende primitive Kandidatenwort ein solches Zertifikat besitzen oder durch ein ergänzendes Argument ausgeschlossen werden. Besonders bei sehr kleinem Λ kann die notwendige Anzahl kleiner B-Starts für die gewählte Schwelle zu schwach ausfallen. Für eine universelle Wahl von s, Y und Fenstern liegt kein Beweis vor. Ein belegter Ausschluss einer unbeschränkten Familie wäre ein Teilergebnis. Das Vollständigkeitsargument über alle Kandidaten bleibt ein eigenes Forschungsproblem.
=======
Die rechte Seite wächst in c. Ist sie bei c = k−1 höchstens 9Λ, braucht der Zyklus mindestens k kleine B-Starts. Alle B-Starts sind ≡ 7 mod 8; weil die Zustände verschieden sind, liegen ihre sortierten Werte mindestens acht auseinander. Diese Folgerungen sind elementar. Ein neuer Ausschluss braucht eine unabhängig schärfere obere Schranke für c.

### Wo die Methode überhaupt greifen kann

1. **Nur fast kritische Wörter bleiben.** Wegen Σ 1/x_i ≤ b/s sind alle Wörter mit Λ ≥ b/(9s) schon durch s allein erledigt (`closed_min_bound`). Für die übrigen sei θ = 9Λs/b < 1.
   - Mit Y = 2s/θ ergibt die Schwellenform c > θb/2.
   - Gebraucht wird also ein Anteil von etwa θ/2 der B-Starts unterhalb von etwa 2s/θ.
   - Je kleiner θ, desto weniger kleine B-Starts erzwingt die Masse. 247, Remark 7.3, beschreibt dieselbe Grenze: Die Λ-Massen-Aufteilung wirkt nur, wenn Λ·2^71 knapp über einer ganzen Zahl k ≥ 1 liegt.
2. **Fensterkollaps = Abstandskriterium.**
   - Ist 2^p(F) > Y, hat jede Position höchstens einen zulässigen Wert in [s, Y).
   - Positionen mit gleichem Fenster teilen diesen Wert.
   - Daraus folgt C ≤ Zahl der verschiedenen Fenster, deren Restklasse in [s, Y) liegt.
   - Das ist `eq_of_common_follow`, kombiniert mit der Driftungleichung. Gewinn bringt es nur bei wiederholungsreichen Wörtern, und die sind großteils schon durch das Abstandskriterium erfasst (Z6′).
3. **Generische Wörter und Zirkularität.**
   - Bei generischen Wörtern sind ab Fensterlänge ≈ log n alle Fenster verschieden. Dann zählt nur noch, wo die Restklassen r(F) liegen.
   - Nötig ist 2^L ≳ 2s/θ, also mindestens etwa 70 Bit (rund 25 Zeichen).
   - Je länger das Fenster, desto näher kommt man an die Nennerbedingung. Beim vollen Fenster ist r_i ≡ −N_i·3^(−q) mod 2^p, und die Aussage „r_i liegt nicht in [s, Y)“ ist für einen echten Zyklus genau Δ ∤ N.
   - Das ist derselbe Befund wie im Zirkularitätstest und bei Armstrong `rotation-lattice-single-divisibility`. Ein Gewinn muss also aus Fenstern mittlerer Länge kommen, deren Restklassen sich für eine ganze Familie explizit kontrollieren lassen.

**Stand Issue #3 (29.11.):** Die Langlaufklasse ist durch die Laufmasse leer, und das P-unabhängige Kontextkriterium R+ hat in allen Daten jedes Fenster-Ergebnis mit erledigt. Siehe [Bericht](Z6_ISSUE3_BERICHT.md).

## 3. Nächster prüfbarer Schritt

1. **Obere Schranke aus der tatsächlichen Reihenfolge.**
   - Für jeden B-Start ein zyklisches Fenster F wählen, das dort beginnt.
   - Die Legalität legt den Start in einer Restklasse modulo 2^p(F) fest, siehe `eq_of_common_follow`. Der erste Buchstabe B fixiert x ≡ 7 mod 8. Jeder weitere fixiert zwei bzw. drei Bits, weil der Koeffizient 3^q(P) von x nach dem Präfix P ungerade ist.
   - Für eine gemeinsame Fensterlänge in Bits gegebenenfalls auf ein gemeinsames Modul verfeinern.
   - Die zulässigen ganzen Werte in [s, Y) bestimmen. Gleiche Fenster belegen denselben Wert im primitiven Zyklus höchstens einmal. [FollowWord.lean](../Collatz/FollowWord.lean)
2. **Unabhängig zählen.**
   - Einen bipartiten Graphen aus B-Positionen und ihren zulässigen kleinen Werten bilden.
   - Ein maximales Matching ist eine obere Schranke C für c. Für einen Beweis genügt jedes nachprüfbare Zertifikat, etwa eine Knotenüberdeckung der Größe C.
   - Ergibt sich C/s + (b−C)/Y ≤ 9Λ mit 0 ≤ C ≤ b, ist das Wort ausgeschlossen.
   - Die exakte Produktform erlaubt rationale Vergleiche ohne numerische Logarithmen, wie in `closed_min_bound`.
   - Getrennt protokollieren, welcher Anteil der Schranke aus dem Fensterkollaps stammt (Abschnitt 2, Punkt 2) und welcher aus der Lage der Restklassen (Punkt 3).
3. **Gegenprobe vor Formalisierung.**
   - Auf primitiven positiv driftlückenbehafteten Wörtern gleicher Zusammensetzung protokollieren: θ, Schwelle, Fenster, Matching und den Vergleich mit der bloßen Restklasse 7 mod 8.
   - Aussagekräftig sind nur Wörter, die weder in der Zwei-Tausch-Familie liegen noch schon durch `eq_of_common_follow` erledigt sind.
   - Die Schranken dürfen allein aus Wort, Legalität und ausdrücklich benannten Voraussetzungen folgen (s aus E1 als Hypothese). Den exakten rationalen Umlauf nur als Kontrolle verwenden.
   - Ein Unterschied im Matching allein ist noch kein Zyklusausschluss.
4. **Erstes mathematisches Etappenziel.**
   - Eine durch ihre Laufanordnung definierte, unbeschränkte Wortfamilie angeben, die nicht durch das Abstandskriterium oder frühere Familien erfasst ist und deren θ nach unten beschränkt bleibt.
   - Für sie soll die erforderliche Anzahl kleiner B-Starts die mögliche Anzahl nachweislich übersteigen.
   - Parametervoraussetzungen, untere Zustandsschranke und alle numerischen Zertifikate offenlegen.
   - Erst nach einem solchen Nachweis lohnt die Lean-Formalisierung des Familienausschlusses.

## 4. Offener Schritt zum allgemeinen Satz

Für Z6 müsste jedes verbleibende primitive Kandidatenwort ein solches Zertifikat besitzen oder durch ein ergänzendes Argument ausgeschlossen werden. Zwei Barrieren sind bekannt:

- **Kleines θ.** Bei sehr kleinem Λ erzwingt die Masse für jede Schwelle nur wenige kleine B-Starts. Ein einzelner kleiner Zustand kann das ganze Budget tragen (247, Remark 7.3).
- **Generische Wörter.** Der Fensterkollaps greift nicht. Lange Fenster führen auf die Nennerbedingung zurück, also auf Zirkularität.

Für eine universelle Wahl von s, Y und Fenstern liegt kein Beweis vor. Ein belegter Ausschluss einer unbeschränkten Familie wäre ein Teilergebnis. Das Vollständigkeitsargument über alle Kandidaten bleibt ein eigenes Forschungsproblem.
>>>>>>> abe99941d4ad66f140c83f4166ede2e669d401d5
