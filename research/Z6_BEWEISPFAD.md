# Möglicher Beweispfad für Z6

Stand 29. November 2026. Forschungsplan für den Ausschluss positiver ganzzahliger H-Zyklen. Die Divergenzfrage D4 ist ein separates Beweisziel.

## 1. Ziel und gesicherter Stand

Für ein H-Wort w sei Δ = 2^p − 3^q und N(w) sein affiner Zähler. Nach `z6_iff_stairQ` genügt und erfordert Z6, für jedes Wort mit mindestens einem B und Δ > 0 die Teilbarkeit Δ ∣ N(w) auszuschließen. Es genügt, einen hypothetischen Zyklus in seiner kleinsten Periode zu betrachten. Seine Zustände sind dann paarweise verschieden. [Lean-Reduktion](../Collatz/StairSum.lean)

Für U = B²A und V = B³A schließt `two_swap_no_cycle_odd_length` bei ungerader Blocklänge jede Buchstabenrotation aus, sofern eine Blockrotation genau zwei disjunkte gleichgerichtete Tausche UV → VU erzeugt. Für alle Blocklängen liefert `two_swap_no_cycle_218` denselben Ausschluss mit der expliziten Hypothese `ShortcutShiftBound218`. Der Transfer erzeugt vier binäre Fehlstellen und auf der kleinsten Zustandsperiode eine Shiftordnung von mindestens zehn. Diese Erweiterung liegt zum angegebenen Stand im offenen PR #2 mit erfolgreicher CI. Ihr Nutzen für den Beweispfad ist ein erledigter Fall. Beliebige H-Wörter können andere Läufe und viele Fehlstellen bei jeder relevanten Rotation haben. [Direkter Beweis](../Collatz/ZROddLength.lean) · [PR #2](https://github.com/konan108/collatz-h-lean/pull/2) · [Paper 218 v3, Korollar 3(c)](https://rstation.ai/problems/collatz/papers/218/v3)

## 2. Die Anregung aus Paper 247 auf H übertragen

Paper 247, §7, verbindet die erforderliche Summe von Beiträgen kleiner Minima mit Schranken an deren Lage. Die Zahl 168 zählt lokale Minima auf der Shortcut-Uhr. Bei H entspricht A dem Bitwort 10 und B dem Bitwort 110. Jedes H-Zeichen erzeugt genau einen lokalen Shortcut-Minimalpunkt am Blockanfang. Die Übergänge 0→1 markieren die Grenzen eindeutig. Auf kleinster Periode zählt man daher H-Buchstaben. H-Laufpaare und Dimer-Circuits sind andere Zählgrößen. Die Schranke von Paper 247 liefert hier keine Verbesserung gegenüber der im Projekt dokumentierten Mindestlänge 568. Übertragen werden soll die Methode aus §7. [Paper 247 v1](https://rstation.ai/problems/collatz/papers/247/v1) · [Projektübersicht](../README.md)

### Exakte Identität und notwendige Verteilung kleiner Zustände

Sei x_i der positive H-Zustand unmittelbar vor Zeichen i und b die Zahl der B-Schritte. Dann ist z_i = 6x_i+1 das zugehörige lokale Shortcut-Minimum. Setze Λ = log(2^p/3^q) > 0. Aus A(x)/x = 3/4 und B(x)/x = (9/8)(1+1/(9x)) folgt durch Multiplikation um den Zyklus

$$
2^p/3^q = \prod_{i:w_i=B}(1+1/(9x_i)),\qquad
9\Lambda < \sum_{i:w_i=B}1/x_i .
$$

Die strikte Ungleichung folgt aus log(1+u)<u für u>0. Damit tragen in H-Koordinaten nur die B-Starts zur Korrektur der Drift bei. Für jede bewiesene untere Schranke s für alle B-Starts und jede Schwelle Y>s sei c die Zahl der B-Starts unter Y. Dann gilt notwendig

$$
9\Lambda < c/s+(b-c)/Y .
$$

Sobald die rechte Seite bei c=k−1 höchstens 9Λ ist, benötigt der Zyklus mindestens k solche kleinen B-Starts. Alle B-Starts sind zudem 7 modulo 8. Verschiedenheit im primitiven Zyklus erzwingt Abstand mindestens acht zwischen ihren sortierten Werten. Diese Folgerungen sind elementar. Ein neuer Ausschluss braucht eine unabhängig schärfere obere Schranke.

## 3. Nächster prüfbarer Schritt

1. **Obere Schranke aus der tatsächlichen Reihenfolge.** Für jeden B-Start ein zyklisches Fenster F wählen, das dort beginnt. Die Legalität legt den Start in einer Restklasse modulo 2^p(F) fest: Der nächste Zweig fixiert zwei bzw. drei weitere Bits, da der Zählerkoeffizient des bisherigen Präfixes ungerade ist. Für eine gemeinsame Fensterlänge in Bits gegebenenfalls die Klassen auf ein gemeinsames Modul verfeinern. Die zulässigen ganzen Werte in [s,Y) bestimmen. Mehrfach vorkommende Fenster dürfen denselben Wert im primitiven Zyklus höchstens einmal belegen.
2. **Unabhängig zählen.** Einen bipartiten Graphen aus B-Positionen und ihren zulässigen kleinen Werten bilden. Die Größe eines maximalen Matchings ist eine obere Schranke C für c. Für einen Beweis genügt jedes nachprüfbare obere Zertifikat, etwa eine Knotenüberdeckung der Größe C. Ergibt sich C/s+(b−C)/Y ≤ 9Λ mit 0≤C≤b, ist das Wort ausgeschlossen. Die exakte Produktform erlaubt auch rationale Vergleiche ohne numerische Logarithmen. Bereits vorhandene Minimumschranken nach ihrer Richtung und ihren Voraussetzungen prüfen. [MinBound.lean](../Collatz/MinBound.lean)
3. **Gegenprobe vor Formalisierung.** Auf primitiven positiv driftlückenbehafteten Wörtern gleicher Zusammensetzung die Schwelle, die Fenster und den Vergleich mit der bloßen Restklasse 7 modulo 8 protokollieren. Besonders aussagekräftig sind Wörter außerhalb der Zwei-Tausch-Familie. Die Schranken müssen allein aus Wort, Legalität und belegten externen oder internen Voraussetzungen folgen. Den exakten rationalen Umlauf nur als Kontrolle verwenden. Ein Unterschied im Matching allein ist noch kein Zyklusausschluss.
4. **Erstes mathematisches Etappenziel.** Eine durch ihre Laufanordnung definierte, unbeschränkte Wortfamilie angeben, für die die erforderliche Anzahl kleiner B-Starts die mögliche Anzahl nachweislich übersteigt. Parametervoraussetzungen, untere Zustandsschranke und alle numerischen Zertifikate offenlegen. Erst nach einem solchen Nachweis lohnt die Lean-Formalisierung des Familienausschlusses.

## 4. Offener Schritt zum allgemeinen Satz

Für Z6 müsste jedes verbleibende primitive Kandidatenwort ein solches Zertifikat besitzen oder durch ein ergänzendes Argument ausgeschlossen werden. Besonders bei sehr kleinem Λ kann die notwendige Anzahl kleiner B-Starts für die gewählte Schwelle zu schwach ausfallen. Für eine universelle Wahl von s, Y und Fenstern liegt kein Beweis vor. Ein belegter Ausschluss einer unbeschränkten Familie wäre ein Teilergebnis. Das Vollständigkeitsargument über alle Kandidaten bleibt ein eigenes Forschungsproblem.
