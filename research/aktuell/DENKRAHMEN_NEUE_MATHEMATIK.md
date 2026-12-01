# Denkrahmen: Wie in diesem Projekt neue Mathematik entsteht

Stand: 30.11.2026. Grundlage ist die Rekonstruktion, warum rStation-Paper 245
(Gleichverteilung mod d) gelungen ist, und der Vergleich mit 242, Issue #3
(Fenster-Überdeckung) und Issue #5 (ContextMass).

## 0. Die Ausgangsbeobachtung

Neue Mathematik entstand hier nicht beim Angriff auf das Kernproblem. Sie entstand,
als ein **bewiesener Mechanismus** auf eine **präzise kleinere Frage** in der
**richtigen Struktur** angewendet wurde, die **niemand besetzt** hatte.

Bei 245 sah das konkret so aus:
- A2 (keine Eigenfunktion vom Betrag 1 auf ℤ₂) und A3 (exakte Gleichverteilung mod 2^m)
  waren korrekt, aber für Zyklen nutzlos, weil ℤ₂ die falsche Ebene ist.
- In v18 wurde auf d | Δ mit ggT(d, 6) = 1 gewechselt, bei fester Zahl k ungerader
  Schritte.
- Die Rückkehrbedingung wurde zur Spur affiner Abbildungen.
- A2s Starrheitsargument wurde über den Kommutator BA = AB + ¼ übertragen. Daraus folgt κ < 1.

Der Rahmen unten macht daraus ein wiederholbares Vorgehen.

## 1. Fünf Prinzipien

**P1 – Mechanismus vor Ziel.** Gefragt wird nicht „Was bräuchte ich für 4.14?“,
sondern „Welcher bewiesene Mechanismus liegt bereit, und wo greift er?“.
Prüffrage: *Kann ich den Kern des Beweises in einem Satz nennen, und ist er schon
irgendwo bewiesen, bei uns oder in der Literatur?*

**P2 – Ebenenwechsel.** Ein Mechanismus, der „nichts bringt“, steht oft nur auf der
falschen Ebene. Mögliche Wechsel sind:
- 2-adisch ↔ mod d mit d | Δ,
- alle Wörter ↔ feste Dichte oder feste Zahl k,
- Einzelwort ↔ Familie,
- H-Uhr ↔ Shortcut-Uhr (z = 6x+1),
- Zustand ↔ Blockstart.

Prüffrage: *In welcher Struktur lebt die Zielaussage, und in welcher wurde der
Mechanismus bewiesen?*

**P3 – Die Frage, die die Methode beantwortet.** Gefragt wird „Was liefert Methode M
nachweislich in Regime R?“. Erst ein ehrlich beantwortbarer Zuschnitt ist neu.
Prüffrage: *Ist die Aussage für festes Regime beweisbar, ohne StairQ oder eine
andere offene Vermutung?*

**P4 – Reichweite messen, Grenze publizieren.** Zu jedem Ergebnis gehört eine
quantitative Aussage, wie weit es trägt und was fehlt. Beispiele sind die
Reach-Bemerkung κ₀ < 0,52 in 245 und die zertifizierte Untergrenze κ > 0,8.
Eine dokumentierte Barriere ist selbst ein Ergebnis.

**P5 – Besetzungsprüfung vor Investition.** Vor größerem Aufwand kommt ein
Literatur- und rStation-Abgleich. 242 lag in einem dichten Feld (Armstrong, 218),
245 in einer freien Nische. Der Abgleich dauert eine Stunde; ein besetztes Ergebnis
kostet Tage.

## 2. Ablauf in sechs Toren

| Tor | Frage | Bestanden, wenn … | Sonst |
|---|---|---|---|
| T1 Mechanismus | Welcher Satz trägt den Beweis? | Er ist bewiesen, möglichst schon in Lean. | Zurück ins Inventar (§3). |
| T2 Ebene | Stimmen die Strukturen überein? | Es gibt eine explizite Übersetzung, z. B. eine Spurformel oder ein Shortcut-Transfer. | Ebenenwechsel nach P2 suchen. |
| T3 Zuschnitt | Ist die Frage ohne offene Vermutung beweisbar? | Ja, oder die Hypothese ist eine sichtbare `def … : Prop`. | Regime verkleinern. |
| T4 Besetzung | Steht das schon irgendwo? | Kein Treffer auf rStation, arXiv oder bei Lagarias. | Abgrenzung formulieren oder abbrechen. |
| T5 Barriere | Wie weit trägt es, was blockiert es? | Die Grenze ist quantitativ benannt. | Erst messen (Python mit mpmath oder Intervallen), dann behaupten. |
| T6 Absicherung | Ist es maschinengeprüft und unabhängig gegengelesen? | Lean ohne sorry/axiom; Gegenprüfung durch einen getrennten Prüfer. | Nicht einreichen. |

Für die Bewertung gilt: Erst nach T4 wird über einen Neuheitsanspruch geredet.
Erst nach T6 wird über eine Einreichung geredet.

## 3. Mechanismus-Inventar (bewiesen, wiederverwendbar)

| Mechanismus | Wo bewiesen | Kernidee in einem Satz | Ursprüngliche Ebene |
|---|---|---|---|
| Spektrale Starrheit | A2, 245 | Gleichheit in der Dreiecksungleichung erzwingt eine gemeinsame Eigenfunktion; der Kommutator verbietet sie. | ℤ₂ → ℤ/d |
| Exakte Gleichverteilung | A3 | Eine Bijektion auf Wörtern verteilt β_ω gleichmäßig mod 2^m. | ℤ/2^m |
| Rückkehr als Spur | 245 | d \| β_ω ⇔ die zusammengesetzte affine Abbildung mod d ist die Identität. | ℤ/d |
| Shortcut-Transfer | 242, `ShortcutTransfer.lean` | z = 6x+1, A ↦ 10, B ↦ 110, p = 8n+3j, q = 5n+2j. | H-Uhr → Shortcut-Uhr |
| Laufmasse | `ContextMass.lean` | 2^p/3^q = ∏(1 + 1/(9x)) über B-Schritte, also 9Λ < Σ 1/x. | Zustände → Blockstarts |
| Distinkte Zustände | `ContextMass.lean`, rStation 24/31 | Primitivität und Determinismus machen Blockstarts paarweise verschieden; daraus folgt eine harmonische Schranke über arithmetische Progressionen. | Zyklus → Restklassen |
| Zwei-Term-ggT | Swap-Satz, `ZR*.lean` | Zweigliedrige Höhenpolynome erledigt eine ggT-Schranke. | ℤ[X]/(X^q−2, X^p−3) |
| Zertifizierte Fenster | Issue #3, `z6_window_cover.py` | Ein R+-Kontextkriterium mit Intervallarithmetik. | numerisch → zertifiziert |

Jede neue Idee wird zuerst gegen diese Tabelle gehalten. Lautet die Antwort
„Mechanismus X auf Ebene Y“, ist das ein Kandidat.

## 4. Bekannte Sackgassen (nicht erneut angreifen ohne neues Argument)

- **Parseval-Barriere:** Nur Beträge von Exponentialsummen zu schranken kann StairQ nicht beweisen, denn Σ_{t≠0}|S(t)| ≥ Δ − C.
- **Einzelwort-Barriere:** Ein Kriterium, das nur aus den Spurgleichungen eines Wortes folgt, gilt für echte Zyklen automatisch.
- **Spektral- und Transferoperator-Ansätze** für den Zyklenausschluss selbst. Sie liefern Dichte, keinen Ausschluss.
- **Frontalangriff** auf 4.14 oder StairQ im Allgemeinen.
- **Neuheit durch Formalisierung allein:** Lean macht ein Ergebnis glaubwürdig, aber nicht neu (Lehre aus der ContextMass-Prüfung).

## 5. Probe: der Rahmen an den offenen Fronten

**a) Lässt sich 245 auf StairQ übertragen?** StairQ lebt in ℤ/Δ, also genau in der
Struktur von 245 (T2 bestanden). Aber κ < 1 ist eine Mittelwert- und Betragsaussage
über viele Wörter. Damit greifen sowohl die Parseval- als auch die
Einzelwort-Barriere (T5 durchgefallen).
- Urteil: Dichteaussagen über Höhenpolynome sind möglich, ein Ausschluss nicht.
- Ehrlicher Zuschnitt: „Für welchen Anteil der Höhenmengen mit fester Termzahl t verschwindet das Polynom mod d nicht?“ Das ist ein 245-artiges Ergebnis auf der Höhen-Ebene. Es ist ein Kandidat, sofern T4 frei ist.

**b) Paper 250 mit 4 Fehlstellen, offene Fälle M = 3 (zweite Familie) und M = 4.**
- Der Mechanismus (Plusfaktor/Vorzeichen) ist bewiesen, die Ebene (Shortcut-Uhr) stimmt.
- Der Zuschnitt ist eng, die Nische ist offen.
- Das ist derzeit der **beste Kandidat** nach diesem Rahmen.
- Nächster Schritt: T5 zuerst. Rechnerisch prüfen, ob das Vorzeichenargument bei M = 4 überhaupt eine Lücke lässt, bevor Lean-Aufwand entsteht.
- Ausgearbeitet als [`FORSCHUNGSAUFTRAG_P250_M3_M4.md`](FORSCHUNGSAUFTRAG_P250_M3_M4.md). Die Vorabmessung (T5) ist dort schon erledigt.
- **Nachtrag 30.11.:** rStation 252 (Fenstersatz) schließt alle Fälle mit M ∣ k und damit die Kernklassen O3/O4, bevor wir angefangen haben. Lehre zu P5: Eine offene Nische, die ein Paper selbst benennt, ist binnen Stunden besetzt. Offen bleiben die faktorlosen Klassen.

**c) Z6-Fensterüberdeckung (Issue #3) und ContextMass.**
- Hier sind Mechanismen bewiesen und abgesichert. Es fehlt aber T4: Die Zutaten sind bekannt (rStation 8, 24/31, 71/77, 74).
- Ein eigener Beitrag entsteht erst durch einen Ebenenwechsel, etwa Laufmasse und Restklassen mod d statt mod 2^m.
- Dafür müsste der Spurmechanismus aus 245 mit der Blockstart-Distinktheit verbunden werden. Das ist offen.
- Der Rahmen markiert das als *Idee*, nicht als Plan.

## 6. Arbeitsregeln, die daraus folgen

1. Jede neue Untersuchung beginnt mit einer Zeile: *Mechanismus / Ebene / Frage / Konkurrenz.*
2. Vor dem Beweis kommt die Messung. Numerik mit zertifizierten Intervallen entscheidet, ob T5 bestanden werden kann.
3. Bewiesenes und Vermutetes bleiben getrennt, in Dateien und im Text. Hypothesen erscheinen nur als sichtbare `def … : Prop`.
4. Grenzen werden als eigener Abschnitt geschrieben, nicht als Fußnote.
5. Ein Ergebnis, das T4 nicht besteht, wird als Formalisierung oder Werkzeug dokumentiert, nicht als neues Theorem.
6. Herkunft von Ideen festhalten, z. B. „Kommutator-Idee eingebracht am …, aus …“. Bei 245 ist sie nicht dokumentiert, und das erschwert die Wiederholung.

## 7. Grenzen dieses Rahmens

- Er stützt sich auf **einen** klaren Erfolgsfall (245) und zwei Teilerfolge.
  Er ist eine Heuristik, keine Garantie.
- Er bevorzugt bescheidene, sichere Ergebnisse. Ein echter Durchbruch bei StairQ
  bräuchte vermutlich einen Mechanismus, der in §3 noch nicht steht. Der Rahmen hilft,
  ihn zu erkennen, wenn er auftaucht, nicht ihn zu erfinden.
