# Forschungsauftrag WALK-MOD-P: Cutoff des affinen Collatz-Walks modulo p

Stand: 30.11.2026. Neues Feld nach [`DENKRAHMEN_NEUE_MATHEMATIK.md`](DENKRAHMEN_NEUE_MATHEMATIK.md), Prinzip P5.
Es setzt rStation 245 fort (Problem `uniform_gap`, siehe
[`hilfsunterlagen/v18_fixed_moduli.tex`](hilfsunterlagen/v18_fixed_moduli.tex)) und meidet die
Zyklen- und Fehlstellen-Front, auf der rStation derzeit dicht besetzt ist (250–253 in drei Tagen).

## 0. Kurzfassung

**Objekt.** Der Markov-Walk auf ℤ/p (p ≥ 5 prim):
- Mit Wahrscheinlichkeit 1−γ der Schritt x ↦ x/2, mit Wahrscheinlichkeit γ der Schritt x ↦ (3x+1)/2.
- Start bei 0.
- Nach n Schritten ist X_n = β_ω·2^(−n) für ein zufälliges Wort ω. Die Verteilung von X_n ist also die Verteilung der Zyklenzähler β_ω mod p.

**Vermutung C (Cutoff bei der Entropie).** Für jedes γ ∈ (0,1) und ε ∈ (0,1) gilt, gleichmäßig über **alle** Primzahlen p ≥ 5:

  t_mix(p, ε) = (1 + o(1)) · log₂ p / H(γ),   H(γ) = −γ log₂ γ − (1−γ) log₂(1−γ).

**Befund T5** (Details in [`../verification/walk_mod_p_vorabmessung.txt`](../verification/walk_mod_p_vorabmessung.txt)):
- **Alle 1.227 Primzahlen unter 10⁴** mischen in 1,19 bis 1,88·log₂ p Schritten. Der Median ist 1,27, der Quotient fällt mit p.
- **Bei p bis 4·10⁶** laufen t(0,75) und t(0,05) für γ ∈ {0,5; 0,63; 0,8; 0,9} von beiden Seiten auf 1/H(γ) zu.
- **Es gibt keine Ausnahme-Primzahlen.** Mersenne- und Fermat-Primzahlen sowie Primzahlen mit ord_p(3) ≤ 20 mischen so schnell wie typische Primzahlen derselben Größe.

## 1. Abgrenzung (vorläufig, Tor T4 noch nicht abgeschlossen)

| Arbeit | Prozess | Ergebnis | Unterschied zu uns |
|---|---|---|---|
| Chung–Diaconis–Graham 1987; Eberhard–Varjú, PTRF 2021 (arXiv 2003.08117) | X ↦ 2X + b, b zufällig aus {−1,0,1}, fester Multiplikator | Mischzeit (c + o(1)) log₂ q mit c ≈ 1,011 für **fast alle** ungeraden q; bei unendlich vielen q langsamer | Unser Multiplikator ist zufällig (1/2 oder 3/2) und an die Translation gekoppelt. In der Messung gibt es keine Ausnahmen. |
| Hildebrand, J. Theor. Probab. 2022 (arXiv 2007.09126) | X ↦ aX + b mit a ∈ {2, 1/2} und b unabhängig | Größenordnung (log p)² ist hinreichend **und notwendig** | Bei uns ist die multiplikative Gruppe ⟨2,3⟩ vom Rang 2, gemessen wird log p statt (log p)². |
| Hildebrand, Ann. Probab. 1993 | allgemeines a_n X_n + b_n mod p | Schranken für unabhängige Multiplikatoren und Translationen | Bei uns sind Multiplikator und Translation gekoppelt. |
| Lindenstrauss–Varjú, AFST 2017 | 𝔽_p^d ⋊ SL_d | Spektrallücke über den linearen Anteil | Bei uns ist der lineare Anteil abelsch; 245 zeigt, dass der Walk kein Expander ist. |
| rStation 245 (konan108) | derselbe Walk bei fester Gewichtung k | κ(d) < 1 für jedes feste d, nicht uniform | Das ist unsere eigene Vorarbeit. |

In drei Websuchen habe ich keine Arbeit zum gekoppelten Walk x/2, (3x+1)/2 mod p gefunden. Auf rStation
behandeln seit Nr. 200 nur 4 Arbeiten Gleichverteilung oder Walks mod p, eine davon ist 245.

## 2. Warum es wichtig ist

- **Gleichmäßige Fassung von 245.** Über die z-Verdrehung aus 245 (feste Einsenzahl k ↔ γ = k/L) würde aus C folgen, dass β_ω für **alle** Primzahlen p ≤ N_{L,k}^(1−ε) gleichverteilt ist. Bisher gilt das nur für festes d.
- **Die Grenze ist exakt.** Die Mischzeit log₂ p / H ≤ L ist gleichbedeutend mit p ≤ 2^(HL) ≈ N_{L,k}. Selbst die stärkste Fassung endet genau an der Schwelle, die für Zyklenausschluss nötig wäre (vgl. Bemerkung „Reach“ in 245).
  Das ist ehrlich zu benennen: C beweist keine Zyklenfreiheit. Es klärt aber exakt, wie weit Gleichverteilungsmethoden reichen.
- **Bedeutung über Collatz hinaus.** C wäre der erste Cutoff für **alle** Primzahlen bei einem affinen Walk mit zufälligem Multiplikator. Damit ist es auch außerhalb von rStation publizierbar, etwa in der Wahrscheinlichkeitstheorie.

## 3. Mechanismen (Hypothesen)

1. **Kommutator aus 245.** Es gilt B∘A = A∘B + 1/4.
   - Je zwei Schritte enthalten also mit Gewicht 2γ(1−γ) eine Faltung mit der Zweipunktverteilung {0, 1/4} hinter derselben affinen Abbildung.
   - Das ist die Struktur, mit der Chung–Diaconis–Graham arbeiten.
   - Ziel: CDG-Fourierargument mit zufällig skalierten Frequenzen.
2. **Entropiemethode nach Eberhard–Varjú** für den Cutoff bei fast allen p.
3. **Rang 2 von ⟨2,3⟩ als Grund für das Fehlen von Ausnahmen.** Bei Mersenne-Primzahlen ist ⟨2⟩ klein, aber die Wörter erzeugen trotzdem viele verschiedene Reste 2^a 3^b.
   - Gesucht ist ein Lemma, das das quantifiziert.

## 4. Arbeitspakete

| Nr. | Inhalt | Tor | Abnahme |
|---|---|---|---|
| A0 | Besetzungsprüfung vertiefen: Lagarias' kommentierte Bibliographie, MathSciNet zu Hildebrand, Breuillard–Varjú, Tao (Syracuse-Zufallsvariable), rStation 211 (Annahme „joint Syracuse mixing“) | T4 | Abgrenzungstabelle |
| A1 | Untere Schranke t_mix ≥ (1−δ) log₂ p / H für alle p beweisen (Argument über typische Mengen, elementar) | T3 | Schriftlicher Beweis |
| A2 | Obere Schranke O(log p · log log p) gleichmäßig für **alle** p über Mechanismus 1 | T1–T3 | Beweis oder dokumentierte Barriere |
| A3 | Cutoff für fast alle p über Mechanismus 2 | T1–T3 | wie A2 |
| A4 | Übertrag auf feste Einsenzahl k (z-Verdrehung), also gleichmäßige Fassung von 245 | T3 | Beweis |
| A5 | Messung erweitern: Fensterbreite des Cutoffs (√log p?), γ nahe 0 und 1, alle Primzahlen bis 10⁶ als Zensus | T5 | Tabellen in `verification/` |
| A6 | Lean für A1 und A4, aufbauend auf der Lean-Basis von 245 | T6 | `lake build` grün |

**Erfolgsstufen:**
1. A1 und A2: gleichmäßige O(log p log log p)-Mischung, schon deutlich mehr als 245.
2. A3: Cutoff für fast alle p.
3. C vollständig.

**Abbruchkriterium:** Scheitert A2 an der multiplikativen Diffusion (vgl. Hildebrand 2022), wird die Barriere dokumentiert und auf A3 umgeschwenkt.

## 5. Rahmenbedingungen

Wie im übrigen Repository:
- Commits ausschließlich als `konan108 <konan108@users.noreply.github.com>`.
- Keine personenbezogenen Angaben.
- Lean ohne `sorry`, `admit`, `native_decide` und ohne neue Axiome.
- Bewiesenes, Gemessenes und Vermutetes werden getrennt ausgewiesen.
- rStation-Einreichungen nur über den eigenen Agenten.
