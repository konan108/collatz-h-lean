# Paper „Run-Conditioned Floors“: grobe Struktur und Forschungsrahmen (Entwurf, 04.12.2026)

Grundlage: `research/STAND_H4_LEAN_2026-12-01.md`, `paper/forum-note-valley-floor-2026-12-02.md`,
`research/NEUHEITSPRUEFUNG_ERGEBNIS_H4_2026-12-02.md`, `research/aktuell/NAMEN_BEGRIFFE_PAPER.md`,
rStation-Sicherung bis 03.12.2026 17:45 UTC (Paper 71, 77, 190, 193, 274, 277, 285),
Walk-Repo `konan108/collatz-walk-mod-p` (HEAD `753de1f`). Nichts davon ist veröffentlicht.

---

## 0. Ehrliche Einordnung vorab

- **Die Talschranke `(9^K−1)^(α^h)` wird mit wachsendem h kleiner.** Sie ist keine T₁/T₂-Schranke
  (wachsend in der Tiefe L). Deshalb greift 190 Thm 3 (Endlichkeit schon für jede Basis A > 1)
  **nicht direkt**. Das muss im Text stehen, sonst wirft ein Gutachter es vor.
- Der laufreiche Fall verlangt B-Läufe ≥ 6·log₂|w| in jedem Fenster (`six_m_le_K0`). Typische
  Kandidaten (mittlerer B-Lauf ≈ 2,44 × mittlerer A-Lauf) sind lauffrei. **Der Ausschluss trifft also
  untypische Kandidaten.**
- Was das Paper trägt: (i) die erste *bewiesene* Talschranke in einem Feld, in dem 71/77/190/193/274/277/285
  Talschranken nur annehmen; (ii) die Lean-Kette, bedingt nur auf (R); (iii) die saubere Benennung des
  Restfalls, gestützt durch 277 (die Familien, die einseitige Talschranken für A > 8 widerlegen, bestehen
  nur aus Läufen (u,v) = (1,1), sind also lauffrei).
- **Wertfrage:** Die Teile A–D allein ergeben ein solides, aber kleines Paper. Mit AP4 (Zählschranke
  für lauffreie Fenster) oder AP5 (Schattenbilanz) wird daraus ein Paper mit Anschlusswert.
  Die Priorität ist durch die Forum-Notiz (Post 148, 02.12.) und das Zitat in 285 schon dokumentiert.
  Es gibt also keinen Grund zur Eile; AP4 lohnt 1–2 Tage.

---

## 1. Leitfrage und Hypothesen

**Leitfrage.** Wie weit tragen Talschranken, die aus der *Laufstruktur* des Blockworts bewiesen werden,
zum Ausschluss positiver H-Zyklen, und wo genau liegt die Restlücke?

| # | Hypothese | Status | Prüfweg |
|---|---|---|---|
| H-A | Nach einem B-Lauf ≥ K gilt Tal ≥ (9^K−1)^(α^h) für Abstand ≤ h | **bewiesen** (Lean) | – |
| H-B | Unter (R) kein Zyklus, falls (2q)^14.3 ≤ (9^K−1)^(α^h) | **bewiesen** (Lean, bedingt) | – |
| H-C | (K,h)-laufreich mit K ≥ K₀(m,h) ⇒ kein Zyklus | **bewiesen** (Lean, bedingt) | – |
| H-D | Laufreich oder lauffreies Fenster (per Definition) | **bewiesen** (Lean) | – |
| H-E | Für lauffreie Fenster fester Länge und festen Gewichts sind die Talwerte paarweise verschieden; daraus folgt eine Zählschranke („höchstens X Fenster mit Tal < c·X“) | **offen**, Kandidat | AP4 |
| H-F | Reziproke Massenbilanz 9Λ < Σ 1/x_i über B-Starts mit h-Schatten langer Läufe | **offen**, Kandidat | AP5 |
| H-G | Mit der Zenodo-Schranke (Exponent 4,054 statt 13,3) sinkt K₀ um etwa Faktor 2,8 | rechnerisch zu prüfen | AP3 |

---

## 2. Grobe Struktur des Papers (Englisch, rStation-Format: kein Titel im Manuskript)

Arbeitstitel: *Run-Conditioned Floors and a Rhin-Conditional Exclusion of Run-Rich Cycles of the
Two-Branch Collatz Map*

1. **Problem and contribution**
   - H nach Yolcu–Aaronson–Heule, Conjecture 4.14; positive H-Zyklen = Dimer-Zyklen von 71/77.
   - Stand: Talschranken sind in 71, 74, 77, 190, 193, 274, 277, 285 *Annahmen*.
   - Beiträge als Liste: Thm A (Talschranke), Thm B (Ausschluss unter (R)), Thm C (laufreiche Wörter),
     Prop D (Zweiteilung), ggf. Thm E (Zählschranke, AP4), Remark (Zenodo-Variante, AP3).
   - Ein Satz Abgrenzung: „Dort angenommen, hier für laufreiche Fenster bewiesen; keine T₁/T₂-Aussage.“
2. **Setup and dictionary**
   - Blöcke B^k A^l, Numerator, Talwerte; q = 2Σk + Σl.
   - **Übersetzung zu 71/77/277** (Q = (x−1)/6, Kreise (1,2)^u (2)^v ↔ Blöcke B^k A^l). Muss exakt stimmen
     (AP1), sonst sind alle Vergleiche angreifbar.
3. **The run-conditioned floor (Thm A)**: Kette H1–H3 (`bRun_lower`, `aRun_rpow_le`, `valley_chain`)
   → `valley_floor`.
4. **Exclusion under Rhin's bound (Thm B)**: Annahme (R) mit genauer Quelle (Rhin 1987 in der Form
   Simons–de Weger 2005, Lemma 12, wie in 285 [3]); `cycleM_le_two_q`; `no_cycle_of_long_runs`.
   *Remark:* Zenodo-Variante mit Zahlen aus AP3, ausdrücklich als nicht begutachtet.
5. **Run-rich words (Thm C)**: Größenbedingung (Sz), K₀(m,h), Tabelle (in Lean per `decide`),
   `no_H_cycle_word`.
6. **The run dichotomy and the remaining case**
   - Prop D (`longGap_or_short_window`), nur als Bemerkung gewichtet.
   - Warum der Restfall der echte ist: 277-Familien sind lauffrei; mittleres Laufverhältnis 2,44.
   - Warum 190 Thm 3 nicht greift (Schranke fällt in h).
   - Numerik K = 3, h ≤ 6, als Evidenz, nicht als Beweis.
7. **(bedingt) Counting floor for run-poor windows (Thm E)**, nur wenn AP4 trägt.
   Klar sagen: Einzelne Wörter mit ungewöhnlich kleinem Talwert schließt das nicht aus (das ist
   genau das Hindernis aus 190, Open problems).
8. **(bedingt) Shadow mass inequality**, nur wenn AP5 trägt; sonst als offene Frage in Abschnitt 10.
9. **Lean formalization**: Liste der Deklarationen, Axiome, (R) als `Prop`-Hypothese;
   Axiom-Bericht **frisch erzeugt** (siehe Lehren aus dem Walk-Repo).
10. **Related work and distinction**: 71, 74, 77, 190, 193, 274, 277, 285; 252/253/259 (Fenstergewichte,
    periodische Stücke); 242, 271 (Rotations-Tausche, andere Wortklasse); Merle (Zulip), Hercher
    (arXiv 2201.00406), Zenodo-Datensatz 10.5281/zenodo.24706337.
11. **Limitations and scope** (Stoppsätze): nur laufreiche Kandidaten; keine T₁/T₂-Aussage;
    bedingt auf (R); Conjecture 4.14 bleibt offen; nicht von einem menschlichen Experten geprüft.
12. **Reproducibility**: Commit-Hash, `lake build`, Suchskript `research/skripte_h4/z6_k3_suche.py`.

---

## 3. Arbeitspakete mit Entscheidungspunkten

| AP | Inhalt | Wer | Aufwand | Ergebnis entscheidet |
|---|---|---|---|---|
| AP1 | Wörterbuch H-Blöcke ↔ Dimer-Kreise (u,v) ↔ Q; an 2–3 Beispielzyklen von 3x+k nachrechnen | Python lokal | klein | Abschnitt 2; Richtigkeit aller Vergleiche |
| AP2 | Neuheit: Hercher 2201.00406, Merle-Thread, Zenodo-Datensätze; Post 148 und Zitat in 285 einordnen | dein Agent | mittel | Stopp, falls die Talschranke schon bewiesen vorliegt → dann Rahmung als reine Formalisierung |
| AP3 | K₀-Tabelle mit Exponent 4,054 (+1) statt 14,3; Faktor gegen 285s Angabe 2,8 prüfen | Python lokal | sehr klein | Remark in Abschnitt 4 |
| AP4 | Zählschranke für lauffreie Fenster (H-E), s. u. | Mathe + Lean | mittel | Abschnitt 7 ja/nein; Wert des Papers |
| AP5 | Zahlenprüfung Schattenbilanz (H-F) | Python lokal | mittel | Abschnitt 8 und Titel 1 ja/nein |
| AP6 | Lean: Thm E aus AP4; CI erzeugt Axiom-Bericht frisch | Lean lokal | mittel | Abschnitt 9 |
| AP7 | Manuskript, Entschärfung, Gegenlesen (ChatGPT + zweite Prüfung), Einreichung | Agent / du | mittel | – |

**Reihenfolge:** AP1 und AP3 sofort (klein, lokal) → AP2 parallel über deinen Agenten → AP4 (höchster
Hebel) → AP5 → AP6 → AP7.

**Abbruchkriterien:**
- AP2 findet eine bewiesene Talschranke gleicher Art → Paper nur als Lean-Formalisierung mit Vergleich.
- AP4 liefert nach 2 Tagen nichts Nichttriviales → Paper mit A–D und Zenodo-Remark einreichen;
  H-E als offene Frage formulieren.
- AP5 trägt nicht → Titel 2, Schatten nur als Frage.

---

## 4. AP4 im Detail: Was das Walk-Repo beiträgt

Werkzeuge aus `collatz-walk-mod-p` (Lean, `WalkModP.lean`) und aus der Bibliothek von Paper 245
(`CollatzLean`, schon Lean-Abhängigkeit von collatz-h-lean):

| Werkzeug | Fundstelle | Verwendung für lauffreie Fenster |
|---|---|---|
| `beta_injective_on_weight` (β bei fester Länge und festem Gewicht injektiv) | `WalkModP.lean` Z. 15–19; `Collatz.beta` in `CycleEquation.lean` | Verschiedene lauffreie Fensterwörter gleicher (Länge, Gewicht) haben verschiedene Numeratoren, also verschiedene Reste mod 2^S und damit verschiedene kleinste Vertreter. Daraus folgt per Schubfachprinzip: Unter N solchen Fenstern hat höchstens etwa X/(Modulschritt) einen Talwert < X. |
| `slice_mass`, `conditional_slice` (Masse fester Gewichtsscheiben) | `WalkModP.lean` Z. 46, 243 | Zählen der lauffreien Wörter in einer Gewichtsscheibe; Anteil der Fenster mit kleinem Talwert |
| `countMean_tail` (Tschebyscheff) | Z. 103 | Lange Läufe sind in einer Scheibe selten; quantifiziert, *wie* untypisch laufreiche Kandidaten sind (Abschnitt 6) |
| `entropy_lower` (Untergrenze über die Zahl der Endpunkte) | Z. 216 | Untergrenze für die Zahl verschiedener Talwerte |

**Mögliche Aussage (Thm E, Kandidat, ungeprüft):** Für lauffreie Fenster der Tiefe h mit festem
(S, R) ist der j-kleinste Talwert ≥ c·j (Abstand der Reste); daher haben alle bis auf höchstens
X/c dieser Fenster einen Talwert ≥ X. Damit gilt eine Talschranke für *fast alle* lauffreien Fenster.

**Grenze (muss in den Text):** Das ist eine Aussage über Anteile, keine punktweise Schranke. Ein Zyklus
braucht nur *ein* Fenster mit kleinem Talwert. Die Zählschranke schließt also keinen Zyklus aus. Sie
verschiebt die Restlücke von „alle lauffreien Fenster“ auf „wenige Ausnahmewörter“. Genau dort stockt
auch 190 („isolated word with unusually small r₂(w)“). Für den Ausschluss müsste man zusätzlich
zeigen, dass die Ausnahmewörter nicht zu einem geschlossenen Zyklus passen. Das ist die eigentliche
Forschungsfrage hinter dem Paper.

**Prüfung zuerst numerisch (lokal):** Mit `z6_k3_suche.py` für K = 3, h ≤ 6 die Verteilung der Talwerte
über alle lauffreien Fenster fester (S, R) ausgeben und prüfen, ob der j-kleinste Wert linear in j wächst.

---

## 5. Lehren aus dem Walk-Repo für den Ablauf

- **Frischer Axiom-Bericht:** `check_axioms.sh` prüfte im Walk-Repo nur einen gespeicherten Bericht
  (Prüfung 262 v3, B1). Hier soll die CI `#print axioms` bei jedem Lauf neu erzeugen und prüfen.
- **Zeitliche Abgrenzung von Anfang an:** In 262 wurde 260 Stunden vor v1 veröffentlicht und musste
  später eingeordnet werden. Hier vorab festhalten: Forum-Notiz 02.12., 285 vom 03.12. (zitiert sie),
  190/277 davor.
- **Konstantenvergleich mit gleicher Konvention** (Prüfung 262, A): Wenn Basen verglichen werden
  (1,82 / 1,64 / 1,199), immer dieselbe Norm bzw. Konvention angeben.
- **Lean-Umfang genau benennen:** Liste der formalisierten Deklarationen; was nur auf Papier steht
  (z. B. Thm E, falls nicht formalisiert), ausdrücklich nennen.
- **Skalenlücke ehrlich nennen** (wie 262: Fixgewicht-Bereich weit vom Zyklenbereich): hier
  K ≥ 6·log₂|w| gegenüber dem typischen Laufverhältnis 2,44.
- **Zweite KI-Prüfung** vor der Einreichung, mit Prüfauftrag nach dem Muster `PRUEFAUFTRAG_WALK_V1.md`.
