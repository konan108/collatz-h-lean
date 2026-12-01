# Prüfauftrag: Neuheit des H4-Ergebnisses (02.12.2026)

Basisstand: main (siehe `git log -1`). Lies zuerst `research/aktuell/STAND_H4_LEAN_2026-12-01.md` und
`research/aktuell/Z6_WIEDERHOLUNGSARME_TALWERTE_2026-12-01.md`. Zweck: klären, ob die folgenden Aussagen
in der Literatur oder auf rStation schon stehen, damit das Paper richtig gerahmt wird. Es geht
um ein Urteil mit Belegen, nicht um eine Bewertung der Qualität.

## Zu prüfende Aussagen
- **A. Talschranke nach langem B-Lauf.** Nach einem B-Lauf der Länge ≥ K ist der Talwert bei
  Abstand d ≤ h mindestens (9^K − 1)^(α^h), mit α = log₄ 3 (`valley_floor`, `valley_floor0`).
- **B. Zyklusausschluss über polynomiale Logarithmenschranke.** Kombination von A mit Rhin 1987
  (untere Schranke für |p·log 2 − q·log 3|, Exponent 13,3) zu `(2q)^14.3 ≤ (9^K − 1)^(α^h)` als
  hinreichender Bedingung für Zyklusausschluss (`no_cycle_of_long_runs`).
- **C. Lauflängen-Abdeckung.** Nur Kandidaten, in denen jedes Fenster aus h+1 Blöcken einen
  B-Lauf ≥ K0 m h ≥ 6·log₂ |w| enthält, werden ausgeschlossen (`LongGap`, `BigEnough`, `six_m_le_K0`).
- **D. Dichotomie** `LongGap` oder Fenster aus lauter kurzen B-Läufen, mit der Folgerung, dass der
  typische Kandidat (mittlerer B-Lauf ≈ 2,44 je A-Lauf) im beschränkten Fall liegt.
- **E. Lean-Formalisierung.** Eine in Lean 4 / Mathlib formalisierte Kette dieser Art für
  Collatz-/H-Zyklen, ohne `sorry`, bedingt nur auf `RhinBound1987`.

## Wo suchen
- Zyklen im Collatz-Problem: Böhm–Sontacchi, Steiner, Crandall, Eliahou, Simons–de Weger,
  Hercher, Belaga–Mignotte, Laurent–Mignotte–Nesterenko, Rhin, Baker-Schranken.
- Abbildung H: Yolcu–Aaronson–Heule (arXiv 2105.14697), Armstrong, rStation 218, 242, 245, 247.
- Lean/Formalisierung: Mathlib-Archiv, Zulip, GitHub-Suche nach „Collatz Lean“.
- Begriffe: Zyklus-Ausschluss mit Lauflängen, „long runs“, „valley“, „height propagation“,
  Linearformen in Logarithmen, Kontraktion/Expansion mit Folgen von 9/8 und 3/4.

## Regeln
- Jede Angabe mit Fundstelle (Link oder arXiv-Nummer, Satz-/Abschnittsnummer). Keine Fundstelle
  erfinden, bei Unsicherheit „nicht verifiziert“ schreiben.
- Nichts aus fremden Texten abschreiben, nur sinngemäß zusammenfassen.
- Bei der Recherche keine Hinweise auf Identität oder Repo-Inhalt nach außen geben (Pseudonym).

## Ausgabe: `research/aktuell/NEUHEITSPRUEFUNG_ERGEBNIS_H4_2026-12-02.md`
Eine Tabelle mit den Spalten Aussage (A–E), Urteil (bekannt / teilweise bekannt / neu / unklar),
nächste Fundstelle, ein Satz Begründung. Danach höchstens 10 Zeilen: Was ist der neue Kern, und
wie sollte das Paper deshalb gerahmt werden?
