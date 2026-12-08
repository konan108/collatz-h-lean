# Neuheitsprüfung: „Positive cycles of the Yolcu–Aaronson–Heule map H have more than 1100 ascending blocks“

Stand: 2026-12-08. Geprüfter Entwurf: `paper/paper_kblock.md` (Branch `kblock`).
Geprüft: Paper 77 (v2, vollständig gelesen), Paper 71 (v2, Lemma 2, Lemma 3, Theorem 1–2, Corollary 4, Abschnitt 3), Paper 186 (v2, Abstract, Theorem 1, Corollary 2), Paper 62 (v1, nur Kopfbereich und Trefferstellen), Scan neuerer Arbeiten zu H-Zyklen, Dimer-Zyklen, m-Zyklen und Conjecture 4.14 (Stand nach 01.11.2026), Log und Zertifikat auf dem Branch.

**Nicht erledigt:** Die externe Literaturprüfung (Simons–de Weger 2005, Hercher 2023, arXiv:2205.10582) wurde in dieser Sitzung nicht durchgeführt. Die entsprechende Zeile unten ist als „nicht geprüft“ markiert.

## 1. Tabelle

| Beitrag | bekannt (ja / teilweise / nein) | Fundstelle | Unterschied |
|---|---|---|---|
| L2: Schrittungleichung x_{i+1}+1 ≤ (x_i+1)^{1+λ}, mit μ = log_8 9 = 1+λ | **ja** | Paper 77, Input 1 (μ = log_8 9, aus [1, Beweis von Lemma 3]); Paper 71 v2, Lemma 3 (Ursprung der Schrittungleichung h' ≤ μh) | Identisch in Aussage und Herleitung (8^{l_i} | x_i+1, (9/8)^l = (8^l)^λ). Nicht als neu ausgeben. |
| L1: Produktungleichung Δ(m+1) < k·2^p, äquivalent 1−e^{−δ} < k/(m+1) | **ja** | Paper 77, Theorem B (Abschnitt 3, Gl. 3.1): 0 < S ln2 − R ln3 < 6M/(x_min−1) | Gleiche Größenordnung, aber in Paper 77 als Kreisprodukt mit zweiseitiger Höhenschranke. Unsere Form ist die Blockform (k Blöcke statt M Kreise). Die Äquivalenz ist eine Umformung, keine neue Abschätzung. |
| Theorem 1 (Längenschranke über S_k = ((1+λ)^k−1)/λ) | **teilweise** | Paper 77, Theorem A und Input 2 (zweiseitige Höhenschranke W_M < Kβ^M, β ≈ 1.04555) | Paper 77 nutzt zusätzlich den zyklischen Abschluss und erhält dadurch eine stärkere Schranke (983 Kreise bei Untergrenze 2^90). Unsere einseitige S_k-Schranke liefert 919 bei X0 = 92. Der Entwurf ist in dieser Form schwächer. |
| Vorwärts-Minimumsuche bis 2^126 (hverify.c), Abschnittsschnitt 2N(v) ≤ 2^k·Δ | **teilweise** | Paper 77, Proposition 1 (Rückwärts-Residuensuche bis 2^90, cyc12d.c, 209·10^9 Knoten); Paper 77, Corollary D (Untergrenze 1.02·10^15 für Minima) | Andere Methode (Vorwärtssuche je dyadischer Stufe) und größere Reichweite (2^126 statt 2^90). Die Ergebnisse sind nicht vergleichbar, weil die Ausgangsmengen verschieden sind. |
| Zertifikat K = 1311 unter V(2^126) und Rhin (kblock_cert.py, 600 Dezimalstellen) | **nein** (im Korpus nicht gefunden) | Theorem 2 unseres Entwurfs; Paper 77 Input 4 und Input 5 (Rhin-Form und Untergrenzen) als Vergleich | Die Zertifikatsform mit unteren Bestapproximationen von log_3 2 ist in 77 nicht in dieser Form geführt. Die verwendeten Eingaben (Rhin, obere Brüche) sind dort aber vorhanden. |
| Blockform als Lean-formalisierbare Aussage (Collatz.BlockBound) | **nein** (im Korpus nicht gefunden) | Keine Fundstelle | Eigener Beitrag; Formalisierung ist nicht geprüft. |
| Schranke 2^129 für alle Zyklen, die 7 mod 8 vermeiden | **nicht vergleichbar** | Paper 186 v2, Theorem 1, Corollary 2 | Betrifft die Familie der nichtkonvergenten Collatz-Bahnen bzw. Zyklen, die 7 mod 8 vermeiden. Ob positive H-Zyklen darunter fallen, ist nicht geprüft. Wenn ja, wäre 2^129 eine stärkere Untergrenze als 2^126 und müsste im Entwurf erwähnt werden. |
| Schranke für Collatz-Zyklen mit kleiner Länge m (Simons–de Weger m ≤ 68; Hercher m ≤ 91) | **nicht geprüft** | Extern, nicht abgerufen | Diese Schranken gelten für Collatz-Zyklen mit m Aufstiegen. Ein Vergleich mit k Blöcken braucht die Umrechnung und ist offen. |
| Conjecture 4.14 / Dimer-Zyklen, Raise der Grenzen 409 bzw. 983 seit 01.11.2026 | **nein** (kein neuerer Beitrag gefunden) | Paper 71 v2, Corollary 4 (M ≤ 235; M ≤ 351 unter Collatz bis 2^71); Paper 77 v2, Corollary D (M ≤ 409; M ≤ 983 mit Untergrenze 2^90) | Im abgerufenen Korpus (Titel und Volltexte der Liste) fand sich nach dem 01.11.2026 keine Arbeit, die 409 oder 983 erhöht. Eine lückenlose Suche über alle Papers nach diesem Datum ist damit nicht belegt. |

## 2. Prüfung von Log und Zertifikat

**Log `verification/kblock/hverify_log_111_126.txt`:** vollständig.
- 16 Stufenzeilen (k = 111 … 126), jede mit offen = 0.
- Schlusszeile `# Kandidaten gesamt 14148225845, offen 0`.
- Summe der Einzelkandidaten stimmt mit der Schlusszeile überein.

**Zertifikat `verification/kblock/kblock_cert_2hoch126.txt`:** vollständig.
- Ok-Zeilen bis k = 1300.
- Kritisches Paar bei k = 1312: p = 67700143040991081441819097014976560, log2(m-Grenze) = 127.416.
- Endzeile: `ERGEBNIS: unter V(2^126) und Rhin keine positiven H-Zyklen mit k <= 1311 Bloecken.`
- Der Endwert 1311 entspricht der Angabe im Entwurf.

**Eigene Reproduktion `verification/kblock/repro_agent_bis_2hoch110.txt`:** Stufen 1 … 110 mit `hverify` aus `research/kblock/hverify.c` (identisch zum Branch). Schlusszeile `# Kandidaten gesamt 482422567, offen 0`. Die Stufe 92 wurde unabhängig neu gerechnet: 2 349 019 Kandidaten, offen 0 (der frühere Vergleichswert 11 520 322 in meinen Notizen war falsch und wird hier korrigiert).

## 3. Empfehlung zur Einordnung

Die Ungleichungen L1 und L2 sind in Paper 77 bereits enthalten (Input 1, Theorem B). Der Entwurf sollte sie deshalb als Übernahme und Vereinfachung ausweisen, nicht als eigenes Ergebnis. Eigenständig sind nach dem Korpus die Blockform in Lean, die Vorwärtssuche bis 2^126 und das Zertifikat K = 1311. Die Einleitung muss Paper 77 ausdrücklich nennen, die Schranken 409 und 983 korrekt zitieren (siehe Abschnitt 4), und die Schranke 2^129 aus Paper 186 erwähnen, sobald geklärt ist, ob sie für H-Zyklen gilt. Der Titel „more than 1100“ ist durch das Zertifikat bis 1311 gedeckt; „1300“ wäre bis 1311 ebenfalls richtig, sollte aber nur gewählt werden, wenn die Abstract-Angaben angepasst werden.

## 4. Korrekturen am Entwurf (zu prüfen)

1. **2^{50.3} für 409** ist falsch. Paper 77 nutzt die Untergrenze 1.02·10^15 ≈ 2^{49.86}.
2. **„983 blocks“** in Abschnitt 6: In Paper 77 bezeichnet 983 Dimer-Kreise (circuits), nicht Blöcke. Die Formulierung muss das trennen.
3. **Verifikation „bis 2^126 via n↦8n+1“** muss gegen Paper 186 abgeglichen werden. Paper 186 steht für einen Schwellwert 2^129 (andere Familie). Die Zuordnung n↦8n+1 ist im Korpus nicht belegt.
4. **Titel:** „1100“ (Entwurf) gegenüber „1300“ (Auftrag). Die Zertifikatszeile nennt 1311; die Wahl bitte bestätigen.
5. **Abschnitt 4 Tabelle:** Die Zeile für 126 steht noch auf „pending“ und ist durch das Log überholt.

## 5. Offene Punkte

- Externe Prüfung von Simons–de Weger 2005, Hercher 2023 und arXiv:2205.10582 (nicht erledigt).
- Ob positive H-Zyklen in die Familie aus Paper 186 fallen (Abgleich der Definitionen).
- Vollständige Lektüre von Paper 62 und Paper 319 (nur Trefferstellen gesichtet).
