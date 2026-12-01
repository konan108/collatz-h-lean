# Ergebnis: Höhenfortpflanzung und Ausschluss langer-Lauf-Wörter (H1–H4) – eigene Prüfung

Stand 01.12.2026, main ab 881bda5. Status: **von Hand und numerisch geprüft, nicht in Lean.**
Quellen: research/FREIES_DENKEN_Z6_CHATGPT_2026-12-01.md (Behauptungen), research/BESETZUNG_HOEHENFORTPFLANZUNG_2026-12-01.md (Besetzung).

## Behauptungen (Konvention A: x -> 3x/4 bei 4 | x; B: x -> (9x+1)/8 bei 8 | 9x+1)
- H1: B-Lauf der Länge k: y+1 = (9/8)^k (x+1), 8^k | x+1, y >= 9^k - 1.
- H2: Nach einem A-Lauf der Länge l gilt für y = 4^l m: x' = 3^l m >= y^alpha, alpha = log_4 3.
- H3: Nach einem B-Lauf der Länge >= K gilt am d-ten folgenden Tal x >= (9^K - 1)^(alpha^d).
- H4: Produktformel exp(Lambda) = prod (1+1/x_i)/(1+1/y_i); liegt vor jedem kurzen B-Lauf höchstens h
  Laufabstände zurück ein Lauf der Länge >= K, L = floor((3K-1)(3/4)^h), und gilt r*2^p <= (2^p-3^q)*2^L,
  dann gibt es keinen Zyklus.

## Prüfung
- Von Hand: Alle Schritte nachgerechnet. Einziger Zusatz: x_i >= 2^L gilt für das Tal vor dem langen Lauf
  (8^K-1 >= 2^(3K-1)) und für die Folgetäler über H2 mit y_j >= x_j und alpha > 3/4.
- Numerisch (research/skripte_h4/h4check.py, exakte Brüche, deterministische legale H-Bahnen):
  H1 an 725 Läufen, H2 an 725 Paaren, Produktidentität an 678 Bahnen, H3 an 38 Talwerten: 0 Verletzungen.
  Kleine Stichprobe bei H3.
- Familie (research/skripte_h4/h4family.py): Für t = 2..40, 60, 80, 100, 150, 200 (r = 3t Läufe) gibt es
  explizite Parameter (a, b) mit Lambda in (1/t, 2/t), bei denen der ganzzahlige Test greift.

## Einordnung
- Bausteine bekannt (190 v1, 71 v2, 74 v2, 77 v2). Kombination „lokal bewiesene Talböden aus langem Lauf
  statt Hypothese T_1/T_2“ in den 266 Papers nicht gefunden.
- Bei großem Lambda ist der Ausschluss schwach (bekannte Schranke z > 2^71 leistet dort dasselbe).
  Der Gewinn liegt im polynomial kleinen Lambda.

## Stärkere Fassung (eigene Beobachtung, noch nicht geprüft)
Die Parameterwahl Lambda in (1/t, 2/t) ist unnötig, wenn man die bekannte Untergrenze
Lambda >= exp(-13.3 (0.46057 + ln q)) (Rhin, nach Simons–de Weger; zitiert in 71 v2, 74 v2) als sichtbare
Hypothese `def RhinBound : Prop` einsetzt. Dann braucht man L >= 8.84 + 14.3 log2 q und damit
K >= ((L/(3/4)^h) + 1)/3. Für h = 2: q = 10^3 -> K = 91; 10^6 -> 175; 10^9 -> 259; 10^12 -> 344.
Ausgeschlossen wären dann alle Wörter, bei denen jedes Tal höchstens h Laufabstände hinter einem Lauf
der Länge >= C_h log q liegt. Zu prüfen: Rhin-Form und Konstanten im Original (nur über Zitate bekannt),
Zusammenspiel mit r <= q, Besetzung durch Paper 71/74/77/190.

## Offen
- Lean-Formalisierung von H2, H3 und der Ausschlussungleichung.
- Prüfung der Rhin-Konstanten im Original.
- Ergänzung durch den Fall beschränkter Läufe (research/Z6_WIEDERHOLUNGSARME_TALWERTE_2026-12-01.md).
