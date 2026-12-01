# Ergebnis: Höhenfortpflanzung und Ausschluss langer-Lauf-Wörter (H1–H4) – eigene Prüfung

Stand 01.12.2026, main ab 881bda5. Status: **von Hand und numerisch geprüft, nicht in Lean.**
Quellen: research/archiv/FREIES_DENKEN_Z6_CHATGPT_2026-12-01.md (Behauptungen), research/archiv/BESETZUNG_HOEHENFORTPFLANZUNG_2026-12-01.md (Besetzung).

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
- Numerisch (research/skripte/h4/h4check.py, exakte Brüche, deterministische legale H-Bahnen):
  H1 an 725 Läufen, H2 an 725 Paaren, Produktidentität an 678 Bahnen, H3 an 38 Talwerten: 0 Verletzungen.
  Kleine Stichprobe bei H3.
- Familie (research/skripte/h4/h4family.py): Für t = 2..40, 60, 80, 100, 150, 200 (r = 3t Läufe) gibt es
  explizite Parameter (a, b) mit Lambda in (1/t, 2/t), bei denen der ganzzahlige Test greift.

## Einordnung
- Bausteine bekannt (190 v1, 71 v2, 74 v2, 77 v2). Kombination „lokal bewiesene Talböden aus langem Lauf
  statt Hypothese T_1/T_2“ in den 266 Papers nicht gefunden.
- Bei großem Lambda ist der Ausschluss schwach (bekannte Schranke z > 2^71 leistet dort dasselbe).
  Der Gewinn liegt im polynomial kleinen Lambda.

## Stärkere Fassung (eigene Beobachtung, noch nicht geprüft)
Die Parameterwahl Lambda in (1/t, 2/t) ist unnötig, wenn man die bekannte Untergrenze
Lambda >= p^(-13.3) (Rhin 1987, im Original geprüft, siehe unten) einsetzt. In Lean wäre das eine sichtbare
Hypothese `def RhinBound : Prop`. Dann braucht man L >= 8.84 + 14.3 log2 q und damit
K >= ((L/(3/4)^h) + 1)/3. Für h = 2 (unbedingte Fassung, siehe Quellenprüfung): q = 10^3 -> K = 93; 10^6 -> 178; 10^9 -> 262; 10^12 -> 347.
Ausgeschlossen wären dann alle Wörter, bei denen jedes Tal höchstens h Laufabstände hinter einem Lauf
der Länge >= C_h log q liegt. Zu prüfen bleibt die Besetzung durch Paper 71/74/77/190 (Agent-Auftrag läuft).

## Quellenprüfung Rhin und Simons–de Weger (Originale gelesen, 01.12.2026)
- Rhin, G.: Approximants de Padé et mesures effectives d'irrationalité, in: Séminaire de Théorie des
  Nombres, Paris 1985–86, Progress in Math. 71, S. 155–164. **Proposition, S. 160, Formel (7):** Für ganze
  u0, u1, u2 mit H = max(|u1|, |u2|) >= 2 gilt |u0 + u1 log 2 + u2 log 3| >= H^(-13,3).
  Formel (8): für H >= H0 (H0 „effectivement calculable“, Wert nicht angegeben) sogar >= H^(-7,616).
  Zum Beweis von (7) dienen exakte simultane Approximationen für q <= 7,32·10^12 (Dubois, Toffin, Macsyma).
- Simons, de Weger: Acta Arith. 117 (2005), 51–70, **Lemma 12:** Lambda = (K+L) log 2 - K log 3
  > exp(-13,3 (0,46057 + log K)). Beweis über Rhin, S. 160, mit u0 = 0, H = u1 = K+L, u2 = -K.
  Dabei ist 0,46057 = log delta mit delta = log 3 / log 2, und H = K+L ist etwa delta·K.
- Übersetzung auf unsere Notation: K = q (Zahl der Faktoren 3), K+L = p (Gesamtzahl der Halbierungen),
  Lambda = p ln 2 - q ln 3 (natürlicher Logarithmus).
- **Korrektur nach Agentenprüfung (61a302a):** Die Form mit 0,46057 gilt nur unter der Verhältnisbedingung
  K+L < 1,000001·delta·K (Lemma 8, dort über x_min > X_0 gesichert). **Unbedingt** ist Rhins (7):
  Lambda >= p^(-13,3). Bei H-Zyklen gilt p <= 2q, also Lambda >= (2q)^(-13,3). Damit braucht man
  L >= log2(r) + 13,3 (1 + log2 q) <= 13,3 + 14,3 log2 q (r <= q). Innerhalb des Beweises ist die schärfere
  delta-Form trotzdem erlaubt: Aus Lambda < r·2^(-L) folgt p/q - delta < 2^(-L)/ln 2, also die Verhältnisbedingung
  für L >= ca. 21.
- Nötige Mindestlänge K des langen Laufs (unbedingte Fassung, K >= ((L/(3/4)^h)+1)/3):
  q = 10^3: K(h=1..4) = 70, 93, 124, 165
  q = 10^6: K(h=1..4) = 133, 178, 237, 315
  q = 10^9: K(h=1..4) = 197, 262, 349, 465
  q = 10^12: K(h=1..4) = 260, 347, 462, 615
- Die Schranke (8) mit dem Exponenten 7,616 würde K etwa um den Faktor 8,6/14,3 senken, wäre aber nur
  nutzbar, wenn H0 explizit bekannt ist. Wert nicht in der Quelle: nicht verwenden.
- Die Originale liegen nicht im Repo (Urheberrecht), nur diese Notiz mit Seitenangaben.

## Offen
- Lean-Formalisierung von H2, H3 und der Ausschlussungleichung.
- Prüfung der Rhin-Konstanten im Original.
- Ergänzung durch den Fall beschränkter Läufe (research/aktuell/Z6_WIEDERHOLUNGSARME_TALWERTE_2026-12-01.md).
