# Besetzungsprüfung: wiederholungsarme zweiseitige Fenster und kleinste Talwerte bei H-Zyklen

Stand: 2026-12-01. Geprüfte Notiz: `research/aktuell/Z6_WIEDERHOLUNGSARME_TALWERTE_2026-12-01.md` (main, Commit 299f4ad), Aussagen W1 bis W5.

## Wie gesucht wurde

- rStation, Problem `collatz`: alle 266 Papers in der jeweils aktuellen Version im Volltext geladen und per Regex durchsucht nach: two-sided trough, trough centre, least centre, Q_min, Hypothesen T_1/T_2, 13.3, 14.3, Rhin, de Bruijn, low repetition / squarefree / longest repeat, bounded run lengths, Rückwärts-Vorgänger ((8x−1)/9, 4x/3, Φ^{-1}), Kontraktionskonstanten 243/256 bzw. 0.9493. Zusätzlich alle Abstracts mit „window“, „valley“ oder „floor“ gelistet (113 Papers; nur Abstract-Ebene, nicht einzeln gelesen).
- Im Volltext gezielt gelesen (einschlägige Abschnitte): 71 v2 (Definition, Lemma 1–3, Theoreme 1–2, Abschnitt 3), 74 v2 (Abschnitte 3 und 6), 77 v2 (Theorem B), 190 v1 (Theorem 3, offene Probleme), 193 v1 (Abschnitte 1.2, 5, 6, Tabelle 3).
- Externe Literatur (Rhin, Simons–de Weger, Lagarias, Baker-artige Schranken) **nicht im Original gelesen**, nur über die Zitate in 71 v2, 74 v2, 77 v2 und 218 v3.

Koordinaten: Die Papers arbeiten mit der Syracuse-Abbildung. Unter z = 6x + 1 ist der H-Zustand x die Koordinate Q („stretch start“) aus 71 v2, 77 v2, 190 v1, 193 v1. Ein Laufpaar B^k A^l ist dort ein Zirkel (u, v) = (k, l), Φ die Zirkel-Abbildung.

## Auftrag 1: zweiseitiges Fenster, Restklasse, kleinster legaler Wert (W1) — gefunden

- **71 v2, Definition vor Lemma 2:** „two-sided trough centre of depth L“ (alle Φ^j(Q), 0 < |j| ≤ L, sind stretch starts und größer als Q, paarweise verschieden) und „forward trough of depth L“. **Lemma 2:** Das Zyklusminimum ist ein zweiseitiges Zentrum der Tiefe ⌊(M−1)/2⌋ und ein Vorwärts-Trog der Tiefe M−1.
- **71 v2, Lemma 1:** Φ ist auf stretch starts injektiv, mit Rückwärtsformel v = v_3(Q′), b = Q′/3^v, 2u = v_3(4^v b + 1), Q = 8^u(4^v b + 1)/9^u − 1. Das ist die eindeutige Rückwärtslesung des Vergangenheitsteils aus W1 (in Zirkel- statt Schrittform).
- **193 v1, Abschnitte 2 und 5:** Zu einem Fensterpaar (w_−, w_+) liegt jedes Zentrum in einer Restklasse Q ≡ r(w_−, w_+) mod 24·2^{S_+}·3^{R_−}, wobei der Zukunftsteil die 2-adische und der Vergangenheitsteil die 3-adische Bedingung liefert („bi-adic CRT“). Mit einer exakten Meet-in-the-middle-Suche über diese Restklassen werden die kleinsten Zentren Q_min,2(L) für L = 1 bis 7 zertifiziert (Tabelle 3, Proposition 5.1).
- **77 v2:** „eligible windows“ (jeder Punkt ist als affine Funktion des Zentrums mit Steigung > 1 darstellbar) als Einschränkung der Fenster.

Ergebnis: gefunden. W1 ist bekannt (71 v2 Lemma 1 und Definition; 193 v1 Abschnitt 5). Die Notiz verwendet Einzelschritte A/B statt Zirkel und „legal lesbar“ statt „alle Nachbarn größer als das Zentrum“; das ist eine Variante desselben Ansatzes.

## Auftrag 2: Wachstum des kleinsten Zentrums (W2, W3) — teilweise

- **Als Hypothese formuliert:** 71 v2, Hypothesen T_2(A) (Q ≥ 1 047 039·A^{L−1} für zweiseitige Zentren) und T_1(A) (Q ≥ 14 847·A^{L−1} für Vorwärts-Tröge); Theoreme 1 und 2: Sie schließen Dimer-Zyklen aus für A = 10.88 bzw. 3.33, mit Kettenbruchdaten für 3.59 bzw. 1.90. 77 v2 senkt das auf eligible Fenster mit 3.29 bzw. 1.82. 190 v1, Theorem 3, senkt die nötige Basis bedingt auf jedes A > 1.
- **Numerik:** 71 v2, Abschnitt 3: kleinste zweiseitige Zentren 1 047 039, 1 511 084 031, 2 788 836 769 791 (L = 1, 2, 3), Vorwärts-Tröge 14 847, 1 134 591, 1 072 070 655. 193 v1, Tabelle 3: zertifizierte Q_min,2(L) bis L = 7 (zuletzt etwa 3.5·10^26), Schrittverhältnisse zwischen etwa 10^2 und 10^5. Die Werte der Notiz (h = 2 bis 5) sind wegen anderer Fensterdefinition (Einzelschritte, Lauflängen ≤ 3, Wiederholungsfilter) nicht direkt vergleichbar.
- **Ausdrücklich offen:** 190 v1, Abschnitt „Open problems“ (Punkt 1): eine unbedingte Untergrenze Q_min(L) ≥ B·A^{L−1} ist offen. 193 v1, Abschnitt 6, Punkt 2: die zentrale offene Hürde ist, den kleinsten Vertreter r(w_−, w_+) gleichmäßig über alle unregelmäßigen Mehrblock-Wörter zu beschränken; Teilergebnisse dort nur für homogene Fenster (ineffektiv, über Ridout) und für Maße von Zylindern (Basis etwa 1957.75).
- **W2 (K ≤ 2, x ≥ (224/219)^h):** nicht als Satz gefunden. Nahe dran ist 71 v2, Abschnitt 3: ein Zirkel mit u ≤ 2 bildet jedes Q ≥ 19 auf einen kleineren Wert ab, da (3/4)^v·(9/8)^u ≤ 0.9493; daraus wird dort nur eine Siebbedingung (512 ∣ Q + 1) für Zentren gezogen. Eine explizite Untergrenze für x aus h legalen Paaren rechts vom Tal habe ich nicht gefunden; sie folgt elementar aus dieser Kontraktion.
- **W3 (Wachstum unter Wiederholungsfilter R ≤ 3·log_2 h):** nicht gefunden. Kein Paper filtert Fenster nach der Länge der längsten Wiederholung.

Ergebnis: teilweise. Exponentielles Wachstum des kleinsten Zentrums ist als Hypothese (T_1, T_2) formuliert und numerisch belegt, aber unbewiesen; die Varianten W2 und W3 stehen nicht so in der Literatur.

## Auftrag 3: min X ≪ r^14.3 mit Irrationalitätsmaß (W4) — gefunden

- **71 v2, Beweis von Theorem 1:** Aus der Zyklusidentität (Λ < R/(3·x_min)) und Rhins Schranke in der Form von Simons–de Weger folgt X < log_2 R + 13.3·log_2 S − log_2 3 + ε < 14.3·log_2 S − log_2 3 + ε mit X = log_2 x_min. Das ist genau die Form min X ≪ (Länge)^{14.3}.
- **74 v2, Abschnitt 3 und Abschnitt 6(b):** Rhins Schranke als Λ > exp[−13.3·(0.46057 + ln R)] (zitiert nach Simons–de Weger, Abschnitt 5, Lemma 12), kombiniert mit Λ < 2r/(x_min − 1) bzw. dem Laufprodukt: X_m < log_2(2r) + 13.3·0.46057/ln 2 + 13.3·log_2 R. Bei beschränkten Lauflängen ist R ≍ r, also x_min ≪ r^{14.3}.
- **77 v2, Theorem B:** Λ < 6M/(x_min − 1) über das Zirkelprodukt, ebenfalls mit Rhin kombiniert.
- **218 v3, Eingabe (I5):** C < 600·n^{14.3}, zurückgeführt auf Lagarias (Lemma 2.2(1)) über 216 v1. Nur über das Zitat geprüft.
- Die Exponenten 13.3 und 14.3 kommen in über 30 rStation-Papers vor.

Ergebnis: gefunden. W4 ist bekannt.

## Auftrag 4: Existenz wiederholungsarmer Wörter mit kleinem Zentrum (W5) — nicht gefunden

- „de Bruijn“ kommt in 32, 38, 86, 98, 239, 246 vor, jeweils für Automaten, Fensterverteilungen oder Graphzyklen, nicht für kleinste Zentren.
- „low repetition“, „square-free word“, „longest repeat“ o. ä.: kein Treffer.
- Verwandt: 193 v1, Abschnitt 6, Punkt 2, bemerkt, dass Zyklen mit kleinem Gewinn und minimale Tröge die Zirkelbuchstaben unregelmäßig wechseln müssen; die Frage nach einer polynomialen Obergrenze für Zentren wiederholungsarmer Fenster wird nicht gestellt. Eine positive Antwort auf W5 würde T_2(A) für jedes A > 1 widerlegen, da das Minimum über alle Fenster höchstens so groß ist wie das über die gefilterten.
- „minimal solution of a system of congruences“ im Sinn der Notiz: nur als Rechenverfahren (193 v1, Meet-in-the-middle), nicht als Wachstumsfrage.

Ergebnis: nicht gefunden.

## Urteil je Aussage

- **W1:** bekannt (71 v2 Definition und Lemma 1; 193 v1 Abschnitt 5).
- **W2:** teilweise bekannt (Kontraktion für u ≤ 2 in 71 v2 Abschnitt 3; die explizite Untergrenze (224/219)^h nicht gefunden, folgt aber elementar). Die Rechnung von W2 selbst wurde hier nicht nachgeprüft.
- **W3:** teilweise bekannt (exponentielles Wachstum als Hypothese T_1/T_2 in 71 v2, numerisch in 71 v2 und 193 v1; der Wiederholungsfilter und die Zahlen der Notiz sind neu und nicht unabhängig nachgerechnet).
- **W4:** bekannt (71 v2 Beweis von Theorem 1; 74 v2 Abschnitte 3 und 6; 77 v2 Theorem B).
- **W5:** neu als Frage (nicht gefunden; inhaltlich mit der offenen Hürde in 193 v1 Abschnitt 6 und den Hypothesen T_1/T_2 verwandt).
