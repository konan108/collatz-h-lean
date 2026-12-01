# Neuheitsprüfung H4: Ergebnis (02.12.2026)

**Methodischer Hinweis vorab:** Die vorgesehene Quellenprüfung war nur teilweise möglich. arxiv.org und leanprover-community.github.io sind aus der Sitzung heraus nicht erreichbar (Namensauflösung fehlgeschlagen). Die Urteile stützen sich deshalb auf Suchtreffer-Auszüge, nicht auf das Öffnen der Quellen. Jede Zeile, die das nicht verifiziert hat, ist entsprechend markiert. Vor einer Aussage im Paper müssen die Fundstellen direkt geprüft werden.

## Tabelle

| Aussage | Urteil | Nächste Fundstelle | Begründung |
|---|---|---|---|
| A. Talschranke nach langem B-Lauf, Tal ≥ (9^K−1)^(α^h) | unklar | keine gefunden (nicht verifiziert) | Keine Quelle gefunden, die eine solche Talschranke angibt. Die Suche nach „valley“/„height propagation“ lieferte nichts Passendes. Ob Yolcu–Aaronson–Heule (arXiv:2105.14697) eine vergleichbare Höhen-Argumentation enthält, ist nicht geprüft. |
| B. Zyklusausschluss über Kombination mit Rhin 1987, (2q)^14.3 ≤ (9^K−1)^(α^h) | teilweise bekannt | Rhin 1987, Approximants de Padé et mesures effectives d’irrationalité, Progress in Math. 71, S. 155–164 (zitiert nach Suchtreffer); Hercher arXiv:2201.00406 | Die Rhin-Schranke |Λ| ≥ H^(−13.3) ist laut Suchtreffer (2025er arXiv-Preprint) in der Literatur zitiert, Primärquelle nicht geöffnet. Die Methode „Linearform in Logarithmen → Zyklusausschluss“ ist bekannt (2-Zyklen: Mathematics of Computation 2005, Laurent–Mignotte–Nesterenko; Hercher nutzt Schranken dieser Art nach Suchtreffer, nicht verifiziert). Die konkrete Kombination mit der Talschranke aus A ist nach den Treffern nicht gefunden. |
| C. Lauflängen-Abdeckung: jedes Fenster aus h+1 Blöcken enthält B-Lauf ≥ K0·m·h ≥ 6·log₂\|w\| | unklar | keine gefunden | Keine Quelle zu dieser Abdeckungsaussage. Kein Treffer für eine entsprechende Dichotomie. Das spricht für Neuheit, ist aber kein Beleg. |
| D. Dichotomie LongGap / lauter kurze B-Läufe; typischer Kandidat (≈ 2,44) im beschränkten Fall | unklar | keine gefunden | Keine Quelle gefunden. Das Mittelwert-Argument für den typischen Kandidaten ist in den Treffern nicht erwähnt. Neuheit nicht bewertbar. |
| E. Lean-Formalisierung, ohne sorry, bedingt nur auf RhinBound1987 | teilweise bekannt | Zulip-Thread „Conditional no-cycle proof for Collatz“ (leanprover-community.github.io, Stream 113488-general, Feb. 2026; nicht geöffnet) | Ein Lean-4-Projekt (Eric Merle) mit bedingtem Nicht-Zyklen-Beweis, laut Suchtreffer 0 sorry, drei Hypothesen, nur für Zyklen mit k ≤ 1322. Gouëzel hat Kritik an den Hypothesen geäußert. Das ist eine ähnliche Kategorie, aber nach Treffer schwächer. Mehrere „vollständige“ Lean-Beweise (Zenodo, 2025) sind laut Suchtreffer unbegutachtet und unzuverlässig. |

## Offene Punkte
- Hercher arXiv:2201.00406: Prüfen, ob dort lineare Formen in Logarithmen benutzt werden und welche Schranke für m gilt (Treffer nennen m ≥ 91 bzw. 92 im JIS-Version, Quellenlage widersprüchlich).
- Yolcu–Aaronson–Heule arXiv:2105.14697: Nach Suchtreffer kein Zyklusausschluss, nur Terminierungsansatz mit SAT. Abschnitt zu Höhen/Tälern nicht geprüft.
- Zenodo-Preprints (u. a. https://zenodo.org/records/17233993) behaupten laut Suchtreffer einen vollständigen Zyklusausschluss mit Baker–Matveev-Schranken. Sie sind unbegutachtet und nicht geprüft. Für die Neuheitsfrage sind sie relevant, weil sie die Kernfrage ebenfalls berühren.
- Rhin-Primärquelle und eine Sekundärquelle mit genauer Formulierung nicht verifiziert.

## Rahmung (höchstens 10 Zeilen)
- Neuer Kern ist die Kombination aus Talschranke (A), Lauflängen-Abdeckung (C) und Dichotomie (D). Dafür fand die Suche keine Fundstelle, das ist aber keine Neuheitsaussage.
- Die Rhin-Schranke und die Linearform-Methode sind bekannt. Daher sollte das Paper die Rhin-Bedingung als externe Hypothese (E) ausweisen und nicht als eigenes Ergebnis.
- Die Lean-Formalisierung mit Bedingung nur auf RhinBound1987 ist der stärkste verteidigbare Beitrag. Sie sollte als Formalisierung gerahmt werden, mit Vergleich zum Merle-Projekt (schwächere Hypothesen als dort, Stand Treffer).
- Vorschlag: Rahmung als Formalisierung plus bedingtes Ergebnis, nicht als Lösung des Zyklusproblems.
- Vor Veröffentlichung müssen arXiv:2201.00406, arXiv:2105.14697 und der Zulip-Thread direkt geöffnet und die Urteile gegengeprüft werden, weil die Sitzung sie nicht erreichen konnte.
- Die Zenodo-Behauptungen eines vollständigen Ausschlusses müssen vor einer Neuheitsaussage geprüft werden. Sonst ist ein Prioritätsstreit möglich.
- Empfehlung: Methode und Formalisierung getrennt darstellen, Neuheit nur für die Lean-Kette beanspruchen, bis die Quellen geprüft sind.
