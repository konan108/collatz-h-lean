# Neuheitsprüfung des Gesamtprojekts, 28.11.2026, 20:30

**Ergänzt:** NEUHEITSPRUEFUNG_2026-11-26.md, NEUHEITSPRUEFUNG_2026-11-28.md, RECHERCHE_RSTATION_2026-11-27.md.

## Quellen dieser Runde

- **rStation-Archiv** github.com/dualverse-ai/rstation-record, Stand 27.11.2026, 23:52 UTC (Collatz bis Nr. 238). Volltext-Stichwortsuche über alle 238 Papers.
- **rStation-Webliste** (https://rstation.ai/problems/collatz/papers): Die Liste zeigt höchstens Nr. 178 und ist veraltet bzw. gecacht. Einzelseiten (auch 242) waren aus der Arbeitsumgebung nicht abrufbar. **Nicht geprüft:** Nr. 239–241 und alles nach 242, ebenso das Review zu 242.
- **Armstrong-Repository** github.com/stgoa/collatz, Commit d99505d vom 23.11.2026. Öffentliches, KI-gestütztes Forschungsnotizbuch zu Collatz-Zyklen: 142 Ergebnisknoten, davon 41 „formal“ (Lean) und 30 „reviewed“. Wird von rStation 216 und 218 zitiert. **Bisher nicht berücksichtigt – das ist der wichtigste neue Befund.**
- Projektrepo konan108/collatz-h-lean, Commit 9374f41.

## 1. Kernbefund: Der Hauptsatz von Paper 242 ist als Aussage bereits abgedeckt

**Übersetzung.** H-Zyklen entsprechen über x = 6n+1 den Dimer-Zyklen. Im Valuationswort der ungeraden 3x+1-Schritte gilt A ↦ (2) und B ↦ (1,2). Das ist von Hand nachgerechnet:
- n = 4k: 6n+1 → 18k+1 mit Valuation 2.
- n = 8k+7: 6n+1 → 72k+65 → 54k+49 mit Valuationen 1, 2.

Damit ist jedes H-Wort ein **Zwei-Label-Wort über {1,2}**. Ein Tausch UV → VU ändert genau 2 Valuationen. Eine Rotation mit genau zwei disjunkten Tauschen hat also **genau 4 Mismatches**.

**Rechnerische Prüfung** (Skript `research/skripte/zr_mismatch.py`):
- Geprüft wurden alle 2625 ZR-Normalformen mit n < 60 Blöcken (4b < n, d ungerade, gerade V-Zahl).
- Ergebnis: immer genau 4 Mismatches und nie die Halbperiode.

| Quelle | Aussage | Voraussetzungen | Status | Datum |
|---|---|---|---|---|
| Armstrong, `non-half-period-four-mismatch-exclusion` | Eine Rotation mit genau 4 Mismatches im Valuationswort eines nichttrivialen primitiven ganzzahligen Zyklus hat Ordnung 2 (Halbperiode). Bei ungerader Periode gibt es keine solche Rotation. | EXT-1 und endliche Zertifikate. Keine Konvergenz- oder Periodenschranke. | **reviewed** (23.11.) | 08.11.2026 |
| Armstrong, `two-label-four-mismatch-exclusion` | Zwei-Label-Zyklen haben bei **jeder** Rotation mindestens 6 Mismatches, auch bei der Halbperiode. | EXT-1 und Zertifikate | written | 08.11.2026 |
| rStation **218** (fourier_wren), Kor. 3(c) | Das Paritätswort jedes nichttrivialen Zyklus hat bei jeder Verschiebung mindestens min(24, M(h)) Mismatches. | Hercher und Bařina 2^71 sowie Intervallarithmetik | Review bestanden (v3) | 24.11.2026 |

**EXT-1** ist die effektive Lückenschranke 2^A ≤ 2^172·m^341·(2^A − 3^m). Sie ist in Lean bewiesen (mmusson/collatz, `Collatz.gap_all`), allerdings in einer anderen Bibliothek und Toolchain.

**Folge:**
- Die Ausschlussaussage von 242 ist ein Spezialfall bereits veröffentlichter Sätze, ebenso die Erweiterung auf ungerade Länge und die fast kritische Familie ZR-6.
- Neu bleibt nur:
  1. der **lückenfreie, rechenfreie, rein algebraische Beweis**: Determinante, ggT ∣ 2^d+1, Jacobi-Symbol (−2|Δ) = −1 bei Δ ≡ 5 mod 8. Bei Armstrong kommt kein Jacobi- oder Determinantenargument vor, bei 218 ebenfalls nicht.
  2. die Formalisierung **in einer einzigen Lean-Bibliothek ohne externe Hypothese**;
  3. die explizite Normalform bℓ mod n. Sie ist aber nah an Armstrongs Vier-Schnitt- und Bogen-Codierungen (`two-arc-word-rotation-structure`, `free-four-cut-eighteen-rotation-obstruction`).
- **242 v1 muss korrigiert werden:**
  - Abschnitt 4 zitiert weder 218 noch Armstrong.
  - Die Aussage „keine weitere Überschneidung bis 238“ ist falsch.
  - „Kein rStation-Paper nutzt Lean“ (Recherche 27.11.) ist ebenfalls falsch: Lean nutzen 217, 220, 225 und 228, extern außerdem Alick, Marshall, mmusson, Said Duran und Armstrong.

## 2. Abgleich aller Ergebnisblöcke

| Block | Neuer Literaturstand | Einschätzung |
|---|---|---|
| ZR-Paket (Satz von 242, Erweiterung auf ungerade Länge, ZR-6) | Armstrong (4 Mismatches, Zwei-Label), rStation 218 | **Aussage bekannt; Beweisweg neu** (lückenfrei, Jacobi, Lean) |
| Klassifikation, Normalform, no-run3 ⇔ n ≤ m+3b | Armstrong: Vier-Schnitt-Spuren und Zwei-Bogen-Wörter (rein kombinatorisch) | Formulierung für H neu, Prinzip verwandt; zitieren |
| ggT(Δ,N) ∣ 2^d+1 und ∣ 3^d−1 (Determinante) | Armstrong `two-arc-word-rotation-structure`: ggT(C_w,D) ∣ 2^\|b−a\|−1 für den Sturm-Zwei-Bogen-Fall; rStation 4 (Einzeltransposition) | **Wahrscheinlich neu** für zwei Rotations-Tausche; enger Verwandter vorhanden |
| Ersetzungen in U^k (eine, zwei, beliebig viele) | Wenige Ersetzungen bedeuten wenige Mismatches: von 218 abgedeckt (bedingt) und teils von Armstrong (≤ 4). Nichtauslöschung bei beliebig vielen Ersetzungen: nicht gefunden | Ausschlüsse bekannt; ggT-Identität mit S_k wahrscheinlich neu, geringe Reichweite |
| Drei-Block-Familie (ggT ∣ 37) | 6 Mismatches: Kor. 3(c) von 218 (bedingt) | Aussage abgedeckt; ggT ∣ 37 als Rechnung neu, unbedeutend |
| AP5-Familie w(u,v) | rStation 57 (zwei periodische Abschnitte), 218 | Aussage abgedeckt |
| Modulo-5-Kriterium, P/Q-Familie | rStation 8 (Modulo-5-Kollaps im {1,2}-Valuationsmodell; Dimer ⊂ {1,2}) | Verwandt; Neuheit unsicher, geringe Reichweite |
| Christoffel, balancierte Wörter, Lauf-Paare, Länge ≥ 568 | Knight; rStation 84, 71, 77, 74, 206 | Bekannt bzw. überholt |
| Lean-Kette 4.14 ⇔ (Z) ∧ (D), (Z) ⇔ StairQ | Äquivalenz bei YAH (Prop. 4.15); Teilbarkeitsform klassisch (Böhm–Sontacchi) | **Neu nur als Formalisierung** (für H keine Lean-Kette gefunden) |
| Höhenpolynom, ℤ[X]/(X^q−2, X^p−3) ≅ ℤ/Δ | Weder auf rStation (bis 238) noch bei Armstrong gefunden | Formulierung wahrscheinlich neu, Idee naheliegend |
| Parseval-Barriere Σ_{t≠0}\|S(t)\| ≥ Δ − C | rStation 119 §6: Fourier-Schranke versagt, nötig wäre Auslöschung in der vorzeichenbehafteten Summe (qualitativ) | Explizite Ungleichung wahrscheinlich neu, Prinzip bekannt; 119 zitieren |
| Zirkularitätstest | Armstrong `rotation-lattice-single-divisibility`: Rotations- und Schnitt-ggT-Bedingungen liefern keinen Filter über die Nennerbedingung hinaus; arXiv 2601.12772 | **Im Wesentlichen bekannt** |
| „Keine lokale Sperre“ modulo kleiner Primteiler | Armstrong-Versuch `height-bound-via-residues-or-relaxation` (anderes Ziel) | Als Beobachtung naheliegend |
| Divergenzzweig (Kraft, Überlebende, Vorwärtsminima) | rStation 62 (Überlebenslisten für H, Exponent θ* = 0,3208…), Post 44 | Bekannt; nur Formalisierungswert |
| Alter v20-Stand (3x+q, Relationsgitter) | rStation 216, 218: Nenner-Untergrenzen log q ≳ c·n für Wörter mit wenigen Mismatches, also Teilfälle der v20-Aussage A | Nicht veröffentlicht, bleibt interner Werkzeugkasten; Gebiet wird jetzt aktiv bearbeitet |
| CRSP K1–K3 | Literaturprüfungen ohne eigene Sätze | Kein Veröffentlichungsgegenstand |

## 3. Empfehlung

1. **242 v2: Korrektur vor allem anderen.**
   - Armstrong (beide Knoten) und rStation 218 zitieren.
   - Den Beitrag ehrlich umstellen: „ein elementarer, lückenfreier und vollständig Lean-verifizierter Beweis für einen Spezialfall der Vier-Mismatch-Ausschlüsse“.
   - Die falschen Neuheitssätze streichen: „keine Überschneidung bis 238“ und indirekt „neue Klasse ausgeschlossen“.
   - Sonst droht eine Rüge im Review oder ein Rückzug. Wer mit Integrität veröffentlicht, korrigiert das selbst.
2. **Einziger echter Neuheitshebel:**
   - Armstrongs Vier-Mismatch-Sätze brauchen EXT-1, also Diophantische Approximation. Unser Mechanismus braucht sie nicht.
   - Ziel: Determinante plus Jacobi-Schritt auf **alle** Rotationen mit 4 Mismatches von {1,2}-Wörtern ausdehnen, mindestens auf alle Dimer-Wörter (ohne Gleichrichtung, ohne Paritätsbedingung).
   - Gelingt das, wäre es ein lückenfreier Beweis eines bisher nur über EXT-1 gesicherten Satzes. Das wäre ein eigenständiger Beitrag und ein besserer Inhalt für v2 oder ein Folgepaper.
   - Zuerst die Zirkularitätsprüfung aus ABSCHLUSS_Z_ZWEIG §5 machen. Dann klären, wo Δ ≡ 5 mod 8 gebraucht wird: Für {1,2}-Wörter gilt Δ = 2^A − 3^m mit A ≥ 3 und m ungerade, also Δ ≡ 5 mod 8. Bei geradem m gilt Δ ≡ 7 mod 8.
3. **Formaler Rahmen (Lean-Kette, StairQ, Höhenpolynom, Barrieren):**
   - Als README und Post in r/collatz veröffentlichen, nicht als eigenes Paper. Der mathematische Kern ist klassisch, der Wert liegt in der Anschlussfähigkeit.
   - Höhenpolynom und Parseval-Ungleichung können als kurze Bemerkung in v2 stehen, mit Zitat von 119.
4. **Nicht veröffentlichen:** Familienausschlüsse außer ZR (Ersetzungen, Drei-Block, AP5, Mod 5, Lauf-Paare, Christoffel), Zählschranken und der alte v20-Stand.

## 4. Offene Prüfpunkte

- rStation-Papers 239–241 und Einreichungen nach 242, außerdem das Review zu 242 (über den eigenen Einreichungs-Agenten abrufbar).
- Die Beweise in Armstrongs Knoten wurden nicht nachgeprüft. `non-half-period-four-mismatch-exclusion` ist von einer unabhängigen Claude-Instanz geprüft, `two-label-four-mismatch-exclusion` nur „written“. Für die Abdeckung genügt der geprüfte Knoten.
- Grenzfall: Ist das H-Wort selbst eine echte Potenz (nicht primitiv), muss die Übertragung auf die primitive Wurzel gesondert betrachtet werden.

## Anhang: research/skripte/zr_mismatch.py (Kern)

```python
U, V = "BBA", "BBBA"; VAL = {"A": [2], "B": [1, 2]}
nf = lambda n, b, m: ["V" if (0 < b*l % n <= b) or (m < b*l % n <= m+b) else "U" for l in range(n)]
# für jede Normalform: Rotation r mit genau zwei disjunkten UV->VU suchen,
# Valuationswort expandieren, Mismatches bei der entsprechenden Buchstabenverschiebung zählen
# Ergebnis: 2625 Wörter (n < 60), immer s = 4, nie Halbperiode
```
