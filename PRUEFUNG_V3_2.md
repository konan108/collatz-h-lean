# Prüfung rStation-Paper 262 v3 (Walk-Repo), zwei Prüfungen

Nur geprüft, nichts committet oder veröffentlicht. Alle Angaben stammen aus den Dateien bzw. aus Befehlsausgaben dieser Sitzung.

**Eingaben.** Das Walk-Repo (`konan108/collatz-walk-mod-p`, HEAD `753de1f`) lag als Klon im Scratchpad der Vorsitzung unter `…/a324ca22-…/scratchpad/walk`. Dort liegen `paper/rstation-walk-v3-entwurf.md` (untracked) und `paper/rstation-walk-v2.md`. Der Entwurf heißt nicht `rstation-walk-v3.md`. Paper 260 liegt als `…/scratchpad/collatz_260_versions_1.md` (892 Zeilen). Das ist die lokale Kopie des Originals; ich habe sie nicht neu von rStation geladen. Zeilenangaben beziehen sich darauf.

**Offen für Sie:** B1 (frischer Lean-Lauf) und B4 (Lean-Beweis Lemma 5). Hier ist weder `release.lean-lang.org` noch der Mathlib-Cache erreichbar, ein Build wäre nicht ohne Weiteres möglich. Die Befehle stehen in Abschnitt B.

---

## A. Konstantenvergleich Prop. 4 gegen Paper 260 Thm 1

**Ergebnis: „Faktor etwa 3“ stimmt unter gleicher Konvention.** Die Konvention von 260 ist eindeutig.

**Beleg 1: Konvention von 260** (`collatz_260_versions_1.md` Z. 186–198).
- Thm 1 schätzt die *quadrierte* Norm ab: `‖T^{(L)}‖² ≤ (1−γ₂)^{J(L,d)}` mit `γ₂ = 2θ(1−θ)·sin²(π/13)` und `J(L,d) = ⌊⌊L/2⌋/(B_d+1)⌋` (Z. 188–193).
- `J₀(θ) = ⌈log 4 / (−log(1−γ₂))⌉`, also das kleinste J mit `(1−γ₂)^J ≤ 1/4`. Das ist `‖T‖² ≤ 1/4`, also **‖T‖ ≤ 1/2** (Halbwertszeit der Norm, nicht der quadrierten Norm). Z. 195: `N_{1/2} ≤ 2(B_d+1)·J₀`. Z. 198: `J₀(1/2) = 48`.
- `B_d = max(0, ⌈½·log₂(d/13)⌉)` (Z. 98).
- Die Tabelle in 260 (Z. 274–277) nennt dieselben Werte: 960 (10⁶+1), 1920 (10¹²+1), 4704 (10³⁰+1).

**Beleg 2: Neurechnung** (Python, float; die Ganzzahlen m, B_d zusätzlich exakt per Schleife geprüft). θ = 1/2, α = 1/2:

| Größe | Wert |
|---|---|
| γ₂ = α·sin²(π/13) | 0.028636; −ln(1−γ₂) = 0.029054 |
| 1−θ₀ = α(1−cos(π/16)) | 0.009607; θ₀ = 0.990393; −ln θ₀ = 0.009654 |
| Dämpfung pro Block, Quotient γ₂/(1−θ₀) | 2.98 |
| asymptotisches Bit-Verhältnis ln(1−γ₂)/ln θ₀ | 3.01 |
| J₀ (260), ‖T‖ ≤ 1/2 | 47.71 → **48** |
| k (Prop. 4): ‖P^{kb}‖ ≤ θ₀^{k/2} ≤ 1/2 | 143.60 → **144** |

| d | m | B_d | Bits Prop. 4 = k·2(m+1) | Bits 260 = J₀·2(B_d+1) | Verhältnis | ohne Aufrunden |
|---|---|---|---|---|---|---|
| 10⁶+1 | 10 | 9 | 3168 | 960 | 3.300 | 3.311 |
| 10¹²+1 | 20 | 19 | 6048 | 1920 | 3.150 | 3.160 |
| 10³⁰+1 | 50 | 48 | 14688 | 4704 | 3.122 | 3.132 |

Die Tabelle in v3 ist damit bis auf die letzte Stelle reproduziert. Als Gegenprobe habe ich beide Papiere mit „quadrierte Norm ≤ 1/2“ gerechnet (J₀ = 24, k = 72). Die Verhältnisse sind identisch (3.300 / 3.150 / 3.122). Das Ergebnis hängt also nicht von der Konvention ab, solange sie für beide gleich ist.

**Kleine Präzisierung (kein Fehler).** Das Verhältnis 3.1–3.3 enthält zwei Anteile. Der erste ist die Dämpfung pro Block (≈ 2.98). Der zweite ist die Blocklänge: Prop. 4 hat m+1 Paare, 260 hat B_d+1 Paare, und m ≈ B_d + 1 bis 2 (log₄13 ≈ 1.85). Für d → ∞ geht das Verhältnis gegen 3.01.

**Vorschlag für den Satz in v3 (Abschnitt 4), nur als Vorschlag:**

> Beide Schranken schätzen die quadrierte Norm pro Block ab (260: `1−γ₂ = 1−α sin²(π/13)`, hier: `θ₀ = 1−α(1−cos(π/16))`). Pro Block dämpft 260 um den Faktor 2.98 stärker. Gemessen in Bit bis `‖P^N‖ ≤ 1/2` (260: `J₀(1/2) = 48`, hier `k = 144` Blöcke) braucht Proposition 4 für d = 10⁶+1, 10¹²+1, 10³⁰+1 das 3.30-, 3.15- bzw. 3.12-fache; asymptotisch ist das Verhältnis 3.01.

Dazu eine Randbemerkung: Der Satz „Die Zahlen sind eigene Rechnung“ ist jetzt belegt. Die Konvention „‖·‖ ≤ 1/2“ sollte im Satz stehen, im Entwurf steht sie nur im Text der Rechnung.

**unklar:** nichts. Einschränkung: Ich habe 260 aus der lokalen Kopie gelesen, nicht frisch von rStation.

---

## B. Lean

### B1. Axiom- und Identitätsskripte

**Teilergebnis: Skripte laufen, aber nur gegen den gespeicherten Bericht. Ein frischer Lean-Lauf fehlt (bitte bei Ihnen ausführen).**

Wörtliche Ausgabe hier, im Walk-Klon, Wurzelverzeichnis:

```
$ bash scripts/check_axioms.sh verification/walk80_axioms.txt
axiom report OK (6 entries, standard axioms only)
exit=0
$ bash scripts/check_identity.sh
identity check OK
exit=0
```

Beachten: `check_axioms.sh` nimmt eine Berichtsdatei als Argument (`$1`) und erzeugt sie nicht selbst. Das Skript prüft also nur den *gespeicherten* Bericht. Es hat sechs Einträge gefunden, so viele wie `#print axioms` in `AxiomReport.lean`.

Inhalt von `verification/walk80_axioms.txt`:

```
'WalkModP.beta_injective_on_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'WalkModP.slice_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'WalkModP.countMean_words' depends on axioms: [propext, Classical.choice, Quot.sound]
'WalkModP.countMean_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'WalkModP.entropy_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'WalkModP.conditional_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Die sechs Namen stimmen mit `AxiomReport.lean` überein (`beta_injective_on_weight`, `slice_mass`, `countMean_words`, `countMean_tail`, `entropy_lower`, `conditional_slice`). Statisch: `grep -nE "sorry|native_decide|^axiom|admit|unsafe|opaque"` über `WalkModP.lean` und `AxiomReport.lean` liefert keine Treffer. Das beweist nicht, dass die Datei so kompiliert. Es zeigt nur, dass der Quelltext nichts davon enthält.

**Zum Selbstausführen** (im Walk-Repo, Toolchain `leanprover/lean4:v4.37.0-rc1`):

```bash
cd research/walk_mod_p/lean
lake exe cache get   # lädt Mathlib-Cache
lake build WalkModP
lake env lean AxiomReport.lean > /tmp/walk_axioms_fresh.txt
cd ../../..
bash scripts/check_axioms.sh /tmp/walk_axioms_fresh.txt
diff /tmp/walk_axioms_fresh.txt verification/walk80_axioms.txt && echo IDENTISCH
```

Bitte die rohe Ausgabe von `lake build` (Warnungen, Fehler) mitschicken.

### B2. Toolchain, Mathlib-Pin, Bibliothek von Paper 245

**Ergebnis: alles passt; der Hash existiert noch.**
- `lean-toolchain` im Walk-Paket: `leanprover/lean4:v4.37.0-rc1`. Dasselbe steht im Bibliotheks-Repo (`lean-toolchain` bei `e347290`).
- `lake-manifest.json` im Walk-Paket pinnt Mathlib auf `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` (`inputRev v4.37.0-rc1`). Das Manifest der Bibliothek hat dieselbe Revision. `git ls-remote` auf `leanprover-community/mathlib4` zeigt, dass das Tag `v4.37.0-rc1` weiterhin auf `31ce06e…` zeigt.
- `lakefile.toml` pinnt `CollatzLean` auf `rev = e3472905ad70f873abde2bacc1b252af0894860a`. Dieser Commit **existiert** im Repo `konan108/collatz-numerator-equidistribution` (`git cat-file -t` = `commit`, enthalten in `origin/main`, Betreff „Transfer.lean: close replicate 0 goal“, 28.11.2026). Aktueller HEAD dort: `bd7c72e`.
- Die Historie wurde dort am 30.11.2026 umgeschrieben. `docs/HASH-MAP-2026-11-30.md` ordnet zu: **alt `40bd3b8` → neu `e347290`**. Das Walk-Paket nutzt bereits den neuen Hash. Es gibt nichts zu korrigieren.
- Zwischen `e347290` und HEAD `bd7c72e` gibt es **keine** Unterschiede in `CollatzLean/`, `lean-toolchain`, `lake-manifest.json` und `lakefile.toml` (`git diff --stat` leer).

Folge für v3 (Abschnitt 11): Der Satz „Die Commit-Hashes … sind … geändert … Das ist nicht geprüft.“ kann ersetzt werden. Vorschlag: „Die Lean-Bibliothek von Paper 245 ist bei Commit `e347290` (früher `40bd3b8`; Historie am 30.11.2026 umgeschrieben, Zuordnung in `docs/HASH-MAP-2026-11-30.md` des Bibliotheks-Repos) erreichbar.“ Das gilt für die Erreichbarkeit. Dass das Paket damit baut, zeigt erst Ihr Lauf aus B1.

### B3. Injektivität bei festem Gewicht und β(bw)

**Ergebnis: enthalten und stimmt überein.**
- `WalkModP.lean` enthält `theorem beta_injective_on_weight {u v : List Bool} (hl : u.length = v.length) (hk : ones u = ones v) (hb : beta u = beta v) : u = v` (Z. 17–19). Das ist die Aussage „β ist bei festem Gewicht (und fester Länge) injektiv“.
- `CollatzLean/CycleEquation.lean` (Z. 39–41, Bibliothek bei `e347290`): `def beta : List Bool → ℤ | [] => 0 | b :: ω => bit b * 3 ^ ones ω + 2 * beta ω`. Das ist wörtlich `β(bw) = 2β(w) + b·3^{|w|₁}`.
- Der Beweis nutzt genau das Argument aus v3 Abschnitt 6: `3^k` ist ungerade, die Parität liefert das erste Bit; dann Induktion.
- Konsistenz mit der Formel in v3 Abschnitt 1 (`β_b = Σ 3^{S_n−S_i}2^{i−1}`): Das erste Bit trägt `3^{S_n−S_1}·2⁰ = 3^{ones(Rest)}`. Das passt zur Rekursion mit dem Listenkopf als erstem Bit.
- Gegenprobe in Python, alle Wörter mit n ≤ 14: Rekursion = Summenformel, β bei festem (n, k) injektiv. Das ist keine Lean-Prüfung, nur eine Plausibilitätsprobe.

**Einschränkung:** Die Aussage in Lean setzt gleiche Länge *und* gleiches Gewicht voraus. v3 sagt „für festes n und festes Gewicht“, das deckt sich.

### B4. Lemma 5 formalisieren (optional)

**Nicht gemacht**, weil hier kein Lean-Build möglich ist. Vom mathematischen Beweis habe ich Folgendes per Brute Force geprüft (alle n ≤ 14, alle k, kein Lean):
- `max_{w∈Ω_{n,k}} β_w = 2^{n−k}(3^k − 2^k)`: bestätigt.
- Vertauschen eines benachbarten „10“ zu „01“ an den Positionen i, i+1 vergrößert β **genau** um `3^{S_n−S_i}·2^{i−1}` (S_i vor dem Tausch). Dieser Betrag ist positiv, alle anderen Summanden bleiben gleich. Der Term der verschobenen Eins wird mit 2 multipliziert. Der Beweisschritt in v3 ist also richtig.
- Beachte die Formulierung: „um den Faktor 2 für den betroffenen Term“ stimmt, β insgesamt wächst nicht um den Faktor 2, sondern um den Zuwachs des einen Terms.
- Das Maximum 0^{n−k}1^k folgt, weil Sortieren durch solche Vertauschungen jedes Wort dorthin führt. Der Wert: `Σ_{j=1}^k 3^{k−j}·2^{n−k+j−1} = 2^{n−k}(3^k−2^k)`.

Skizze für den Lean-Beweis (ungetestet): zeigen, dass `beta` beim Ersetzen von `… true :: false :: …` durch `… false :: true :: …` wächst, und dann Induktion über die Anzahl der Inversionen. Mit der Listenrekursion `beta (b :: ω) = bit b * 3^ones ω + 2 * beta ω` ist das ein Induktionsbeweis über die Liste. Wenn Sie ihn lokal angehen wollen, ist `Collatz.beta` aus `CycleEquation.lean` der richtige Ausgangspunkt.

---

## C. Abgleich v2 → v3

Verglichen: v2 Z. 13 (Absatz „The closest prior work …“ in der Einleitung; die Überschrift „Relation to earlier work“ gibt es in v2 nicht, die Zeile steht in Abschnitt 1) und v2 Z. 79–83 (Abschnitt 8) gegen v3 Abschnitte 1, 4, 9, 10, 12.

| # | Aussage / Einschränkung in v2 | In v3? | Relevant | Textvorschlag (ein Satz) |
|---|---|---|---|---|
| 1 | **260 erschien wenige Stunden vor v1 und wurde in v1 nicht benutzt.** | fehlt | ja | „Paper 260 erschien wenige Stunden vor Version 1 dieses Papers und wurde dort nicht benutzt; Proposition 4 und Lemma 3 wurden unabhängig davon gefunden und gelten daher als gleichzeitig, nicht als früher oder später.“ |
| 2 | **255:** Schranke `‖Pⁿ‖² ≤ 1−θ(1−θ)/(√2+θ√(K−1))²` für n=⌈log₂d⌉, d.h. Kontraktion nach O((log d)²) Schritten, TV O((log d)³), Thm 2 Fixgewicht für d ≤ exp(cL^{1/3}). | teilweise (nur §11 und der Kommutator) | ja | „Paper 255 zeigt eine konstante Kontraktion nach O((log d)²) Schritten (n=⌈log₂d⌉), TV O((log d)³) und Fixgewicht-Äquidistribution für d ≤ exp(cL^{1/3}); 260 verbessert die Kontraktionszeit auf O(log d).“ Das gehört in §10, denn Kor. 5 nennt O((log p)²) ohne Zuordnung. |
| 3 | **260 enthält mehr als Thm 1:** killed und branch-damped Operatoren, Stopping-Time-Argument, ballot-bedingte Äquidistribution (Ensemble E₀). | fehlt | ja (gering) | „Paper 260 behandelt dieselbe Kontraktion auch für killed und branch-damped Operatoren (Stopping-Time-Argument) und Äquidistribution auf dem Ballot-Ensemble E₀.“ |
| 4 | **260 Thm 4: Einschränkungen.** Nur Ensemble E₀, Steigung k/L ∈ [1/2, log₃2], Q ≤ 2^{(H−ε)L}; Thm 3(b) hier ist für die volle Fixgewichtsscheibe und allgemeine Steigung, behauptet nichts für E₀ und verbessert 260 nicht dort, wo 260 greift. | v3 §10 sagt nur „auf dem Gewichtsband mit Markov für Primzahlen nutzbar“ | **ja** (irreführend ohne Einschränkung) | „260 Thm 4 gilt nur für das Ballot-Ensemble E₀ bei Steigung k/L ∈ [1/2, log₃2] und Q ≤ 2^{(H−ε)L}; Theorem 3 hier betrifft die volle Fixgewichtsscheibe bei beliebiger Steigung und verbessert 260 dort nicht, wo 260 anwendbar ist.“ (260 Thm 4 laut Z. 482–488 verifiziert.) |
| 5 | **263: Das größere Fenster gilt für TV und Relativfehler einzelner Reste, nicht für die Rate o(1/p).** | **widersprüchlich**: v3 Remark 4 / §9 sagt, o(1/p) „folgt mit größerem Fenster aus Paper 263“ (Handrechnung, „nicht formal geprüft“) | **ja** | „263 Thm 3(1) liefert TV ≤ √S⁽²⁾/(2q_E) und relative Einzelrestfehler; die Ableitung einer Rate p·TV → 0 im Fenster c < 0.0819 ist hier eigene Handrechnung und nicht von 263 behauptet.“ |
| 6 | 263: Fenster exp(cL/(log L)²), Untergrenze Θ(log d) für die Halbwertszeit der Operatornorm; keine TV-Untergrenze. | vorhanden (§10) | nein | – |
| 7 | **Offene Vermutung:** Cutoff bei (log₂p)/H mit Fenster O(√log p) für *alle* Primzahlen; Lücke zwischen log p und (log p)². | in v3 ersetzt durch „Für γ ∉ 𝓘 gibt es hier keinen Cutoff“, die Vermutung für alle Primzahlen steht nicht mehr drin | ja | „Offen bleibt der Cutoff bei (log₂p)/H mit Fenster O(√log p) für alle Primzahlen; bewiesen ist er nur für fast alle (Thm 2); die obere Schranke für alle Primzahlen liefert die Literatur [260, 263], nicht diese Arbeit.“ (§12) |
| 8 | **Fixgewicht-Bereich log p ≤ c√n liegt weit vom Zyklenbereich p ≈ 2ⁿ.** (v2 §8) | in §12 nur „dünne Menge“; die Skalenlücke fehlt | ja | „Der Fixgewichtsbereich log p ≤ c√n ist weit vom Zyklenbereich p ≈ 2ⁿ entfernt und kann die Teiler von 2^L−3^k nicht erfassen.“ |
| 9 | „Beweise sind geschriebene Beweise; nur endliche Teile in Lean 4 formalisiert.“ | in §11 nur indirekt („endliche untere Schranke … nicht neu geprüft“) | ja (gering) | „Die Beweise sind geschrieben; formalisiert sind in Lean 4 nur die sechs Deklarationen aus Abschnitt 11 (Injektivität bei festem Gewicht, Tschebyscheff-Zählung, endliche Entropie-Untergrenze).“ (Nach Ihrem Lauf B1 anpassen.) |
| 10 | Literaturvergleich zu Chung–Diaconis–Graham, Eberhard–Varjú, Breuillard–Varjú (nur unter GRH), Hildebrand (1993 setzt unabhängige Multiplikator/Innovation voraus, deshalb nicht direkt anwendbar; Volltext nicht auf Überschneidung geprüft). | im Text von v3 nicht mehr vorhanden, obwohl [3]–[7] in der Literaturliste stehen (§1–§13 zitieren sie nicht) | ja (Nebenbefund, steht in v2 §8, nicht in Z. 13) | „Der Walk ist ein Verwandter der Fixmultiplikator-Walks von [3,4]; [7] zeigt einen Cutoff für fast alle Primzahlen und Multiplikatoren nur unter GRH, [5,6] setzen unabhängige Multiplikator- und Innovationsfolgen voraus, der Volltext von [5] wurde nicht auf Methodenüberschneidung geprüft.“ |
| 11 | Hinweis, dass die Punktmasse-Schranke O((log p)²) (v2 Thm 1) nicht neu ist, aus 260 + Faktor √p folgt. | vorhanden (Kor. 5) | nein | – |

**Unklar:**
- Punkt 5: Ob die Handrechnung in v3 §9 trägt (p·TV → 0 aus 263 Thm 1 / Lemma 2.1(3) / Thm 3(1)), habe ich nicht nachgerechnet. 263 Thm 3(1) (Z. 452–458 der lokalen Kopie) gibt TV ≤ √S⁽²⁾/(2q_E). Dass das für p·TV → 0 reicht, hängt von S⁽²⁾ und q_E ≍ L^{−1/2} auf Ω_{L,k} ab. Das habe ich nicht geprüft.
- Punkt 1: Den genauen Zeitabstand („wenige Stunden“) kann ich aus den Dateien nicht belegen; er steht in v2 Z. 13 und müsste an den rStation-Zeitstempeln geprüft werden.
- Die Punkte beruhen nur auf v2 Z. 13 und Z. 79–83. Andere Stellen von v2 (z. B. Abschnitt 4–6) habe ich für C nicht herangezogen.
