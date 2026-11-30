# WALK-MOD-P — Entropieschranken für den gekoppelten affinen Walk

Grundlage: [Auftrag 80e58ec](https://github.com/konan108/collatz-h-lean/blob/80e58ec4211ea973e1424eb813b7e56e1e041b43/research/FORSCHUNGSAUFTRAG_WALK_MOD_P.md). Mechanismus: Kommutator der beiden Zweischrittwörter, arithmetische Kontrolle kleiner Frequenzen, Trunkierung und additives großes Sieb. Ebene: Endpunkt des Bernoulli-Walks bzw. Gleichverteilung auf einer Gewichtsschicht. Konkurrenz: insbesondere Eberhard–Varjú und rStation 245. Die analytischen Aussagen unten sind schriftliche Beweise; die Reichweite des Lean-Moduls ist separat ausgewiesen. Keine Prioritätsbehauptung.

## Ergebnis und Quantoren

p≥5 prim; A(x)=x/2, B(x)=(3x+1)/2 auf F_p, unabhängige Bits mit P(B)=γ, 0<γ<1 fest. Start bei 0. U bezeichnet die Gleichverteilung, d(n)=TV(Law(X_n),U), t(ε)=min{n:d(n)≤ε}, 0<ε<1 fest. Die zwei Permutationen erhalten U. Schreibe H=H₂(γ), D=max(1,γ log₂3), logarithmische Entropien in Bits.

* Alle p, alle festen γ: untere Schranke (log₂p)/H−O_{γ,ε}(√log p), obere Schranke O_{γ,ε}((log p)²).
* Alle p bei γ=1/2: obere Schranke O_ε(log p log log p).
* Für 2H>D und fast alle Primzahlen: t(ε)=(log₂p)/H+O_{γ,ε}(√log p). Präzise: In [P,2P] gilt diese Aussage bis auf o(P/log P) Ausnahmen. Numerischer Parameterbereich etwa 0,110028<γ<0,829982; die strikte analytische Bedingung ist maßgeblich.
* Für festes Gewicht gibt es eine direkte TV-Schranke für alle p auf der Skala log p=O(√n) mit hinreichend kleiner Konstante, sowie eine Entropieschranke auf der oberen Seite für fast alle p im selben offenen Dichtebereich. TV kontrolliert absolute Ereignisfehler. Eine relative Nullrest-Asymptotik benötigt weitere Präzision, etwa o(1/p) TV als hinreichende Bedingung.

## A1. Untere Seite für jede Primzahl

Ein bestimmtes Wort mit k Einsen hat Information I=−log₂ Pr(w)=nH+(k−γn)log₂((1−γ)/γ). Mit Wahrscheinlichkeit mindestens 1−η liegt |k−γn|≤c√n, c=√(γ(1−γ)/η), nach Chebyshev. Diese Wörter haben Wahrscheinlichkeit mindestens 2^(−nH−cL√n) pro Wort, L=|log₂((1−γ)/γ)|. Ihre Endpunkte liegen in einer Menge mit höchstens 2^(nH+cL√n) Elementen. Testen dieser Menge in der Ereignisdefinition des TV-Abstands liefert

    d(n) ≥ 1−η−2^(nH+cL√n)/p.

Wähle η<(1−ε)/2 und n=⌊(log₂p)/H−C√log₂p⌋ mit C ausreichend groß. Der letzte Term geht gegen null. Für γ=1/2 gilt sogar d(n)≥1−2^n/p. An der unteren Seite der relativen Schwelle (1−δ) ist der Grenzwert 1, indem man anschließend η gegen null gehen lässt.

## A2. Zweischrittoperator und uniforme Schranken

Auf nichttrivialen Frequenzen ist der Zweischrittoperator durch eine nichtnegative Matrix Q majorisiert. Schreibe e_p(x)=exp(2πix/p). Rückwärts vom Testcharakter t wählt man die Zahl K∈{0,1,2} der Einsen im nächsten Paar mit Binomial(2,γ) und springt zu 3^K t/4. Bei K=1 ergeben die beiden Ordnungen dieselbe Steigung, die Translationen 1/4 und 1/2. Ihre gemittelte Phase hat Betrag |cos(πr/p)|, mit r dem zentrierten ganzzahligen Vertreter von t/4. Die übrigen Zeilenbeiträge haben Betrag höchstens eins vor Gewichtung. Die Matrixmajorante ist folglich ein Erwartungswert gewichteter Permutationen mit Gewichten ≤1. Alle Spaltensummen sind ≤1. Diese Majorante gilt auch bei der zusätzlichen Verdrehung exp(iθK): beide gemischten Wörter haben gleiches Gewicht.

**Entweichen der Frequenzen.** Sei m=⌈log₄ p⌉. Schreibe r_j für den zentrierten Vertreter der Frequenz vor Paar j, geteilt durch 4 im Körper. Bei |r_j|,|r_{j+1}|<p/16 impliziert die Kongruenz 4r_{j+1}=3^{K_j}r_j mod p ganzzahlige Gleichheit: der absolute Wert der Differenz ist <13p/16. Wären r_0,…,r_m sämtlich klein, so folgte 4^m | r_0, weil die Dreierpotenzen ungerade sind. Dies ist bei 0<|r_0|≤p/2 unmöglich.

Spätestens bei j=m wird daher ein großes |r_j| erreicht. Diese erste Zeit hängt nur von den bereits gezogenen Paargewichten ab. Das **nächste** Gewicht K_j ist unabhängig und mit Wahrscheinlichkeit α=2γ(1−γ) gleich 1. Der Dämpfungsfaktor ist dann höchstens cos(π/16). Alle übrigen Faktoren sind ≤1. Die Zeilensummennorm von Q^(m+1) ist somit höchstens θ₀=1−α(1−cos(π/16))<1. Aus der Spaltensummenschranke und Schurs Normabschätzung folgt die euklidische Operatornorm ≤√θ₀. Restschritte kontrahieren. Für b=2(m+1) und Anfangsverteilung μ ergibt dies per Parseval und Cauchy–Schwarz

    TV(P^n μ,U) ≤ ½ θ₀^(⌊n/b⌋/2) · [p Σ_x |μ(x)−1/p|²]^(1/2).

Von der Punktmasse startet der letzte Faktor bei √(p−1). Das ergibt O(log²p). Für ein allgemeines γ ist hier die quantitative Lücke sichtbar: Pro Block von O(log p) Schritten wird nur ein konstanter Verlust nachgewiesen. Ein Startfaktor von polylog(p) statt √p reicht für das angestrebte Ergebnis.

**Fairer Start.** In der ganzen Zahl ist β₀=0 und β_{i+1}=β_i bei 0, bzw. 3β_i+2^i bei 1. Es gilt X_n=β_n/2^n mod p. Bei γ=1/2 ist Eβ_n=n2^n/4 durch Induktion. Bei festem n,k ist β injektiv: Die Parität verrät das erste Bit, und nach dessen Entfernung benutzt man die bekannte verbleibende Einsenzahl in β(bw)=2β(w)+b3^ones(w). Daher hat jede ganze Zahl höchstens n+1 Urbilder unter allen Wörtern der Länge n. Alle Wörter sind beim fairen Walk gleichwahrscheinlich.

Setze n₀=⌊log₂p⌋ und behalte β≤n₀2^n₀/(4η) für ein festes 0<η<ε/2. Die verworfene Masse ist ≤η. Pro Restklasse liegen höchstens 1+n₀2^n₀/(4ηp) mögliche ganze Zähler im Intervall. Nach Normierung der behaltenen Masse gilt p‖μ‖∞=O_η((log p)²), denn p/2^n₀≤2. Der quadratische Startfaktor ist ≤√(p‖μ‖∞)=O_η(log p). Nach O_ε(log log p) weiteren Blöcken liegt der TV-Abstand der normierten Verteilung unter ε−η. Die ursprüngliche Verteilung liegt dann höchstens ε von U entfernt. Die faire Schranke verlangt weder eine Rangannahme noch Ausnahmen unter Primzahlen.

## A3. Großsiebabschätzung für fast alle Primzahlen

Sei ν eine positive Teilverteilung auf ganzen Zahlen in [0,R] mit Gesamtmasse a. Für π_P=π(2P)−π(P) und ν_p ihre Projektion gilt

    (1/π_P) Σ_{P<p≤2P} [½‖ν_p−aU_p‖₁]²
        ≤ (R+1+4P²)/(4π_P) · Σ_j ν(j)².                      (1)

Tatsächlich ist (½‖ν_p−aU_p‖₁)² ≤ ¼ Σ_{1≤t<p}|Σ_j ν(j)e_p(tj)|². Die reduzierten Brüche t/p sind modulo eins im Abstand mindestens (2P)^−2 getrennt. Das additive große Sieb ergibt (1). Der Faktor 2^(−n) im tatsächlichen Walk permutiert nur die Reste. Die Annäherung der ganzen Verteilung an U kostet zusätzlich höchstens 1−a in TV.

Schreibe S_i für die Einsenzahl in den ersten i Bits. Trunkiere auf G={max_{0≤i≤n}|S_i−γi|≤C√n}. Nach Kolmogorovs Maximalungleichung ist Pr(Gᶜ)≤γ(1−γ)/C². Für jedes behaltene Wort gilt

    β = Σ_{0≤i<n, bit_i=1} 2^i 3^(S_n−S_{i+1}) ≤ n 2^(Dn+2C log₂(3)√n).

Seine Wahrscheinlichkeit ist höchstens 2^(−Hn+LC√n). Wegen der Injektivität bei festem Gewicht ist ‖ν‖∞≤(n+1)2^(−Hn+LC√n); und Σν²≤‖ν‖∞. Sei n=⌈(log₂P)/H+B√log₂P⌉. Wenn D<2H, ist R=o(P²) für alle festen B,C. Wähle zuerst C mit Verlust <ε/2, danach B mit BH>LC/√H. Mit π_P asymptotisch P/log P geht die rechte Seite von (1) gegen null: die verbleibenden Potenzen von log P werden durch 2^(−c√log P) geschlagen. Markov gibt d_p(n)≤ε für alle bis auf o(π_P) Primzahlen dieses Intervalls. Zusammen mit A1 ergibt das die behauptete Lage und obere Fensterbreite. Der Wechsel von log₂P zu log₂p kostet O(1). Dies beweist weder ein Gaußprofil noch eine passende untere Schranke für die Breite. An den Endpunkten D=2H oder darüber liefert diese Rechnung keine solche Folgerung.

## A4. Feste Einsenzahl

**Alle Primzahlen, schwächere Skala.** Wähle γ=k/n in einem festen kompakten Teilintervall von (0,1). Die massengewichtete Fouriertransformierte von Law(X_n | S_n=k) gewinnt man durch Integration des verdrehten Bernoulli-Operators gegen exp(−ikθ) dθ/(2π). Auf allen Nichtnullfrequenzen gilt die A2-Operatornorm gleichmäßig in θ. Minkowski, Fourierinversion in der Gewichtszahl und die Binomialmasse b_k=Pr(S_n=k) ergeben

    TV(Law(X_n | S_n=k), U_p) ≤ √(p−1) θ₀^(⌊n/b⌋/2) / (2 b_k).

Hier ist b_k ≳ n^(−1/2) gleichmäßig (Stirling). Somit gilt Konvergenz für alle p mit log p≤c√n und ausreichend kleinem c abhängig vom kompakten γ-Intervall. Mit kleinerem c folgt sogar p·TV→0 (relative Kontrolle einer einzelnen Restklasse). Ein unverdrehter TV-Satz allein gibt diese Konditionierung nicht. Für die Annahme einer Primzahl p|2^n−3^k aus 245 ist außerdem zu beachten, dass eine Aussage über fast alle p gerade diese dünne Teilermenge verfehlen kann.

**Entropieskala für fast alle p.** Sei k/n=α, mit α→γ und 2H(γ)>D(γ). Wähle P=P_n→∞ mit nH(α)≥(1+δ)log₂P und nD(α)≤(2−δ')log₂P für feste δ,δ'>0. Diese Voraussetzungen lassen Intervalle unmittelbar jenseits der Entropiezeit zu. Konditioniere Bernoulli(α) auf S_n=k. Die Masse eines einzelnen Wortes ist jetzt 1/C(n,k). Behalte max_i|S_i−αi|≤n^(2/3). Die unbedingte Ausfallwahrscheinlichkeit ist nach Hoeffding und Vereinigungsabschätzung ≤2n exp(−2n^(1/3)); Division durch b_k=Ω(n^−1/2) erhält o(1). Dann R≤n2^(nD(α)+O(n^(2/3)))=o(P²). Injektivität liefert Σν²≤1/C(n,k)≤(n+1)2^(−nH(α)). Aus (1) folgt TV→0 für fast alle p in (P,2P], im Sinne verschwindender Anteile für jede feste Toleranz. Auf der unteren Seite gilt elementar TV≥1−C(n,k)/p. Dies sind Schichtverteilungen; bei Variation von n ändert sich auch die Konditionierung.

## A0. Quellen und Abgrenzung

| Quelle | Was auf diesen Walk übertragbar ist |
|---|---|
| [Chung–Diaconis–Graham / Eberhard–Varjú](https://arxiv.org/abs/2003.08117) | Fester Multiplikator, additive Innovation. Der Großsiebmechanismus und die Halbentropieschwelle motivieren A3. Hier hängen Translation und Steigung am selben Bit; typisch beschränkte Zähler und schichtweise Injektivität liefern die walk-spezifischen Eingaben. |
| [Breuillard–Varjú](https://arxiv.org/abs/1909.09053) | Fester Multiplikator, typische Multiplikatoren und Primzahlen, Hauptcutoff unter Zahlkörper-RH. Unser A3 mittelt nur über Primzahlen, ohne diese Hypothese. |
| [Hildebrand 1993](https://www.jstor.org/stable/i313023), [Hildebrand 2022](https://arxiv.org/abs/2007.09126) | Der symmetrisierte Prozess der jüngeren Arbeit zieht additive Innovation und Multiplikator unabhängig. Die Abschätzung O(log² p) dort entscheidet den gekoppelten Walk hier nicht. Die 1993er Arbeit ist ein Prioritätsprüfpunkt; keine vollständige MathSciNet- oder Volltext-Abnahme. |
| [Lindenstrauss–Varjú](https://arxiv.org/abs/1409.3564) | Spektrallücken über den linearen Anteil in höherer Dimension. Ein solcher Input ist im obigen elementaren Fourierbeweis nicht vorausgesetzt. |
| [Tao](https://arxiv.org/abs/1909.03562), [rStation 211](https://rstation.ai/problems/collatz/papers/211) | Tao untersucht ternäre Syracuse-Offsets; 211 verwendet eine gemeinsame Mischung als Hypothese für ein anderes Pfadereignis. Keines der hier benötigten Großsiebresultate wird aus (J) abgeleitet. |
| [rStation 245](https://rstation.ai/problems/collatz/papers/245) | Schichtzählung, Nullrest und feste Moduln. Die z-Verdrehung und der gemischte Zweischritt sind Vorarbeiten. TV=o(1) und relative Nullrestkontrolle sind verschiedene Zielgrößen. |
| [Lagarias, Bibliographie](https://arxiv.org/abs/math/0309224), [Fortsetzung](https://arxiv.org/abs/math/0608208) | Überblick zu älteren stochastischen Modellen. Zeitlich und thematisch keine vollständige Prioritätsprüfung. |
| [Montgomery–Vaughan, The Large Sieve, §19.1](https://personal.science.psu.edu/rcv4/571s25/montgomery-vaughanII.pdf) | Klassische additive Großsiebungleichung für getrennte Frequenzen in (1). |

Die Rechnung belegt keinen „ersten Cutoff“ der Literatur. Auch eine finite Messreihe ohne Ausreißer kann die Abwesenheit asymptotischer Ausnahmeprimzahlen nicht entscheiden.

## A5. Vollzensus und Randprofile

`verification/walk80_census.csv` enthält alle 78.496 Primzahlen von 5 bis 1.000.000 bei γ=log(2)/log(3) (binary64-Eingabe 0.6309297535714574). t75,t25,t05 sind die ersten Zeiten unter den TV-Schwellen 0,75, 0,25 und 0,05 einschließlich Gleichheit. Die letzte Spalte ist der kleinste gemessene Abstand zu einer dieser Schwellen bis t05.

| Primintervall | Anzahl | Median t25/log₂p | Maximum | Median t05−t75 |
|---|---:|---:|---:|---:|
| [5, 1.000) | 166 | 1,323 | 1,883 | 9 |
| [1.000, 10.000) | 1.061 | 1,266 | 1,404 | 9 |
| [10.000, 100.000) | 8.363 | 1,231 | 1,345 | 10 |
| [100.000, 1.000.000] | 68.906 | 1,211 | 1,396 | 10 |

Kleinster beobachteter Schwellenabstand im Vollzensus: 2,08988·10⁻⁷. Die Werte sind Gleitkommarechnungen ohne Intervallzertifikat. Der Code berechnet die Verteilung des ganzzahligen Zählers; die Multiplikation mit 2^(−n) permutiert die Reste. Die Kontrollroutine prüft sämtliche Primzahlen auf Vollständigkeit, die ersten 100 Profile durch direkte Vorwärtsiteration der beiden ursprünglichen Zweige und drei faire Profile durch exakte Ganzzahlarithmetik.

`verification/walk80_window.csv` enthält weitere 40 Rand- und Vergleichsprofile (fünf Primzahlen, acht γ). Bei p=1.000.003 ergeben sich für t05−t75 bei γ=0,01; 0,05; 0,1; 0,5; 0,8; 0,9; 0,95; 0,99 die Breiten 434, 89, 44, 8, 22, 45, 89, 434. Die Konstanten sind stark γ-abhängig. Bei den äußersten Gewichten ist die Primzahlreichweite zu klein für eine belastbare Fensterasymptotik. Die O(√log p)-Aussage in A3 ist eine obere Schranke für feste Toleranzen und typische Primzahlen im bewiesenen Parameterbereich.

Reproduktion ab Repositorywurzel:
```sh
g++ -O3 -march=native -fopenmp -std=c++17 research/walk_mod_p/census_fast.cpp -o /tmp/walkcensus
OMP_NUM_THREADS=8 /tmp/walkcensus 1000000 0.6309297535714574 > verification/walk80_census.csv
# Einzelnes Profilpanel; Ausgabeformat wie im Zensus.
/tmp/walkcensus 1000003 0.01 sample
python3 research/walk_mod_p/check_census.py
```

## A6. Lean und Prüfstatus

Eigenständiges Lake-Paket in `research/walk_mod_p/lean/`, Lean 4.37.0-rc1, aufbauend auf der 245-Basis `c8e2214e914f566391da540472e01fcb836aeed9`. Der Default-Build dieses Pakets und der des gepinnten 245-Projekts liefen erfolgreich. Die sechs Einträge in `verification/walk80_axioms.txt` verwenden nur propext, Classical.choice und Quot.sound.

* `entropy_lower` ist die endliche, nichtasymptotische A1-Schranke für ein beliebiges Endpunktabbild, mit reeller Bernoulli-Wortmasse, expliziter Varianz und Entropie in natürlichen Logarithmen. Die Hypothese `close` ist die obere TV-Ereignisungleichung. `countMean_words` bindet die verwendete Binomialrekursion an das Wortmodell von 245.
* `conditional_slice` berechnet die konditionierte Ereigniswahrscheinlichkeit als Anzahl der Trefferwörter geteilt durch den Binomialkoeffizienten. `beta_injective_on_weight` beweist die arithmetische Voraussetzung für das Sieb.
* Die asymptotische Umformung von A1, die Fourierabschätzung, Großsiebungleichung und die analytischen Mischzeitschranken aus A2–A4 sind in diesem Paket nur schriftlich bewiesen. Für sie stehen Lean-Formalisierung und unabhängiges Fachreview aus. Das allgemeine Alle-Primzahlen-Ziel C bleibt offen.

```sh
cd research/walk_mod_p/lean
lake build
lake env lean AxiomReport.lean
```
