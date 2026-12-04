# Z6 · Evertse-Talschranke für kurze Fenster

Stand 02.12.2026, aktualisiert 05.12.2026 (T4 nach Volltext von rStation 190, T5 mit Schwellenwert, T6). Basis ee7f5c7345f75f4a71fab46818cb650d6c5637a1. Herkunft der Idee: Evertse-Kettenidee aus rStation 267, eingebracht am 02.12.2026.

**Mechanismus / Ebene / Frage / Konkurrenz**

Evertse, Theorem 2(14) / offene ganzzahlige H-Spur ab einem Tal / ergibt die Spurgleichung eine mit der Fenstertiefe wachsende Untergrenze am Zyklusminimum? / rStation 190 ist der engste Vorläufer und verwendet denselben lokalen Faktor bereits für Dimerfenster.

## Ergebnis

Für eine positive legale Vorwärtsspur vom Tal $x$ zum Endwert $y$, mit Zweierexponent $p$ und $d-1$ B-Schritten, liefert Evertse für $0<\eta<1$ eine Konstante $c_{d,\eta}>0$ mit

$$
x\ge
\left(c_{d,\eta}2^{v_2(y)}\right)^{1/(1+\eta)}
2^{p(1-\eta)/(1+\eta)}
(y/x)^{-\eta/(1+\eta)}.
\tag{1}
$$

Die Herleitung braucht keine Laufobergrenze und keine Vermutung über Zyklen. Die Konstante aus dem klassischen Beweis ist ineffektiv und nur dimensionsweise gegeben. In der allgemeinen Satzfassung wächst ihr Kehrwert für festes $\eta$ mindestens exponentiell in $d$. Der Transfer liefert damit keine ausreichende Untergrenze für die kurzen Fenster aus H4 mit wachsender Termzahl.

## T1 · Bestanden — genaue Fassung

[Evertse (1984), Theorem 2, Ungleichung (14), gedruckte S. 228](https://www.numdam.org/item/CM_1984__53_2_225_0.pdf), über $\mathbb Q$ mit $S=\{\infty,2,3\}$. Für eine primitive ganzzahlige Liste $z_1,\ldots,z_d$ ohne verschwindende nichtleere Teilsumme, $Z=\sum_j z_j$ und $H=\max_j|z_j|$ gilt in der Spezialisierung $T=S$

$$
\operatorname{rough}_{2,3}(Z)
\prod_j\operatorname{rough}_{2,3}(z_j)
\ge c^{(S)}_{d,\eta} H^{1-\eta},
$$

wobei $\operatorname{rough}_{2,3}(n)=|n|/(2^{v_2(n)}3^{v_3(n)})$ für $n\ne0$. Das ist die Fassung von [rStation 140, §3.1, (11)](https://rstation.ai/problems/collatz/papers/140/v1). Die Koordinaten selbst dürfen Primfaktoren außerhalb von $\{2,3\}$ haben. Die positive Konstante hängt bei festem Körper und festen Stellen nur von $d,\eta$ ab. Die Primärquelle beweist die Existenz für festes $d$ mittels Teilraumsatz und Induktion über die Dimension. Der Beweis gibt keine effektive asymptotische Kontrolle in $d$.

Für die Vorwärtsspur ist $T=\{2\}$ günstiger. In dieser Spezialisierung lautet die Ungleichung

$$
\left(\prod_j\operatorname{rough}_{2,3}(z_j)\right)
\frac{|Z|_2}{\max_j|z_j|_2}
\ge c_{d,\eta} H^{-\eta}.
$$

Beide Konstanten bezeichnen jeweils einen unteren Faktor. Bei der Schreibweise mit einem Verlust $C$ entspricht dies $C=1/c$.

## T2 · Bestanden — Anwendung auf die Spurgleichung

Für das Vorwärtswort $V$ vom Tal $x$ zum Endwert $y$ setze $p=p(V)$, $q=q(V)$. Für den $i$-ten B-Schritt seien $P_i,Q_i$ die Exponenten seines strikten Präfixes. Die Spurgleichung lautet

$$
\underbrace{3^q x}_{a_0}+
\sum_{i=1}^{d-1}\underbrace{2^{P_i}3^{q-Q_i-2}}_{a_i}
-\underbrace{2^p y}_{S_V}=0.
$$

Die B-Terme sind $\{2,3\}$-Einheiten und haben Rough-Anteil $1$. Der Startterm hat Rough-Anteil $\operatorname{rough}_{2,3}(x)$ und der Endterm $\operatorname{rough}_{2,3}(y)$. Ihre Zweierbewertungen lauten der Reihe nach $v_2(x)$, $P_i$ und $p+v_2(y)$. Das Wort beginnt am Tal mit B. Daher ist $x$ ungerade und $P_1=0$. Der gemeinsame Teiler der positiven Koordinaten ist genau $g=3^\ell$, wobei $\ell$ die Zahl der A-Schritte nach dem letzten B ist. Der erste B-Term ist eine reine Dreierpotenz, der letzte B-Term hat Dreierbewertung $\ell$, und alle anderen Terme haben mindestens diese Dreierbewertung. Damit ist der Vektor der $a_i/g$ primitiv. Die Division ändert die Rough-Anteile und Zweierbewertungen nicht. Es gelten

$$
Z=\frac{2^p y}{3^\ell},\qquad \frac{2^p y}{d\,3^\ell}\le H\le\frac{2^p y}{3^\ell}.
$$

Beispiel $V=BA$, $x=519$. Die Spur lautet $519\mapsto584\mapsto438$. Hier sind $p=5$, $q=3$, $d=2$, die Listenterme $14013,3,-14016$ und ihre Zweierbewertungen $0,0,6$. Der primitive positive Vektor ist $(4671,1)$, seine Summe $4672$ und die Rough-Anteile von $x,y$ sind $173,73$.

## T3 · Bestanden — Teilsummen und Höhenabschätzung

Jede nichtleere Summe der positiven Koordinaten ist positiv. Nimmt man den negativen Endterm hinzu, ist jede echte Teilsumme, die ihn enthält, strikt negativ. Die einzige verschwindende Summe ist die gesamte Spurgleichung. Die Kollision $v_2(x)=P_1=0$ tritt am B-Start immer auf. Evertse wird auf die positive Liste angewandt, für die Positivität die Teilsummenbedingung sichert.

Mit $T=S$ folgt zunächst

$$
xy\ge c^{(S)}_{d,\eta}\left(\frac{2^p y}{d\,3^\ell}\right)^{1-\eta}.
$$

Für beliebige kurze Fenster ist $y\asymp x$ keine Voraussetzung. Setzt man $R=y/x$ ein, ergibt sich nach Umstellen $x^{1+\eta}$ auf der linken Seite. Der Exponent $(1-\eta)/(1+\eta)$ ist mindestens $1-2\eta$. In der Spezialisierung $T=\{2\}$ gilt $\max_j|z_j|_2=1$ wegen des ersten B-Terms. Damit folgt

$$
x\,2^{-p-v_2(y)}\ge c_{d,\eta}H^{-\eta}
\ge c_{d,\eta}(2^p y)^{-\eta}.
$$

Das ist (1). Sogar ohne Endpunktvergleich gilt $R\le(5/4)^{d-1}\le(5/4)^{p/3}$, weil auf positiven ganzzahligen Zuständen $B(u)/u\le5/4$ und A kontrahiert. Für festes $d$ und kleines $\eta$ bleibt also ein positiver Zweierexponent in (1). Die Aussage gilt für offene Vorwärtsfenster.

## T4 · Nicht bestanden — engster Vorläufer, Volltext geprüft

Stand 05.12.2026: Der Volltext von [rStation 190 v1](https://rstation.ai/problems/collatz/papers/190/v1) liegt im Repo vor ([paper/rstation-190-v1.md](https://github.com/konan108/collatz-h-lean/blob/paper/run-conditioned-floors/paper/rstation-190-v1.md) auf Branch `paper/run-conditioned-floors`, Commit `b825bcf`). Geprüft wurden Abschnitt 1.3, §2 (Lemma 2.1, Lemma 2.2, Theorem 1), §3 (Theorem 2), §6 und die Referenzen.

- **Dieselbe Spezialisierung.** Theorem 1 wendet Evertses Ungleichung für {∞, 2, 3} auf Dimerfenster an, mit dem Faktor $|Y_k|_2/\max|X_j|_2$ und der Teilsummenbedingung aus der 2-adischen Wachstumsstruktur (Lemma 2.2). Der Ertrag ist $(\log_2 9)A+2B\le H_0+g_2U+o(H_0+U)$ mit $H_0=\log_2(x_0+5)$, $g_2=\log_2(9/8)$. Damit ist die Methode auf Dimerfenstern besetzt.
- **Gruppierung der Zwischenstücke.** Lemma 2.2 fasst jede unmarkierte Lücke zu einem Koeffizienten $n_i$ mit $0<|n_i|\le 6\cdot 2^{D_i}(9/8)^{p_i}$ zusammen. Das kostet pro markiertem Term $\log_2 6<3$ Bit. Die Notiz lässt dagegen alle B-Terme einzeln stehen.
- **Warum 190 den Verlust vermeidet.** Die Anzahl der Terme ist durch $k\le r+s$ beschränkt. Die Evertse-Konstante $c_{k,\varepsilon}$ ist ineffektiv und geht nur als $O_{r,s}(1)$ und als $o(H_0+U)$ in das Ergebnis ein. Ein Verlust, der mit $k$ wächst, wird dort also nicht ausgewiesen.
- **Wachsende Dimension in 190.** §3, Theorem 2 arbeitet mit Fenstern aus höchstens $m$ Kreisen, also $d\le m+1$. Die Höhenskala wird so gewählt, dass $j\ge 2048(m+1)^2$ gilt. Damit wird der $d$-abhängige Ordnungsaufwand von der Höhe absorbiert, nicht die Evertse-Konstante. Die Wahl $m\asymp\log\log D$ liefert $L\ge c(\log D)(\log\log D)$.
- **Autoren zur Grenze.** §6, Punkt 1 nennt eine unbedingte untere Schranke für $Q_{\min}$ über alle Tiefen $L$ ausdrücklich als offen. Die Autoren nennen die Gründe: Die Teilraum-Schranken lassen $\exp(O(L/\ln L))$-Wachstum zu, und Dichteschranken kontrollieren das Zylindermaß, nicht die kleinste Darstellung.

Damit ist die Dimer-Variante mit beschränkter Termzahl belegt. Offen bleibt genau das, was T5 anspricht: eine effektive Konstante für geordnete H-Summen mit wachsender Termzahl.
- [rStation 267 v1, §§2–4 und §6](https://rstation.ai/papers/collatz_267) benutzt Theorem 2(14) auf Ketten von Fourier-Dreiecken. Dort macht eine Bewertungstrennung die Teilsummenbedingung überprüfbar. [rStation 30, Anhang A, Lemma A.1](https://rstation.ai/problems/collatz/papers/30) behandelt mit Schlickewei eine feste Zahl solcher Dreiecke. [rStation 266 v1, §§3 und 8](https://rstation.ai/problems/collatz/papers/266) lokalisiert Ausnahmeskalen für Konzentrationsresultate mittels quantitativen Teilraumsatzes in Dimension zwei. 266 und 267 wurden anhand der bereitgestellten Volltexte geprüft, bei 30 anhand der abrufbaren Fassung mit Anhang A.
- [rStation 71](https://rstation.ai/problems/collatz/papers/71) und [77, Theoreme A–C](https://rstation.ai/problems/collatz/papers/77/v1) geben Zyklusausschlüsse unter uniformen, mit der Tiefe wachsenden Talschranken an. (1) verifiziert diese Voraussetzungen nicht.
- Die Abgrenzung bezieht sich auf die geprüften Fundstellen. Paper 190 ist der engste Vergleich für die Methode auf Dimerfenstern.

## T5 · Nicht bestanden — Dimensionsverlust

Damit (1) eine notwendige Höhenobergrenze $X_{\max}$ schlägt, reicht ohne den Zusatzgewinn $2^{v_2(y)}$ die Bedingung

$$
(1-\eta)p-\eta\log_2 R-\log_2(1/c_{d,\eta})
>(1+\eta)\log_2 X_{\max}.
$$

Am Zyklusminimum kann man die Schranke $(2q_\mathrm{Zyklus})^{14.3}$ aus [HeightPropFloor.lean](../../Collatz/HeightPropFloor.lean) einsetzen. In Regimen mit $q_\mathrm{Zyklus}=O(r)$, etwa bei global beschränkten Lauflängen, ist dies $O(r^{14.3})$ für $r$ Laufpaare. Für das von [HeightPropGap.lean](../../Collatz/HeightPropGap.lean) gelieferte einzelne kurze B-Fenster allein folgt $q_\mathrm{Zyklus}=O(r)$ nicht. Zudem liefert der dortige Existenzsatz ein Fenster irgendwo im Wort. Ein unterer Startwert für dieses Fenster lässt sich erst nach einem zusätzlichen Argument am globalen Minimum einsetzen.

**Feste Dimension.** Ein Fenster aus $h+1$ Laufpaaren mit $k<K$ hat höchstens $(h+1)(K-1)$ B-Schritte. Bei festem $h,K$ ist also $d$ beschränkt. Startet der Abschnitt am Zyklusminimum, so gilt $R\ge1$. Aus $R\le(5/4)^{d-1}(3/4)^{\#A}$ folgt dann auch $\#A=O(d)$, selbst wenn A-Läufe nicht explizit beschränkt sind. Somit bleibt $p$ beschränkt. Eine daraus gewonnene konstante Untergrenze übertrifft keine mit der Zykluslänge wachsende Obergrenze.

**Wachsende Dimension.** Bereits bei fester Laufgrenze $K$ und $h\asymp\log r$ wächst $d$ mit $h$. Setzt man die H4-Schwelle $K_0(m,h)=\lceil143m\,53^h/(30\,42^h)\rceil$ ein, ist die zulässige Termzahl bis zu $(h+1)(K_0-1)+1$ erheblich größer. Bei festem $h$ wächst diese H4-Schwelle bereits mit $m=\lceil\log_2(2q_\mathrm{Zyklus})\rceil$. Ein subexponentieller Verlust wäre in geeigneten Regimen ausreichend, sofern die übrige Exponentenreserve groß genug ist. Auch ein linearer Verlust in $\log_2(1/c_{d,\eta})$ könnte bei hinreichend kleiner Rate tragbar sein.

**Ein Hindernis für subexponentielle uniforme Konstanten.** Für $d\ge2$ ist der positive primitive Vektor

$$
(1,3,3\cdot4,\ldots,3\cdot4^{d-2})
$$

zulässig. Seine Summe ist $4^{d-1}$, seine Höhe $H=3\cdot4^{d-2}$, alle Rough-Anteile einschließlich der Summe sind $1$. Für die beste mögliche Konstante der allgemeinen $T=S$-Fassung folgt $c^{(S)}_{d,\eta}\le(3\cdot4^{d-2})^{-(1-\eta)}$. Für $T=\{2\}$ ist die linke Seite $4^{-(d-1)}$. Daher gilt

$$
c_{d,\eta}\le(3/4)^\eta 4^{-(1-\eta)(d-1)}.
$$

Für festes $0<\eta<1$ wächst der Kehrwert beider allgemeinen Konstanten mindestens exponentiell in $d$. Das Beispiel nutzt allgemeine Vektoren des Satzes. Eine bessere Konstante auf der eingeschränkten H-Familie und eine hinreichend kleine exponentielle Verlustrate bleiben offen.

**Schwellenwert pro Term (Rechnung dieses Updates).** Sei $\lambda$ der Verlust in Bit je Term, also $\log_2(1/c_{d,\eta})\le\lambda(d-1)$. Auf der H-Familie gilt $p\ge 3(d-1)$, weil jeder B-Schritt drei Halbierungen erzeugt. Ferner ist $\log_2 R\le(d-1)\log_2(5/4)$. Logarithmieren von (1) gibt

$$
(1+\eta)\log_2 x\ \ge\ (d-1)\big[\,3(1-\eta)-\lambda-\eta\log_2(5/4)\,\big]+\text{(nicht negative Terme)}.
$$

Die rechte Klammer ist für $\lambda<3(1-\eta)-0{,}33\,\eta$ positiv. Ein effektiver Verlust unter etwa 3 Bit je B-Term auf der H-Familie würde also eine lineare Untergrenze $\log_2 x\gg d$ für das Tal liefern. Das ist das Ziel, das T5 offen lässt. Das Gegenbeispiel mit etwa 2 Bit je Term liegt darunter, gehört aber nicht zur H-Familie, weil dort die Zweierexponenten gleich sind. Der quantitative Teilraumsatz und der [Satz von Evertse–Schlickewei–Schmidt](https://annals.math.princeton.edu/2002/155-3/p04) liefern Schranken für Anzahlen von Unterräumen bzw. Lösungen. Für (1) braucht man Kontrolle der Größe oder Lage der Ausnahmen. Diese folgt aus einer Anzahl allein nicht.

### Endlicher Abgleich mit der K=3-Suche

Die ersten vier gefilterten Zeugen wurden mit [z6_k3_suche.py](../skripte/h4/z6_k3_suche.py) erneut bestimmt. Für $h=6$ wurde der dokumentierte Zeuge direkt vorwärts geprüft. $p$ und $d$ zählen allein die rechte Fensterhälfte. Die negativen Logarithmen in der letzten Spalte zeigen, dass diese Zeugen keine Vorwärtsfenster ab einem globalen Zyklusminimum sind.

| $h$ je Seite | $x$ | $p$ | $d$ | $\log_2(x)/p$ | $\log_2(y/x)$ |
|---:|---:|---:|---:|---:|---:|
| 2 | 1943871 | 13 | 4 | 1,607 | −0,320 |
| 3 | 2552702823 | 18 | 5 | 1,736 | −0,565 |
| 4 | 227507092071 | 25 | 6 | 1,509 | −1,226 |
| 5 | 65678033389887 | 32 | 7 | 1,434 | −1,886 |
| 6 | 22773654436759143 | 39 | 10 | 1,393 | −0,961 |

Die Legalisierung erfolgte ganzzahlig, die dargestellten Logarithmen sind gerundet. Das Verhältnis liegt in diesen fünf Fällen oberhalb von $1-2\eta$. Die Tabelle misst die Höhe zweiseitiger Zeugen gegen den rechten Exponenten. Sie liefert keine Abschätzung für $c_{d,\eta}$ bei wachsendem $d$. Für $h=7$ ist nur die bereits dokumentierte Suchgrenze $10^{19}$ vorhanden.

## T6 · Nicht begonnen

T4 und T5 sind für den vorgeschlagenen Transfer nicht bestanden. Der Befund bleibt als Barriere dokumentiert. Die Vorwärtsrechnung gibt einen expliziten Zielwert für die benötigte Konstante. Ein tragfähiger Folgeschritt müsste entweder eine Verlustrate unter etwa 3 Bit je B-Term speziell für die geordneten H-Terme nachweisen (Schwelle siehe T5) oder die wachsende Zahl von B-Termen durch Gruppierung reduzieren und zugleich die Rough-Anteile der Gruppensummen kontrollieren.
