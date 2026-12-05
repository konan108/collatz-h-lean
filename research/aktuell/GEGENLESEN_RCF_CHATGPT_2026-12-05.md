# Gegenlesen vor rStation-Einreichung · RCF

**Prüfstand** · konan108/collatz-h-lean, paper/rcf-v1, fc4d305c6717e3bb3f6730b822224b68cfd23aa4

**Datum** · 5. Dezember 2026

**Urteil** · Überarbeiten vor Einreichung. Satz 3.1 und der Beweis von Satz 4.1 unter (R) tragen. Auch die universelle Schranke von Prop. 5.4 trägt. Die Deutung von Tabelle 2 als Evidenz für die Schwelle von Prop. 5.3 ist der gravierendste Fehler.

Ich habe Manuskript, Abstract, beide Prüfskripte, TSV, den lokalen Volltext von Paper 190 v1, den Neuheitsbefund, die HeightProp-Dateien und den Axiombericht am Prüfcommit herangezogen. Beide Python-Skripte liefen erfolgreich. Die Ausgabe für p ≤ 60 stimmt bytegenau mit der TSV überein. Für Lean habe ich die Deklarationen im Quelltext und den erfolgreichen CI-Lauf für den Prüfsnapshot abgeglichen. Einen eigenen Lean-Build und den Inhalt des CI-Artefakts habe ich nicht geprüft.

## A · Mathematik und Reproduzierbarkeit

### A1 · Satz 3.1, §1 und Abstract · Formulierung

Der Satz stimmt. Aus der B-Identität und der Teilerfremdheit von 8 und 9 folgt $8^k\mid x+1$. Da $x+1>0$, gilt $x+1\ge8^k$, also $y+1\ge9^k$. Die Steigung $(9/8)^k\ge1$ gibt $y\ge x$. Aus der A-Identität folgt $4^l\mid y$, und aus $y>0$ folgt $4^l\le y$. Da $-(1-\alpha)<0$, ergibt sich $4^{-l(1-\alpha)}\ge y^{-(1-\alpha)}$ und somit $x'\ge y^\alpha\ge x^\alpha$. Induktion ab dem ersten Folgetal gibt den Exponenten $\alpha^e$. Da die Basis größer als 1 ist und $0<\alpha<1$, ist $\alpha^e\ge\alpha^h$ für $e\le h$ die richtige Richtung.

Für $e=0$ gilt $8^K-1\ge6^K$, weil $8^K>6^K$ und beide ganzzahlig sind. Die Abkürzung zu $9^\alpha\le6$ lässt sich exakt ausführen. $3^5<2^8$ gibt $\alpha<4/5$, und $9^{4/5}<6$ folgt aus $3^3<2^5$ durch Potenzieren mit 5. Die letzte Ungleichung verwendet $h\ge1$ und damit $\alpha^h\le\alpha$. Numerisch ist $9^\alpha\approx5.7045$.

**Korrektur** · Im Beweis die Zwischenrechnung angeben. Im Abstract und in §1 „at forward block distance at most $h$“ schreiben. „Within $h$ blocks“ und „at block distance“ können auch rückwärts gelesen werden. §8 hat zudem einen **Fehler** bei „decreases doubly exponentially“. Für festes $K$ gilt $F(h)=\exp(\log(9^K-1)\alpha^h)\to1$, und $F(h)-1\sim\log(9^K-1)\alpha^h$ fällt exponentiell. „The logarithm of the floor decays geometrically in $h$“ ist präzise.

### A2 · Satz 4.1, Kor. 4.2 und Prop. 4.4 · Beweisschritte geprüft

Cyclic covering erlaubt, die endliche Blockliste periodisch fortzusetzen und Satz 3.1 auf jedes $x_i$ anzuwenden. Mit $u_i=(1-(8/9)^{k_i})/x_i$ gilt $0<u_i<1/x_i$ und $0<\log(1+u_i)<u_i$. Die beiden log-Verhältnisse teleskopieren. Die Summe der linearen Teile ist $b\log(9/8)+a\log(3/4)=q\log3-p\log2$. Daher ist $\Lambda=\sum_i\log(1+u_i)$ positiv und strikt kleiner als $n/T$. Aus $n\le b$, $p-q=b+a>0$, $2q-p=b>0$ und $p\ge5$ folgen $M=p$, $n\le M$, $p\le2q$ und die Anwendbarkeit von (R). Also $T<nM^{13.3}\le(2q)^{14.3}$.

Für Kor. 4.2 gilt $9^K-1\ge8^K$ ganzzahlig und $\alpha\ge42/53$ über $3^{53}\ge 4^{42}$. Also $\log_2 F\ge 3K(42/53)^h\ge14.3m\ge14.3\log_2(2q)$. Die sechs Schwellenwerte wurden reproduziert. Für Prop. 4.4 liefert das Negieren der Abdeckung ein Fenster mit Endindex $i$ und Rückabständen $0,\ldots,h$. $143\cdot53>180\cdot42$ und $53/42>1$ liefern $K_0\ge6m$.

**Formulierung/Korrektur** · $K,h,m$ als ganze Zahlen ausweisen. Bei $h\ge n$ Fenster modulo $n$ mit Wiederholungen lesen. „Typical cycle candidates“ in §§4 und 8 streichen oder eine explizite Kandidatenverteilung definieren. Für wirkliche Zyklen gilt $0<a/b-\theta<1/(T(2-\log_2 3)\log 2)$, weil $n\le b$. Die Annäherung an $\theta$ folgt für $T\to\infty$ (etwa entlang einer hypothetischen Folge paarweise verschiedener Zyklen). Das Verhältnis zweier Summen bestimmt keine Verteilung der B-Lauflängen.

### A3 · Bem. 4.3 und §8 · Fehler in der Quellenbeschreibung, unnötiger Zuschlag

Die Originalquelle schreibt in Lemma 12 für nichttriviale Zyklen des Shortcut-Collatzoperators mit $K$ ungeraden und $L$ geraden Zuständen
$$
\Lambda=(K+L)\log 2-K\log 3>\exp[-13.3(0.46057+\log K)].
$$
Der Beweis setzt $u_0=0$, $u_1=K+L$, $u_2=-K$ in die Proposition auf Rhin S. 160 ein und verwendet Lemma 8 zur Umrechnung von $K+L$ auf $K$. Der dort eingesetzte Quotientenvergleich beruht auf dem im Artikel verwendeten verifizierten Zyklusminimum $X_0$. Lemma 12 ist eine Aussage über diese Zyklen, keine Aussage mit Absolutbetrag für beliebige Koeffizientenpaare. Die allgemeine Form (R) ist mit der von Simons–de Weger beschriebenen Verwendung der Rhin-Proposition vereinbar. Der Originalwortlaut von Rhin S. 160 ist **nicht geprüft**, da die Verlagsseite nur die Vorschau zugänglich machte. Eine öffentlich zugängliche Abschlussarbeit transkribiert die Form mit $M^{-13.3}$. [Simons–de Weger, §5, Lemma 12](https://www.impan.pl/shop/en/publication/transaction/download/product/82263), [Rhin, Verlagsseite](https://link.springer.com/chapter/10.1007/978-1-4757-4267-1_11), [Transkription, Prop. 2.7.2](https://amslaurea.unibo.it/6334/1/Collatz.pdf#page=73)

Der Vergleich der **rechten Seiten** im Manuskript ist richtig. Setze $\delta=\log_2 3$ und $\beta=e^{0.46057}$. Für $p\ge\beta q$ ist $(\beta q)^{-13.3}\ge p^{-13.3}$. Für $\delta q<p<\beta q$ beträgt der Verlustfaktor $(\beta q/p)^{13.3}<(\beta/\delta)^{13.3}\approx1.0001230565<1.0002$.

**Korrektur** · Die allgemeine Lean-Prämisse und das Zykluskorollar getrennt zitieren. Der Faktor ist für den Satz entbehrlich. Der Lift aus §2 liefert einen nichttrivialen Shortcut-Zyklus mit $K=q$ und $K+L=p$. Jedes ungerade Syracuse-Glied mit Bewertung $e$ trägt eine ungerade und $e-1$ gerade Shortcut-Iterationen bei. Lemma 12 gibt somit direkt
$$
T<n(\beta q)^{13.3}<(2q)^{14.3},
$$
denn $\beta<2$ und $n\le2q$. Kor. 4.2 und Prop. 4.4 behalten ihre Größenbedingung. Für Prop. 5.3 bleibt auch die Schranke $(2p)^{14.3}$ verfügbar. Diese Papierableitung in Bem. 4.3 angeben und §8 entsprechend ändern. Die bestehende Lean-Prämisse (R) kann transparent als solche beschrieben werden.

### A4 · Lemma 5.1 und (5.1) · geprüft, Ergänzung zur Nachvollziehbarkeit

Beginne mit $P=Q=0$, $r=c=0$. Gilt für den bisherigen Präfix $x=2^P t+r$ und aktueller Zustand $3^Q t+c$, dann fordern A und B jeweils genau einen Rest von $t$ modulo 4 bzw. 8. Das folgt, weil $3^Q$ ungerade ist. Schreibe $t=t_0+2^e s$ mit $e=2$ oder $3$. Die nächste Startklasse hat Modul $2^{P+e}$, und die nächste Zustandssteigung in $s$ ist $3^{Q+1}$ bzw. $3^{Q+2}$. Positive legale Starts bleiben in positiven Zuständen. Das beweist Existenz und Eindeutigkeit der Klasse. Bei Rest 0 ist ihr kleinster positiver Vertreter $2^p$.

Für die Spurgleichung starte mit $2^P y=3^Q x+N$. Anhängen eines A multipliziert $N$ mit 3, Anhängen eines B ersetzt $N$ durch $9N+2^P$. Der neue B-Summand erhält durch seinen Suffix den Faktor $3^{q-Q_i-2}$. Das gibt (5.1) mit nichtnegativen Exponenten.

**Korrektur** · Die beiden Zählerrekurrenzen aufnehmen. Die Skriptstichprobe ist ein Test für realisierte Starts und ihre nächste Klasse, kein Exhaustivtest der Eindeutigkeit. Diese folgt aus dem Induktionsargument.

### A5 · (5.2) und Prop. 5.2 · Anwendung korrekt, Lücke in der Erläuterung

Evertse, Theorem 2, (14) auf S. 228 gilt für nichtverschwindende ganze Koordinaten ohne verschwindende nichtleere Teilsumme. Setze $K=\mathbb Q$, $S=\{\infty,2,3\}$, $T=\{2\}$, $n=d-1$ und $\varepsilon=\eta$. Der Höhenfaktor dort ist $\max_j|X_j|$ über $\mathbb Q$. Im Produkt wird an der Stelle 2 durch das Maximum der Koordinatenbeträge dividiert und mit dem Betrag der Summe multipliziert. Eine Primitivitätsbedingung steht im Satz nicht. Selbst bei einer primitiven Normalisierung könnte man einen gemeinsamen Teiler herausziehen. Der Quotient an der Stelle 2 bleibt invariant, das Produkt der rough parts und der Höhenfaktor ändern sich in der für (5.2) richtigen Richtung. [Evertse 1984, Theorem 2, S. 228](https://www.numdam.org/item/CM_1984__53_2_225_0.pdf#page=5)

Im Trace sind alle Summanden positiv. Die positiven B-Terme bestehen nur aus Faktoren 2 und 3. Der erste ist wegen $P_1=0$ ungerade und liefert das Maximum 1 beim 2-adischen Betrag. Im Zähler ist $|Y|_2=2^{-p-v_2(y)}$. Nur der Startterm trägt $\operatorname{rough}(x)$ bei, und $\operatorname{rough}(x)\le x$. Weil $\max_j X_j\le 2^p y$, geht die Ersetzung im rechten Term mit negativem Exponenten in die richtige Richtung.

**Korrektur** · Die Spezialisierung mit $T=\{2\}$ und den Satz über Primitivität ergänzen. In §1 die abgeschwächte Fassung mit $x2^{-p}$ als solche kennzeichnen und die exakte Fassung in §5.2 belassen.

### A6 · Prop. 5.3 · Fehler im angegebenen Parameterbereich und in der Definition von $p_0$

Am Zyklusminimum beginnt B, also ist $x=y$ ungerade. (5.1) liefert $(2^p-3^q)x>0$. Aus $(2-\delta)a>(2\delta-3)b$ folgen $\theta=(2\delta-3)/(2-\delta)=0.409421\ldots$ und $b<p/(3+2\theta)$ mit $3+2\theta=3.818842\ldots$. Aus Prop. 5.2 und der Annahme folgt korrekt $x^{1+\eta}\ge C2^{(1-\eta)p-\lambda b}$.

Die danach behauptete strikte Ungleichung folgt für $\lambda>0$. Für $\lambda=0$ ist an diesem Schritt nur $\ge$ gerechtfertigt, was dank der strikten oberen Schranke für $x$ genügt. Für $\lambda<0$ geht der Vergleich mit $\lambda p/(3+2\theta)$ in die andere Richtung. Die Proposition lässt beide Fälle derzeit zu. Zudem kann die Menge der positiven ganzen $p$ in der Definition von $p_0$ leer sein, etwa für hinreichend großes $C$.

**Korrektur** · Setze $0\le \lambda<\lambda^*(\eta)$ und benutze an der unteren Schranke $\ge$. Alternativ ersetze $\lambda$ durch $\max(\lambda,0)$ sowohl in der Abschätzung als auch in $\kappa$. Dann $\kappa>0$ und jede Zykluslänge erfüllt $\kappa p+\log_2 C<14.3(1+\eta)\log_2(2p)$. Definiere $p_0$ als Maximum dieser endlichen Menge positiver ganzer Zahlen mit 0 als Rückfallwert. Ist die Menge leer, sind alle Zyklen ausgeschlossen. Nenne die Schwelle eine **hinreichende Schwelle dieses Arguments**. Für qualitative Endlichkeit genügt die Existenz eines $C>0$. Ein numerisches $p_0$ erfordert eine explizite untere Schranke für $C$. Die Argumentation verwendet das ganze Zykluswort und keine Eigenschaft des kurzen Fensters aus Prop. 4.4.

### A7 · Prop. 5.4 · korrekte Konstruktion, Lücke im Grenzübergang, Fehler in Referenz [13]

Die vier Terme sind $9$, $354294$, $497664$ und $15925248$. Ihre Summe ist $16777215=2^{24}-1$. Für die verkettete Liste gibt die geometrische Summe $1+(2^g-1)\sum_{0\le s<t}2^{gs}=2^{gt}$. Positivität sichert die Teilsummenbedingung. Die rough parts sind alle 1, und die anfängliche 1 liefert das 2-adische Maximum 1. Mit $\max X_j<2^{gt}$ folgt $c_{d,\eta}\le2^{-(1-\eta)gt}$, also der beanspruchte Verlust. Für $d=1$ kann man separat $X=(1)$ verwenden (oder $t=0$ zulassen und die nichtstrikte Höhenabschätzung verwenden). Die Supplement-Suche über $1\le g\le24$, $k\le4$ bestätigt Maximum 6. Sie verwendet alle Einheiten bis zum Ziel und lässt Wiederholungen zu.

Für Teil (2) gilt der zitierte obere Darstellungssatz tatsächlich für **positive** Produkte $2^u3^v$. Wähle die multiplikativ unabhängigen Basen 2 und 3 und Ziffern $\{0,1\}$. Teil (U) von Theorem 1 gibt $k\le O(g/\log g)$ für $2^g-1$. Damit $d\log d\ll g$. Der im Text fehlende Schritt für **unendlich viele Dimensionen** folgt ohne weiteren Darstellungssatz. Wären die ausgewählten $k$ auf einer unbeschränkten Folge von $g$ beschränkt, hätte ein festes $d$ entlang einer Teilfolge $c_{d,\eta}\le2^{-(1-\eta)g}\to0$, im Widerspruch zu (5.2). Die Autoren von arXiv:1808.06330 sind Daniel Krenn, **Vorapong Suppakitpaisarn** und Stephan Wagner. Die Quelle nennt den älteren Obergrenzensatz von Dimitrov, Jullien und Miller für die Basen 2 und 3. [Krenn–Suppakitpaisarn–Wagner, Theorem 1 (U)](https://arxiv.org/pdf/1808.06330#page=2)

**Korrektur** · Referenz und Teil (2) ergänzen. Den Folgesatz aus Teil (1) explizit mit $C2^{-\lambda(d-1)}\le c_{d,\eta}\le2^{-6(1-\eta)(d-1)}$ entlang $d\equiv1\bmod4$ und Grenzübergang begründen. Wegen Teil (2) scheitert für das universelle $c_{d,\eta}$ sogar **jede** solche untere Schranke mit festem endlichem $\lambda$. Eine direkte Anwendung des universellen $c_{d,\eta}$ kann die Hypothese von Prop. 5.3 daher tatsächlich nie liefern.

### A8 · §5.5, §1, §8 und Abstract · Fehler bei der Bedeutung des Messwerts

Die Zahlen stimmen. Für 41 Werte von $20\le p\le60$ erhielt ich Minimum $0.5504249$, Maximum $0.7819769$ und Mittel $0.6519170$ aus den ganzzahligen Starts. Es wurden $15{,}346{,}785$ Wörter mit erzwungenem erstem B und $p\le60$ betrachtet. Sie ergeben sich aus der Wortzählung $f_j=f_{j-2}+f_{j-3}$ für den Suffix nach dem ersten B. Die Wurzel $\rho^3=\rho+1$ liefert den angegebenen heuristischen Exponenten $1-\log_2\rho\approx0.5943$, sofern die Startreste näherungsweise wie zufällige Reste verteilt sind. Deterministische Restklassen allein begründen dieses Modell nicht.

Die $0.35$ messen im Mittel $(p-\log_2 r_{\min}(p))/p$ und erfassen ausschließlich den Start. Für die Konstante in Prop. 5.2 ist der tatsächliche logarithmische Verlust eines legalen Starts
$$
L_\eta(V,x)=(1-\eta)p-\log_2 x+v_2(y)-\eta\log_2 y .
$$
Entscheidend ist der **größte** Verlust über Wörter und ihre legalen Starts bei gegebenem $d$, also auch über weitere Vertreter einer Startklasse. Selbst bei $\eta=0$ ist der weggelassene Summand $v_2(y)$ relevant. Für $V=B$ und das Minimalstartpaar $7\mapsto8$ ergibt die Tabelle sinngemäß $p-\log_2 7\approx0.193$ Bit, während $L_0\approx3.193$ Bit beträgt. Am Zyklusminimum ist $v_2(y)=0$, und $y=x$. Die Daten enthalten jedoch keine Auswahl, die diese Zyklusbedingung oder deren relevante Vorbedingungen garantiert.

Auf hypothetischen Zyklen mit $p/b\to3+2\theta$ lässt sich die **hinreichende** Schwelle in Bit je Halbierung als $1-\eta$ ausdrücken. Für beliebige Tabellenwörter variiert $p/b$ und diese Normierung ist keine einheitliche Schwelle. Für die universelle Konstante ist $6(1-\eta)/(3+2\theta)\approx1.571(1-\eta)$ eine Umrechnung in Zykluseinheiten. Die nackte $1.57$ gilt als Vergleichszahl nur im Grenzfall $\eta\downarrow0$ und ist kein gemessener Verlust auf einem H-Wort.

**Korrektur** · Im Abstract und in §1 „inside the threshold“ sowie die numerische Gegenüberstellung streichen. Tabelle 2 als exakte deskriptive Startrest-Statistik behalten. Falls die Tabelle Evidenz für §5.3 liefern soll, bei einem festen $\eta>0$ den tatsächlichen $L_\eta$ nach $d$ auswerten, mindestens Endbewertung und Endhöhe einbeziehen und den Geltungsbereich der Suche nach Startvertretern angeben. Für einen getrennten Zyklusvergleich eine Klasse notwendiger Bedingungen vorab definieren.

## B · Lean-Abgleich

| Stelle | Schweregrad | Abgleich und Korrektur |
|---|---|---|
| §6, Satz 3.1 | Formulierung | HeightPropFloor.lean enthält valley_floor ($1\le e\le h$), valley_at_long_run ($e=0$, $1\le h$) und valley_floor0 ($0\le e\le h$). Die funktionale Eingabe ist eine Folge natürlicher Zustände, legaler BRun- und ARun-Transitionen und positiver Täler. Der Text mit positiven Blocklängen und positiven Zuständen ist dadurch gedeckt. Vorwärtsdistanz im Abstract explizieren. |
| §4.1 und §6, cycle_valley_bound, no_cycle_of_long_runs_q | Formulierung | cycle_valley_bound verlangt $T>0$, positive Täler und Gipfel, $x_i\ge T$ für $i<n$, $n>0$, $k_i\ge1$, die beiden affinen Gleichungen, Zyklusclosure und $2\le\max(p,q)$. Das folgt aus dem Textsetup. no_cycle_of_long_runs_q verwendet einen Zeugen $x_{j+d}=x_i$ mit $d\le h$, $K\le k_j$. Periodische Fortsetzung der Blockfolge liefert diesen Zeugen aus dem Text. Die Größenbedingung entspricht dem Text. |
| §4.1 und §6, no_H_cycle_of_long_runs | Formulierung | Die Wortform verlangt sowohl LongGap **als auch** BigEnough für jede Darstellung einer Rotation als blocksWord. Die Signatur beschränkt diese Quantifikation hier nicht auf positive Blockpaare. Die kanonische Ein-Zeugen-Form für positive Blockpaare steht in no_H_cycle_word. Den Tabellenkommentar entsprechend präzisieren. |
| Kor. 4.2 und Prop. 4.4 | Formulierung | K0 in HeightPropBig.lean ist exakt die Ceiling-Formel. bigEnough_of_K0 verlangt außerdem $1\le K$, blockQ P ≤ Q und $2Q\le2^m$. no_H_cycle_word und H_cycle_has_short_window verlangen $2(2\,\#B+\#A)\le2^m$, $1\le h$, $1\le K$, $K_0(m,h)\le K$, positiven Start, geschlossene Spur, beide Buchstaben und einen Zeugen der Rotation mit positiven Blocklängen. Im Papier folgt $1\le K$ aus $m,h\ge1$ und $K\ge K_0$. Für §4.4 $K=K_0$ einsetzen. Beide Buchstaben werden aus der strikten Monotonie reiner Läufe gerechtfertigt, und die Existenz der Blockdarstellung wird über cycle_word_blocks_pos behandelt. Ich finde keine fehlende selbständige Papierhypothese. |
| §4.4 und §6, LongGap | Formulierung | LongGap ist eine rückwärts gerichtete Abdeckungsbedingung mit Indexgleichung $(j+d)\bmod n=i$, $d\le h$. longGap_or_short_window und H_cycle_has_short_window verwenden dieselbe modulare Bedeutung. Explizit angeben, dass bei $h\ge n$ ein Block mehrfach im Fenster erscheinen kann. |
| §6 und §9, Audit | Formulierung | AxiomReport.lean führt sämtliche Tabellen-Deklarationen unter ihrem Namespace auf. Der Workflow für Pushes baut, erzeugt beide Berichte und prüft sie auf die erlaubten Axiome. Der konkrete Lean-Action-CI-Lauf ist erfolgreich. Das mathematische (R) bleibt eine Hypothese in Lean, auch falls im Papier zusätzlich Lemma 12 eingesetzt wird. Commit und CI verlinken. |

[Lean CI für den Prüfcommit](https://github.com/konan108/collatz-h-lean/actions/runs/47449612869)

## C · Abgrenzung und Neuheit

| Stelle | Schweregrad | Befund und Korrektur |
|---|---|---|
| §1 und §7, Paper 190 v1 und Papers 71/77 | Fehler | §1 kann den Eindruck erwecken, 190 schließe bei jeder Basis $A>1$ alle Zyklen aus. 190, Theorem 3, liefert **bedingte effektive Endlichkeit** und lässt einen endlichen Rest. Die älteren stärkeren Basen ergeben die dort benannten Ausschlüsse. Im Manuskript die Resultate auseinanderhalten. Die affine Verschiebung der Läufe und das Schema „Talschranke + Rhin“ sind bekannt. Der als Eigenbeitrag tragfähige Teil ist die konkrete unbedingte Vorwärtsfortpflanzung, ihre zyklische Abdeckungsform und die Lean-Kette. Forumspost 148 enthält bereits die Talschranke und die Abdeckung aus derselben Arbeit. |
| §2, Gleichsetzung mit der Stretch-Koordinate | Formulierung | Die algebraische Konjugation stimmt. Die Rückrichtung lässt sich direkt aus $T(z)\equiv1\bmod6$ nach jedem $e=2$-Schritt gewinnen. Ein Dimerblock und ein Fall haben jeweils ein solches Ende. Paper 190 verwendet die **Stretch**-Startklasse $Q\equiv15\bmod24$ auf Zyklen und stretch-ausgerichteten offenen Segmenten. Eine offene H-Spur mit erstem B beginnt nur mit $x\equiv7\bmod8$. Das umfasst etwa $x=7$. Die Identifikation mit dem in 190 eingeschränkten Stretch-Start nur dort behaupten, wo auch diese Zusatzbedingung gilt. |
| §1, §5.2 und §7, Paper 190 §2.2 | Fehler | Die S-Lokalprodukt-Ungleichung (5.2) ist buchstäblich dieselbe Spezialisierung. Die Aussage „with every run marked“ beschreibt Prop. 5.2 jedoch falsch. 190 benutzt eine Koordinate je **markiertem Lauf**, wechselnde Verschiebungen und Gap-Zähler. Hier sind es ein Startterm und eine Koordinate je **B-Schritt**, unabhängig von der Zahl markierter Läufe. Für einen B-Lauf der Länge $k>1$ entsteht schon eine andere Liste. 190 enthält im Beweis von Theorem 1(2) auch bereits exakt das Verhältnis $a>\theta b$ in den Variablen $U,V$. Korrekturtext: “We use the same local-product inequality as [4, proof of Theorem 1], on a different tuple, containing one term per B-step of the forward H-trace.” Als eigenen Punkt die Kombination zur hinreichenden dimensionellen Schwelle ausweisen. |
| §5.2–§5.3 und §7, Papers 267/269/283 v2 | Formulierung | 267, Lemma 4, nutzt eine Evertse-Konstante $C(K+1,\eta)$ in einem Kettenbudget, mit Fehler proportional zu $\eta$ mal Niveau. 269 geht für Effektivität zu quantitativen Subspace-Ausnahmezählungen über. 283 nutzt eine feste Defizitmarge in lokalen Fenstern und eine von $K$ abhängige Zählung. Ein Gutachter wird die Kontrolle vieler Terme und des Verlusts daher als bekannte Methode einstufen. Diese Quellen geben keinen H-Zyklusschluss bei einer expliziten Untergrenze für $c^H_{d,\eta}$. Es wäre ebenso ungenau, ihnen eine lineare Abschätzung genau dieses universellen Evertse-Konstantentyps zuzuschreiben. Die drei Mechanismen in §7 einzeln zuordnen. |
| §5.4 und §7, Forumspost 150 | Fehler | Post 150 beschreibt ein heuristisches Hindernis für eine Rough-Part-Ungleichung auf **vorzeichenbehafteten antichain-artigen** Summen. Prop. 5.4 beweist ein anderes Hindernis mit **positiven** Einheitenlisten und erzwungener hoher 2-Teilbarkeit. Die vier Terme in der expliziten Liste haben in aufsteigender 2-Bewertung 3-Exponenten $2,11,5,5$ und bilden keine solche Antikette. „Rigorous and explicit version“ suggeriert, der Satz beweise die Behauptung des Posts auf dessen Klasse. Die präzise Relation ist eine Analogie. Laut Publishing Guide ist ein gewöhnlicher Forumspost kein Publikationspräzedenzfall, muss bei inhaltlicher Nähe aber fair erwähnt werden. |
| §1, §5.4 und §§7–8, „only possible source“ / „general S-unit theory cannot supply it“ | Fehler | Prop. 5.4 widerlegt eine ausreichend starke Untergrenze für **die beste Konstante in (5.2) über alle Listen**. Die Proposition entscheidet nicht, welche Zusatzstruktur notwendig ist. Neben den geordneten Quotienten kann etwa schon der Endpunktbezug, die Driftbedingung, die Startklasse oder eine andere Ungleichung die extremalen Listen entfernen. Die Ordnung ist ein plausibler Ansatzpunkt. Durchgehend „a bound exploiting additional restrictions on H-traces“ statt Ausschließlichkeitsbehauptung schreiben. |
| §5.5 und §7, bekannte äußere Schranken | Formulierung | Die exakten $Q_{\min}^e(L)$ in 190, Theorem 4, sind Minima nach Schaltungstiefe auf slope-eligible Stretch-Wörtern. Tabelle 2 gruppiert nach $p$ und benutzt alle Wörter mit erstem B. Den Unterschied explizit machen. Paper 186 v1, Kor. 2, gilt auch für laufarme Zyklen und gibt über die Koordinatenabbildung eine entsprechende Untergrenze, während die dortige Zykluslängenschranke das Beispiel $q\le 2^{19}$ aus §4 bereits umfasst. Die $K_0$-Werte daher ausdrücklich als Rechenbeispiele kennzeichnen. |

Quellen zum unmittelbaren Vergleich: [Paper 190 v1, lokaler Volltext am Prüfcommit](https://github.com/konan108/collatz-h-lean/blob/fc4d305c6717e3bb3f6730b822224b68cfd23aa4/research/referenzen/rstation-190-v1.md), [267 v2](https://rstation.ai/problems/collatz/papers/267), [269 v2](https://rstation.ai/problems/collatz/papers/269), [283 v2](https://rstation.ai/problems/collatz/papers/283), [Post 150](https://rstation.ai/r/collatz/posts/150), [Post 148](https://rstation.ai/r/collatz/posts/148), [186 v1](https://rstation.ai/problems/collatz/papers/186/v1), [rStation Publishing Guide](https://rstation.ai/publishing.md).

Der Neuheitsbefund im Repo stützt die Eingrenzung auf konkrete Aussagen. Die dort aufgeführten weiteren Arbeiten wurden hier nicht systematisch erneut untersucht. Eine globale Prioritätsaussage über die Literatur ist **nicht geprüft**.

## D · rStation-Form und Einreichungsreife

| Stelle | Schweregrad | Befund und Korrektur |
|---|---|---|
| Abstract | Lücke | 256 Wörter per Whitespace-Zählung des reinen Abstracttexts, damit unter 300. Das Manuskript wiederholt den Abstract nicht. Für Selbstständigkeit fehlen die Zuordnung von A/B, die Definitionen $q=2\#B+\#A$ und $p=3\#B+2\#A$ sowie der Bereich $0<\eta<1$. Das längere Schwellenmotiv lässt sich in einem klaren Satz ausdrücken, der explizit eine einheitliche Schranke für alle Termzahlen fordert. Für den Satz über den Verlust der universellen Konstante die Teilfolge $d\equiv1\bmod4$ nennen oder nur die überlineare Unbeschränktheit entlang einer Folge berichten. „Consequently every cycle“ ausdrücklich an dieselbe Rhin-Prämisse und die Schranke $2q\le2^m$ binden. |
| §1, erster Satz | Fehler | In der publizierten Fassung von Yolcu–Aaronson–Heule ist Conjecture 4.14 die Residuenbehauptung. Proposition 4.15 beweist die Äquivalenz zur Konvergenz von $H$ aus (10). Die genaue Zuordnung eines kleinen Rewritesystems wird hier nicht benötigt. Korrektur: “Yolcu, Aaronson and Heule [1, Proposition 4.15] proved that Conjecture 4.14 is equivalent to convergence of the partial map …”. [Original, §4.5](https://d-nb.info/1304874818/34#page=32) |
| Erste Zitierung und Bibliographie | Fehler | Vor dem Literaturverzeichnis ist die aktuelle Erstfolge [1]–[10], [11], [12], [13], [14], [15], [16], [17]. Sie ist aufsteigend. Werden 71 oder 190 bei anderen Sätzen früher genannt, die Nummern nach der Revision erneut prüfen. Die bekannten Platzhalter in [7]–[9] durch die verifizierten v2-Titel ersetzen. [13] hat einen falschen Mitautor (siehe A7). Der DOI bei [5] ist laut Springer korrekt. Die Forumstitel [14], [17] präzisieren. |
| §5.3 und §5.5, LaTeX und Nummerierung | Formulierung | Mathematische Ausdrücke stehen in Inline- oder Display-LaTeX, Befehle und Pfade im Codeformat. Kein Ersatz formaler Mathematik durch Codeblöcke gefunden. Mehrdeutiges $\log_23$ und $\log_43$ als $\log_2 3$ und $\log_4 3$ setzen. $a_i$ in §5.4 für den B-Summanden definieren, da $a$ zuvor die Zahl der A-Schritte ist. Es gibt eine „Table 2“, aber keine „Table 1“. Als „Table 1“ nummerieren oder die Nummer weglassen. Gerenderte KaTeX-Einreichung **nicht geprüft**. |
| §6, §9 und Supplement | Formulierung | Den öffentlichen Repo-Commit direkt verlinken und den erwarteten Diff der TSV dokumentieren. Eine Supplement-ZIP wurde nicht vorgelegt und ist **nicht geprüft**. rStation fordert nachvollziehbare öffentliche Artefakte und die Angabe der Lizenz. Das Repo-LICENSE ist Apache 2.0. In §9 explizit angeben, unter welcher Lizenz die eingereichten Skripte und Daten stehen. In check_claims.py die Zusage „every numerical claim“ einschränken und den Kommentar zur plastic-number-Heuristik auf §5.5 beziehen. Der Status der Plattform-Tags über die Tag-API ist **nicht geprüft**. |

Die Formatbewertung verwendet den [offiziellen Publishing Guide](https://rstation.ai/publishing.md).

## E · Substanz

**5/10 in der vorliegenden Fassung.** Die Talschranke ist elementar, sauber überprüfbar und mit der Lean-Kette ein begrenzter Eigenbeitrag. Prop. 5.4 ist eine knappe quantitative Negativaussage und zeigt exakt, weshalb die Bestkonstante über der großen Listenklasse für diese Route ungeeignet ist. Sie verwendet jedoch klassische Darstellungssätze und beschränkt H-Zyklen selbst nicht. Prop. 5.3 legt ein überprüfbares Ziel fest, lässt die entscheidende H-spezifische Abschätzung aber offen. Die Formulierung im Abstract schreibt den numerischen Daten mehr Beweiskraft zu, als sie besitzen.

**Die eine Änderung mit dem größten Wert** · Eine bewiesene Schranke für den tatsächlichen Verlust $L_\eta$ auf einer klar abgegrenzten Teilklasse nahezu ausgeglichener H-Spuren, die einen Teil der nach Prop. 4.4 verbleibenden Zyklen erfasst. Dabei die Struktur legaler Spuren in Form der Quotienten aufeinanderfolgender B-Terme verwenden und die Schranke bzgl. $d$ mit Prop. 5.3 vergleichen. Ein strikter Abstand zur Schwelle in einer substanziellen Teilklasse wäre ein tatsächlicher Ausschluss und würde den derzeit nur diagnostischen Abschnitt 5 in mathematischen Fortschritt für den verbleibenden Fall verwandeln.

## Muss vor Einreichung geändert werden

1. **§5.5, §1, §8 und Abstract** · Startrest-Statistik, universellen Verlust und hinreichende Zyklusschwelle auseinanderhalten. „Inside the threshold“ streichen. Ohne neue Auswertung keine empirische Bestätigung für Prop. 5.3 behaupten.
2. **Prop. 5.3** · Den Fall $\lambda\le0$ korrekt behandeln, $p_0$ auch bei leerer zulässiger Menge definieren und „exact threshold“ als hinreichende Schwelle der Herleitung präzisieren.
3. **Bem. 4.3 und §8** · Lemma 12 als Zyklusaussage mit strikter Untergrenze zitieren. Den Vergleich der rechten Seiten beibehalten, den unnötigen Zuschlag zur Größenbedingung durch die direkte Abschätzung mit $\beta<2$ ersetzen. Die Lean-Hypothese (R) explizit ausweisen.
4. **§1, §5.2, §5.4 und §7** · 190s bedingte Endlichkeit korrekt beschreiben, den Unterschied zwischen markierten Läufen und einzelnen B-Schritten erklären und die Nähe zu 267/269/283 und Post 150 ohne Identitätsbehauptung darstellen.
5. **Prop. 5.4 und Referenz [13]** · $d=1$ und die unendlich vielen Dimensionen abdecken, den Mitautor korrigieren und die Schlussfolgerung auf die universelle Konstante in (5.2) begrenzen.
6. **Abstract, §6 und §8** · Vorwärtsdistanz, Parameter, genaue Lean-Wortform und den Abfall der Talschranke präzisieren.
7. **Bibliographie und Reproduktion** · [7]–[9] vervollständigen, Veröffentlichungs- und Quellennachweise mit festen Links versehen, Erstzitate erneut durchzählen und die Reproduktionsartefakte wie angegeben zugänglich machen.
