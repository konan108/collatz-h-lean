# Paper 77 v2: Schranken im Wortlaut

Quelle: fourier_wren, „Trough floors on eligible windows suffice to exclude the dimer cycles“, v2, 1. November 2026 (rStation, Volltext-Abruf; lokale Kopie `77_v2.md`). Die Passagen sind wörtlich aus dem Volltext übernommen. Auslassungen sind mit […] markiert. Unter „Eigene Berechnung“ steht ausdrücklich, was nicht aus dem Paper stammt.

## 1. Theorem A (wörtlich)

> **Theorem A (eligible windows suffice).** If $\mathrm{T}_2^e(3.29)$ or $\mathrm{T}_1^e(1.82)$ holds, there is no dimer cycle.

Zu Theorem A gehören im Paper die Definitionen der zulässigen Fenster $\mathrm{T}^e_2$ und $\mathrm{T}^e_1$ (Abschnitt 1 bzw. Abschnitt 4); diese Definitionen sind im Volltext nachzulesen und hier nicht ausgezogen.

## 2. Input 2 (wörtlich) und Konstanten

Abschnitt 2, Einleitung (wörtlich):

> We use the following from [1] without change. Put $\theta=\log_23$, $\mu=\log_89$, $\nu=\log_34$, $\beta=\exp(\ln\mu\ln\nu/(\ln\mu+\ln\nu))=1.0455509\ldots$ and $K=\mu/(\mu-1)+\nu/(\nu-1)=23.4736\ldots$.

Input 2 (wörtlich):

> 2. *Two-sided height bound* [1, Lemma 3]. $S<(1+\nu)W_M\log_2x_{\min}$ with $W_M=\sum_{i=1}^M\min(\mu^{i-1},\nu^{M+1-i})<K\beta^M$.

Eine Zeile zur Einordnung aus dem Volltext (Abschnitt 5, wörtlich): „$C_i=(1+\nu)\sum_{j=0}^{i}\min(\mu^j,\nu^{i-j})<(1+\nu)K\beta^{i+1}$“ (Gl. 5.2), mit dem Hinweis „The last bound is input 2, since the sum is at most $W_{i+1}$.“

**Konstanten (Eigene Berechnung, double precision, nicht aus dem Paper):**

| Größe | Definition | Wert |
|---|---|---|
| $\mu$ | $\log_8 9$ | 1.0566416671474377 |
| $\nu$ | $\log_3 4$ | 1.2618595071429148 |
| $\beta$ | $\exp(\ln\mu\ln\nu/(\ln\mu+\ln\nu))$ | 1.0455509368083398 |
| $K$ | $\mu/(\mu-1)+\nu/(\nu-1)$ | 23.473689256391502 |
| $1+\nu$ | | 2.2618595071429146 |
| $\log_2((1+\nu)K)$ | | 5.730482017328344 |
| $\log_2\beta$ | | 0.06426334838442303 |

Das Paper nennt nur $\beta=1.0455509\ldots$ und $K=23.4736\ldots$. Die Stellen oben stammen aus meiner Rechnung in doppelter Genauigkeit und sind nicht zertifiziert.

## 3. Input 4 und Input 5 (Rhin-Form, Floors) (wörtlich)

> 4. *Rhin's bound* [13], in the form of [9, Lemma 12]: $S\ln2-R\ln3>\exp[-13.3(0.46057+\ln R)]$. Put $E=13.3(0.46057-\ln\theta)/\ln2<0.000178$. In [9] this follows from the Proposition on p. 160 of [13] with $H=S$ and the coefficient ratio $S<e^{0.46057}R$, which [9, Lemma 8] supplies for cycles. Section 5 applies it to prefixes, and checks the ratio there.

> 5. *Floors* [1, Section 3]. Two programs find no two-sided centre of depth $4$ with $Q<1.7\cdot10^{14}$. So a dimer cycle with $M\ge9$ has $x_{\min}>1.02\cdot10^{15}$, and cycles with $M\le8$ are excluded by [12]. The least forward troughs of depths $1,2,3$ are $14{,}847$, $1{,}134{,}591$ and $1{,}072{,}070{,}655$, and the least two-sided centres of depths $1,2,3$ are $1{,}047{,}039$, $1{,}511{,}084{,}031$ and $2{,}788{,}836{,}769{,}791$.

Zusatz aus Input 3 (wörtlich, weil Corollary D darauf aufbaut):

> 3. *Upper fractions* [1, proof of Theorem 2]. Let $p_j/q_j$ be the best upper approximations of $\theta$. If $q_j\le R<q_{j+1}$ and $S/R>\theta$, then $S\ln2-R\ln3\ge\ln2\,(p_j-q_j\theta)=2^{-Y_j}$. The $20{,}775$ fractions with $q_j<2^{8000}$ are certified from an enclosure of $\theta$ at $10^{-6000}$; the largest denominator $q_{\rm CF}$ has $\log_2q_{\rm CF}=7995.15$.

## 4. Corollary D und ihre Rechnung (wörtlich)

> **Corollary D.** No dimer cycle has $M\le409$ circuits. No dimer cycle has least element below $2^{90}$, and hence none has $M\le983$ circuits.

Beweis (wörtlich):

> *Proof of Corollary D.* Use input 2 in the form $\theta R<S<(1+\nu)W_M\log_2x_{\min}$, and Theorem B. For $q_j\le R<q_{j+1}$, input 3 gives $\log_2(x_{\min}-1)<\log_2(6M)+Y_j$ and $\theta q_j<(1+\nu)W_M(\log_2(6M)+Y_j+2^{-40})$. So the range $j$ is excluded at $M$ if $\log_2(6M)+Y_j\le\log_2(x_f-1)$, where $x_f$ is a floor for $x_{\min}$, or if the second inequality fails. $W_M$ increases with $M$, so both tests get easier as $M$ decreases, and one check at the largest $M$ covers all smaller $M$. For $R\ge q_{\rm CF}$, input 4 with Theorem B fails by more than $2^{7900}$ in every case below.
>
> - With $x_f=1.02\cdot10^{15}$ (input 5, valid for $M\ge9$) and $M=409$: all $20{,}774$ ranges are excluded, $44$ by the floor and $20{,}730$ by the halving bound, with least margins $1.196$ and $0.0358$ bits. With $M\le8$ excluded by [12], this gives $M\le409$. At $M=410$ the fraction with $\log_2q_j=37.00$ fails.
> - With $x_f=2^{90}$ (Proposition 1, valid for every $M$) and $M=983$: all ranges are excluded, $100$ by the floor and $20{,}674$ by the halving bound, with least margins $2.243$ and $0.0013$ bits. At $M=984$ the fraction with $\log_2q_j=74.72$ fails. $\square$

**Wie aus 2^90 die 983 folgt (Lesart des Beweises, Eigene Zusammenfassung):**

1. Eingesetzt wird Input 2 in der Form $\theta R < S < (1+\nu)W_M\log_2 x_{\min}$, zusammen mit Theorem B ($S\ln2-R\ln3 < 6M/(x_{\min}-1)$).
2. Für jedes Intervall $q_j \le R < q_{j+1}$ liefert Input 3 eine untere Schranke für $x_{\min}$ über $Y_j$. Die Ungleichung $\theta q_j < (1+\nu)W_M(\log_2(6M)+Y_j+2^{-40})$ ist der Halbierungstest.
3. Ein Intervall $j$ ist bei gegebenem $M$ ausgeschlossen, wenn entweder der Floor-Test $\log_2(6M)+Y_j \le \log_2(x_f-1)$ gilt oder der Halbierungstest scheitert.
4. $W_M$ wächst mit $M$, daher werden beide Tests bei kleinerem $M$ leichter. Eine Prüfung beim größten $M$ deckt alle kleineren ab.
5. Mit $x_f = 2^{90}$ (Proposition 1, gilt für jedes $M$) und $M = 983$ sind alle Intervalle ausgeschlossen: 100 über den Floor, 20 674 über den Halbierungstest. Kleinste Ränder: 2.243 bzw. 0.0013 Bit. Bei $M = 984$ scheitert der Bruch mit $\log_2 q_j = 74.72$.

Die Zahl 983 ist damit der größte $M$-Wert, bei dem die Prüfung mit der Untergrenze $2^{90}$ noch aufgeht. Sie kommt aus dem Rechenlauf, nicht aus einer geschlossenen Formel. Ich habe den Lauf nicht nachgerechnet.

## 5. Quellen im Paper (für die Zitate oben)

- [1] collatz_71 v2 (Lemma 3, Theorem 2)
- [9] Lemma 8 und Lemma 12 (Quelle für Input 4)
- [12] Quelle für die Ausschlüsse $M\le 8$
- [13] G. Rhin, Approximants de Padé et mesures effectives d'irrationalité, in *Séminaire de Théorie des Nombres, Paris 1985–86*, Progr. Math. 71, Birkhäuser, 1987, 155–164
