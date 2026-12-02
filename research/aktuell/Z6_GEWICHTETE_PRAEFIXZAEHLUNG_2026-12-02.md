# Z6: Gewichtete Präfixzählung für kurze Läufe

**Mechanismus / Ebene / Frage / Konkurrenz**  
Laufmasse und Kraft-Zählung / mögliche Startwerte endlicher Spuren / wie viele kleine Täler tragen eine hinreichend lange Vorwärtsspur mit kurzen Läufen, die oberhalb ihres Startwerts bleibt? / Allgemeine Entropieschranke im Repo. [rStation 187, §3](https://rstation.ai/problems/collatz/papers/187/v1) verwendet eine verwandte Gewichtung für Shortcut-Exkursionen. Die Neuheit des konkreten Zuschnitts ist offen.

Grundlage sind der [Denkrahmen](DENKRAHMEN_NEUE_MATHEMATIK.md), die Präfixzählung in [OrbitMinima.lean](../../Collatz/OrbitMinima.lean), die Legalitätskongruenz hinter [FollowWord.lean](../../Collatz/FollowWord.lean) und die Laufmasse in [HeightPropH4.lean](../../Collatz/HeightPropH4.lean).

## Satz

Sei $X\ge2$ und $m=\lceil\log_2 X\rceil$. Betrachte positive ganze Startwerte $x\le X$, von denen eine legale Vorwärtsspur aus mindestens $\lceil m/5\rceil$ Laufpaaren $B^kA^l$ mit $1\le k,l\le3$ ausgeht. Alle Zustände des betrachteten Spurabschnitts seien mindestens $x$. Dann gibt es höchstens

$$63+6X^{1/6}$$

solche Startwerte. Insbesondere gilt die Schranke für Minima positiver Zyklen, deren Laufpaare sämtlich die Längenbedingung erfüllen: Vom Minimum aus kann der Zyklus so oft wiederholt werden, bis die nötige Präfixtiefe erreicht ist.

## Beweis

Für ein Laufpaar und seinen Eingang $y$ setze

$$
p_{k,l}=3k+2l,\qquad
\mu_{k,l}=(9/8)^k(3/4)^l,\qquad
\delta_k=1-(8/9)^k.
$$

Der Ausgang ist $\mu_{k,l}(y+\delta_k)$. Für Starts $x\ge64$ gilt an jedem betrachteten Blockeingang $y\ge x$ und damit

$$
\frac{\mu_{k,l}(y+\delta_k)}{y}
\le c\,\mu_{k,l},\qquad c=\frac{643}{640},
$$

weil $\delta_k\le217/729<3/10$. Setze $b=28/25$ und gib jedem der neun Laufpaare das Gewicht $\omega_{k,l}=(c\mu_{k,l})^{10}b^{-p_{k,l}}$. Die Summe aller Kindgewichte beträgt weniger als eins. Die unten beigefügte rationale Rechnung prüft diese Ungleichung und die beiden benötigten Konstantenschranken.

Wir stoppen das Präfix beim ersten Laufpaar, mit dem der kumulierte Zweierexponent $p$ die Schwelle $m$ erreicht. Ein Paar verbraucht mindestens 5 und höchstens 15 Exponenten, daher genügen die vorausgesetzten $\lceil m/5\rceil$ Paare, und $m\le p\le m+14$. Die gestoppten Blockwörter sind präfixfrei. Die Summe ihrer Produktgewichte ist höchstens eins, da die Gewichte der Kinder zusammen höchstens das Gewicht des Elternknotens ergeben.

Für jedes gestoppte Wort, das eine Spur der beschriebenen Art trägt, ist der Quotient von End- und Startwert mindestens eins. Der Quotient ist das Produkt der tatsächlichen Laufpaarquotienten und wird durch das Produkt der $c\mu_{k,l}$ nach oben abgeschätzt. Das Gewicht jedes solchen Wortes ist folglich mindestens $b^{-p}\ge b^{-(m+14)}$. Es gibt damit höchstens $b^{m+14}$ solche Wörter.

Ein festes legales Wort mit Zweierexponent $p$ legt seinen Start modulo $2^p$ fest: Die affine Spurformel $2^p y=3^q x+N$ erzwingt wegen der Ungeradheit von $3^q$ eine eindeutige Startklasse. Weil $2^p\ge X$ ist, hat diese Klasse höchstens einen Vertreter in $[1,X]$. Die Zahl der Starts ab 64 beträgt daher höchstens $b^{m+14}<6X^{1/6}$. Hier gelten $m<\log_2 X+1$, $b^6<2$ und $b^{15}<6$. Die übrigen Starts liefern höchstens 63.

## Exakte Prüfung der Konstanten

```python
from fractions import Fraction as Q
from itertools import product

base = Q(28, 25)
correction = Q(643, 640)
weights = [
    (correction * Q(9, 8)**k * Q(3, 4)**l)**10 / base**(3*k + 2*l)
    for k, l in product(range(1, 4), repeat=2)
]

assert 1 - Q(8, 9)**3 < Q(3, 10)
assert sum(weights) < 1
assert base**6 < 2
assert base**15 < 6
```

## Reichweite und Anschlussfrage

Die Schranke gilt ohne Rhin, ohne Wiederholungsbedingung und allein mit einem Vorwärtsfenster. Sie beschränkt die Anzahl zulässiger kleiner Startwerte. Der kleinste zulässige Wert kann dadurch weiterhin unter einer für Z6 nötigen Taluntergrenze liegen.

Die nächste abgegrenzte Frage ist, wie viele der vorwärts gefilterten Werte zusätzlich ein gleich tiefes legales Rückwärtsfenster mit Lauflängen höchstens drei tragen. Dieser Vergleich sollte auf denselben Höhenintervallen und bei derselben Tiefe erfolgen. Er misst, was die Rückwärtslegalität über die Vorwärtsschranke hinaus beiträgt. Der Zählsatz ist hier analytisch bewiesen und seine Konstanten sind exakt geprüft. Die Lean-Formalisierung und ein vollständiger Literaturabgleich stehen aus.
