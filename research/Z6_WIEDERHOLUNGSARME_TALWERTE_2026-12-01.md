# Z6: Wiederholungsarme zweiseitige Fenster und kleine Talwerte

Forschungsnotiz vom 01.12.2026. Basisstand: 2951827514b6501d076152622d0aff54be56763b. Die Rechnungen betreffen offene, legal lesbare Teilspuren. Ob sie sich zu einem geschlossenen ganzzahligen Umlauf ergänzen lassen, ist eine weitere Frage.

## Warum der Mittelpunkt entscheidend ist

Ein Laufpaar ist $B^k A^l$ mit $k,l\ge1$. Für die endliche Suche enthält jede Seite des Tals genau $h$ Laufpaare. Das Zentrum liest links zuletzt A und rechts zuerst B. $R(w)$ ist die maximale Länge eines an zwei verschiedenen Startstellen vorkommenden Teilworts des linearen expandierten A/B-Fensters. Überlappungen zählen. Bei Vergrößerung eines Fensters sinkt sein kleinster legaler Mittelpunkt nicht.

Für ein Zykluskandidatenwort mit $r$ Laufpaaren sei $X_i$ die beste aus dem jeweiligen Fenster ableitbare Taluntergrenze, $\delta_i=1-(8/9)^{k_i}$ und $\Lambda=\log(2^p/3^q)>0$. Die Trennungsfrage lautet
$$\sum_i\delta_i/X_i\le\Lambda<(\sum_i\delta_i)/\min_i X_i.$$
Aus der rechten Seite folgt $\min_i X_i<r/\Lambda$. Bei fest beschränkten Lauflängen sind $p,q=O_K(r)$. Mit der externen polynomialen Logarithmenschranke $\Lambda\gg_K r^{-13.3}$ erhält man als notwendige Bedingung $\min_i X_i\ll_K r^{14.3}$. Die folgenden Rechnungen benötigen diese externe Schranke nicht.

## Vorstufe ohne feste Obergrenze für die Lauflängen

Für ein symmetrisches Fenster aus $2h+1$ Blöcken um den ausgezeichneten Block lässt sich die Trennung bereits bei $r=2h+2$ konstruieren. Wähle $u$ aus $2h+1$ Blöcken $P=BA,Q=B^2A^2$ und ergänze zyklisch einen Sonderblock $S=B^KA^L$. Man kann $u$ mit höchstens logarithmisch langen Blockwiederholungen wählen: Bei einer zufälligen binären Folge der Länge $n$ stimmen zwei gegebene Teilwörter der Länge $j$ auch bei Überlappung mit Wahrscheinlichkeit $2^{-j}$ überein. Für $j=\lceil2\log_2 n\rceil+1$ ist die erwartete Paarzahl kleiner als eins. Das einmalige S erzeugt keine neuen zyklischen Wiederholungen auf Blockebene.

Genau ein Fenster sieht S nicht. Sein kleinstes legales Zentrum $X$ hängt nur von $u$ ab. Da beide gewöhnlichen Blöcke auf positiven ganzzahligen Starts zwischen $x/2$ und $15x/16$ enden, gilt $X\ge(16/15)^{h+1}$. Mit $H=16rX$, $8^K-1\ge H$ und $2^{-h}3^L\ge H$ erzwingt jedes andere Fenster eine Höhe von mindestens $H$: Vor dem Sonderblock kontrahieren die gewöhnlichen Blöcke, nach dem Sonderblock starten sie bei einem positiven Vielfachen von $3^L$. Damit ist die lokale Summe kleiner als $(17/81+1/16)/X<1/(3X)$, die Minimumschranke wegen $\delta(K)>1/2$ größer als $1/(2X)$. Über beliebig große $K,L$ lässt sich die Drift zwischen diese Werte legen (irrationales Verhältnis $\log(9/8)/\log(4/3)$). Dies betrifft die Laufpaarfolge. Im expandierten Wort erzeugt S selbst lange Wiederholungen. Die anschließende Untersuchung entfernt genau diese Freiheit.

## Beschränkte Läufe: analytischer Befund

Für $K\le2$ und $x\ge7$ ist der größte mögliche Endwert eines Paars derjenige von $B^2A$, nämlich $(243x+51)/256\le(219/224)x$. Bei $h$ legalen Paaren rechts vom Tal folgt $x\ge(224/219)^h$. Damit scheiden polynomiell kleine Zentren bei $h\ge cr$ für jedes feste $c>0$ aus. Für $K=3$ stehen mit $B^2A$ und $B^3A$ Steigungen auf beiden Seiten von eins zur Verfügung. Der Kontraktionsbeweis endet hier.

## Exakte endliche Suche für K = 3

Zielgröße $T_{3,3}(h)$: kleinstes positives Zentrum bei $R(UV)\le3\log_2 h$. Verglichen wird mit dem Minimum ohne diese Bedingung. Die Radiuskonvention der Tabelle ist genau $h$ vollständige Paare links und $h$ rechts. Außerhalb des offenen Fensters sind keine Zeichen vorgeschrieben.

| h | erlaubtes R | Minimum ungefiltert | R dort | Minimum gefiltert |
|---:|---:|---:|---:|---:|
| 2 | 3 | 298599 | 6 | 1943871 |
| 3 | 4 | 26425959 | 7 | 2552702823 |
| 4 | 6 | 15066564927 | 7 | 227507092071 |
| 5 | 6 | 454434383463 | 11 | 65678033389887 |
| 6 | 7 | 1087431602759271 | 11 | 22773654436759143 |
| 7 | 9 | 4118980883634841191 | 12 | größer als $10^{19}$ |

Bei $h=5$ erreicht das gefilterte Minimum die Vergangenheit BABABABAAABAAA und die Zukunft BBABAABAABABA. Ihr expandiertes Gesamtfenster hat $R=6$. Bei $h=6$ liegt das gefilterte Minimum bei der Vergangenheit BAABABBAABABAABA und der Zukunft BABABBABABBBABA mit $R=7$. Bei $h=7$ ist nur die Untergrenze für die gefilterte Spalte ermittelt (kein Treffer bis $10^{19}$, 274 s). Das gefilterte Minimum wächst auf allen sechs Tiefen um etwa den Faktor 300 je Stufe. Es gibt keine asymptotische Folgerung aus sechs Tiefen.

Das Skript liegt als `research/skripte_h4/z6_k3_suche.py` (Aufruf `python z6_k3_suche.py h obergrenze`).

### Vollständigkeit des Tests

Für $D_W=2^{p(W)},M_W=3^{q(W)}$ und den affinen Zähler $N(W)$ bestimmt die Zukunft $V$ das Zentrum modulo $D_V$ durch $M_Vx+N(V)\equiv0$. Die Vergangenheit $U$ liefert $D_Ux\equiv N(U)\pmod{M_U}$. Rechts legt die Zweierkongruenz alle Schritte fest. Links hat jeder positive Wert höchstens einen legalen Vorgänger: $4x/3$ bei $3\mid x$, $(8x-1)/9$ bei $x\equiv8\bmod9$. Diese Fälle sind disjunkt.

Für die Existenz eines Fensters darf man links den äußersten B-Lauf und rechts den äußersten A-Lauf auf je ein Zeichen kürzen. Das erhält Zentrum und Paarzahl und kann $R$ nur senken. Der Code zählt alle so gekürzten Zukünfte auf, kombiniert die Startklasse mit der Kongruenz der unmittelbaren Vergangenheit $BA^l$ und verfolgt die verbleibenden Kandidaten rückwärts. Nach einem gefilterten Treffer genügt dessen Zentrum als obere Suchgrenze auch für das ungefilterte Minimum.

### Reproduktion

Python 3, nur Ganzzahlarithmetik. Die Grenze ist einschließlich. Eine fehlende Ergebniszeile innerhalb eines Ergebnispaares (Ausgabe None) bedeutet: kein Treffer bis zur ausgewiesenen Grenze.

```python
from itertools import product


def backward_word(x, h):
    blocks = []
    for i in range(h):
        l = 0
        while x % 3 == 0:
            x = 4 * (x // 3)
            l += 1
            if l > 3:
                return None
        if l == 0:
            return None
        k = 0
        while x % 9 == 8:
            x = (8*x - 1) // 9
            k += 1
            if i == h-1:  # linker Fensterrand
                break
            if k > 3:
                return None
        if k == 0:
            return None
        blocks.append("B"*k + "A"*l)
    return "".join(reversed(blocks))


def longest_repeat(w):
    for j in range(1, len(w)+1):
        windows = {w[i:i+j] for i in range(len(w)-j+1)}
        if len(windows) == len(w)-j+1:
            return j-1


def search(h, cap):
    best = [None, None]
    for runs in product(range(1, 4), repeat=2*h-1):
        v = "".join("B"*k + "A"*l for k, l in
                    zip(runs[::2], runs[1::2] + (1,)))
        d, m, n = 1, 1, 0
        for c in v:
            if c == "A":
                d, m, n = 4*d, 3*m, 3*n
            else:
                d, m, n = 8*d, 9*m, 9*n + d
        s = (-n * pow(m, -1, d)) % d
        limit = best[1][0] if best[1] else cap
        for l in (1, 2, 3):
            # Unmittelbare Vergangenheit B A^l
            mod = 3**(l+2)
            t = 3**l * ((-pow(4**l, -1, 9)) % 9)
            first = s + d * (((t-s) * pow(d, -1, mod)) % mod)
            for x in range(first, limit+1, d*mod):
                u = backward_word(x, h)
                if u is None:
                    continue
                R = longest_repeat(u+v)
                row = (x, R, u, v)
                if best[0] is None or x < best[0][0]:
                    best[0] = row
                if 2**R <= h**3 and (best[1] is None or x < best[1][0]):
                    best[1] = row
    return best


for h, cap in [(2, 10**8), (3, 10**10), (4, 10**12),
               (5, 10**15), (6, 10**16)]:
    print(h, cap, search(h, cap), flush=True)
```

**Offene Frage.** Gibt es feste Konstanten C und d mit einem legalen Zentrum höchstens h^d und R höchstens C·log₂ h für unendlich viele h bei K=3? Der Filter trennt die beiden Minima auf allen fünf untersuchten Skalen. Eine unbeschränkte Familie, ein allgemeiner Ausschluss und eine Lean-Verifikation stehen aus.
