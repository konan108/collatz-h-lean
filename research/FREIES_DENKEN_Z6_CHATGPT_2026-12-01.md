# Z6: Wie weit hebt ein langer B-Lauf die benachbarten Täler an?

Forschungsnotiz vom 01.12.2026 zum Stand `ad2e9f3ddfd977fcd03217d1e3c9d2b281e99c99`. Grundlage sind der Beweispfad und beide Ergebnisnotizen zum Vorzeichenlemma. Status: elementare Herleitung für eine Teilklasse, zwei exakte Rechentests, keine Lean-Verifikation und kein geprüfter Neuheitsanspruch.

## 1. Ein langer Abstieg kann die Höhe nicht beliebig vernichten

Betrachte einen hypothetischen positiven ganzzahligen Umlauf mit beiden Zeichen. Schreibe ihn zyklisch in B-Läufen der Längen $k_i$ und nachfolgenden A-Läufen der Längen $l_i$. Sei $x_i$ das Tal vor dem B-Lauf und $y_i$ der Gipfel danach. Dann gelten

$$y_i+1=(9/8)^{k_i}(x_i+1),\qquad x_{i+1}=(3/4)^{l_i}y_i.$$

Die erste Gleichung gibt $8^{k_i}\mid x_i+1$, also $x_i\ge8^{k_i}-1$ und $y_i\ge9^{k_i}-1$. Entscheidender ist die zweite. Da $x_{i+1}$ ganz ist, gilt $y_i=4^{l_i}m$ mit ganzem $m\ge1$. Für $\alpha=\log_4 3$ erhält man

$$x_{i+1}=3^{l_i}m=y_i^\alpha m^{1-\alpha}\ge y_i^\alpha.$$

Die Abschätzung ist unabhängig von der Länge des Abstiegs. Sie benutzt die Legalität am Gipfel und gilt auch ohne geschlossene Spur. Lokal ist der Exponent scharf: Für $y=4^l$ ist $x'=3^l=y^\alpha$. Ob solche Gipfel einem vorgegebenen langen B-Lauf folgen können, ist eine zusätzliche arithmetische Frage.

**Reichweite.** Nach einem B-Lauf der Länge mindestens $K$ gilt am $d$-ten folgenden Tal, $d\ge1$,

$$x_{i+d}\ge(9^K-1)^{\alpha^d}.$$

Für $d=1$ folgt dies aus dem Gipfel. Für den Induktionsschritt genügt $y_j\ge x_j$. Ein langer B-Lauf schützt also auch kurze B-Läufe hinter mehreren unbeschränkt langen A-Läufen vor kleinen Startwerten. Weder eine Wiederholung noch gleiche Worthälften werden benötigt. Bei $d$ in der Größenordnung von $\log K/|\log\alpha|$ fällt der garantierte Logarithmus der Höhe allerdings auf konstante Größe.

## 2. Die Drift kostet pro Lauf, nicht pro Zeichen

Setze $D_w=2^{p(w)}, M_w=3^{q(w)}$ und $\Lambda=\log(D_w/M_w)>0$. Die Produktformel aus dem Beweispfad teleskopiert auf jedem B-Lauf. Sein exakter Beitrag lautet

$$\log(1+1/x_i)-\log(1+1/y_i)<1/x_i.$$

Das folgt durch Division von $(y_i+1)/(x_i+1)=(9/8)^{k_i}$ durch $y_i/x_i$ und anschließende Summation der logarithmischen Quotienten. Äquivalent ist $\exp(\Lambda)=\prod_i (1+1/x_i)/(1+1/y_i)$, denn die realen Zustandsquotienten multiplizieren sich im Umlauf zu eins.

**Ganzzahliger Ausschlusstest.** Es gebe $r$ B-Läufe. Vor jedem kurzen Lauf liege in zyklischer Rückwärtsrichtung in höchstens $h$ Laufabständen ein Lauf der Länge $\ge K$. Mindestens ein langer Lauf sei vorhanden. Setze

$$L=\left\lfloor (3K-1)(3/4)^h\right\rfloor.$$

Dann wäre jedes Tal mindestens $2^L$: am langen Lauf wegen $8^K-1\ge2^{3K-1}$, an folgenden Tälern wegen $9^K-1\ge2^{3K-1}$ und $\alpha>3/4$. Notwendig wäre daher

$$1-M_w/D_w\le\Lambda < r/2^L.$$

Somit reicht $rD_w\le(D_w-M_w)2^L$ zum Ausschluss. Das ist eine hinreichende Bedingung, ohne externe Untergrenze für das Zyklusminimum. Eine schärfere Fassung summiert für jedes Tal die Kehrwerte seiner jeweils besten transportierten Höhenschranke.

## 3. Zwei Belastungstests

**A. Jenseits der Betragsschranke am ausgezeichneten Schnitt.** Wähle $P=B^b A^a$. Die zweite Hälfte $Q$ besteht aus $r$ Paaren $A^{a_i}B^{b_i}$, mit möglichst gleichmäßig verteilten positiven Längen und denselben Gesamtanzahlen. Sei $k=\lfloor b/r\rfloor$, $D=4^a8^b$, $M=3^a9^b<D$. Es gilt $N(P)/D=(3/4)^a((9/8)^b-1)<1$, während schon der letzte B-Lauf $N(Q)/D\ge(9/8)^k-1$ erzwingt. Die Differenz kann die Schwelle $D+M$ also um einen exponentiell in $k$ wachsenden Faktor übersteigen. Zyklisch hat $PQ$ höchstens $r+1$ B-Läufe, alle mindestens $k$ lang. Hier genügt schon die Laufmasse ohne Transport.

**B. Zwei Drittel der B-Läufe haben Länge eins.** Wähle $t$ Gruppen von B-Lauflängen $(k_i,1,1)$, getrennt durch beliebige positive A-Läufe mit Summe $a\ge3t$. Verteile $b-2t$ B auf die $t$ langen Läufe. Der folgende Test verwendet ihre möglichst gleichmäßige Verteilung. Dann gelten $r=3t$, $K=\lfloor(b-2t)/t\rfloor$ und $h=2$. Die vier Zusammensetzungen im Skript sind teilerfremd. Bei ihnen kann es in keiner Rotation zwei gleich gefüllte Hälften geben. Anders als bei A benötigt der hier verwendete Höhennachweis die Übertragung auf die kurzen Läufe.

| $a,b$ | A: ganzzahliger Anteil von $|N(Q)-N(P)|/(D+M)$ | B: Läufe | B: $K,L$ | Ausschluss A und B |
|---|---:|---:|---:|---|
| 52,127 | 85 | 12 | 29,48 | ja |
| 95,232 | 103 | 24 | 27,45 | ja |
| 165,403 | 291 | 36 | 31,51 | ja |
| 278,679 | 498 | 60 | 31,51 | ja |

Bei A ist ausschließlich der bezeichnete Schnitt auf Versagen der Betragsschranke geprüft. Andere Schnitte, die exakte Endpunktteilbarkeit und andere bekannte Ausschlüsse können dieselben Wörter erledigen. Bei B kann in diesen kleinen Beispielen auch die vorhandene Minimumschranke nach Einsetzen der verbesserten Mindesthöhe genügen. Die Tabelle belegt die Rechnung und keine Priorität.

**Unbeschränkter Zuschnitt für B (Herleitung).** Für jedes $t\ge2$ wähle die Gesamtanzahlen so, dass $1/t<\Lambda<2/t$ und $b$ beliebig groß ist. Das ist möglich: Für $u=\log(9/8)/\log(4/3)$ ist $u$ irrational (ein rationales Verhältnis ergäbe eine Gleichheit von Zweier- und Dreierpotenzen mit widersprüchlichen Exponenten). Daher ist der gebrochene Anteil von $bu$ dicht, auch für ungerade $b$ und nach Entfernen jedes endlichen Anfangsstücks. Mit $a=\lceil bu\rceil$ ist $\Lambda=(a-bu)\log(4/3)$. Für große $t$ liegt das gewünschte offene Intervall innerhalb des erreichbaren Bereichs. Für die wenigen kleinen $t$ mit zu großem Zielwert kann man stattdessen $a=\lceil bu\rceil+j$ mit geeignetem nichtnegativem ganzem $j$ wählen. Bei festem $t$ wächst $K$ unbegrenzt, während $1-M_w/D_w>1-e^{-1/t}$ bleibt. Damit greift der Test für hinreichend großes $b$. Lässt man dann $t$ wachsen, erhält man beliebig kleine positive Driftlücken und unbeschränkt viele Laufpaare. Für garantierte Primitivität kann man einen der langen Läufe zum eindeutig längsten machen, indem man, falls nötig, eine Einheit von einem anderen langen Lauf überträgt. Im Test setzt man dann vorsichtshalber $K=\lfloor(b-2t)/t\rfloor-1$. Ungerades $b$ verhindert gleich gefüllte Hälften. Die Klasse behält große Freiheit in der Verteilung der A-Läufe.

### Python zur Reproduktion (nur ganze Zahlen)

```python
def check(a,b,r):
    k=b//r
    P='B'*b+'A'*a
    Q=''.join('A'*((i+1)*a//r-i*a//r)+'B'*((i+1)*b//r-i*b//r)
              for i in range(r))
    D=4**a*8**b
    M=3**a*9**b
    def numerator(w):
        n,d=0,1
        for c in w:
            if c=='A': n,d=3*n,4*d
            else: n,d=9*n+d,8*d
        return n
    E=abs(numerator(Q)-numerator(P))
    # at most r+1 cyclic B runs, each of length >= k
    mass_ok=(r+1)*D**2 < (8**k-1)*(D**2-M**2)
    return k, E//(D+M), mass_ok

for a,b,r in [(52,127,4),(95,232,8),(165,403,12),(278,679,20)]:
    print(a,b,r,*check(a,b,r))

for a,b,t in [(52,127,4),(95,232,8),(165,403,12),(278,679,20)]:
    k=(b-2*t)//t
    L=(3*k-1)*9//16
    D,M=4**a*8**b,3**a*9**b
    print(a,b,3*t,k,L,3*t*D < (D-M)*2**L)
```

## 4. Wo ich weiterforschen würde

**Priorität: die kleinste erreichbare Höhe nach einem vorgegebenen Gipfelprofil.** Die Herleitung ersetzt $m$ in $y_i=4^{l_i}m$ bisher immer durch seine triviale Untergrenze eins. Dabei kommt derselbe Gipfel aus einem B-Lauf: Mit $k=k_i$, $l=l_i$ gilt für den positiven Restfaktor zwingend

$$4^l m\equiv-1\pmod {9^k}.$$

Der kleinste positive Vertreter $m_0(k,l)$ liefert direkt $x_{i+1}\ge3^l m_0(k,l)$. Das koppelt zwei **benachbarte** Lauflängen und kann gerade im Bereich $4^l\approx 9^k$ den größten Verlust der Potenzabschätzung beheben. Das ist eine untere Schranke aus einem echten Teilwort. Ihre lokale Berechnung sagt noch nichts über die weiteren Buchstaben.

**Erster konkreter Schritt:** Für $1\le k\le200$ jeweils die beiden $l$ unmittelbar unter und über $\log_4(9^k)$ untersuchen, also dort, wo die elementaren Schranken wechseln. Exakt $m_0=(-4^{-l})\bmod 9^k$ berechnen. Die kleinsten beobachteten Quotienten $3^l m_0/(9^k-1)^\alpha$ nach $k$ ordnen und die Ausreißer auf wiederkehrende Restklassen von $(k,l)$ prüfen. Ein kleines $m_0$ ist genauso interessant wie ein großes: Es liefert die konkrete Gleichung $4^l m_0+1=9^k h$, an der eine vorgeschlagene gleichmäßige Verstärkung scheitern könnte. Erst einen parametrischen Zuschnitt mit kontrollierten Ausreißern suchen, dann den Beitrag zum Ausschluss gegen reine Laufmasse, Minimumschranke und bekannte Zweiseitenfenster vergleichen.

**Vorabmessung zum ersten Schritt (gerechnet).** Alle 400 Inversen wurden ganzzahlig bestimmt. Bei Beschränkung auf $k\ge1,20,50,100$ lag der jeweils kleinste beobachtete Gewinn in Bits bei 0,208 / 61,744 / 158,042 / 315,227, jeweils am unteren Rand des betreffenden Bereichs. Nur Rangfolge und Logarithmen sind Gleitkommarechnungen. Das ist keine asymptotische Schranke.

```python
from math import log2

scores = []
for k in range(1,201):
    m9 = 9**k
    lo = (m9.bit_length()-1)//2
    for l in (lo,lo+1):
        m0 = (-pow(4**l,-1,m9)) % m9
        gain = l*log2(3)+log2(m0)-log2(3)/2*log2(m9-1)
        scores.append((gain,k,l,m0))
for cutoff in (1,20,50,100):
    gain,k,l,m0 = min(row for row in scores if row[1]>=cutoff)
    print(cutoff,k,l,round(gain,3))
```

**Ein analytisch zugänglicher Ausreißertyp.** Ist der tatsächliche Restfaktor $m=2^e$, verlangt die Kongruenz $9^k\mid 2^{2l+e}+1$. Der Exponent $v=2l+e$ muss ungerade sein. Für ungerades $v$ gilt $v_3(2^v+1)=1+v_3(v)$: Entfernt man einen Faktor drei aus $v$, kommt genau ein Dreier aus $X^2-X+1$ hinzu, da $X\equiv-1\pmod3$; bei zu drei teilerfremdem ungeradem Exponenten ist der Quotient $(2^v+1)/3$ modulo drei gleich $v$ (Entwicklung von $2=-1+3$). Also $3^{2k-1}\mid 2l+e$. Für $l$ in der untersuchten Übergangszone können kleine Zweierpotenzen als Restfaktoren bei wachsendem $k$ damit nicht auftreten. Der nächste enge Forschungsfall sind Restfaktoren $m=c2^e$ mit kleinem festem ungeradem $c>1$: Wie klein kann $e$ im Übergangsbereich sein? Für allgemeines $c$ liefert das vorstehende Argument keine Formel.

**Grenze.** Wörter mit ausschließlich kurzen Läufen liefern keinen hohen Ausgangsgipfel für dieses Argument. Auch ein einzelner langer Lauf mit einer weit entfernten Folge kurzer Läufe garantiert kein großes Minimum. Ich sehe hier einen prüfbaren Teilweg für Z6, keinen Mechanismus zur Vollständigkeit.
