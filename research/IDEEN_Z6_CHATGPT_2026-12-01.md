# Z6-Ideenpapier · 01.12.2026

Geprüfter Ausgangsstand `50c0ccc64b4de1bce660b8833058366e7eeb1922`. Gelesen wurden Denkrahmen, Beweispfad und die einschlägigen Stellen in `StairSum.lean`, `FollowWord.lean` und `ZRNearCritical.lean`. Status: eigene Herleitungen, ein ganzzahliger Rechentest und offene Beweisziele. Neuheit, unabhängige Gegenprüfung und Lean-Verifikation stehen aus.

## 1. Rangfolge an Blockgrenzen erhalten

**Mechanismus / Ebene / Frage / Konkurrenz** — Distinkte ganzzahlige Zustände und affine Spurformel / von den Werten einer einzelnen Spur zur relativen Ordnung zweier gleichzeitig gelesener Teilspuren / kann eine halbe Umdrehung ihre Rangfolge vertauschen? / Fehlstellen- und Halbperiodensätze, Abstandstests, Literaturauftrag 1.

**T1 – Mechanismus.** Zerlege das zyklische Wort in zwei Zeilen gleich vieler Zellen. Die zwei Wörter jeder Spalte sollen dieselben Buchstabenzahlen haben. Schreibe für diese Spalte $D=2^p,M=3^q,E=N(C_2)-N(C_1)$. Für die Differenzen $u,v$ der Zustände am Eintritt und Austritt liefert die vorhandene Spurformel $Dv=Mu+E$. In einer primitiven geschlossenen Spur sind beide Differenzen ungleich null. Bei einem Vorzeichenwechsel wäre $|E|=M|u|+D|v|\ge M+D$. Nach einer Zeile ist die Differenz aber genau das Negative der Anfangsdifferenz. Der vorgeschlagene Widerspruch vergleicht **mindestens einen erforderlichen mit null möglichen Rangwechseln**, sobald jede Spalte $|E|<M+D$ erfüllt.

**T2 – Ebene.** Die Paarung verbindet verschiedene Positionen derselben hypothetischen Bahn. Verschiedene Zellen einer Spalte dürfen verschiedene Folgewörter sein. Allgemein wäre bei $r$ gleich aufgebauten Zeilen und paarweise erhaltener Ordnung die Rangfolge nach einem Zeilendurchlauf unverändert, obwohl die Zeilenstarts zyklisch permutiert werden. Für den ersten Meilenstein genügt $r=2$.

**T3 – Zuschnitt.** Erste Zielfamilie: Wähle eine Grundzeile aus $U=BBA,V=BBBA$, beginnend mit $U$. Die erste Zeile bleibt so stehen. In der zweiten wird das erste $U$ zu $BAB$, jedes weitere $U$ bleibt stehen, jedes $V$ darf unabhängig $BBAB$ oder $BBBA$ sein. Der einzelne Tausch am Ende einer geänderten Zelle hat $|E|/D=1/32$: $N(AB)=4,N(BA)=3$, und ein gemeinsames Präfix kürzt sich bei dieser Normierung heraus. Das erste geänderte $U$ erzeugt zyklisch genau einen maximalen B-Lauf der Länge eins. Alle anderen A-Abstände enthalten zwei bis vier B. Dieser Marker soll zugleich Primitivität und die Abgrenzung von sämtlichen Rotationen gewöhnlicher U/V-Expansionen sichern. Das Ziel braucht keine externe Mindesthöhe.

**T4 – Besetzung.** Offen. Die hier gewählte Paarung erzeugt bei vielen Änderungen unbeschränkt viele Fehlstellen. Das allein schließt die Anwendbarkeit eines anderen bekannten Offsets oder eines bestehenden Halbperiodensatzes nicht aus.

**T5 – Reichweite.** Für eine feste Grundzeile mit $n$ Blöcken und $j$ V gibt es $2^j$ markierte Varianten. Verwende die Parameter aus `zr6_params` mit $j=2b$. Die halbe Steigung ist $\rho=3^{5n+4b}/2^{8n+6b}<1$, die volle $\rho^2$. Aus $1-\rho<1/K$ folgt $1-\rho^2<2/K$. Die Parameter erlauben gleichzeitig unbeschränkt viele A/B-Laufpaare $2n$, beschränkte Einzelläufe und beliebig kleine positive Driftlücke. Das Defizit zählt Rangwechsel. Ein Defizit der harmonischen Masse unter $9\Lambda$ wird hier nicht beansprucht. Die Barriere ist die Existenz einer Spaltenpaarung mit kontrollierten lokalen Differenzen.

**T6 – Absicherung.** Offen. Zuerst Vorzeichenlemma, eindeutigen Marker einschließlich beider Zeilengrenzen und die Rangumkehr unabhängig prüfen. Dann erst über eine Formalisierung entscheiden.

## 2. Ganzzahlige Gegenprobe für große lokale Differenzen

**Mechanismus / Ebene / Frage / Konkurrenz** — positive Darstellbarkeit durch zwei teilerfremde Zahlen / von einer Betragsschranke zur Gittergleichung einer Spalte / kann ein lokal zu großer Zähler überhaupt einen strikten Rangwechsel finanzieren? / lokale Kongruenz- und Fenstertests, Literaturauftrag 2.

**T1.** Ein strikter Rangwechsel erfordert $|E|=Mx+Dy$ mit $x,y\ge1$. Für eine nichtleere Spalte sei $x_0\in[1,D]$ der kleinste positive Vertreter von $|E|M^{-1}\bmod D$. Der exakte arithmetische Test für diese Darstellung lautet $Mx_0+D\le |E|$. Eine mögliche Darstellung besagt noch nichts über die Einbettung in eine geschlossene Spur.

**T2.** Die Eingabe sind zwei frei aus der Familie gewählte lokale Zellen. Weder der Rotationszähler des Gesamtworts noch ein unbekanntes Zyklusminimum gehen ein.

**T3.** Ziel ist eine größere Klasse lokal ordnungserhaltender Spalten. Als Belastungstest dienen $A^lB^k,B^kA^l$. Hier ist $|E|=(4^l-3^l)(9^k-8^k)$. Für diese Spalten gibt es zwischen Anfang und Ende keinen echten gleich zusammengesetzten Präfixschnitt.

**T4.** Offen. Die elementare Darstellung durch zwei Erzeuger ist kein Neuheitsanspruch. Zu suchen ist ihre Anwendung auf die Rangordnung zyklisch gekoppelter Teilspuren.

**T5.** Bei $(l,k)=(5,11),(10,24),(20,48)$ versagt jeweils der Betragstest. Als mögliche positive Eingangsabstände bleiben höchstens $1,14,312$. Der kleinste zulässige Restvertreter liegt jedes Mal darüber. Hier gewinnt der Gittertest tatsächlich drei lokale Fälle hinzu. Ein einziger darstellbarer Wert beendet dieses lokale Zertifikat für die betreffende Spalte. Eine unbeschränkte Zusatzfamilie für diesen stärkeren Test bleibt offen.

**T6.** Exakter Rechentest unten. Als nächste Gegenprobe gezielt darstellbare lokale Differenzen suchen und bereits vom Folgewort-Test erledigte globale Beispiele kennzeichnen.

## 3. Negative Kontrolle mit teilerfremden Buchstabenzahlen

**Mechanismus / Ebene / Frage / Konkurrenz** — Teilbarkeit beider Buchstabenzahlen durch die Zeilenzahl / von der lokalen Ordnung zurück zur globalen Zusammensetzung / wann ist jede solche Zerlegung schon vor der ersten Rechnung unmöglich? / Halbperioden- und Faktorkriterien, Literaturauftrag 3.

**T1.** Bei $r>1$ Zeilen mit spaltenweise gleicher Zusammensetzung sind beide Gesamtanzahlen Vielfache von $r$. Der ggT ist hier ein notwendiger Vorfilter.

**T2.** Verwende nur eine Grundzeile aus Idee 1 und ändere ihr erstes $U$ zu $BAB$. Mit den Parametern aus `zr6_params` zählt sie $n$ Zeichen A und $2n+2b$ Zeichen B. Wegen ungeradem $n$ und $\gcd(n,b)=1$ ist der ggT eins.

**T3.** Ziel ist eine harte Negativkontrolle für die Methode. Auch nach Rotation bleiben die Anzahlen gleich. Der einzelne kurze B-Lauf legt die Kontrolle außerhalb gewöhnlicher U/V-Expansionen.

**T4.** Offen ist die Einordnung als Kontrollfamilie. Die Teilbarkeitsbeobachtung selbst ist elementar.

**T5.** Die volle Steigung dieser Einzelfolge ist genau $\rho$ aus Idee 1. Damit liegen auf der unerreichbaren Seite ebenfalls primitive, beliebig lange, fast kritische Wörter mit beschränkten Läufen. Das betrifft jede Zeilenzahl $r>1$. Über die Existenz eines Zyklus für solche Wörter entscheidet die Kontrolle nichts.

**T6.** Die Parameteraussage stammt aus dem gepinnten Stand. Konstruktion und Methodenbarriere wurden hier nicht in Lean geprüft.

### Rechentest zu Idee 2

Ganzzahliger Rechenweg. Die Spalten der Ausgabe bedeuten $l,k$, Versagen des Betragstests, maximaler möglicher Eingangsabstand und Existenz der positiven Darstellung.

```python
for l, k in [(5, 11), (10, 24), (20, 48)]:
    D, M = 4**l * 8**k, 3**l * 9**k
    E = (4**l - 3**l) * (9**k - 8**k)
    x0 = (E * pow(M, -1, D)) % D or D
    print(l, k, E >= M + D, (E - D) // M, M*x0 + D <= E)
```

Ausgabe: `5 11 True 1 False`, `10 24 True 14 False`, `20 48 True 312 False`.

### Drei externe Suchaufträge für T4

1. Suche nach „half-period order preservation“, „rank reversal“, „paired affine paths“ und „cyclic permutation of distinct states“ bei binären Zyklen. Prüfe insbesondere 218, 242, 250 und 252 auf eine Folgerung für die **gesamte** Familie aus Idee 1. Liefere Satz, Voraussetzungen und Übersetzung der Zeitachse.
2. Suche nach der lokalen Gleichung $M|u|+D|v|=|E|$ für gleich zusammengesetzte Teilwörter, auch unter „crossing trajectories“, „numerator difference“ und „positive semigroup“. Unterscheide einen lokalen Nichtkreuzungssatz von reinen Endpunktkongruenzen.
3. Suche nach Kriterien für synchronisierte Mehrfachzerlegungen bei teilerfremden Buchstabenzahlen. Prüfe, ob ein bekannter Satz variable Steigungen innerhalb einer Spalte zulässt und dadurch die Kontrollfamilie aus Idee 3 erreicht.

**Priorität:** 1 zuerst, weil eine konkrete unbeschränkte Familie und ein Defizit von mindestens einem Rangwechsel gegen null vorliegen, beides als überprüfbares Beweisziel. 2 danach, weil ein messbarer Gewinn gegenüber dem Betragstest vorliegt. 3 als Pflichtkontrolle jeder Erweiterung. Vor größerem Lean-Aufwand kommen der Besetzungsabgleich und die unabhängige Prüfung der Familienkonstruktion.
