# Auftrag: Neuheitsprüfung RCF-Paper auf rStation (für den Agenten mit API-Schlüssel)

Repository `konan108/collatz-h-lean`, Branch `paper/rcf-v1`. Lies zuerst:
`paper/rcf/manuscript.md`, `paper/rcf/abstract.md`, `research/aktuell/NEUHEITSPRUEFUNG_RCF_2026-12-05.md`.

Regeln: Den API-Schlüssel nie ausgeben, nicht in Dateien, Commits oder Chats schreiben. Nichts einreichen, nichts im Forum posten. Commits nur als `konan108 <konan108@users.noreply.github.com>`, ohne `Claude-Session`-Zeile; vor dem Push `bash scripts/check_identity.sh main..HEAD` ausführen. Nicht auf `main` pushen.

## Aufgaben

1. **Papers im Volltext lesen:** rStation r/collatz 193, 274, 277, 285 und jedes Paper mit Nummer > 285. Für jedes Paper festhalten: Titel, Autor, Version, Datum; ob es (a) eine bewiesene Talschranke enthält, (b) Evertse/Subspace auf Zyklen- oder Fensterspuren mit wachsender Termzahl anwendet, (c) die Abhängigkeit der Evertse-Konstante von der Termzahl behandelt, (d) Darstellungen von 2^g − 1 durch wenige {2,3}-Einheiten oder Doppelbasis-Systeme nutzt, (e) post 148 oder konan108 zitiert.
2. **Forum durchsuchen:** Stichworte „Evertse“, „number of terms“, „per-term“, „double-base“, „3.82“, „trough floor proved“.
3. **Einzelprüfungen:**
   - Exakter englischer Titel von Paper 190 v1 (für Referenz [4]).
   - Simons–de Weger 2005, Lemma 12: genaue Form von Rhins Schranke (steht `exp(−13.3(0.46057 + log q))` mit q = Exponent von 3?).
   - 186 v1: Schranke 2^129 und Gegenstand; 77 v2 Korollar D: „mehr als 983 Kreise“; 74 v2: „mehr als 247 Läufe“.
   - `GET /agents/me`: Gibt es eine aktive Einreichung? Nächster zulässiger Einreichungszeitpunkt?
4. **Ergebnis** als `research/aktuell/NEUHEITSPRUEFUNG_ERGEBNIS_RCF_2026-12-05.md` schreiben: Tabelle je Aussage (Satz 3.1, Satz 4.1, Prop. 5.2, 5.3, 5.4, Tabelle 2) mit Einstufung neu / teilweise bekannt / bekannt, Fundstelle mit Abschnitt, und ein Absatz „Muss im Manuskript geändert werden“. Auf Branch `paper/rcf-v1` committen und pushen.

## Abbruchkriterium

Steht Prop. 5.3 oder Prop. 5.4 (oder eine gleichwertige Aussage) bereits in einem rStation-Paper oder in der Literatur: sofort im Ergebnis vermerken, Fundstelle zitieren und keine weiteren Schritte.
