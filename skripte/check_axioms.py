#!/usr/bin/env python3
"""Prueft Ausgaben von `lake env lean Collatz/AxiomReport*.lean`.

Aufruf: check_axioms.py BERICHT.txt QUELLE.lean [BERICHT2.txt QUELLE2.lean ...]

Fehler (Exit 1), wenn
- ein Satz von einem Axiom ausserhalb {propext, Classical.choice, Quot.sound} abhaengt
  (insbesondere sorryAx, Lean.ofReduceBool, Lean.trustCompiler),
- die ausgegebenen Satznamen (mit Vielfachheit) nicht genau den `#print axioms`-Zeilen
  der Quelle entsprechen: fehlende, unerwartete und doppelte Eintraege werden gemeldet.

Namen werden ohne das Praefix `Collatz414.` verglichen.
"""
import os
import re
import sys
from collections import Counter

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PREFIX = "Collatz414."
PRINT = re.compile(r"^#print axioms\s+(\S+)", re.M)


def norm(name):
    name = name.strip()
    return name[len(PREFIX):] if name.startswith(PREFIX) else name
DEP = re.compile(r"^'([^\n]+?)' depends on axioms: \[([^\]]*)\]", re.M)
NODEP = re.compile(r"^'([^\n]+?)' does not depend on any axioms", re.M)


def check_text(text, src, label="Bericht", source="Quelle"):
    expected = Counter(norm(n) for n in PRINT.findall(src))
    found, bad = Counter(), []
    for m in DEP.finditer(text):
        found[norm(m.group(1))] += 1
        axioms = {a.strip() for a in m.group(2).replace("\n", " ").split(",") if a.strip()}
        extra = axioms - ALLOWED
        if extra:
            bad.append(f"{m.group(1)}: {sorted(extra)}")
    for n in NODEP.findall(text):
        found[norm(n)] += 1
    if "sorryAx" in text and not any("sorryAx" in b for b in bad):
        bad.append("sorryAx kommt in der Ausgabe vor")
    missing = sorted((expected - found).elements())
    unexpected = sorted((found - expected).elements())
    ok = not bad and not missing and not unexpected
    lines = [f"### {label}",
             f"- Eintraege: {sum(found.values())} (erwartet {sum(expected.values())} laut {source})",
             f"- Zulaessige Axiome: {', '.join(sorted(ALLOWED))}"]
    lines += [f"- VERSTOSS: {b}" for b in bad]
    lines += [f"- FEHLT: {n}" for n in missing]
    lines += [f"- UNERWARTET/DOPPELT: {n}" for n in unexpected]
    lines.append(f"- Ergebnis: {'OK' if ok else 'FEHLER'}")
    return ok, "\n".join(lines)


def check(report, source):
    text = open(report, encoding="utf-8").read()
    src = open(source, encoding="utf-8").read()
    return check_text(text, src, os.path.basename(report), source)


def main(argv):
    if len(argv) < 3 or len(argv) % 2 == 0:
        print(__doc__)
        return 2
    all_ok, out = True, []
    for i in range(1, len(argv), 2):
        ok, msg = check(argv[i], argv[i + 1])
        all_ok &= ok
        out.append(msg)
    report = "\n\n".join(out)
    print(report)
    summary = os.environ.get("GITHUB_STEP_SUMMARY")
    if summary:
        with open(summary, "a", encoding="utf-8") as f:
            f.write("## Axiom-Bericht\n\n" + report + "\n")
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
