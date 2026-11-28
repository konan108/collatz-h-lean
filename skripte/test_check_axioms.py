#!/usr/bin/env python3
"""Regressionstests fuer check_axioms.py (laufen in der CI vor dem Build)."""
import os
import sys
import unittest

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check_axioms import check_text  # noqa: E402

SRC = """open Collatz414
#print axioms foo
#print axioms bar'
#print axioms NFParams.baz
#check @foo
"""
STD = "[propext, Classical.choice, Quot.sound]"


def report(names, axioms=STD):
    return "\n".join(f"'Collatz414.{n}' depends on axioms: {axioms}" for n in names) + "\n"


class CheckAxioms(unittest.TestCase):
    def test_ok(self):
        self.assertTrue(check_text(report(["foo", "bar'", "NFParams.baz"]), SRC)[0])

    def test_no_axioms_entry(self):
        text = report(["foo", "bar'"]) + "'Collatz414.NFParams.baz' does not depend on any axioms\n"
        self.assertTrue(check_text(text, SRC)[0])

    def test_no_axioms_before_entry(self):
        # Eintrag ohne Axiome direkt vor einem normalen Eintrag darf nicht verschmelzen
        text = "'Collatz414.NFParams.baz' does not depend on any axioms\n" + report(["foo", "bar'"])
        self.assertTrue(check_text(text, SRC)[0])

    def test_multiline_axiom_list(self):
        text = report(["foo", "bar'"]) + \
            "'Collatz414.NFParams.baz' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
        self.assertTrue(check_text(text, SRC)[0])

    def test_missing(self):
        self.assertFalse(check_text(report(["foo", "bar'"]), SRC)[0])

    def test_replaced_by_duplicate(self):
        # Eintrag fuer bar' entfernt und durch Kopie von foo ersetzt: gleiche Anzahl, muss scheitern
        self.assertFalse(check_text(report(["foo", "foo", "NFParams.baz"]), SRC)[0])

    def test_unexpected(self):
        self.assertFalse(check_text(report(["foo", "bar'", "NFParams.baz", "extra"]), SRC)[0])

    def test_sorry(self):
        text = report(["foo", "bar'"]) + report(["NFParams.baz"], "[propext, sorryAx]")
        self.assertFalse(check_text(text, SRC)[0])

    def test_other_axiom(self):
        text = report(["foo", "bar'"]) + report(["NFParams.baz"], "[Lean.ofReduceBool]")
        self.assertFalse(check_text(text, SRC)[0])


if __name__ == "__main__":
    unittest.main()
