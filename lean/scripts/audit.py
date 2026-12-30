#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. See LICENSE.
"""Check the proof sources and the axiom reports for every mapped declaration."""
import argparse
import csv
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"Classical.choice", "propext", "Quot.sound"}
BANNED = re.compile(r"\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|extern|csimp|"
                    r"implemented_by|debug\.skipKernelTC|Lean\.ofReduceBool|Lean\.trustCompiler)\b"
                    r"|\bdecide\s+\+native\b")
GOAL = re.compile(r"^  sorry$", re.MULTILINE)
REPORT = re.compile(r"^'([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)\s*$", re.M)


def targets():
    config = json.loads((ROOT / "comparator.json").read_text())
    if set(config["permitted_axioms"]) != ALLOWED:
        raise ValueError("Invalid permitted axioms")
    with (ROOT / "CLAIM_MAP.tsv").open() as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    compared = [row["lean_declaration"] for row in rows if row["comparator"] == "yes"]
    if compared != config["theorem_names"] or len(set(compared)) != len(compared) or not compared:
        raise ValueError("The claim map and comparison targets differ")
    return compared


def scan(names):
    for path in ROOT.rglob("*.lean"):
        if ".lake" in path.relative_to(ROOT).parts:
            continue
        source = path.read_text()
        if path.name == "RegistryChallenge.lean":
            source, removed = GOAL.subn("", source)
            if removed != len(names):
                raise ValueError("Wrong number of challenge goals")
        found = BANNED.search(source)
        if found:
            raise ValueError(f"{path}: {found.group()}")
    print("PASS proof source scan")


def inspect(output, names):
    dependencies = REPORT.findall(output)
    if [entry[0] for entry in dependencies] != names:
        raise ValueError("Missing, repeated or unexpected axiom report")
    for name, words in dependencies:
        used = set(filter(None, (word.strip() for word in words.split(","))))
        if used - ALLOWED:
            raise ValueError(f"{name} uses {used - ALLOWED}")
        print(f"PASS {name}  {', '.join(sorted(used))}")


def test():
    assert BANNED.search("theorem fake : False := by sorry")
    assert BANNED.search("by native_decide")
    assert not BANNED.search("by exact True.intro")
    inspect("'Example' depends on axioms: [propext]", ["Example"])
    for bad in ["", "'Example' depends on axioms: [sorryAx]"]:
        try:
            inspect(bad, ["Example"])
        except ValueError:
            continue
        raise AssertionError(bad)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scan", action="store_true")
    parser.add_argument("--test", action="store_true")
    options = parser.parse_args()
    if options.test:
        test()
        return
    names = targets()
    scan(names)
    if not options.scan:
        result = subprocess.run(["lake", "env", "lean", "PrintAxioms.lean"],
                                cwd=ROOT, text=True, stdout=subprocess.PIPE)
        print(result.stdout)
        result.check_returncode()
        inspect(result.stdout, names)


if __name__ == "__main__":
    main()
