"""Check this distribution with the Python standard library alone.

The paper, the claims, the guide and the Lean files are compared with a
replay of the routes. PDF text and Lean proofs have separate commands,
check_pdf.py and formal/verify.sh, because they need external tools.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "replay"))
import run as replay  # noqa: E402

IDS = list("TECFHBWUDKN")
WORDS = {5: "five"}
require, unique, load = replay.require, replay.unique, replay.load


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inventory():
    """Every file is listed once in MANIFEST.sha256 and in PROVENANCE.json."""
    rows = []
    for line in (ROOT / "MANIFEST.sha256").read_text().splitlines():
        item = re.fullmatch(r"([a-f0-9]{64})  ([.a-zA-Z0-9_/-]+)", line)
        require(item, "invalid manifest line")
        rows.append((item[2], item[1]))
    hashes = unique(rows)
    files = {}
    for path in ROOT.rglob("*"):
        rel = path.relative_to(ROOT)
        if rel.parts[0] == ".git" or rel.as_posix() == "MANIFEST.sha256":
            continue
        require(not path.is_symlink(), f"symlink {rel}")
        if not path.is_dir():
            require(path.is_file(), f"unexpected file type {rel}")
            files[rel.as_posix()] = path
    for name in ("changes.md", "paper.pdf"):
        require(name in files and files[name].stat().st_size > 0, f"missing or empty {name}")
    extra = sorted(hashes.keys() ^ files.keys())
    require(hashes and not extra, f"missing or unregistered files {extra}")
    require(list(hashes) == sorted(files), "manifest order")
    listed = load(ROOT / "PROVENANCE.json")["files"]
    require(listed == sorted(set(files) - {"PROVENANCE.json"}), "PROVENANCE.json file list")
    return hashes, files


def ranges(values):
    """Validate the table of spare numbers. It must cover m >= 3 without gaps."""
    require(values.keys() == {"spare", "moves_per_m"} and values["moves_per_m"] == 2, "claims values")
    rows, start = [], 3
    for row in values["spare"]:
        lo, hi, b = row["from"], row["to"], row["b"]
        require(type(lo) is int and type(b) is int and lo == start, "spare ranges")
        rows.append((lo, hi, b))
        if hi is None:
            break
        require(type(hi) is int and hi >= lo, "spare ranges")
        start = hi + 1
    require(len(rows) == len(values["spare"]) == 3 and rows[-1][1] is None and
            rows[0][0] == rows[0][1], "spare ranges")
    return rows


def spare(rows, m):
    return next(b for lo, hi, b in rows if lo <= m and (hi is None or m <= hi))


def tex_blocks(rows, routes, boundary):
    (a, _, x), (b, c, y), (d, _, z) = rows
    theorem = "\n".join([
        r"\[", " b(m)=", r" \begin{cases}",
        rf" {x} & (m={a}),\\", rf" {y} & ({b}\le m\le{c}),\\", rf" {z} & (m\ge{d}),",
        r" \end{cases}", r" \qquad \ell(m)=2m.", r"\]"])
    lines = [r"\begin{itemize}"]
    for row in routes:
        first, *rest = row["moves"].split(" ")
        body = r"\ ".join([first] + ["{" + move + "}" for move in rest])
        lines.append(rf"\item[$C_{{{row['cycle']}}}$] ${body}$")
    lines.append(r"\end{itemize}")
    evens, odds = (",".join(map(str, boundary[k])) for k in ("missing_even", "odd"))
    count = WORDS[len(boundary["odd"])]
    text = (f"On the boundary cycle $C_{{16}}$, right after the eighth move the even vertices ${evens}$ "
            f"are empty and the occupied odd vertices are the {count} vertices ${odds}$.")
    return {"theorem": theorem, "routes": "\n".join(lines), "boundary": text}


def check_tex(tex, expected):
    tags = re.findall(r"^% (begin|end) (\S+)$", tex, re.M)
    require(tags == [(edge, key) for key in expected for edge in ("begin", "end")],
            "missing, repeated or unknown marked passage in paper.tex")
    for key, text in expected.items():
        actual = tex.split(f"% begin {key}\n")[1].split(f"\n% end {key}")[0]
        require(actual == text, f"paper.tex passage {key} differs from the replayed data")


def guide_table(rows):
    lines = ["| Half length m | Cycle lengths | Spare sensors b(m) | Capacity | Shortest length |",
             "|---|---|---:|---:|---:|"]
    for lo, hi, b in rows:
        m = str(lo) if lo == hi else f"{lo} to {hi}" if hi else f"{lo} or more"
        n = str(2 * lo) if lo == hi else f"{2*lo} to {2*hi}" if hi else f"{2*lo} or more"
        lines.append(f"| {m} | {n} | {b} | m+{b} | 2m |")
    return "\n".join(lines)


def check_claims(claims, files, tex):
    provenance = load(files["PROVENANCE.json"])
    for metadata in (claims, provenance, load(files[".zenodo.json"])):
        require(metadata["version"] == "1.0.0" and metadata["publication_date"] == "2026-12-31",
                "release version or date")
    require(claims["status"] == provenance["status"] == "published",
            "release status")
    by_id = unique((row["id"], row) for row in claims["claims"])
    require(list(by_id) == IDS, "claim identifiers")
    for key, row in by_id.items():
        label = "sec:" + key
        require(row["locations"] == ["paper.tex#" + label] and
                tex.count(r"\label{" + label + "}") == 1, f"claim {key} location")
        require(row["evidence_files"] and set(row["evidence_files"]) <= files.keys(), f"claim {key} files")
        require(row["basis"] and bool(row["lean"]) == ("Lean" in row["basis"]), f"claim {key} basis")
        for item in row["lean"]:
            require(item["file"] in row["evidence_files"], f"claim {key} Lean file")
            source = files[item["file"]].read_text()
            require(len(re.findall(rf"^theorem {re.escape(item['name'])}\b", source, re.M)) == 1,
                    f"claim {key} declaration {item['name']}")
    rows = ranges(claims["values"])
    (a, _, x), (b, c, y), (d, _, z) = rows
    require(by_id["T"]["conclusion"] ==
            f"b({a})={x}, b(m)={y} for {b} <= m <= {c}, b(m)={z} for m >= {d}, and l(m)=2m for all m >= 3.",
            "claim T conclusion differs from the values")
    return rows


def lean_states(files):
    """Read the placements written out in the Lean files for m = 3,...,8."""
    out = {}
    gate = files["formal/Gate.lean"].read_text().split("private def six : ")[1].split("theorem six_path")[0]
    lists = re.findall(r"^  \| (\d+) => ofLabels \[([\d,]+)\]$", gate, re.M)
    out[3] = {int(t): frozenset(map(int, v.split(","))) for t, v in lists}
    text = files["formal/Prefixes.lean"].read_text()
    for m in range(4, 9):
        part = text.split(f"def s{m} : ")[1].split("\n\n")[0]
        masks = re.findall(r"^  \| (\d+|_) => fromMask (\d+) ", part, re.M)
        out[m] = {2 * m if t == "_" else int(t):
                  frozenset(v for v in range(2 * m) if int(mask) >> v & 1) for t, mask in masks}
    return out


def check_lean(files, rows, routes):
    (a, _, x), (_, c, y), (_, _, z) = rows
    line = f"def candidate (m : Nat) : Nat := if m = {a} then {x} else if m ≤ {c} then {y} else {z}"
    require(files["formal/Gate.lean"].read_text().splitlines().count(line) == 1, "Lean spare numbers")
    written = lean_states(files)
    for row in routes:
        n = row["cycle"]
        states = replay.replay(replay.parse(row["moves"], n), n)
        m = n // 2
        times = range(1, n) if m == 3 else range(1, n + 1)
        require(written[m] == {t: states[t] for t in times}, f"Lean placements for m={m}")


def main():
    hashes, files = inventory()
    routes = load(files["replay/routes.json"])["routes"]
    result = replay.current()
    require(load(files["replay/summary.json"]) == result, "summary.json differs from the replay")
    tex = files["paper.tex"].read_text()
    claims = load(files["claims.json"])
    rows = check_claims(claims, files, tex)
    require([row["m"] for row in result["small"]] == list(range(3, 9)), "small range")
    for row in result["small"] + result["section_5"]:
        require(row["spare"] == spare(rows, row["m"]) and row["moves"] == 2 * row["m"],
                f"values for m={row['m']}")
    require(all(row["first_peak_move"] == 4 for row in result["section_5"]), "first maximum in section 5")
    check_tex(tex, tex_blocks(rows, routes, result["C16_after_move_8"]))
    require(files["README.md"].read_text().count(guide_table(rows)) == 1, "table in README.md")
    check_lean(files, rows, routes)
    for name, path in files.items():
        require(digest(path) == hashes[name], f"digest mismatch {name}")
    # Run the reader's own entry point in the same mode and in a child process.
    mode = "-OB" if sys.flags.optimize else "-B"
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
    subprocess.run([sys.executable, mode, "replay/run.py", "--compare"], cwd=ROOT, env=env, check=True)
    require(inventory()[0] == hashes, "distribution changed")
    print(f"Manifest OK, {len(files)} files. Claims OK, {len(claims['claims'])} entries.")
    print("NOT RUN here: PDF text (check_pdf.py), Lean proofs (formal/verify.sh)")
    small, large = (sum(row["states"] for row in result[k]) for k in ("small", "section_5"))
    print(f"PASS {len(result['small'])} printed routes with {small} placements, "
          f"{len(result['section_5'])} section 5 routes with {large} placements")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, IndexError, TypeError, AttributeError,
            subprocess.SubprocessError) as error:
        sys.exit(f"FAIL {error}")
