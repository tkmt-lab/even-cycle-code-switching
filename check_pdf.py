"""Compare the text of paper.pdf with the data. Needs pdftotext (Poppler).

Exit status 0: checked. 1: a difference. 2: not run, because paper.pdf
or pdftotext is absent. Status 2 says nothing about the PDF.
"""
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "replay"))
import run as replay  # noqa: E402


def flat(text):
    """Drop white space and unify the minus signs used by PDF fonts."""
    return re.sub(r"\s+", "", text.replace("\u2212", "-").replace("\u2013", "-"))


def main():
    pdf = ROOT / "paper.pdf"
    if not pdf.is_file() or shutil.which("pdftotext") is None:
        print("NOT RUN: paper.pdf or pdftotext is missing", file=sys.stderr)
        return 2
    done = subprocess.run(["pdftotext", "-layout", str(pdf), "-"], check=True, capture_output=True)
    text = done.stdout.decode("utf-8")
    replay.require("??" not in text and "\ufffd" not in text, "unresolved reference or character")
    body = flat(text)
    for row in replay.load(ROOT / "replay/routes.json")["routes"]:
        replay.require(body.count(flat(row["moves"])) >= 1, f"route on C{row['cycle']} not found in the PDF")
    boundary = replay.current()["C16_after_move_8"]
    for key in ("missing_even", "odd"):
        replay.require(",".join(map(str, boundary[key])) in body, f"C16 {key} not found in the PDF")
    print("PASS paper.pdf contains the six routes and the C16 placement")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, OSError, KeyError, subprocess.SubprocessError) as error:
        sys.exit(f"FAIL {error}")
