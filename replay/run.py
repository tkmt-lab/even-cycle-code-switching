"""Replay the routes of the paper from the definition of an identifying code.

Usage: python3 -B replay/run.py            print the summary as JSON
       python3 -B replay/run.py --compare  compare it with replay/summary.json
Only the standard library is used.
"""
import argparse
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
CYCLES = (6, 8, 10, 12, 14, 16)
LARGE = range(9, 33)


def require(ok, why):
    if not ok:
        raise ValueError(why)


def unique(pairs):
    out = {}
    for key, value in pairs:
        require(key not in out, f"duplicate key {key}")
        out[key] = value
    return out


def load(path):
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique)


def signature(code, v, n):
    return frozenset(code & {(v - 1) % n, v, (v + 1) % n})


def identifying(code, n):
    signatures = {signature(code, v, n) for v in range(n)}
    return frozenset() not in signatures and len(signatures) == n


def parse(text, n):
    """Read '+v' and '-v' tokens. Each label must occur exactly once."""
    moves = []
    for token in text.split(" "):
        found = re.fullmatch(r"([+-])(0|[1-9][0-9]*)", token)
        require(found, f"C{n}: malformed move {token!r}")
        moves.append((found[1], int(found[2])))
    require(sorted(v for _, v in moves) == list(range(n)), f"C{n}: labels are not used once each")
    return moves


def replay(moves, n):
    """Return every placement. Reject a wrong move, a bad code or a wrong end."""
    code = set(range(0, n, 2))
    states = [frozenset(code)]
    for t, (sign, v) in enumerate(moves, 1):
        require(v in range(n) and (v in code) == (sign == "-"), f"C{n} move {t}: wrong sign")
        code ^= {v}
        states.append(frozenset(code))
    for t, state in enumerate(states):
        require(identifying(state, n), f"C{n} time {t}: not an identifying code")
    require(states[-1] == frozenset(range(1, n, 2)), f"C{n}: does not end at the odd labels")
    return states


def times(m):
    """Section 5: the move at which each label changes."""
    out = {}
    for j in range(m):
        out[2 * j + 1] = j + 1 if j <= 2 else 2 * j - 2
        out[2 * j] = {0: 2 * m - 2, 1: 2 * m - 1, m - 1: 2 * m}.get(j, 2 * j + 1)
    return out


def steps(m):
    """Section 5: the same route written as a procedure."""
    moves = [("+", 1), ("+", 3), ("+", 5)]
    for i in range(2, m - 1):
        moves += [("+", 2 * i + 3), ("-", 2 * i)]
    return moves + [("-", 0), ("-", 2), ("-", 2 * m - 2)]


def describe(states, m):
    sizes = [len(s) for s in states]
    return {"m": m, "moves": len(states) - 1, "states": len(states),
            "peak": max(sizes), "spare": max(sizes) - m, "first_peak_move": sizes.index(max(sizes))}


def four_cycle():
    rows = {}
    for name, code in (("E", {0, 2}), ("O", {1, 3})):
        require(not identifying(code, 4), "C4 endpoint unexpectedly identifies")
        rows[name] = [[v, w, sorted(signature(code, v, 4))] for v in range(4) for w in range(v + 1, 4)
                      if signature(code, v, 4) == signature(code, w, 4)]
    return rows


def summary(routes):
    require([r["cycle"] for r in routes] == list(CYCLES), "cycles missing, repeated or reordered")
    small = []
    for row in routes:
        require(row.keys() == {"cycle", "moves"}, "unexpected route fields")
        n = row["cycle"]
        states = replay(parse(row["moves"], n), n)
        small.append(describe(states, n // 2))
        if n == 16:
            boundary = {"move": 8, "missing_even": sorted(set(range(0, 16, 2)) - states[8]),
                        "odd": sorted(v for v in states[8] if v % 2)}
    large = []
    for m in LARGE:
        when = times(m)
        require(sorted(when.values()) == list(range(1, 2 * m + 1)), f"m={m}: times are not a bijection")
        moves = steps(m)
        require([v for _, v in moves] == sorted(when, key=when.get), f"m={m}: times and steps differ")
        large.append(describe(replay(moves, 2 * m), m))
    return {"small": small, "C4_equal_signatures": four_cycle(),
            "C16_after_move_8": boundary, "section_5": large}


def current():
    data = load(HERE / "routes.json")
    require(data.keys() == {"routes"}, "unexpected fields in routes.json")
    return summary(data["routes"])


def render(result):
    return json.dumps(result, indent=1) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--compare", action="store_true")
    result = current()
    if parser.parse_args().compare:
        require(load(HERE / "summary.json") == result, "summary.json differs from the replay")
        print(f"PASS {len(result['small'])} printed routes, {len(result['section_5'])} section 5 routes")
    else:
        sys.stdout.write(render(result))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, TypeError, AttributeError) as error:
        sys.exit(f"FAIL {error}")
