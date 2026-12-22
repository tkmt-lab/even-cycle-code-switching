# The main theorem in Lean

With Lean 4.35.0 on the path, run `bash formal/verify.sh` from the root of
the distribution. It checks 31 files in a temporary directory and takes
under a minute on a current machine. Mathlib is not needed. The script also
prints the statement and the axioms of the main theorem.

## Definitions, all in Gate.lean

| Paper | Lean |
|---|---|
| Labels 2j and 2j+1 | `Vertex m` is `Fin m × Bool`, with `label` |
| Closed neighborhood and signature | `closed`, `trace`. A trace lists the vertices in one fixed order, so equal lists mean equal sets. |
| Identifying code | `identifies` |
| E and O | `E`, `O` |
| Number of sensors, difference in one move | `size`, `dist`, `Move` |
| Route with k spare sensors and n moves | `Path m k n s`, `Route m k n`. Both ends and all times between them satisfy the conditions. Labels may be used again. |
| Values of b(m) | `candidate` |
| Attainment and the two lower bounds | `Optimum m k n` |

## Order of the argument

1. Gate.lean proves the length bound `length_lower`, the case m = 3 and
   the first time with three holes, `first_three_holes`.
2. FirstRemoval, Basic, Legality, MoveBridge, CountBridge and SmallLower
   prove the lower bound for 4 ≤ m ≤ 8. Prefixes, SmallRoute and
   SmallOptimum give the printed routes and the optimum in that range.
3. Counting, Local, Geometry and ThreeHoleStatic prove the three-hole
   lemma. ThreeHoleLift, Integrated and Lower carry it to all routes with
   m ≥ 9. Attack holds examples, including the one at m = 8.
4. LargeSchedule defines the route of section 5. MovesTimes, MovesDist,
   Moves, Capacity, CyclicLabels, R096RouteGeometry, ScheduleFacts,
   Signatures and LargeRoute prove its properties.
5. Upper and Optimum combine these results in `cycleOptimum`. Consumer
   extracts the three parts.

Gate.lean also contains `classification`, an earlier statement with four
hypotheses. The main theorem does not use it. The local test as an
equivalence and the fact that E and O are the only minimum codes are not
formalized. The files are those of the project, except that one of two
modules named Geometry was renamed R096RouteGeometry together with its one
import line in Signatures.lean. Comments in Prefixes.lean name a file
witnesses.json, which is not part of this distribution and is not needed.
