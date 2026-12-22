# What the checks establish

## Proofs

The article proves the theorem for all m at least 3. The Lean theorem
`cycleOptimum` in [formal/Optimum.lean](formal/Optimum.lean) has m and
the hypothesis 3 ≤ m as its only arguments. Its conclusion joins three
statements: a route with the stated spare number and 2m moves exists,
every route of any length needs at least that spare number, and every
route at that spare number has at least 2m moves.

| Statement in the paper | Lean | Paper proof | Replay |
|---|---|---|---|
| Theorem, all m ≥ 3 (T) | yes | yes | values attained for 3 ≤ m ≤ 32 |
| Local test as an equivalence, minimum size m (E) | no | yes | C4 endpoints rejected |
| Exactly two minimum codes (C) | no | yes | no |
| First removal of an even label (F) | yes | yes | no |
| Three-hole lemma, m ≥ 9 (H) | yes | yes | example at m = 8 |
| Four spare sensors needed, m ≥ 9 (B) | yes | yes | no |
| Six printed routes (W) | yes, within the capacity | direct check | yes, with the exact maximum |
| Route of section 5, m ≥ 9 (U) | yes | yes | 9 ≤ m ≤ 32 |
| At least 2m moves (D) | yes | yes | no |
| One spare sensor is not enough (K) | follows from T | yes, from known arguments | no |

The correspondence between the definitions in the paper and in Gate.lean
is made by reading. [formal/README.md](formal/README.md) states it.

## Lean run for this edition

On 22 December 2026 (UTC) the 31 files in `formal` were type checked from
an empty build directory with the official Linux build of Lean 4.35.0,
commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc. The downloaded archive
had SHA-256
7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d.
The main theorem depends on propext, Classical.choice and Quot.sound and
on no other axiom. A changed conclusion (2m+1 in place of 2m) was rejected.
No second kernel was run.

## PDF and manuscript review

On 22 December 2026 (UTC), two clean builds of [paper.pdf](paper.pdf)
from paper.tex with pdfLaTeX produced identical bytes. Each build used
three passes and the settings in PROVENANCE.json. The final logs showed
no unresolved references or overfull boxes. The PDF passed check_pdf.py.
All pages were also inspected as images.

A separate AI reader within the project read the manuscript and claim
index before the revisions in [changes.md](changes.md). The reader
checked the arguments and replayed the routes independently. This review
preceded typesetting and did not include a Lean run.

## Replay

`replay/run.py` starts from the definition of a signature and does not use
the local test. It rejects a removal from an empty vertex, a placement on
an occupied one, a repeated or missing label, an empty or repeated
signature at any time, and a wrong final placement.

* The six printed routes have 72 placements in all, both ends included.
  The printed text in the paper is generated from `replay/routes.json`,
  and the placements agree with those written out in the Lean files.
* On length 16 the placement after move 8 misses 0, 4 and 10 and has the
  odd labels 1, 3, 7, 9 and 13.
* On length 4 each endpoint gives two centers the same signature.
* The route of section 5 is replayed for m from 9 to 32, with 1,008
  placements. The formulas for the times and the three-step procedure
  give the same order of moves.

The replay attains the values. It does not search all routes, so the lower
bounds rest on the proofs. The finite range does not prove the general case.

## Independent checks before this edition

Before this edition, checks within the project derived parts of the argument
separately and then compared them with it. They covered the first removal,
the length bound, the finite cases, and the moves and signatures of the
route in section 5. One of them had constructed a different valid route on
length 18, which differs from the route of section 5 at times 16 and 17.
Both routes have 18 moves and at most 13 sensors, so the article speaks of
a route and not of the only one. Once every odd vertex is occupied,
the remaining placements contain O, so permuting the last three removals
preserves identification and all sizes. This observation is on paper only.
The project checks were internal. There was no external peer review.

## Literature

The search dates and indexes are those in section 7 of the paper. The
following related works were not read in full. Nothing in the article
relies on their unread parts.

* Gravier, Moncel and Semri, Identifying codes of cycles (2006). The abstract and
  the restatement of Theorem 1 by Junnila and Laihonen were checked.
  The published text remains unverified.
* Honkala, Hudry and Lobstein (2016). The author manuscript of 7 May 2015
  was read for the cited pages, not the published version.
* Curtis, Flagg and Hogben. Version 2 on arXiv was read for the cited
  passage, not the published version.
* Chen, Lu and Miao, Mynhardt and Teshima, and Hirahara and Ohsaka are
  cited from the arXiv versions named in the references, and Junnila and
  Laihonen from the final author manuscript. Only those versions are named
  as the source.
* Hudry and Lobstein, doi:10.1016/j.tcs.2018.09.034. Abstract only. The
  PDF at HAL-01884809 could not be opened.
* The book chapter doi:10.1007/978-3-030-77983-2_6. Preview only.
* The project literature review on 22 December 2026 read Section 3.3
  (pp. 75–86) of Julien Moncel's 2005 thesis, HAL tel-00010293v1.
  It checked the static cycle results attributed to Gravier, Moncel and
  Semri and their proofs. The review did not cover version 2. The PDF
  preparation relied on the review record for this section because the
  thesis could not be reopened.

The PDF preparation checks on 22 December included the C6 example on
p. 6 of the Honkala, Hudry and Lobstein manuscript, Theorem 2.1 in
Junnila and Laihonen, Lemma 3.7 and Theorem 3.9 in Alikhani, Fatehi and
Mynhardt (journal version and arXiv v2), and Theorem 7 in Haas and
Seyffarth (arXiv v2).

## Distribution

`check_packet.py` compares the marked passages of the paper, the table in
the guide, the claims and the spare numbers in Gate.lean with one another
and with the replay. It does not interpret other changes to mathematical
text. Digests identify files relative to the supplied list and do not
authenticate the publisher.
