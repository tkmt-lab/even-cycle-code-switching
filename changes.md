# Review changes for version 1.0.0

Line numbers refer to the distributed files. The theorem, proof, numerical
results, Lean sources and replay are unchanged.

## Manuscript review

| Finding | Response | Location |
|---|---|---|
| Major 1. Release information and review status | Set the edition to 1.0.0 dated 2026-12-31. Both languages distinguish the independent project reading from external peer review. The citation omits an unassigned article identifier. | `README.md:3,82–87,118,135–138`, `.zenodo.json:5–12`, `claims.json:2–4,175–178`, `CITATION.cff:5–6,18`, `CHANGELOG.md:1`, `PROVENANCE.json:2–6`, `paper.tex:15` |
| Minor 1. Incomplete reference | Added the title, volume and page range of Argiroffo, Bianchi, Lucarini and Wagler. | `paper.tex:333–336` |
| Minor 2. Scope of replay | Specified 9 ≤ m ≤ 32 for the distributed Section 5 replay. The Lean statement covers every m ≥ 9 for that construction. | `paper.tex:295–300`, `VERIFICATION-RECORD.md:21` |
| Minor 3. Bibliography | Supplied initials and years consistently. For preprints, the dates identify the cited versions. | `paper.tex:308–347` |
| Minor 4. Reading the length bound | Clarified that the shortest switch at the least capacity takes as many moves as there are vertices. | `README.md:5–10` |
| Minor 5. Other optimal orders | The last three removals may be permuted. Each placement still contains all odd vertices and the sizes stay the same. The observation is a paper argument. | `claims.json:119,130`, `paper.tex:83,225–231`, `VERIFICATION-RECORD.md:78–83` |

The author manuscript of Honkala, Hudry and Lobstein was reopened.
Page 6 describes adding first with one spare detector and explains why
this fails on the six-cycle with the two specified codes (`paper.tex:63,242–243`).

## Literature review

| Finding | Response | Location |
|---|---|---|
| Required 1. Total domination | Credited Alikhani, Fatehi and Mynhardt for the cycle threshold, including the exception at length 8. The comparison for distinct minimum sets uses the proof of Lemma 3.7 as well as its statement. | `paper.tex:249–255,340–343` |
| Required 2. Reference [6] and search date | Added the 22 December 2026 review. Distinguished its reading of Section 3.3 of Moncel's thesis from the unverified journal text. The thesis could not be reopened for this revision, so this is reported as a project search finding without a new theorem citation. | `paper.tex:284–292,325–328`, `claims.json:160–161`, `VERIFICATION-RECORD.md:91–93,105–110` |
| Recommendation. Ordinary domination | Gave the one-spare order for these endpoints and separately cited the bipartite connectivity theorem of Haas and Seyffarth. | `paper.tex:257–260,344–347` |
| Additional public records | Distinguished the fixed-size moves studied in two SCOPE2026 records from separate additions and removals. | `paper.tex:246–247,348–353` |

## Distribution

The [PDF](paper.pdf) is linked in `README.md:28`. Its build and checks
are recorded in `PROVENANCE.json` and `VERIFICATION-RECORD.md:39–50`.
Both the PDF and this response are required by `check_packet.py:45–46`
and included in the file list and SHA-256 manifest.
