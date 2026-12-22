Read claims.json first for assumptions, ranges and limits. Then read
paper.tex for the proofs and formal/README.md for what Lean covers.
Work in a clean copy and keep output outside it, because any extra file
makes check_packet.py fail. Run python3 -B check_packet.py and
python3 -OB check_packet.py. The replay covers m from 3 to 32 only.
General statements rest on the paper and the Lean files. The spare
number is the excess over m, and the capacity is m plus that number.
Treat a check that was not run as not run, not as a pass.
