# Spare sensors for switching between the two minimum identifying codes of an even cycle

**v1.0.0** · Publication date 2026-12-25 · [日本語](#日本語)

Sensors on alternate vertices of an even cycle identify every vertex by the
set of sensors at it and next to it. To switch to the opposite alternating
placement one sensor at a time without losing identification, you need the
minimum number of spare sensors shown below, even if sensors can return to
previously occupied vertices. With that many spares, the shortest switch takes exactly
as many moves as the cycle has vertices.

| Half length m | Cycle lengths | Spare sensors b(m) | Capacity | Shortest length |
|---|---|---:|---:|---:|
| 3 | 6 | 2 | m+2 | 2m |
| 4 to 8 | 8 to 16 | 3 | m+3 | 2m |
| 9 or more | 18 or more | 4 | m+4 | 2m |

```sh
python3 -B check_packet.py
```

The last line should read `PASS 6 printed routes with 72 placements, 24 section 5 routes with 1008 placements`.
Run it in a clean copy of this directory. Python 3.12 or later and its standard library are enough.

## Reading the result

<!-- paper-links -->
[Paper (PDF)](paper.pdf) · [TeX source](paper.tex) · [Claim index](claims.json) · [Evidence and limits](VERIFICATION-RECORD.md) · [Lean files](formal/README.md)

[Changes after review](changes.md) · [Build instructions](#checks)
<!-- /paper-links -->

Label the cycle 0, 1, ..., 2m-1 and keep the labels. The signature of a vertex
is the set of sensor labels at the vertex and its two neighbors. A placement is
an identifying code if all signatures are nonempty and pairwise different. A
route starts at all even labels, ends at all odd labels, adds or removes one
sensor per move, and consists of identifying codes at every time.

On the cycle of length 6 the route `+1 +3 -0 +5 -2 -4` uses two spare sensors.
On length 16 a route with three spare sensors passes through a placement that
misses 0, 4 and 10 and has only five odd labels. From length 18 on, three
missing even labels force six odd ones. This is why a fourth spare sensor is
needed.

## Checks

| Command | What it checks | Needs |
|---|---|---|
| `python3 -B check_packet.py` | File list and digests, claims, marked passages of the paper, table above, replay of the routes, placements written in the Lean files | Python only |
| `python3 -OB check_packet.py` | The same with optimization on | Python only |
| `python3 -B replay/run.py` | Prints the replay as JSON | Python only |
| `bash formal/verify.sh` | Type checks the 31 Lean files and the axioms of the main theorem | Lean 4.35.0 |
| `python3 -B check_pdf.py` | Routes and the length 16 placement in the text of `paper.pdf` | `pdftotext` (Poppler) and the PDF |

`check_packet.py` runs without Lean and without Poppler and says which checks it
did not run. `check_pdf.py` returns status 2 when the PDF or `pdftotext` is
missing. That status is not a pass.

To build the PDF, use pdfLaTeX with fontenc, lmodern, amsmath, amssymb,
amsthm, microtype, geometry, xcolor and hyperref, in a directory outside
this one. An extra file here makes `check_packet.py` fail.

```sh
work=$(mktemp -d) && cp paper.tex "$work" && (
  cd "$work" && export SOURCE_DATE_EPOCH=1797897600 FORCE_SOURCE_DATE=1 TZ=UTC || exit 1
  for pass in 1 2 3; do pdflatex -interaction=nonstopmode -halt-on-error paper.tex || exit 1; done
  printf '%s\n' "$work/paper.pdf"
)
```

## Scope

The result concerns these two endpoints, radius one and single additions and
removals. It does not count shortest routes or describe the graph of all
identifying codes. That one spare sensor is not enough follows from known
arguments, and Honkala, Hudry and Lobstein state it for length 6.

Lean proves the main theorem for all m at least 3. The local test as an
equivalence, the fact that there are only two minimum codes, and the comparison
with earlier work are proved or argued on paper only.

We searched on 3, 4, 14 and 22 December 2026. In the sources listed in
Section 7 we found no earlier result giving both values for all m at least 3.
We make no claim of priority. The project checked the cycle results in
Moncel's thesis, but the published text of Gravier, Moncel and Semri (2006)
remains unverified. A separate AI reader within the project read the
manuscript independently before these revisions. There was no external peer review.

## Acknowledgments and use of AI

Honkala, Hudry and Lobstein raised the exchange of minimum identifying codes
and treated this pair on length 6. Mynhardt and Teshima asked about
reachability between such codes. The local test is in the work of Chen, Lu
and Miao, and the minimum sizes are in that of Bertrand, Charon, Hudry and
Lobstein. Curtis, Flagg and Hogben related exchanges to single additions and
removals. The results of Alikhani, Fatehi and Mynhardt on total domination
and of Haas and Seyffarth on domination provide the comparisons in Section 7.
I am grateful to them, and I hope this work adds something new to the
field they opened.

Generative AI was used in constructing and checking the proofs, in the
formalization, in replaying the finite sequences, in organizing the literature
records and in writing. Claude prepared this English edition and its files and
reran the Lean check. Codex revised the text and checked the PDF.
Tatsuhiko Takimoto takes responsibility for the claims
and the presentation. Contact: research@tatsuhikotakimoto.com

## License

Code and Lean files use [Apache-2.0](LICENSE). The article, documentation and
data use [CC BY 4.0](CC-BY-4.0.txt). See [LICENSE-NOTICE.txt](LICENSE-NOTICE.txt)
and [CITATION.cff](CITATION.cff).

## 日本語

### 偶閉路の二つの最小識別符号を切り替えるための予備センサー数

v1.0.0、公開日 2026 年 12 月 25 日。 [論文 PDF](paper.pdf)

偶閉路の一つおきの頂点に置いたセンサーを、反対の交互配置へ移します。
各頂点は、自身と両隣にあるセンサーのラベル集合で識別されます。
一手で一点を設置または撤去し、途中も識別を保つとき、必要な予備は周長 6 で 2 個、
周長 8 から 16 で 3 個、周長 18 以上で 4 個です。同じ頂点への再設置を許すどの経路にも
通用する下界で、各周長で最小の予備数を守りながら、周長と同じ手数で切替を終えられます。

一式の直下で `python3 -B check_packet.py` を実行してください。末尾は
`PASS 6 printed routes with 72 placements, 24 section 5 routes with 1008 placements` です。
Python の標準ライブラリだけで動きます。PDF の本文の検査（`check_pdf.py`）には Poppler の
`pdftotext`、Lean の検査（`formal/verify.sh`）には Lean 4.35.0 が要るので、入口を分けました。

主定理は半周長 3 以上の全域を Lean で証明しています。局所判定の同値性、最小符号が二つに
限られること、先行研究との比較は紙の上の議論です。予備 1 個で足りないことは既知の議論から
従い、周長 6 の場合は Honkala–Hudry–Lobstein がすでに述べています。

2026 年 12 月 3 日・4 日・14 日・22 日に調べた索引と版の範囲では、半周長 3 以上の全域で
両方の値を与える結果は見つかりませんでした。優先権は主張しません。Moncel の博士論文で
閉路の結果と証明を確認しました。Gravier–Moncel–Semri（2006）の刊行本文は未確認です。
改稿前の原稿をプロジェクト内の別の AI が独立に読みました。外部の査読は受けていません。

識別符号とその再配置を切り開いてきた研究者の方々の仕事に、この小さな仕事がわずかでも新しい
ものを付け加えられたなら幸いです。生成 AI を証明の構成と照合、形式化、有限列の再生、文献記録の
整理、執筆に用いました。英語版と一式の作成、Lean の再検査は Claude が行いました。改稿と PDF の
確認は Codex が担当しました。主張と記述の責任は著者の滝本竜彦が負います。コードと Lean は Apache-2.0、論文・文章・データは CC BY 4.0 です。
