# Pattern Overlap in Permutations with Many Distinct Patterns and Prescribed Initial Orders

**snowmanonice · Research preprint v1.0 · 30 December 2026**

[Read the paper (PDF)](paper/pattern-overlap.pdf) · [LaTeX source](paper/main.tex) · [Lean proofs](formal/README.md) · [Run the examples](#reproducing-the-examples)

What can happen when the maximum of a permutation moves from one cut to another? Count the patterns common to both placements that disappear when the maximum is deleted. The paper compares this count with the number of choices outside the cuts, correcting for the extra ways of marking a pattern.

We show that the resulting ratio can grow rapidly even when every late insertion scores nearly as well as the best candidate and the order of many of the smallest letters has been prescribed in advance.

## Results

Let $m=\lceil\delta n\rceil$ for fixed $0<\delta\le1$. Require each restriction to the smallest $r$ letters, $m\le r\le n$, to realize at least $2^{r-r/2^a}$ different classical patterns including the empty pattern. Let $a$ tend to infinity.

* **Prescribed order.** Write $\Lambda$ for the largest number of smallest letters whose relative order can be specified arbitrarily while still permitting a corrected overlap ratio greater than one. For $a=O(n^{1/3})$, the paper proves $m/\Lambda=a-\log_2 a+O(1)$.
* **Size of the ratio.** Fix $0<\eta<\delta$ and prescribe any order of the smallest $\lfloor\eta n/a\rfloor$ letters. For $a=o(\sqrt n)$ the logarithm of the maximum corrected ratio has order $n\log(a)/a$, uniformly over the prescribed orders.
* **Near-optimal scores.** Taking $a=\lceil 2\log_2 n\rceil$ gives late steps within a factor $1-1/n$ of the best score available from each step's own predecessor, while large violations remain possible.

The [marked comparison](https://lefttosolve.com/p/oeis-a371823.R2.H2.R2.H2) motivating this question is about a *specific* greedy sequence. Its exact optimization and tie-breaking rules matter. These results do not prove or refute the greedy-row statement or the conjecture in [OEIS A371823](https://oeis.org/A371823).

## What is verified

The manuscript includes complete mathematical arguments. The [formal companion](formal/README.md) verifies finite upper bounds and parts of the lower bound, including a conditional overlap theorem. The [audit](formal/axioms.json) lists 162 named Lean results. Realizing every hypothesis by the concrete construction, combining the restrictions and passing to the asymptotics remain paper arguments. The upstream problem statement has an open goal. No audited result depends on that placeholder.

## Reproducing the examples

With Python 3.10 or later, the first command requires only the standard library. The second requires NumPy. The recorded run used Python 3.13.7 and NumPy 2.5.3.

```sh
python -I -B tests/check_history.py --arithmetic-only
python -I -B tests/check_history.py
```

[Expected output](tests/expected.txt) includes the parameter checks, 8,490 small-permutation comparisons, 27 decoding tests and 81 explicitly generated pairs of witnesses. The largest numerical example is checked with integers. Only the scaled example is materialized, and its selections are conditioned on the required tests. The sample frequencies are not estimates of the density.

For the paper, compile `paper/main.tex` twice with pdfLaTeX. All bibliography entries and the table are embedded. See the [Lean replay instructions](formal/README.md#replay) for dependencies and the precise verification boundary.

## Authorship, review and reuse

The project owner **snowmanonice** chose the research direction and directed the investigation. OpenAI Codex (GPT-6) generated the mathematical arguments, drafted the paper, wrote the code and ran the checks. Additional AI review was used to look for errors. This is a preprint, with no claim of independent human verification or peer review. Corrections and counterexamples are welcome.

The manuscript, including its TeX source and PDF, is released under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original Lean and Python sources are released under [Apache-2.0](LICENSE). External dependencies retain their own licenses. The [formal notes](formal/README.md#dependencies-and-credit) identify the upstream sources and contributors.
