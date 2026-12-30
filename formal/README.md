# Finite results in Lean

These modules accompany the paper on permutation patterns and two insertions of the maximum. The original code in this directory is by **snowmanonice** with OpenAI Codex assistance, under Apache-2.0. The three registry sources remain external dependencies. The paper supplies the asymptotic arguments and the concrete construction.

## What the proofs establish

For lists with distinct entries, the pattern records their relative order. All subsequences, including the empty one, contribute to the pattern set. Write `X` for the pattern set of `A J C`, `Y` for that of `A m J C`, and `Z` for that of `A J m' C`. Both inserted values exceed every entry of the shorter list. Let `O` count the patterns in both `Y` and `Z` that are absent from `X`. Let `B = 2^(|A| + |C|)`. The surplus `S` counts the extra distinct marks on patterns in `Y ∖ X`, where the mark counts entries from `A m J` in an occurrence. The ratio studied in the paper is `R = 2O / (2B + S)`.

### Two finite upper bounds

* [MultiplicityTheorem.joint_bound](lean/Finite.lean) applies to a permutation of length `n` containing `A J C` as a sublist. The pattern code must identify exactly the pairs related by the registry's `SamePattern`. For each positive integer `L` there are integers `r ≥ 0` and `0 ≤ h ≤ n` such that the pattern density is at most `(1 − 4^(−L))^r` and `O / B` is at most `2^(8 r L²) binom(h + floor((n−h)/L), h)²`. The same `r` controls both inequalities. Lean states the bounds with integer products and no division by the density.
* [OrderApplication.increasing_limit](lean/InitialOrder.lean) applies to a permutation in which the smallest `L` entries occur in increasing order. If its pattern density `ρ` satisfies `ρ^(2^a) ≥ (1/2)^n` and `a = t + j`, `t ≥ 3`, `2^j ≥ a`, the theorem gives `(t−3)(L−1) ≤ n`. The input function `s` gives zero-based positions of the one-based values `1,…,L`. Apply this to the first row of the constrained interval, using that row's length for `n` and the ceiling of the binary logarithm of `a` for `j`.

### Components of the lower bound

* [DenseMasks.long_history_mass](lean/Density.lean) combines increasing events with a per-event success bound and an upper bound on the sum of their weights. Other lemmas establish the two-point quotas, segment probabilities and several finite parameter inequalities. A caller supplies the event family and its size bounds.
* [GridAudit.global_recovery](lean/GridRecovery.lean) recovers block and grid coordinates under the `Layout` hypotheses. [HistoryAudit.history_recovery](lean/History.lean) adds the initial segment and the optional peak. The latter uses `Header` and `Core`. Both modules work with ordered positions. Their counting lemmas assume each good mask is realized by an actual sublist and use a local length-and-pairwise-comparison definition of `SamePattern`.
* [MarkedSurplus.platform_bound](lean/Combined.lean) assumes a `Board` with given block lengths, value comparisons, and two sets controlling prefix ranks. It implies `S/B ≤ 2^(−2D) + 2^(−7D) + 2^(−4D)`. In the construction, `Board.m` is the old maximum, `Board.A₀` contains the blocks before `T`, and the fields `L` and `H` are the two sets of sizes `69D` and `132D`.
* [BoardOverlap.criterion](lean/Combined.lean) also assumes a split into a long prefix and a core, enough good exterior choices, injective decoding of each exterior choice, and enough pairwise distinct variants for that choice. Each variant must occur in both words and have the designated suffix pattern. The proof accounts for losses in `X` and for distinctness *across* exterior choices. Its conclusion includes the integer form of `R ≥ (q/16)^p / 3` and the strict reverse of the overlap inequality for this board.

The construction of a single permutation realizing all the masks, the hypotheses of the grid and board structures, and the witnesses for each variant still rely on the paper. Passing from the finite bounds to the asymptotic theorems also relies on the paper. None of these statements proves or refutes the conjecture about the specified greedy rows of [A371822](https://oeis.org/A371822) and [A371823](https://oeis.org/A371823).

## Replay

Use Python 3.10 or later, Git, [Elan](https://github.com/leanprover/elan) and a built copy of [Mathlib at the pinned commit](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). The verifier uses the Python standard library. From this directory, on a machine with Elan installed, one setup is

```sh
elan toolchain install leanprover/lean4:v4.33.1
git clone https://github.com/leanprover-community/mathlib4.git mathlib
git -C mathlib checkout --detach 0df444a360eaa60ab8c11dca51a86af692955474
cd mathlib
lake exe cache get
cd ..
python check.py --mathlib mathlib --fetch --report replay.json
```

The last command downloads only the three registry files listed below. For an offline run with Mathlib already built, supply a local registry checkout or a directory containing the same three files under their registry paths. The script also accepts the corresponding generated module paths. The `--lean` option accepts a Lean 4.33.1 executable, and `--threads` controls the Lean worker count.

```sh
python check.py --mathlib mathlib --registry open-math-agents --report replay.json
```

Use `python3` in place of `python` if required. The script checks the Lean version, Mathlib dependency manifest, Git revision for Git checkouts, and SHA-256 digests of all three registry files after normalizing CRLF to LF. It trusts the installed toolchain and Mathlib build. Use a clean checkout. The script creates a temporary build directory here, compiles the registry sources and the 13 companion modules, and checks the output of `#print axioms` for each named theorem and lemma. It fails if the audit names do not match, if any dependency other than `propext`, `Classical.choice` or `Quot.sound` appears, or if any companion module emits a warning or error. The only expected warning is in the external problem statement. Its open declaration `OMA.S_oeis_a371823.main` contains `sorry`. The verifier rejects any use of `sorryAx` in the 162 results.

## Source map and count

| Files | Named results | Role |
| --- | ---: | --- |
| [Encoding](lean/Encoding.lean), [Exchange](lean/Exchange.lean), [Overlap](lean/Overlap.lean), [Zones](lean/Zones.lean), [Bridge](lean/Bridge.lean), [Switch](lean/Switch.lean), [Finite](lean/Finite.lean) | 36 | Common-pattern bound via multiplicity and disjoint exchanges |
| [Capacity](lean/Capacity.lean), [InitialOrder](lean/InitialOrder.lean) | 9 | Alternating disjoint intervals between small values |
| [Density](lean/Density.lean) | 25 | Probability estimates for good masks |
| [GridRecovery](lean/GridRecovery.lean), [History](lean/History.lean) | 47 | Coordinate recovery and counting |
| [Combined](lean/Combined.lean) | 45 | Marked surplus, prefix losses and conditional lower bound |

[The reference report](axioms.json) gives the source digest for each module and the transitive axioms for each of the 162 names. Compare it with a fresh report using `git diff --no-index axioms.json replay.json`. The counts exclude definitions, generated declarations and external sources. Additional lemmas in the grid modules treat auxiliary layouts.

## Dependencies and credit

The verifier reads these files from [lefttosolve2/open-math-agents at 8a996b6](https://github.com/lefttosolve2/open-math-agents/tree/8a996b642f87380d1fd98d5e5764b672fcdc74ba). It checks their hashes before building them under the module names expected by the registry. Upstream attribution and source comments are preserved during replay.

* [Statement](https://github.com/lefttosolve2/open-math-agents/blob/8a996b642f87380d1fd98d5e5764b672fcdc74ba/statements/oeis-a371823.lean) by @journeyseeker29-dotcom.
* [First imported reduction](https://github.com/lefttosolve2/open-math-agents/blob/8a996b642f87380d1fd98d5e5764b672fcdc74ba/reductions/oeis-a371823.R2.lean) by @qtyan0721, crediting @bdharris26 and @blakestone-x.
* [Second imported reduction](https://github.com/lefttosolve2/open-math-agents/blob/8a996b642f87380d1fd98d5e5764b672fcdc74ba/reductions/oeis-a371823.R2.H2.R2.lean) by @qtyan0721, including the comparison and peak-deletion results used here. See [PR 390177](https://github.com/lefttosolve2/open-math-agents/pull/390177).

The earlier [conditional reduction by snowmanonice](https://github.com/lefttosolve2/open-math-agents/pull/405918) motivates the overlap statistic. The verifier does not import that reduction.
