# Partition rank on permutation support over arbitrary fields

**Joshua Nunley** · Research preprint · 18 December 2026 · v0.1.0

[Paper (PDF)](paper/paper.pdf) · [Readable text](paper/paper.md) · [Verification](VERIFY.md) · [Machine-readable results](metadata/results.json) · [Citation](CITATION.cff)

**The permanent has partition rank exactly $n$ in every characteristic other than two.** For every field and every $n\ge2$, we determine the rank for all tensors whose nonzero entries occur precisely at permutations. These include the determinant, the permanent and arbitrary nonzero choices of their $n!$ coefficients.

**AI disclosure.** OpenAI Codex contributed substantially to the mathematics, formal proofs, manuscript, software and review. See [the contribution record](AI_USE.md). Independent human review is outstanding.

## Which tensors save one term?

In each summand choose any nonempty proper subset of rows. Multiply an arbitrary table on those rows by an arbitrary table on the remaining rows. The partition rank is the fewest such products that sum to the tensor. The split may change from one product to the next. Expansion at one row always uses at most $n$ products.

| Tensor | Partition rank |
| --- | --- |
| Any allowed coefficients at size two or at odd size | $n$ |
| Even $n\ge4$, entrywise rescaling of the determinant | $n-1$ |
| Even $n\ge4$, every other coefficient choice | $n$ |

An entrywise rescaling has $F(\sigma)=\operatorname{sgn}(\sigma)\prod_i w_{i,\sigma(i)}$ for nonzero matrix entries $w_{ij}$ in the original field. In characteristic two the permanent equals the determinant. At size six over the rationals the determinant costs five products and the permanent costs six. Doubling just the identity coefficient of that determinant also raises its cost to six.

**Rigidity.** Every decomposition saving a term has a common row. Choose one side of each split so that the chosen sides are exactly all pairs containing that row. The proof first forces this pattern by counting swaps of roots of unity. Duplicating a column then determines the ratios of permutation coefficients and recovers the weights.

## Relation to prior bounds

The [public descriptions of Krishnan and Moshkovitz, Theorems 1.1 and 1.2](https://prove2.me/missions/Optimal_partition_rank_bounds_for_the_determinant_and_other_multilinear_polynomials) report the parity lower bounds and exact determinant ranks for $n\ge3$. The question here is which coefficients attain the even lower bound. The [paper](paper/paper.md) gives the comparison and a self-contained proof including the lower bounds. We could not review their full submission and make no claim of priority.

The result concerns partition rank. Ordinary tensor rank, border rank and the size of unrestricted arithmetic circuits are separate questions.

## Check the result

* [Explicit.lean](lean/Explicit.lean) states `matching_partition_rank` and `permanent_partition_rank` directly in terms of least lengths, finite sets and functions.
* [Tables.lean](lean/Tables.lean) connects independent tables to the internal representation. [Classification.lean](lean/Classification.lean) assembles the classification for arbitrary equally sized finite index sets.
* [Tight.lean](lean/Tight.lean), [Hub.lean](lean/Hub.lean) and [StarForm.lean](lean/StarForm.lean) identify the common row. [Normalize.lean](lean/Normalize.lean) recovers the weights. [PairedColumns.lean](lean/PairedColumns.lean) gives the upper bound.

See [VERIFY.md](VERIFY.md) for a clean rebuild, the [Lean log](evidence/lean.log) and small examples. Please cite the [versioned preprint](https://github.com/joshnunley/permutation-support-partition-rank/blob/v0.1.0/paper/paper.pdf) and identify the tag or commit used.
