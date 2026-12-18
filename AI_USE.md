# Contributions and use of AI

**Partition rank on permutation support over arbitrary fields**

Research preprint by Joshua Nunley, version 0.1.0

Joshua Nunley directed the research program, set the priorities for complexity bounds, requested formal verification and a separate review, and authorized public release. OpenAI Codex contributed substantially to the research. The work for this release used GPT-6.

## Mathematical work

Codex used the public descriptions of Krishnan and Moshkovitz as a starting point for the covering argument and determinant construction. Codex developed the proof with pairs of ideals, the equality analysis, the common-row argument, the duplicate-column identity and the recovery of weights. Codex wrote the Lean formalization, manuscript, examples, verification scripts and repository documentation. The typesetting and release conventions follow the author's earlier repositories.

[The paper](paper/paper.md) explains how the statement relates to previous bounds. Neither the development session nor the reviewer could retrieve the full Krishnan–Moshkovitz submission. The scope comparison is limited to accessible sources. The release carries no priority claim.

## Review record for v0.1.0

A fresh-context Codex reviewer read the manuscript, the 38 Lean modules, the verification scripts, the pinned dependency information and the saved axiom reports. The review prompted clearer wording about two-row sides at size four and explicit attribution of the earlier determinant constructions. The reviewer reported separate small checks of the covering count, the paired-column formula at sizes four and six, and recovery of the 1,024 distinct rescalings at size four over the field of three elements. These exploratory checks are separate from the included [examples](scripts/examples.py).

The reviewer did not run Lean. A separate clean compilation during release preparation checked 38 modules and 199 printed axiom reports. See [the log](evidence/lean.log) and [rebuild instructions](VERIFY.md).

## Limits

AI reviewers may repeat errors of the development model. Independent human review and peer review are outstanding. No claim is made that the named author has personally verified every step or attribution. Lean checks the formal statements relative to its definitions and dependencies. Please compare the two explicit least-length statements with the intended mathematical question. Proof checking cannot establish novelty or bibliographic completeness.

Please identify the theorem or passage and the tag or commit when reporting a correction.
