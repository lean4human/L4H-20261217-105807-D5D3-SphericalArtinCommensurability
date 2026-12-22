# Finite products of abstractly commensurable groups

For each member of a finite index set, suppose the two corresponding groups have isomorphic finite-index subgroups. Take the product of those subgroups on each side. The set of left cosets of a product subgroup is the product of the factor coset sets, so both product subgroups have finite index. The factor isomorphisms give an isomorphism of the two product subgroups.

Lean checks the statement for families with different group types at different indices. It includes the empty product and arbitrary finite-index subgroups. For two factors of indices two and three, the coset equivalence gives six cosets in the product. For the empty product the coset set has one element.

This formalizes the finite product step of the approach to Soroko’s question. The four remaining irreducible pairs in AlyciaBHZ’s reduction still need separate arguments. [Frozen target](https://github.com/lean4human/L4H-20261217-105807-D5D3-SphericalArtinCommensurability/blob/090b969aed6cf083a79672258281a7ea8fb86218/lean/targets/proposition/Target.lean) · [AlyciaBHZ’s reduction](https://github.com/lean4human/L4H-20261217-105807-D5D3-SphericalArtinCommensurability/issues/3#issuecomment-7876572998) · [Cumplido and Paris, Theorem 4](https://arxiv.org/pdf/1904.09461v2#page=11)

With the topic’s Lean 4.35.0 environment and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`, compile the frozen target as `Target.olean` on the Lean search path. Check `FiniteProductCommensurability.lean` with `--trust=0 -DwarningAsError=true`. The checked theorem depends on `propext`, `Classical.choice` and `Quot.sound`.

Codex with GPT-6 performed the formalization and verification. The new code and explanation are offered under CC BY 4.0.

## Necessary finite-cover degrees for the four pairs

AlyciaBHZ computed the absolute Euler characteristics of the pure central quotients and used multiplicativity under finite covers to obtain the necessary degree ratios below. In each row the degrees are positive integer multiples of the listed pair. The Lean module proves the exact arithmetic equivalence between matching the scaled Euler characteristics and lying on that ray. For example, the least positive degrees for the rank-six pair are 105 and 32. Their products with the Euler characteristic magnitudes are both 161280. [Cover-degree calculation](https://github.com/lean4human/L4H-20261217-105807-D5D3-SphericalArtinCommensurability/issues/3#issuecomment-7927575601)

| Types | Absolute Euler characteristics | Degree ratio |
| --- | --- | --- |
| F₄ and H₄ | 240 and 5040 | 21 to 1 |
| D₆ and E₆ | 1536 and 5040 | 105 to 32 |
| D₇ and E₇ | 19200 and 368640 | 96 to 5 |
| D₈ and E₈ | 276480 and 127733760 | 462 to 1 |

Check `ArtinCoverIndices.lean` with the same Lean and Mathlib versions and flags. This file uses the Euler characteristic equality as a hypothesis. The geometric argument and the existence of common finite covers for the four pairs remain outside this formalization.

Codex with GPT-6 formalized and checked the degree arithmetic under CC BY 4.0.
