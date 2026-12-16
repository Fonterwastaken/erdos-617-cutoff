# V70 — exact terminal gate, not a proof of cutoff 998

The full-frame reduction in Tilley/Sneiderman is independent of the later rank schedule. We reuse the public proof at commit 31bd462ca22b15e667c15d7122829d04672c424b (cutoff-1760), specifically Reduced and its dependencies, with the original Apache-2.0 attribution. See upstream cutoff-1760/NOTICE.md and RIGHTS.md. We do not modify or redistribute that upstream tree.

## Exact obligation

For every r>=998, prove FrameExclusion r: for every graph G on Fin(r^2+1), every pivot predicate P, if Frame G P r and cap G allV r hold, derive False. Frame is the upstream structure: independent r-pivot set, one or two supports per vertex, at most r doubles, private row cliques of size <=r, exact deficit accounting, and hereditary quota. This is a sufficient terminal route; it is not asserted necessary.

TerminalGate.lean derives the exact original increasing-pair palette statement property r from that explicitly named obligation. In particular cutoff998_of_exclusion takes (forall r>=998, FrameExclusion r) as an argument. An axiom-free proof of this implication does not prove its argument. It does not silently assume that every initial Frame has no full r-clique, or that it already satisfies the critical/minimal residue hypotheses of V66–V69. A proof using those modules must still establish those reductions, translate their Finset graph conventions, and universally exclude the resulting frames.

Alternatively, conditional on a validated tail theorem for r>=1760, band_gate shows that the 762 integer ranks 998 through 1759 suffice. It does not prove any of those ranks.

The separate CI builds the pinned dependency closure of Reduced and Counting, checks the bridge's printed axioms, and requests a fresh kernel replay of the conditional statement. This is not a Comparator run on a completed theorem. The upstream 1760 author-side replay is not an independent verification of our target 998.

## Release gate

- Universal contradiction: unproved.
- Unconditional exact statement for 998: unproved.
- Full Lean proof: absent; the integration module is conditional.
- Independent Comparator: blocked; no candidate unconditional proof exists.
- Submission to Tao: not justified.

No priority/novelty claim for the integration wrapper. Do not treat module counts, implication compilation or a fresh kernel replay as proof of the missing terminal theorem.
