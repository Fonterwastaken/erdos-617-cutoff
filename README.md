# Erdős problem #617 — cutoff research

**Status: V33A candidate 9,500, not a confirmed bound.** V32 has 35 plans, 283 bands, 64,807 exact arithmetic predicates and 1,132 Fits wrappers, with residual −1/250. See `schedule_9500.json`, `results_v32.json` and `PAIR_PROOF.md`. The CI job tests `Candidate9500.missing_of_pair`, a theorem with the explicit remaining PairInput hypothesis. A green build does not prove the unconditional cutoff. The pair numerical checks do not replace formalization of the graph proof.

## Reproduction

Run `python3 verify_pair.py`. GitHub Actions reconstructs the pinned public proof, verifies its source manifest, generates the V32 overlay using the pinned generator with 1/9500, and compiles the conditional theorem. The upstream source is downloaded from its original location, not redistributed here. The next step is formalizing PairInput and compiling an unconditional theorem, then running independent proof comparison.

Upstream: [Sneiderman 9825](https://github.com/Robby955/erdos-617-fixed-cases/tree/ae193aeb7acba177219a70394197460b6ce2701d/cutoff-9825), Röhrig, wanli1145, Larmer, Davis, [Svyable](https://github.com/Svyable/500/tree/2403acaec886b643d2d22aeec8aec77a8bd40c42/novel/c101a-15500). [C101a catalogue](https://teorth.github.io/optimizationproblems/constants/101a.html). AI-assisted research; no independent novelty or priority claim.
