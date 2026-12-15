# V35J candidate downstream integration

This branch intentionally modifies only the reconstructed candidate tree. It is not the previously verified 9300 proof.

- Config: weaken the seven positive residual guards bx,b1,upos,cpos,apos,s0,t0; add six explicit half-rank certificates.
- Base: apply Frame.moment_tangent, use rank-only positive guard, preserve negative branch, rederive tilted interpolation, and use mass_major when available.
- Refined: pass base/coarse rank certificates.
- Fee/Extend/Tests: propagate one-point and two-point rank caps through the actual extension consumer.
- Tables: retain the original 9300 witnesses, prove the six additional half-rank guards by exact Lean arithmetic.
- CI: assert exact source replacements, then rebuild the full 9300 theorem and new lemmas.

This is a candidate implementation; no successful source transformation or kernel result has yet been confirmed for this branch. It does not repair the late-rank obstruction at 3800. The V35A relaxed generator is still absent. The protected core branch v35-final preserves the original 9300 Setup.
