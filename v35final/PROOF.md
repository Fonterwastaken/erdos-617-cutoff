# V35G-J — closure of the local moment investigation (not cutoff 3800)

This checkpoint introduces a candidate kernel proof of the graph reweighting lemma, a global Frame mass bound, and a strengthened Frame.moment and extension consumer. They are separate from the verified 9300 theorem. The new CI has to complete before calling these Lean-checked.

## G / H: graph proof and actual rank bookkeeping
Reweight.lean applies weighted_exact and weighted_reserve to the other rows L, then uses interaction_step to lift back to insert i L. It never increases the full rank. FrameTangent.lean gives the real Frame consumer under the explicit scalar half-rank cap eps*T<=1/2. Its negative square is max(0,D-d)^2, and variance is retained until the safe scalar comparison. The extension consumer has an unchanged negative guard and a rank-only positive guard.

## New global mass theorem
Frame.cover, Frame.sep, the inclusion C_i subset B_i, and total mass give d = rho + sum a_i - sum mass(B_i minus C_i). Hence d<=A+rho, without a moment argument. If A+eps<=x, major follows immediately. All eight V35A terminal bands satisfy A+eps<=x, so their major stage can be replaced by this mass argument once the integration compiles. This does not certify their remaining fields.

## I: local sharpness and late-rank obstruction
In the affine rook-graph model on r^2 vertices, choose Y to be k full horizontal rows and L the r-k remaining full horizontal rows; arbitrary q_i in [0,1] are allowed. Every cross mass between distinct rows equals rho; d=0 and all a_i=0. Write Q=sum q_i, Q2=sum q_i^2. The exact ordered interaction is 2rho*k*Q+rho*(Q^2-Q2). beta=-rho*k(k-1). The corrected tangent bound equals this interaction for BOTH tangents, and the reweighting gain is zero for every row. Thus full rank count, small A, bounded q, and all local Floors do not imply any fixed positive saving. The model is not a Frame with Pivots, or a full counterexample on r^2+1. A proof of a positive saving must exploit more than these hypotheses (e.g. pivot cap, global coloring and extra vertex, new graph pricing).

The original auxiliary-price guard has rawU >= (k^2-k)/(1.68*3800) even granting zero residual and T=k, in a singleton band N=K=k with nonnegative actual rank envelope. It exceeds .038 at k>=17. Through k=16 the V35A witness pays only .516488...<1. Hence mass tightening and positive-square deletion alone cannot rescue that witness in the original price architecture. This does not exclude other witness schedules or new proofs.

## J: integration status
Actual Frame moment and extension consumer are coded in FrameTangent.lean; no existing verified Setup guard is weakened in this core branch. The downstream changes required for all seven guards are listed below:
- bx,b1: use mass_major when A+eps<=x, otherwise prove an interval lemma using rank-only positive guard and retain bx',b1'.
- upos: call moment_tangent with eps*base.T(z)<=1/2; positive branch uses only rank term.
- cpos,apos: rederive tiltMoment with max(0,a*R-d)^2, explicit half-rank guards and unchanged negative endpoint inequalities. Preserve the separate lower bounds on beta.
- s0,t0: call errorBound_tangent inside Fee.spend; pass the half-rank cap through Need.exclude and Tests, retaining the 2U cost and negative guards.

No direct numerical reduction of eps*(T^2-N) is justified. The archived V35A generator modifications remain unavailable. This branch is a conservative source-level foundation; a candidate downstream patch is kept separately if generated.

Next: V36A redesign price/partition and search for complete plans before late-rank cap, V36B stronger prefix credit, V36C full selector, V37 full proof and independent comparator. Do not send Tao a new cutoff claim at this stage.
