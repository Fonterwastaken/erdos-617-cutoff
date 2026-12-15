# V41 — full-row deletion, shifted double bound, and lattice pads

Status: mathematical derivations and diagnostic numerical replay, not an unconditional cutoff. Attribution: the private-clique reduction, two-colour quota, and adjacent integer tangents are from the prior literature including Tilley, DOI 10.5281/zenodo.25251931. The following combination is independent work; priority not checked.

## 1. Removing full private rows after absorption

Let r>=4; J is the colour graph in a hypothetical balanced colouring, P its independent pivots of size r, each vertex supported by one or two pivots. There are f full original private cliques (size r) and h=r-f nonfull rows. Each vertex outside any full clique has at most one J-neighbour in it: the other r-1 colours must each occur on its r incident edges to that clique.

A double x supported at full i and j cannot miss a member z of C_j. Otherwise there is a y in C_i other than p_i not adjacent to z (at most one neighbour) or x (x's only neighbour is p_i). The independent triple x,y,z replaces two pivots. Therefore j is nonfull and x is complete to C_j. All doubles assigned this way to a fixed j are mutually adjacent: if two were nonadjacent and share full support i, choose y in C_i other than p_i; otherwise choose y,z from their distinct full rows, avoiding both doubles (at least r-2 candidates per row), and choose them nonadjacent because edges between full rows form a matching. Replace respectively two or three pivots. Thus the enlarged C'_j is a clique and absorbs at most b_j doubles.

Let t be the absorbed count, D'=D-t the residual double count. Delete all f original full rows. The remaining graph on hr+1 vertices has h enlarged cliques and residual doubles, and the original nonfull pivots. Its alpha is at most h if any one of
  t < f, or D' < ceil(f/2), or f+ceil(f/2)>h+1
holds (assume f>0). Proof: suppose independent S of size h+1. If any original full pivot p_i has no neighbour in S, keep it, then choose from the remaining f-1 full rows greedily: at least r-(h+1)=f-1 candidates per row, p_i has no neighbours in the other original private cliques, and each earlier chosen vertex forbids at most one. This extends S to r+1. Thus each full pivot must be blocked by a distinct absorbed double in S, at least f such doubles. Their enlarged rows j are distinct since each C'_j is a clique. If an absorbed x can be replaced in S by its nonfull pivot p_j, the new independent set contains a pivot nonadjacent to all original full pivots, and x no longer blocks its full pivot. More precisely, if all f remain blocked after replacement, choose an independent S minimizing absorbed count at the outset; such replacement contradicts minimality. Therefore each of those at least f assigned rows j must have another member of S adjacent to p_j. It cannot be in C'_j, so it is a residual double, with at most two nonfull supports. Hence at least ceil(f/2) residual doubles in S, proving all three conditions. In particular 5f>2(r+1) suffices. The reduced graph retains the subset nonedge quotas of the r-1 other colours and the clique cap r, but its rank is h, not r.

Deficit budget after absorption: sum b'_j=D'-1, D'<=r-t. Write B_D=(r-t)/r. In the reconstruction of Tilley's section 5, with a bound on tail A', spent price u and remaining excess d, the exact accounting gives sum(d_i+m_i)<=B_D-u+d-rho, and eta<=min((Pi-1)A', (B_D-u)(1-1/Pi)). This replaces global unit budget only, not the unit mass of a clique. A schedule needs total price >B_D. A complete adaptation of all graph lemmas to h pivots is still required.

For r=999 the conditional seed S3>0.413(r-1) would give S3>=413 and f>=S3-2>=411, which exceeds 400. A weaker seed S3>=403 would already suffice. If t>=f in that case, B_D<=588/999<0.6. If t<f, deletion still holds but a 0.6 budget is NOT guaranteed.

## 2. Shifted bound for light-light doubles

Normalize vertex mass rho=1/r. Let d_i=1-mass(C_i). For a double v with supports i,j write x_i,x_j for missed masses. Its two missed sets are completely joined, so x_i*x_j<=E(C_i,C_j). Apply missing-pair quota M(S)>=(1-rho)(mass(S)-1) to C_i union C_j union {v}. Counting missing pairs exactly gives
 E(C_i,C_j)<=d_i*d_j-rho*(d_i+d_j)+rho^2+rho*(x_i+x_j).
Consequently (x_i-rho)(x_j-rho)<=(d_i-rho)(d_j-rho)+rho^2.
If a support is full, the previous lemma gives min miss=0. Otherwise rho<=d_i,d_j<=a. For 0<rho<=eps<a<w, if
 (w-eps)^2>(a-eps)^2+eps^2
then the same holds with rho in place of eps, since the difference is (w-a)(w+a-2rho)-rho^2, decreasing in rho. Both misses cannot be >=w. This replaces the old w^2>a^2+eps. This shifted estimate is related to Tilley's earlier section 3 estimate; the use in the later light-row test is the proposed integration, not a priority claim.

## 3. Lattice pad refinement

For a set of outsiders of mass h each missing at most z of a clique C_i, the quota gives
 h(1-z-rho/2-h/2)<=(1-rho)d_i.
Let eps>=rho, p>=eps/2, 2p<=1-z, and a<(2p-eps)(1-z-p). Suppose h>2p-rho. Choose a subset of integer number of vertices of mass h' in (2p-rho,2p]; possible by the rho lattice. The concave quadratic on that closed interval has minimum at the lower endpoint, because the upper endpoint value minus lower endpoint value equals rho*(1-z-2p)>=0. Hence
 h'(1-z-rho/2-h'/2)>=(2p-rho)(1-z-p)>a,
contradicting (1-rho)d_i<=a. Thus h<=2p-rho and h<=d_i/(1-z-p).
For affine interpolation between nondecreasing pad endpoints and increasing widths, the product (2p-eps)(1-z-p) is concave, so the endpoint tests suffice. This halves the old additive rounding term in the sparse predicate. The proof does not assume rho=eps.

## 4. Positive tangent and numerical variants

Use the positive-side cancellation in V40/TANGENT.md. If d<=1 and T<=1/(2rho), the square of a nonnegative expected deficit is absorbed by the adjacent tangent. With z an upper bound on the total selection load, replace max(d^2,(d-a*z)^2) by max(0,a*z-d)^2. For all endpoints in the first two passes and the gap argument, a sufficient check is eps*(K+L*c*(2-u))<=1/2, since d<=1 and L>=2; the new square is convex as the positive part of an affine function squared. For the refined bound in the second pass replace max(x1^2,(eta+land)^2) by (eta+land)^2. All final heavy, point, and pair tests are left unchanged apart from their inputs. Negative-side savings are not yet integrated.

The diagnostic uses Tilley's actual executable rational predicates with only these explicitly specified changes. The reduced-budget variant sets B_D=3/5 and is conditional. Successful row evaluations are not graph theorems; no source theorem or proof has been silently modified to claim a new cutoff.
