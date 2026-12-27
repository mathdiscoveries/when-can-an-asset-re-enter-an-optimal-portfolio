# Proof of the portfolio re-entry theorem

All inequalities between vectors are coordinatewise. For an index set \(S\)
we abbreviate \(C_{SS}\) by \(C_S\). A support always means the set of
strictly positive coordinates.

## 1. Removing the budget constraint

For \(q\in\mathbb R^n\) let \(x(q)\) minimize
\(\frac12 x^TCx-q^Tx\) over \(x\ge0\). Positive definiteness gives existence
by coercivity and uniqueness by strict convexity. Write \(y(q)=Cx(q)\).
The optimality conditions are
\[
 x\ge0,\qquad y\ge q,\qquad x_i(y_i-q_i)=0\quad(1\le i\le n).
 \tag{1}
\]
Indeed one-sided coordinate variations give necessity, and the first-order
inequality against every feasible vector gives sufficiency. Solutions are
positively homogeneous in \(q\). They are also continuous. Adding the
first-order inequalities for \(q,q'\), with each solution as the other's
competitor, gives, with \(\Delta x=x(q')-x(q)\),
\[
 (\Delta x)^TC\Delta x\le(q'-q)^T\Delta x .
 \tag{2}
\]
The smallest eigenvalue of \(C\) is positive, so this implies a Lipschitz
bound.

Put \(b=D^{-1}\mathbf1>0,\ a=D^{-1}\mu\), and \(q(u)=a+ub\).
Conversely, any rational \(b>0,a\) with distinct ratios \(a_i/b_i\)
gives allowed data by \(D_{ii}=1/b_i,\ \mu_i=a_i/b_i\).
Use \(x(u),y(u)\) as shorthand along this line. The zero solution occurs
exactly for \(u\le u_*=-\max_i\mu_i\). For \(u>u_*\), set
\[
 m(u)=b^T x(u),\qquad t=1/m(u),\qquad w=tD^{-1}x(u).
 \tag{3}
\]
Here \(m>0\), the weights sum to one, and
\[
 Qw-t\mu-tu\mathbf1=tD(y(u)-q(u))\ge0
\]
with equality on the support. These conditions certify the unique simplex
optimizer by the first-order inequality. For \(u'>u>u_*\), the solutions
cannot agree, since any common positive coordinate would require equal
values of \(q_i\) at the two parameters. Thus (2) gives \(m(u')>m(u)\).
At \(u_*\) the mass tends to zero by continuity. As \(u\to\infty\),
\(x(u)/u=x(b+a/u)\to x(b)\ne0\), so \(m(u)\to\infty\).
Consequently (3) is a decreasing homeomorphism of the two parameter
intervals, preserving supports and reversing their order.

At the minimum-variance endpoint let \(m_b=b^Tx(b)>0\). Directly,
\[
 v=D^{-1}x(b)/m_b,\qquad Qv=Dy(b)/m_b,\qquad v^TQv=1/m_b.
 \tag{4}
\]
In fact the right-hand candidate for \(v\) is feasible and \(Qv\ge
\mathbf1/m_b\) with equality on its support, proving optimality at \(t=0\)
and the last identity. Hence \(T(C,D)=\{i:y_i(b)=b_i\}\).

For later use, the parameters with a specified nonempty support \(S\) are
given exactly by
\[
 x_S=C_S^{-1}q_S>0,\quad x_{S^c}=0,\quad C_{S^c S}x_S-q_{S^c}\ge0 .
 \tag{5}
\]
These are affine inequalities on the line. Each support thus occurs on an
interval, possibly a point or the empty set, even for an arbitrary positive
definite \(C\). This statement concerns the entire support, whereas one
asset can occur in many different supports. There are finitely many pieces,
and strict positivity of all inactive gaps in (5) makes a support stable
under small changes of \(q\).

## 2. Why the allowed components prevent re-entry

Equation (1) separates over the components with the same scalar \(u\).
We use the following elementary matrix fact. If \(M\) is symmetric positive
definite with nonpositive off-diagonals, every principal submatrix has an
entrywise nonnegative inverse with strictly positive diagonal. Moreover,
\(M^{-1}\) is strictly positive entrywise if the graph of \(M\) is connected.
To see this take \(s\) larger than the largest eigenvalue and write
\(M=sI-N\). Then \(N\ge0\) entrywise with spectral radius less than \(s\), so
\(M^{-1}=\sum_{k\ge0}N^k/s^{k+1}\). The identity gives the diagonal and
paths give the strict entries in the connected case. The same argument
works on each principal submatrix.

On a B block, (5) gives active slopes \(C_S^{-1}b_S>0\), using \(S\)
locally in the block. Inactive coordinates are zero. Continuity and the
finite partition into affine pieces imply that every coordinate is
nondecreasing over the whole line. Also \(x(b)_K=C_K^{-1}b_K>0\) on this
block \(K\), so all its vertices belong to \(T\).

On an A block \(K\), suppress the block indices and put \(M=C_K^{-1}\).
The vector \(y(q)\) is the coordinatewise least vector satisfying
\[
 z\ge q,\qquad Mz\ge0 .
 \tag{6}
\]
It satisfies (6) itself. For any other feasible \(z\), let
\(I=\{i:y_i>z_i\}\). If nonempty, then \(y_I>q_I\) and \((My)_I=0\)
by (1). Since \(M_{I I^c}\le0\) and \((y-z)_{I^c}\le0\),
\[
 M_{II}(y-z)_I\le (M(y-z))_I\le0.
\]
Multiplication by the nonnegative inverse contradicts positivity on \(I\).
This proves leastness. The sum of two feasible vectors is feasible for the
sum of their right-hand sides, so \(y(q+q')\le y(q)+y(q')\).
Together with positive homogeneity this gives convexity of each \(y_i\).

Define
\[
 g_i(q)=M_{ii}q_i+\sum_{j\ne i}M_{ij}y_j(q).
\]
It is concave, positively homogeneous and superadditive by the signs just
proved. Furthermore
\[
 x_i(q)=\max\{0,g_i(q)\}.
 \tag{7}
\]
Indeed \(g_i=x_i-M_{ii}(y_i-q_i)\), and (1) gives the identity in both
cases \(x_i>0\) and \(x_i=0\). Thus \(x_i(u)>0\) is a strict superlevel
condition for a concave function of \(u\), giving an interval or the empty
set. If \(i\in T\), then \(g_i(b)=x_i(b)\ge0\). For every \(h>0\),
\[
 g_i(q(u+h))\ge g_i(q(u))+h g_i(b)\ge g_i(q(u)).
\]
Such a coordinate can never leave after entering, including when it ties at
zero weight in (4). For \(i\notin T\), continuity and homogeneity give
\((y_i(u)-q_i(u))/u\to y_i(b)-b_i>0\), so it is absent for all large \(u\).
This proves sufficiency and identifies which exits can occur.

## 3. Every excluded block forces a violation for some rational data

We first find two vertices \(i,j\) and a nonempty set \(S\) disjoint from
them. With \(P=(i,j)\), we require
\[
 H=C_{PP}-C_{PS}C_S^{-1}C_{SP}
   =\begin{pmatrix}\alpha&-\gamma\\-\gamma&\beta\end{pmatrix},
 \qquad \gamma>0,\qquad
 C_{iS}C_S^{-1}\text{ has a positive entry}.
 \tag{8}
\]
Here \(H\) is positive definite by eliminating the \(S\) variables from the
quadratic form on \(S\cup P\), so \(\alpha,\beta>0\) and
\(\alpha\beta>\gamma^2\).

**A component with both signs.** Connectivity gives two incident edges of
opposite sign by walking from a positive edge to a negative one. Name them
\(C_{ik}=p>0\) and \(C_{ij}=-r<0\), and put \(s=C_{kj}\).
Eliminating \(k\) gives off-diagonal \(-r-ps/C_{kk}\). If it is negative,
use \(S=\{k\}\). Otherwise \(s\le-rC_{kk}/p\), and eliminating \(i\) gives
\[
 s+pr/C_{ii}\le -rC_{kk}/p+pr/C_{ii}<0
\]
by \(p^2<C_{ii}C_{kk}\). Interchange \(i,k\) in this second case.
In either orientation the regression coefficient on the eliminated vertex
is positive.

**A nonnegative component failing type A.** Some pair \(i,j\) has
\((C_K^{-1})_{ij}>0\). A two-by-two nonnegative positive definite block
has nonpositive inverse off-diagonal, so \(S=K\setminus\{i,j\}\) is
nonempty. By block elimination
\((C_K^{-1})_{PP}=H^{-1}\) (solve with right-hand side zero on \(S\)).
Inverting a positive definite two-by-two matrix reverses its off-diagonal
sign, giving \(H_{ij}<0\). Thus \(C_{iS}\ne0\),
since \(C_{ij}\ge0\). The scalar \(C_{iS}C_S^{-1}C_{Si}\) is strictly
positive and \(C_{Si}\ge0\), so the row in (8) has a positive entry.
These two cases exhaust the excluded components.

**Turning (8) into a gap in a holding set.** Choose positive rational
\(b_S\) with \(p_i=C_{iS}C_S^{-1}b_S>0\), for instance by making one
coordinate at a positive coefficient sufficiently large. Write
\(p_j=C_{jS}C_S^{-1}b_S\). Choose rational \(0<d<p_i\), set
\(b_i=p_i-d\), and choose rational \(e>\max\{-p_j,\beta d/\gamma\}\),
setting \(b_j=p_j+e\). Use \(b_\ell=1\) on the remaining set
\(R=(S\cup P)^c\). Fix a positive rational vector \(z\) on \(S\) and start
with
\[
 a_S=C_S z,\qquad a_P=C_{PS}z,\qquad
 a_R=C_{RS}z-\mathbf1 .
\]
At \(u=0\), \(x_S=z\), all other weights in (1) vanish, and the gaps on
\(R\) equal one. Hence for all sufficiently small \(|u|\) the coordinates
on \(S\) remain positive and those on \(R\) stay inactive. Solve the
equalities on \(S\) to obtain
\[
 x_S=z+C_S^{-1}(ub_S-C_{SP}x_P),\qquad
 (y-q)_P=Hx_P-u(-d,e)^T.
\]
For \(u<0\) close to zero, take \(x_i=-ud/\alpha>0,\ x_j=0\).
The gap at \(j\) is \((-u)(e-\gamma d/\alpha)>0\), since
\(\beta/\gamma>\gamma/\alpha\). For \(u>0\) close to zero both are positive,
as
\[
 x_P=uH^{-1}(-d,e)^T
   =\frac{u}{\alpha\beta-\gamma^2}
     (\gamma e-\beta d,\ \alpha e-\gamma d)^T>0 .
\]
These are the unique solutions of the reduced conditions (1).

Fix a sufficiently small rational \(\eta>0\) so these two supports have
strict inactive gaps at \(-\eta,\eta\). Decrease both \(a_i,a_j\) by the
same sufficiently small positive rational number. The two outer supports
persist by (5), and at zero \(S\) alone is active with every inactive gap
strictly positive. The three support conditions now hold on an open
neighborhood of the new intercept vector. Pick a rational intercept in
that neighborhood off the finitely many hyperplanes
\(a_k b_\ell=a_\ell b_k\) for \(k\ne\ell\). This is possible since their
complement is open dense and rational vectors are dense. All three
parameters have positive mass since \(S\ne\varnothing\). Their supports
persist on neighborhoods in \(u\), and (3) gives the required open
intervals of presence, absence and presence for asset \(i\).
This proves necessity with all rationality and distinctness conditions.

## 4. The sharp count, including fixed diagonal scalings

Assume all components are allowed and fix \(b>0\) rational. Traverse \(u\)
from the empty support on the left. Each asset enters at most once, and
only indices outside \(T\) can exit. A nonempty positivity interval has
one finite left endpoint and at most one finite right endpoint. There are
at most \(n+(n-|T|)\) distinct finite endpoints. Between them the support
is constant, and the initial empty interval is excluded. Even coincident
endpoints or supports present only at a point cannot increase this bound.
Thus \(L\le 2n-|T|\).

For equality, choose \(a\) in the nonempty open set
\(\{a:C^{-1}a>0\}\). This makes the support full at \(u=0\). We can also
require that at every parameter at most one index have both zero weight
and zero gap in (1). In detail, for each \(S\) and distinct \(i,j\notin S\),
the equations
\[
 q_i=C_{iS}C_S^{-1}q_S,\qquad q_j=C_{jS}C_S^{-1}q_S
\]
define a linear subspace \(V\) of codimension two, since the two left
coordinates are independent. For \(S=\varnothing\) the right sides are
zero. Any line \(a+\mathbb R b\) meeting \(V\) requires
\(a\in V+\mathbb R b\), a proper subspace. Exclude all finitely many such
subspaces, along with the ratio ties. A rational \(a\) remains by openness
and density. Applying this exclusion to the actual support proves the
requirement.

Every finite endpoint of an asset's positive interval has zero weight by
continuity and zero gap by approach through positive weights. Hence all
endpoints are distinct. Every asset enters because of full support at
zero. Precisely the \(n-|T|\) indices outside \(T\) exit, by Section 2.
Each endpoint therefore changes the support, and no open piece repeats an
earlier support by (5). From the first entry onward this gives exactly
\(2n-|T|\) nonempty open pieces with distinct supports.

Finally, every A component has at least one index in \(T\), since (1) on
that block at \(q=b>0\) cannot have the zero solution. Every B vertex is
in \(T\). To realize any permitted set, work on each A block \(K\). Its
inverse \(M\) has connected graph, since a disconnected graph would make
\(M\) and hence \(C_K\) block diagonal after permutation. Thus \(C_K\)
is strictly positive entrywise by the matrix fact of Section 2. For the
desired nonempty subset \(U\subseteq K\), put \(h=\mathbf1_U\) on \(K\)
and \(f=C_K h>0\). Set \(b_i=f_i\) on \(U\) and \(b_i=f_i/2\) elsewhere
in the block. Then \(x(b)_K=h\) satisfies (1) with equality \(y_i(b)=b_i\)
exactly on \(U\). Use \(b_i=1\) on B blocks. This rational choice realizes
the desired set. Taking one vertex per A block gives the minimum
\(|T|=c_A+n_B\), proving the claimed maximum for each fixed \(C\).

## 5. Failures invisible on every proper principal submatrix

Use the family in the statement and write \(p=(f_{m-1}+f_m)/2\).
A submatrix omitting at least one of the first two indices is of the
form \((I+J)/2\), where \(J\) denotes the all-ones matrix of the appropriate
size. In size \(k\) its inverse is \(2(I-J/(k+1))\), giving type A.

For a submatrix containing the pair and \(k\) further indices, eliminating
the latter subtracts \(f_k J\) from the two-by-two pair block, since each
cross entry is \(1/2\). The resulting matrix has eigenvalues \(1-p\)
and \(1+p-2f_k\), both positive for \(0\le k\le m\). This proves positive
definiteness by completing the square, including for the full matrix.
The inverse entry for the pair has the sign of \(f_k-p\), positive at
\(k=m\) and negative for \(k<m\).

For \(k>0\), the cross block of the inverse is the negative of the product
of the inverse reduced pair block, the original cross block, and
\(2(I-J/(k+1))\). It is strictly negative because the two outside factors
send their respective all-ones vectors to positive multiples of themselves.
The remaining principal block of the inverse is the inverse of
\[
 (I+J)/2-\frac{1}{2(1+p)}J
   = I/2+\frac{p}{2(1+p)}J ,
\]
by eliminating the pair first. Its off-diagonals are nonpositive by
\((aI+dJ)^{-1}=I/a-dJ/[a(a+kd)]\) for \(a>0,d\ge0\).
Thus all proper submatrices pass, and Section 3 applies to the full matrix.
Taking \(m\) arbitrarily large rules out any test requiring only that all
principal submatrices up to a fixed size pass the interval criterion.

## 6. Exact checks of the two instances

For the three-asset instance the leading principal minors are
\(1,3/4,11/16\). Here \(b=(2/5,1,1)^T\) and \(a=(49/100,1,0)^T\).
The following table gives \(x(u)\) at consecutive knots, starting with
the zero solution at \(u_*\).
\[
\begin{array}{c|c|c}
u& x(u)^T & (y(u)-q(u))^T\\ \hline
-49/40 &(0,0,0)&(0,9/40,49/40)\\
-151/160 &(9/80,0,0)&(0,0,293/320)\\
-1/10 &(0,9/10,0)&(0,0,1/10)\\
0 &(0,1,0)&(1/100,0,0)\\
1/15 &(0,16/15,1/15)&(0,0,0)
\end{array}
\]
The gaps are obtained by multiplication. Interpolate linearly between
successive rows. For each coordinate either the weight or the gap is zero
at both ends, so (1) holds throughout. After the last row extend with
slope \((12,49,58)^T/55\) for \(x\), whose product with \(C\) is \(b\).
This preserves zero gaps. Taking the union of the two endpoint supports
on each open segment and using (3) gives precisely the stated intervals.

For the four-asset instance, the two within-pair difference directions
have eigenvalue \(3/4\). On vectors constant within each pair the remaining
eigenvalues are \(5/4\pm4/5\). In any triple the off-diagonals after
eliminating the third index are either \(1/4-(2/5)^2\) or
\(2/5-(1/4)(2/5)\), both positive. The two-by-two inverse sign rule thus
gives type A for each triple. Eliminating the last pair in the full matrix
gives diagonal \(93/125\) and off-diagonal \(-3/500\), so the inverse has
a positive off-diagonal.

Here \(b=(639/1000,2,1,1)^T\) and \(a=D^{-1}\mu\) is the vector multiplied
by \(D\) in the statement. The ratios \(a_i/b_i\) are distinct, with
\(\mu_2<\mu_3<\mu_1<\mu_4\). Direct substitution gives
\[
\begin{array}{c|c|c}
u &x(u)^T &(y(u)-q(u))^T\\ \hline
1/10 &(2447/1845000,337253/1845000,235487/230625,466112/230625)
 &(0,0,0,0)\\
0 &(0,0,1,2)&(1/100000,1/100000,0,0)\\
-1/10 &(3/24800,0,71297/77500,148797/77500)&(0,337303/2480000,0,0)
\end{array}
\]
These satisfy (1) with strict gaps on inactive indices. Equation (3)
gives the three stated times, and (5) gives stability on neighborhoods.
