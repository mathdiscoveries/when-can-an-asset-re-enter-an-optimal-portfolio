# Which covariance blocks prevent portfolio re-entry?

Let \(n\ge 2\) and let \(C\in\mathbb Q^{n\times n}\) be symmetric positive definite.
For a diagonal matrix \(D\) with positive rational diagonal entries and a vector
\(\mu\in\mathbb Q^n\) with pairwise distinct coordinates, set \(Q=DCD\). For each real
\(t\ge 0\) let
\[
 w(t)=\mathop{\rm argmax}_{w\in\mathbb R^n,\ w\ge 0,\ \mathbf 1^T w=1}
 \left(t\mu^T w-\tfrac12 w^T Q w\right).
\]
The optimizer is unique. Write \(P(t)=\{i:w_i(t)>0\}\),
\(H_i=\{t>0:i\in P(t)\}\), and define
\[
 L(C,D,\mu)=\#\{S\subseteq\{1,\ldots,n\}: P(t)=S
 \text{ throughout some nonempty open interval in }(0,\infty)\}.
\]

Join distinct \(i,j\) when \(C_{ij}\ne 0\). For each connected component \(K\) of
this graph write \(C_K=C_{KK}\) for its principal block.

* **Type A.** All entries of \(C_K\) are nonnegative and every off-diagonal entry
  of \((C_K)^{-1}\) is nonpositive. Singletons have type A.
* **Type B.** The component has at least two vertices and every off-diagonal
  entry of \(C_K\) is nonpositive.

Let \(c_A\) be the number of type A components and \(n_B\) the total number of
vertices of type B components.

## Theorem

For every such \(n,C\), the following are equivalent.

1. For **every** allowed \(D\), **every** allowed \(\mu\), and **every** asset
   \(i\), the set \(H_i\) is empty or an interval.
2. Each connected component has type A or type B.

If condition 2 fails, some allowed \(D,\mu\) give an asset that is strictly
positive on two open intervals separated by an open interval of zero weight.

If condition 2 holds, the exact maximum for each fixed \(C\) is
\[
 \max_{D,\mu} L(C,D,\mu)=2n-c_A-n_B .
\]
More precisely, fix any allowed \(D\), put \(v=w(0)\), and let
\[
 T(C,D)=\{i:(Qv)_i=v^T Qv\}.
\]
This set includes every zero-weight asset tied with the held assets in marginal
variance. Then
\[
 \max_{\mu} L(C,D,\mu)=2n-|T(C,D)|.
\]
As \(D\) varies, the possible sets \(T(C,D)\) are exactly the sets containing
all type B vertices and at least one vertex of every type A component.
All maxima use the rational data and distinctness requirements above.

## No fixed size of principal submatrix suffices

For every integer \(m\ge1\), set \(n=m+2\) and \(f_k=k/(2(k+1))\) for
\(k\ge0\). Let \(C\) have diagonal 1 and all off-diagonals \(1/2\) except
\(C_{12}=C_{21}=(f_{m-1}+f_m)/2\). This rational matrix is positive
definite. Every nonempty proper principal submatrix is type A, yet the
full matrix admits re-entry for some allowed \(D,\mu\).

## Explicit instances of re-entry outside the class

The support statements below use asset labels starting at 1.

* Take
  \[
  C=\begin{pmatrix}1&1/2&-1/4\\1/2&1&0\\-1/4&0&1\end{pmatrix},
  \quad D=\operatorname{diag}(5/2,1,1),\qquad \mu=(49/40,1,0)^T.
  \]
  On the successive open intervals cut out of \((0,\infty)\) by
  \(15/17,1,10/9,200/9\), the supports in increasing order of \(t\) are
  \(\{1,2,3\},\{2,3\},\{2\},\{1,2\},\{1\}\).
* Take
  \[
  C=\begin{pmatrix}
  1&1/4&2/5&2/5\\1/4&1&2/5&2/5\\
  2/5&2/5&1&1/4\\2/5&2/5&1/4&1
  \end{pmatrix},\qquad
  D=\operatorname{diag}(1000/639,1/2,1,1),\qquad
  \mu=D(119999/100000,119999/100000,3/2,9/4)^T .
  \]
  Every three-vertex principal block is type A, but the full block is neither
  type. The supports at the following three increasing values of \(t\) are
  constant on neighborhoods of the indicated points.
  \[
  \begin{array}{c|c}
  t&P(t)\\ \hline
  615000000/2096287211&\{1,2,3,4\}\\
  1/3&\{3,4\}\\
  24800000/70431997&\{1,3,4\}
  \end{array}
  \]
