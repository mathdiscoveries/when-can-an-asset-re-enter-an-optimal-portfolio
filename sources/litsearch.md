# Search log

> This package omits the external scripts described here.

Claim: Which signed covariance blocks prevent portfolio re-entry?
Role: novelty.
Written with the external script (the literature-search skill).

## Restatements

Common change of variables: x = D w, d_i = 1/D_i > 0, a_i = mu_i/D_i. The problem becomes: maximize t a^T x - x^T C x/2 over x >= 0, d^T x = 1. With budget multiplier v, KKT reads s = C x - t a + v d >= 0, x >= 0, x^T s = 0. Here C is fixed (rational, symmetric positive definite, n >= 2), d ranges over all positive rational vectors, and the ratios a_i/d_i = mu_i are pairwise distinct. Dividing by t gives a path in u = v/t.

- A (statistics: nonnegative lasso / nonnegative least squares regularization paths). Minimize y^T C y/2 - (a - u d)^T y over y >= 0, i.e. nonnegative least squares with Gram matrix C and weighted l1 penalty with weights d. Holding interval = each variable enters and leaves the active set at most once along the path. Claim: for fixed Gram matrix C, no variable re-enters for any d > 0 and a (distinct ratios) iff each connected component of C is type A (block entrywise nonnegative with inverse an M-matrix) or type B (at least two vertices, off-diagonals nonpositive); in that class the maximal number of distinct positive active sets is 2n - c_A - n_B. Search lead, not verified as an exact translation: the budget removes the empty active set and restricts u to the range where y is nonzero; signs of u must be kept free.
- B (mathematical programming: parametric linear complementarity). LCP(q + u d, C) with s = C y - a + u d, positive definite symmetric C, y,s >= 0, y^T s = 0. Holding interval = the set of u where y_i > 0 is convex. Type B blocks are Stieltjes (symmetric M-) matrices, type A blocks are inverse M-matrices. Claim: that convexity holds for every i, all d > 0 and all a (distinct ratios) iff every component is A or B, and in that class the maximum over allowed data of the number of distinct nonempty supports persisting on open intervals along the positive-mass part of the path is 2n - c_A - n_B. Only the part with d^T y > 0 permits normalization. For C = I on two assets, d = (1,1), a = (1,0), the supports for u < 0 and 0 < u < 1 are {1,2} and {1}. For u > 1 the support is empty and contributes nothing. Search lead: monotone parametric LCP theorems (y monotone in u) are a stronger conclusion under M-matrix hypotheses. Another lead: type A as an obstacle problem / least majorant relative to a Green (inverse M-) matrix.

Search record for the restatements (both keyed engines were unavailable: no key file on this machine):

- A: Scholar query "nonnegative lasso regularization path variable never re-enters active set Gram matrix M-matrix number of breakpoints" failed. Fallbacks: web search on nonnegative lasso re-entry, M-matrix and positive cone condition; OpenAlex "parametric quadratic programming Stieltjes matrix number of breakpoints solution path" (15 results; led to He et al. and Gomez, He, Pang); arXiv regularization path/M-matrix queries (0 results).
- B: CORE query "parametric linear complementarity problem M-matrix monotone solution number of complementary bases" failed. Fallbacks: zbMATH (Cottle, Kaneko, Megiddo, Danao), OpenAlex, and web searches on parametric LCP monotonicity and hidden Z-matrices; section 4.8 of the Cottle-Pang-Stone monograph was read.

Specialization check. With M = C, q = -a and parameter u, d^T y(u) = 1/t, and u increases with t while the budget binds (compare Exercise 4.11.17(c) of the monograph). If every off-diagonal entry of C is nonpositive, all principal submatrices have nonnegative inverses, so Proposition 4.8.6 applies to every d > 0: supports only shrink as u grows, giving intervals and at most n supports, which agrees with 2n - c_A - n_B there. For type A blocks with a positive off-diagonal entry, the hypothesis holds only for some d. The claim's all-d statement for type A, the converse, the mixed case and exact attainment are not covered by the works read.

## Budget

## Searches

| time_utc | engine | pod | role | query | total | returned | out |
|---|---|---|---|---|---|---|---|
| 2026-12-23T09:20:49Z | arxiv |  |  | all:portfolio AND all:"efficient frontier" AND all:"corner portfolios" | 0 | 0 | records/20261223T092049Z-arxiv-all-portfolio-and-all-efficient-frontier.json |
| 2026-12-23T09:21:00Z | arxiv |  |  | all:"parametric linear complementarity" AND all:matrix | 0 | 0 | records/20261223T092100Z-arxiv-all-parametric-linear-complementarity-an.json |
| 2026-12-23T09:21:26Z | hexagon |  |  | number of corner portfolios long-only mean-variance efficient frontier assets re-enter | 0 | 0 | records/20261223T092126Z-hexagon-number-of-corner-portfolios-long-only-me.json |
| 2026-12-23T09:21:27Z | hexagon |  |  | monotone solutions parametric linear complementarity problem inverse M-matrix | 0 | 0 | records/20261223T092127Z-hexagon-monotone-solutions-parametric-linear-com.json |
| 2026-12-23T09:21:37Z | datacite |  |  | Markowitz AND ("critical line" OR "corner portfolio") | 28 | 10 | records/20261223T092137Z-datacite-markowitz-and-critical-line-or-corner-po.json |
| 2026-12-23T09:22:06Z | datacite |  |  | Cottle AND (complementarity OR parametric) | 11 | 10 | records/20261223T092206Z-datacite-cottle-and-complementarity-or-parametric.json |
| 2026-12-23T09:22:12Z | oeis |  |  | corner portfolios efficient frontier | 0 | 0 | records/20261223T092212Z-oeis-corner-portfolios-efficient-frontier.json |
| 2026-12-23T09:22:13Z | oeis |  |  | inverse M-matrix | 10+ | 10 | records/20261223T092213Z-oeis-inverse-m-matrix.json |
| 2026-12-23T09:22:24Z | zbmath |  |  | monotone solutions parametric linear complementarity | 9 | 9 | records/20261223T092224Z-zbmath-monotone-solutions-parametric-linear-com.json |
| 2026-12-23T09:22:26Z | zbmath |  |  | critical line algorithm corner portfolios number |  | 0 | error: HTTP 404: {'result': None, 'status': {'execution': 'Entry not found!...', 'execution_bool': False, 'internal_code': 'successful access. No results found.', 'last_id': None, 'nr_total_results': None, 'nr_request |
| 2026-12-23T09:22:43Z | s2 |  |  | monotone parametric linear complementarity problem M-matrix |  | 0 | error: api.semanticscholar.org stopped until 2026-12-23T09:52:35Z: HTTP 429 stating no period: 2868 s (strike 3); nothing sent |
| 2026-12-23T09:22:43Z | openalex |  |  | isotone solutions of parametric linear complementarity problems |  | 0 | error: HTTP 429: Anonymous search is temporarily rate-limited while the search cluster is under elevated load. Please retry in 12s, or use a free API key for uninterrupted access: https://openalex.org/rest-api.; api.openalex.org stopped until 2026-12-23T09:22:55Z |
| 2026-12-23T09:22:43Z | se/math |  |  | efficient frontier long-only asset re-enters corner portfolio | 0 | 0 | records/20261223T092243Z-se/math-efficient-frontier-long-only-asset-re-en.json |
| 2026-12-23T09:22:44Z | openalex |  |  | corner portfolios long-only efficient frontier number of assets enter leave |  | 0 | error: api.openalex.org stopped until 2026-12-23T09:22:55Z: HTTP 429, Retry-After: 12; nothing sent |
| 2026-12-23T09:22:43Z | zbmath |  |  | parametric linear complementarity M-matrix isotone |  | 0 | error: HTTP 404: {'result': None, 'status': {'execution': 'Entry not found!...', 'execution_bool': False, 'internal_code': 'successful access. No results found.', 'last_id': None, 'nr_total_results': None, 'nr_request |
| 2026-12-23T09:22:46Z | zbmath |  |  | critical line algorithm | 402 | 10 | records/20261223T092246Z-zbmath-critical-line-algorithm.json |
| 2026-12-23T09:22:49Z | zbmath |  |  | inverse M-matrix quadratic programming nonnegative |  | 0 | error: HTTP 404: {'result': None, 'status': {'execution': 'Entry not found!...', 'execution_bool': False, 'internal_code': 'successful access. No results found.', 'last_id': None, 'nr_total_results': None, 'nr_request |
| 2026-12-23T09:22:43Z | hexagon |  |  | corner portfolios | 0 | 0 | records/20261223T092243Z-hexagon-corner-portfolios.json |
| 2026-12-23T09:22:43Z | arxiv |  |  | all:"critical line algorithm" | 5 | 5 | records/20261223T092243Z-arxiv-all-critical-line-algorithm.json |
| 2026-12-23T09:23:00Z | hexagon |  |  | inverse M-matrix lasso path | 0 | 0 | records/20261223T092300Z-hexagon-inverse-m-matrix-lasso-path.json |
| 2026-12-23T09:23:31Z | hexagon |  |  | critical line algorithm | 5 | 5 | records/20261223T092331Z-hexagon-critical-line-algorithm.json |
| 2026-12-23T09:23:26Z | arxiv |  |  | all:"efficient frontier" AND all:LASSO | 3 | 3 | records/20261223T092326Z-arxiv-all-efficient-frontier-and-all-lasso.json |
| 2026-12-23T09:24:23Z | arxiv |  |  | all:"inverse M-matrix" AND all:complementarity | 1 | 1 | records/20261223T092423Z-arxiv-all-inverse-m-matrix-and-all-complementa.json |
| 2026-12-23T09:25:17Z | openalex |  |  | isotone solutions parametric linear complementarity Minkowski matrix | 3 | 3 | records/20261223T092517Z-openalex-isotone-solutions-parametric-linear-comp.json |
| 2026-12-23T09:25:19Z | openalex |  |  | parametric quadratic programming Stieltjes matrix number of breakpoints solution path | 15 | 10 | records/20261223T092519Z-openalex-parametric-quadratic-programming-stieltj.json |
| 2026-12-23T09:25:17Z | zbmath |  |  | isotone solutions parametric linear complementarity | 2 | 2 | records/20261223T092517Z-zbmath-isotone-solutions-parametric-linear-comp.json |
| 2026-12-23T09:25:17Z | hexagon |  |  | Stieltjes matrix solution path | 0 | 0 | records/20261223T092517Z-hexagon-stieltjes-matrix-solution-path.json |
| 2026-12-23T09:25:24Z | zbmath |  |  | regularization path complexity | 43 | 10 | records/20261223T092524Z-zbmath-regularization-path-complexity.json |
| 2026-12-23T09:25:34Z | zbmath |  |  | corner portfolios | 5 | 5 | records/20261223T092534Z-zbmath-corner-portfolios.json |
| 2026-12-23T09:25:17Z | arxiv |  |  | all:"solution paths" AND all:Stieltjes AND all:quadratic | 0 | 0 | records/20261223T092517Z-arxiv-all-solution-paths-and-all-stieltjes-and.json |
| 2026-12-23T09:25:17Z | datacite |  |  | "regularization path" AND (Stieltjes OR "M-matrix") | 0 | 0 | records/20261223T092517Z-datacite-regularization-path-and-stieltjes-or-m-m.json |
| 2026-12-23T09:25:51Z | arxiv |  |  | all:"regularization path" AND all:"M-matrix" | 0 | 0 | records/20261223T092551Z-arxiv-all-regularization-path-and-all-m-matrix.json |
| 2026-12-23T09:26:35Z | arxiv |  |  | all:"lasso" AND all:"re-enter" AND all:path | 0 | 0 | records/20261223T092635Z-arxiv-all-lasso-and-all-re-enter-and-all-path.json |
| 2026-12-23T09:26:35Z | zbmath |  |  | inverse M-matrix complementarity | 13 | 10 | records/20261223T092635Z-zbmath-inverse-m-matrix-complementarity.json |
| 2026-12-23T09:26:35Z | openalex |  |  | inverse M-matrix linear complementarity problem | 33708 | 10 | records/20261223T092635Z-openalex-inverse-m-matrix-linear-complementarity.json |
| 2026-12-23T09:26:45Z | openalex |  |  | nonnegative lasso solution path Stieltjes OR M-matrix active set monotone |  | 0 | error: api.openalex.org stopped until 2026-12-23T09:26:59Z: HTTP 429, Retry-After: 14; nothing sent |
| 2026-12-23T09:26:43Z | zbmath |  |  | On monotonicity in parametric linear complementarity | 12 | 10 | records/20261223T092643Z-zbmath-on-monotonicity-in-parametric-linear-com.json |
| 2026-12-23T09:27:19Z | openalex |  |  | nonnegative lasso solution path M-matrix active set |  | 0 | error: api.openalex.org stopped until 2026-12-23T09:27:20Z: HTTP 429, Retry-After: 10; nothing sent |
| 2026-12-23T09:27:19Z | zbmath |  |  | Elton Gruber Padberg optimal portfolio selection | 2 | 2 | records/20261223T092719Z-zbmath-elton-gruber-padberg-optimal-portfolio-s.json |
| 2026-12-23T09:28:44Z | openalex |  |  | new and efficient algorithm for a class of portfolio selection problems Pang |  | 0 | error: api.openalex.org stopped until 2026-12-23T09:28:46Z: HTTP 429, Retry-After: 11; nothing sent |
| 2026-12-23T09:28:44Z | arxiv |  |  | all:"hidden Z-matrix" OR all:"hidden Z-matrices" | 1 | 1 | records/20261223T092844Z-arxiv-all-hidden-z-matrix-or-all-hidden-z-matr.json |
| 2026-12-23T09:28:44Z | hexagon |  |  | Markowitz portfolio | 0 | 0 | records/20261223T092844Z-hexagon-markowitz-portfolio.json |
| 2026-12-23T09:28:44Z | zbmath |  |  | Pang efficient algorithm class of portfolio selection problems | 2 | 2 | records/20261223T092844Z-zbmath-pang-efficient-algorithm-class-of-portfo.json |

## Candidates

| id | engine | source | title | verdict | passage |
|---|---|---|---|---|---|
| C1 | web | doi:10.1137/1.9780898719000 | Cottle, Pang, Stone, The Linear Complementarity Problem (Prop. 4.8.6, Thm 4.8.3) | relative | Prop. 4.8.6, for M a P-matrix and a given d: equivalent are '(a) For each index set alpha, (5) holds' and '(b) For each vector q, the function z_q(lambda) = z(lambda, q, d) is antitone in lambda in R'. Mapping M=C, q=-a, lambda=u: if C is a Z-matrix, (5) holds for every d>0, so B-only sufficiency follows. Gap: monotone solutions for a given d, not interval supports for every d; type A fails (5) for some d; no necessity for intervals, no mixed A/B count. |
| C2 | web | doi:10.1007/s10107-021-01766-4 | Gomez, He, Pang, Linear-step solvability of some folded concave and singly-parametric sparse optimization problems | relative | Theorem 18: 'Let p > 0 be an n-step vector for the symmetric positive definite matrix Q. In at most 2n iterations, Algorithm III computes the entire solution path'. Inverse M-matrices are hidden Z, so some weights p work for type A; the text says 'the choice of the weights p_i ... is dependent on the matrix Q'. The claim needs every weight vector d, exact maxima and a converse. |
| C3 | openalex | doi:10.1007/s10107-023-01966-0 | He, Han, Gomez, Cui, Pang, Comparing solution paths of sparse quadratic minimization with a Stieltjes matrix | relative | Proposition 3: 'If Q is a Stieltjes matrix, the nonnegatively constrained path ... has a linear number (at most 2n + 1) of quadratic pieces on [0, infinity)'. Covers Stieltjes Q only (type B side); no inverse M-matrix blocks, no characterization, no exact maximum over data. |
| C4 | zbmath | doi:10.1007/BF01584990 | Cottle, Monotone solutions of the parametric linear complementarity problem | relative | Full text not read. As reported in a web search summary of Kaneko's 1977 abstract: for a P-matrix M the solution is nondecreasing in the parameter for every nonnegative q and every p if and only if M is a Minkowski matrix. Monotonicity characterizes M-matrices only; the claim's interval property also admits type A blocks. |
| C5 | zbmath | doi:10.1007/BF01593768 | Kaneko, Isotone solutions of parametric linear complementarity problems | relative | Full text not read. Search summary of the abstract: isotone solutions for every nonnegative q and every p exactly when M is a Minkowski matrix. Same gap as Cottle 1972: isotone, not interval supports. |
| C6 | zbmath | doi:10.1007/BF01593769 | Megiddo, On monotonicity in parametric linear complementarity problems | relative | Full text not read. Abstract as shown in search results: 'Essentially, we give necessary and sufficient conditions for some notions of monotonicity of solutions for the parametric linear complementarity problem.' Concerns monotonicity, not interval supports or counts. |
| C7 | arxiv | arXiv:2609.37108 | The Efficient Frontier from a LASSO Solver | relative | 'The number of corners need not equal the number of assets, because some assets leave and re-enter.' Observes re-entry numerically; no covariance condition excluding it. |
| C8 | arxiv | arXiv:2609.25704 | The Critical Line Algorithm and the Constrained LASSO: One Curve, Two Literatures | relative | 'Two problems are left open ... The first is the length of the path: near-linear in practice, exponential in the worst case (Mairal and Yu, 2012)'. Supplies the portfolio/lasso dictionary; no sign-block criterion. |
| C9 | arxiv | arXiv:2612.22982 | cvxcla: an operator-based critical line algorithm for the exact mean-variance frontier | relative | 'The number of turning points has no polynomial bound in general'. Algorithmic; no sign-block criterion. |
| C10 | zbmath | arXiv:0903.4817 | Gartner, Jaggi, Maria, An exponential lower bound on the complexity of regularization paths | relative | 'at least Theta(2^{n/2}) = Theta(2^d) many distinct subsets of support vectors occur as the regularization parameter changes'. Worst-case SVM instance, not a classification of fixed C. |
| C11 | web | arXiv:1205.0079 | Mairal, Yu, Complexity analysis of the Lasso regularization path | relative | 'in the worst-case the number of linear segments of the Lasso regularization path is exactly (3^p+1)/2'. Maximum over designs, signed variables; the claim fixes C and restricts to nonnegative weights. |
| C12 | web | https://econpapers.repec.org/RePEc:bla:jfinan:v:33:y:1978:i:1:p:296-302 | Elton, Gruber, Padberg, Simple criteria for optimal portfolio selection: tracing out the efficient frontier | relative | Full text not read. Abstract as summarized by search: finds all corner portfolios for the single index model and the constant correlation model. Two model families; positive constant correlation is a special type A matrix, so it could overlap one case of sufficiency but cannot state the iff for every C. |
| C13 | zbmath | doi:10.1287/opre.28.3.754 | Pang, A new and efficient algorithm for a class of portfolio selection problems | relative | Full text not read. Abstract as summarized by search: an efficient algorithm based on parametric principal pivoting for a class of simplified portfolio selection problems. Algorithmic scope; no support-interval characterization indicated. |
| C14 | web | arXiv:2604.09986 | The Long-Only Minimum Variance Portfolio in a One-Factor Market: Theory and Asymptotics | relative | 'we examine the base case of a general one-factor covariance model, and provide an explicit characterization of the solution'. Minimum-variance endpoint only, not the path in t. |
| C15 | web | arXiv:2603.07692 | Understanding the Long-Only Minimum Variance Portfolio | relative | 'In the case of a 1-factor model, we provide a rigorous and explicit description of the long-only solution'. Endpoint only, not the path in t. |
| C16 | refuter | https://github.com/kolinhuang0427/open-math-results/blob/main/targets/margulies-1311.4066-pfaffian-swap/TARGET.md | Margulies-Morton Pfaffian SWAP target | irrelevant | 'Non-Existence of a Planar Pfaffian Tensor Contraction Network Fragment Simulating SWAP'. Tensor networks; no portfolio, quadratic program or covariance content. Keyword match only. |

## Unavailable

- scholar: the external script exit 4 at 2026-12-23T09:22:43Z: "request failed: cannot read key file ~/.config/ourotrix/search-keys/serpapi.key (FileNotFoundError)"
- core: the external script exit 4 at 2026-12-23T09:22:44Z: "request failed: cannot read key file ~/.config/ourotrix/search-keys/coreapi.key (FileNotFoundError)"

## Not searched

<!-- every source not reached: books in print, paywalled sources, sites that refused -->
- Stack Exchange comment text: unsearched by keyword (site search and the API index posts only; is:comment is a post search)
- Google Scholar and CORE: keyed searches failed because the key files are absent; free sources were used instead (see Restatements).
- Semantic Scholar: rate-limited, no successful query. Several OpenAlex and zbMATH queries also failed or returned nothing, as logged; other queries on both succeeded.
- Full texts not read: Cottle 1972, Kaneko 1977, Megiddo 1977 (paywalled; judged from abstracts in search summaries and the monograph), Danao 1994/1996/1997 (one abstract only), Elton-Gruber-Padberg 1978, Pang 1980 (abstract summaries only).
- Pang's technical reports DTIC ADA043412 and ADA066519: the site returned a bot-check page, so they were not read.
- Print-only portfolio monographs, theses and unindexed seminar notes were not searched.
