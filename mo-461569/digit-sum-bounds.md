# Bounded digit sums for exceptional square roots

Let s be the decimal digit sum, n a positive integer with 10∤n and s(n²)=9, and L=floor(log10 n). Here “exceptional” means that n is outside the three families in [the original question](https://mathoverflow.net/questions/461569). We use the positive-coefficient polynomial classification proved in [section 2 of the structural proof](平方数题-稀疏平方根与进位证明.txt).

## A bound independent of the number of occupied root positions

Put S=s(n), C=(S²−9)/9 and T=floor(C/2). Every exceptional root satisfies

    L ≤ 65 T + 64.

Thus every fixed digit sum admits an explicit finite test for all exceptions, even when the root length is unrestricted in the question.

Write E for the occupied root positions, with 0∈E. In ordinary squaring, the uncarried convolution has total mass S². A unit carry removes nine units, so the sum of outgoing carries is C. A run of consecutive columns with a positive outgoing carry, followed by its first column with zero outgoing carry, is one interval. Its terminal column has a positive final digit because it receives a carry and sends none. Add singleton intervals for all other occupied columns. The intervals covering E+E are disjoint, there are at most nine of them, and the sum of their widths (last position minus first position) is at most C. Empty unoccupied columns are not included.

Greedily choose the least uncovered root position b and cover all positions in [b,b+T]. Let the m chosen positions be b₀=0<⋯<bₘ₋₁. The 2m−1 sums along the chain b₀+b₀, …, b₀+bₘ₋₁, b₁+bₘ₋₁, …, 2bₘ₋₁ all belong to E+E and successive differences are at least T+1. An interval holding j of these points spends width at least (j−1)(T+1). If m≥6 this costs at least 2(T+1)>C across the at most nine intervals. Hence m≤5.

Write n=Σ Aᵢ 10^{bᵢ} with 0<Aᵢ<10^{T+1}. Set H=2T+2. A column of the raw block square has coefficient ≤5(10^{T+1}−1)². Therefore the entire contribution of positions up to p is less than 10^{p+H+1}, by summing the geometric series. Group the pairs (i,j) of blocks by consecutive gaps ≤H in the ordered sums bᵢ+bⱼ. Contributions of distinct groups have disjoint decimal positions.

For an exceptional root with m≥2 the difference rows for consecutive pairs within each group must have full rank m−1 after fixing b₀=0. Indeed, a nonconstant integer kernel direction h, translated to nonnegative coordinates, gives P(X)=Σ Aᵢ 10^{bᵢ} X^{hᵢ}. Every group stays in one coefficient of P², and groups assigned to the same coefficient have disjoint decimal positions. The sum of digit sums of the coefficients of P² is therefore 9. The polynomial classification would force P(1)=n to be standard. Each difference row is a sum of two graph incidence rows. A t-row minor has absolute value ≤2^t by multilinearity and total unimodularity of incidence matrices. Cramer's rule now gives bₘ₋₁≤(m−1)2^{m−2}H≤32H. Adding T bounds L. For m=1 we already have L≤T.

## Complete classification for s(n)=12

The only exceptional roots of digit sum 12 are 39, 48 and 318. Together with the earlier result for S≤9, this forces any exception beyond 375501 to have S≥15.

Here C=15. Let K be the columns sending a positive carry. The sum of incoming carries to those columns is at most C−1, because the final outgoing carry reaches a column outside K. Their raw mass is consequently at least 10C−(C−1)=9C+1. Outside K the raw mass is at most 8. It follows that

    |E+E| ≤ |K|+8 ≤ 23.

Write r=|E|. For r≤6 the previous unrestricted six-position theorem applies. For r≥7, the largest column in the raw convolution is at most Σ dᵢ² by Cauchy–Schwarz, where dᵢ are the nonzero digits. This sum is at most (13−r)²+r−1≤42. Column contributions separated by a gap ≥2 can therefore be separated into decimal groups (42·10/9<100). The preceding full-rank argument applies with H=1.

For r≥9, Freiman's 3k−4 theorem gives an arithmetic progression of length at most |E+E|−r+1≤15 containing E. If its common difference is at least 2, all the raw columns of the square have spacing at least 2 and coefficients below 100. Each of at least 2r−1 columns contributes a nonzero digit, which exceeds the digit budget of nine. Thus the difference is 1 and L≤14. For reference, see [Freiman et al., Theorem A](https://arxiv.org/pdf/1505.00419#page=2).

For r=7,8 the following sharper rank bound suffices. Among the difference rows, first take independent exact coincidences bᵢ+bⱼ=bₖ+bₗ, and let d be the remaining dimension in the r−1 variables with b₀=0. Complete them to a full basis with d rows of right-hand side of magnitude 1. Exact rows within a group are in the span of its consecutive rows. Only the d inexact rows contribute to Cramer's numerator, giving L≤d·2^{r−2}.

To bound d, map each root position to its evaluation vector in a rational basis for the kernel of all exact coincidences. These r points affinely span dimension d, since the first point is the origin and the basis has rank d. They have exactly |E+E| distinct pair sums: coincidences are preserved by construction, and no new ones arise because the original position vector is itself in that kernel. A set of r points spanning real affine dimension d has at least (d+1)r−d(d+1)/2 distinct pair sums (Freiman's dimension lemma). One proof removes an extreme vertex v. If the remaining points still span d dimensions, 2v and v plus the first point on each of at least d distinct incident edges are new sums: a representation on an exposed edge can use only points of that edge, and two points other than v are already too far along it. In dimension one use the first point after the endpoint in the same argument. If the dimension drops, the remaining points span a hyperplane and v plus each of them, as well as 2v, are new. Induction proves the formula (a simplex gives the base case).

For r=7, dimension ≥4 would require at least 25 sums, so d≤3 and L≤96. For r=8, dimension ≥3 would require at least 26 sums, so d≤2 and L≤128. Both ranges lie inside the previously double-checked n<10^193 search. Reading the digit-sum-12 entries from its complete list and squaring verifies precisely the three stated roots.
## Digit sum 15

The following argument bounds every nonstandard root with S=15 by n<10^385. The completed [385-digit exhaustive search](research-audit/new-search/run385-v3-verified.json) then gives exactly five nonstandard roots: 249, 348, 1149, 1761, and 10149. Consequently any exception above 375501 must have digit sum at least 18.

Here C=24 and |E+E|≤32. If r≤6 the previous bound applies. If r≥7, the sum of squares of digits is at most 87: at r=7 the most concentrated partition is (9,1,1,1,1,1,1), and splitting units among additional positions only decreases the maximum. Thus the geometric-series column bound is strictly below 100 and H=1 still suffices. For r≤9 and r≥7 the dimension lemma above gives respectively d≤6,4,3, so the maximum exponents are at most 192,256,384. For r≥12 the 3k−4 theorem applies and the progression has length at most 33−r. A common difference ≥2 would force at least 2r−1 separate decimal blocks.

For r=10 or 11 the dimension is at most 2. Let R be the number of maximal runs of carry columns. The raw mass outside those columns is ≤9−R, since at least one unit per run is sent to a non-carry column. Also 1≤R≤9 and the run lengths have sum at most 24.

If r=10 and there are no adjacent root positions, a strictly monotone row-then-column chain in the 10×10 grid has successive exponent sums at least two apart. One run of length ℓ covers at most ceil(ℓ/2) cells of the chain. All runs cover at most J=floor((24+R)/2) cells. Partition the grid into chains of lengths 19,17,…,1 by successively using the top row and the last column of the remaining square. The number of cells outside all runs is at least Σ max(0,2j−1−J), 1≤j≤10. At R=1,…,9 this is respectively 16,12,12,9,9,6,6,4,4. Each exceeds 9−R. Such a root must therefore have two occupied positions separated by exactly 1.

The unit-gap incidence row is independent of the exact coincidence rows: its evaluation on the actual position vector is 1. Include it in the full-rank basis. At most one other row has a nonzero right-hand side. The cofactor from the unit-gap row is at most 2^8, the other at most 2^7 because its minor still contains the single incidence row. Thus L≤384 for r=10.

If r=11 and |E+E|≤29, the 3k−4 theorem applies. Otherwise |E+E|≥30 and |E+E|≤24+9−R forces R≤3. Among the eleven rows e+E in the ordered-pair grid, at least one is contained in the carry columns: otherwise eleven excluded cells (with their multiplicities) contribute at least eleven raw units. Thus E lies in a translate of at most three disjoint intervals of widths ≤23. Keep only intervals that meet E, take the first occupied position in each and pack its decimal digits into a coefficient less than 10^24. As in the first section the cluster threshold H=48 suffices for these coefficients. With at most three anchors, L≤4·48+23=215, also inside the 385-digit search.
