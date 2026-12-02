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
