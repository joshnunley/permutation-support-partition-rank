# Partition rank on permutation support over arbitrary fields

**Joshua Nunley** · Research preprint · 18 December 2026 · v0.1.0

**Abstract.** Let an order-$n$ tensor over a field $K$ have a nonzero entry at every permutation of $[n]$ and zero elsewhere, with $n\ge 2$. Its partition rank is $n$ except in one case. For even $n\ge 4$, the rank is $n-1$ precisely when independent nonzero rescalings of the matrix entries turn the determinant into the given tensor. Moreover, in every decomposition of length $n-1$ the partitions can be oriented so that the two-row factors use all pairs through one common row. In particular, the permanent has rank $n$ outside characteristic two. The proof uses Hilbert functions, a count of transpositions of roots of unity and a coefficient identity obtained by duplicating one column. The full classification is formalized in Lean.

**AI disclosure.** OpenAI Codex contributed substantially to the mathematics, formal proofs, software and writing. Independent human verification and peer review are outstanding. See [the contribution record](https://github.com/joshnunley/permutation-support-partition-rank/blob/v0.1.0/AI_USE.md).

## 1. Which coefficients save a term?

Write $[n]=\{1,\ldots,n\}$ and let $x:[n]\to[n]$ record a column choice in each row. We study arrays $F(x)$ with

$$
F(x)\ne 0\quad\Longleftrightarrow\quad x\text{ is bijective}.
$$

A partition product is a function $L(x|_S)R(x|_{S^c})$ with $\varnothing\ne S\subsetneq[n]$. The two tables are arbitrary. The partition rank $\operatorname{pr}(F)$ is the least number of such products summing to $F$, with a separate choice of $S$ for each term. Expansion at any row costs at most $n$ terms.

**Theorem 1.** For every field $K$ and $n\ge2$, the rank is $n-1$ precisely when $n$ is even, $n\ge4$, and there are $w_{ib}\in K^\times$ satisfying
$$
F(\sigma)=\operatorname{sgn}(\sigma)\prod_{i=1}^n w_{i,\sigma(i)}\qquad(\sigma\in S_n).
$$
In every other case the rank is $n$.

If a sum of fewer than $n$ products exists, it has exactly $n-1$ terms. After interchanging factors in individual products, their row sets on one side are precisely $\{a,i\}$, one for each $i\ne a$, for a single row $a$.

**Corollary 2.** The permanent tensor, with coefficient $1$ at every permutation, has partition rank $n$ for all $n\ge2$ in characteristic different from two. In characteristic two its rank drops by one exactly for even $n\ge4$.

**Example.** At size six the determinant can use five products and the permanent over $\mathbb Q$ requires six. Multiply the identity coefficient of that determinant by $u\in\mathbb Q^\times$ with $u\ne1$. For any scaling in Theorem 1, the product of the coefficients at the identity and $(12)(34)$ equals the product at $(12)$ and $(34)$, since the two sides use the same entries with the same multiplicities and the signs agree. The changed tensor violates this equality.

### Context and scope

We use the bipartition case of Naslund's partition rank [1]. Lampert and Moshkovitz proved a logarithmic lower bound for the determinant [2]. Chen and Zhao raised it to the largest prime at most $n$ [3]. The October 2026 submission of Krishnan and Moshkovitz [4] reports the sharp lower bounds $n$ for odd $n$ and $n-1$ for even $n$ on this entire support, and the corresponding exact values for the determinant when $n\ge3$. Its public theorem descriptions give a covering argument with degree varieties. We credit that framework, the parity bounds and the even determinant construction to them. Our starting question is which coefficient choices attain the even lower bound.

We give all details of a proof using pairs of ideals and finite differences, including the covering step. We then exploit equality in the covering count, and read off the scalings in $K$ from swaps of two entries. A separate manuscript by Eriksson [5] reports partition-rank results for the permanent at sizes four and five, including size four over every field. The general slice-rank results there concern splits with a singleton side. Partition products may split off any number of rows. Ordinary tensor rank, as considered for the permanent in [6], requires every term to split into individual row factors. These distinctions also matter when drawing conclusions about arithmetic circuits [7]. Theorem 1 concerns the stated bipartition model. It gives no separation of unrestricted circuit classes.

### Outline

Sections 2 and 3 pass from a short decomposition to a cover of all orderings of the complex $n$th roots of unity. No embedding of $K$ into $\mathbb C$ is used. Section 4 determines the equality case of that cover. Sections 5 and 6 use one row of indeterminates to recover the coefficients. Section 7 constructs the short decompositions.

## 2. A cover from the Hilbert function

Let $A=K[X_{ib}:i,b\in[n]]$. Give $X_{ib}$ row degree $e_i$ and column degree $e_b$, where the $e_i$ are the standard unit vectors. Associate to $F$ the formal polynomial

$$
f=\sum_{\sigma\in S_n}F(\sigma)\prod_i X_{i,\sigma(i)}.
$$

A partition decomposition gives $f=\sum_{t=1}^m q_t h_t$ with factors homogeneous of row degrees $s_t=\mathbf1_{S_t}$ and $\mathbf1-s_t$. Indeed, replace each table by the sum of its entries times the corresponding monomials on its own rows. Multiplication joins complementary assignments uniquely. Coefficient comparison gives the converse, over finite fields as well.

**Proposition 3.** Suppose $m<n$. For every ordering $(\omega_i)$ of the $n$ distinct complex $n$th roots of unity, at least one of these row sets satisfies
$$\sum_{i\in S_t}\omega_i=0.$$

We first reduce the proposition to a statement about a single annihilator. Degrees are indexed by $\mathbb Z^n$, with zero spaces outside the nonnegative orthant. Put $H_A(d)=\dim_K A_d$. For row-homogeneous ideals $I\subseteq J$ write $P=J/I$ and
$$H_P(d)=\dim_K J_d-\dim_K I_d.$$

A finite row numerator is a finitely supported family $(k_b)$ giving the identity
$$H_P(d)=\sum_b k_b H_A(d-b).$$
It is unique. In any nonzero difference of two such families, choose a coordinatewise minimal index with nonzero coefficient and evaluate there. Only that index contributes, with multiplier $H_A(0)=1$. Section 3 proves existence and a refinement by column degrees.

Fix the ordering $\omega$ and write $W(d)=\sum_i d_i\omega_i$. Say that $P$ has $r$ vanishing moments when
$$\sum_b k_b W(b)^j=0\qquad(0\le j<r).$$
For $j=0$ the test function is the constant $1$. All sums here use the integer dimension data in $\mathbb C$.

**Lemma 4.** If $fJ\subseteq I$, then $P$ has $n$ vanishing moments.

We prove Lemma 4 in Section 3. To deduce Proposition 3, suppose all $W(s_t)$ are nonzero. For a row-homogeneous $q$ of degree $s$, form
$$
P_+=J/(I+qJ),\qquad P_0=(J\cap(I:q))/I.
$$
Here $(I:q)=\{p:qp\in I\}$. Both new pieces are killed by $q$ and inherit every annihilator of $P$. Multiplication by $q$ from $P_{d-s}$ to $P_d$ has kernel $(P_0)_{d-s}$ and cokernel $(P_+)_d$. Thus
$$
H_P(d)-H_P(d-s)=H_{P_+}(d)-H_{P_0}(d-s). \tag{1}
$$

A shift by $s$ replaces $W(b)$ by $W(b)+W(s)$ in a moment sum. By the binomial theorem it preserves vanishing through any fixed order. Thus, if both new pieces have $r$ vanishing moments, the difference on the left of (1) does too, by uniqueness and linearity. If $W(s)\ne0$, this implies at least $r-1$ vanishing moments for $P$. Indeed, the difference between the powers $z^{j+1}$ and $(z+W(s))^{j+1}$ has leading coefficient $-(j+1)W(s)$ at degree $j$. Use these polynomials in succession starting at $j=0$.

Begin with $A/0$ and impose $q_1,\ldots,q_m$, applying (1) to both resulting pieces at each step. Every final piece is killed by every $q_t$ and hence by $f$. By Lemma 4 and backward induction, $A/0$ would have at least $n-m>0$ vanishing moments. Its numerator is the single coefficient $1$ at zero. This contradicts the moment of order zero and proves Proposition 3.

## 3. A numerator uniform over all perfect matchings

Here is the proof of Lemma 4. Write $x\in\mathbb N^{n\times n}$ for a monomial exponent matrix in this section. Let $R(x)$ and $C(x)$ be its row and column sums. We use comparisons that order monomials first by the lexicographic order of $C(x)$ and then by an arbitrary translation-invariant total refinement. Leading means largest. All comparisons in a fixed row degree involve only finitely many monomials.

### Counting leading positions

For a row-homogeneous ideal $M$ let $U_M$ be the set of leading exponents of nonzero elements of $M_d$, over all $d$. This set is upward closed under coordinatewise increase, by multiplication by monomials. In each row degree the number of its positions equals $\dim M_d$ by row reduction.

More is true. The number at each joint degree $(d,e)$ is independent of the refinement. For each fixed $d$, restrict $M_d$ to the subspace supported only on monomials with $C(x)\le_{\rm lex} e$. The dimension of this subspace counts the leading positions up to and including $e$, because a leading term in this range forces the whole vector into the range. Subtract the dimension for $C(x)<_{\rm lex} e$. This argument uses no column homogeneity of the ideals.

By Dickson's lemma, $U_M$ has finitely many minimal elements. Indeed, an infinite sequence of distinct minima would have a coordinatewise nondecreasing subsequence, obtained by taking a nondecreasing subsequence of natural numbers in each of the finitely many coordinates in turn. Thus $U_M$ is a finite union of orthants $\{x:x\ge y\}$. Intersections of these orthants are again orthants. Inclusion-exclusion and subtraction for $J$ and $I$ give a finitely supported integer family $k$ with
$$
\mathbf1_{U_J}(x)-\mathbf1_{U_I}(x)=\sum_{y\le x} k_y. \tag{2}
$$

Sum (2) at fixed row degree $d$. The number of exponents $x\ge y$ in that degree is $H_A(d-R(y))$. Grouping $k_y$ by $R(y)$ therefore gives the desired row numerator. Likewise, grouping by $(R(y),C(y))$ gives a joint numerator against the counts of all monomials of each joint degree. The same minimal-index argument as in Section 2 gives uniqueness. Consequently
$$
\sum_y k_y\,\Phi(R(y),C(y)) \tag{3}
$$
is independent of the refinement for every test function $\Phi$, although the individual $k_y$ can change.

### Deleting one matching

Fix a permutation $\pi$ and its set of positions $D=\{(i,\pi(i)):i\in[n]\}$. After the column comparison, give priority to larger total exponent on $D$, breaking remaining ties lexicographically on all entries. The leading exponent of $f$ is then $\delta=\mathbf1_D$. All monomials have the same column degree and the coefficient of this particular one is nonzero.

Since leading exponents add under multiplication, $fJ\subseteq I$ implies
$$U_J+\delta\ \subseteq\ U_I\ \subseteq\ U_J.$$
Fix all exponents off $D$ and take the exponents on $D$ sufficiently large. Membership in $U_J$ then stays the same on subtracting $\delta$, by finite generation of the orthants. Hence the left side of (2) vanishes. On the right, take the exponents on $D$ also larger than those of every $y$ in the support of $k$. We obtain
$$\sum_{y:\ y|_{D^c}\le z} k_y=0$$
for every choice $z$ of the off-matching coordinates. Taking successive differences, or choosing a minimal nonzero group, shows that $\sum_{y:\ y|_{D^c}=z}k_y=0$ for every $z$. Thus the sum against any test ignoring $D$ is zero.

### Interpolation

Fix $0\le j<n$. Give the columns a separate ordering $\nu$ of the same roots of unity and put $V(e)=\sum_b e_b\nu_b$. By (3) the polynomial
$$
p_j(z)=\sum_y k_y\big(W(R(y))-zV(C(y))\big)^j
$$
is independent of the refinement. For each $n$th root $z$ there is a permutation $\pi$ with $\omega_i=z\nu_{\pi(i)}$ for every $i$. Use its refinement. The linear expression in parentheses is
$$\sum_{i,b}(\omega_i-z\nu_b)y_{ib},$$
which ignores the positions in $D$. We have just proved $p_j(z)=0$. With $n$ distinct roots and degree at most $j<n$, this polynomial is identically zero. Its value at zero is the $j$th row moment. This proves Lemma 4.

## 4. The equality case of the cover

Call an ordering balanced for a set $S$ if its weights on $S$ sum to zero. Since $n\ge2$ the sum of all $n$th roots is zero. Balance for $S$ and its complement are equivalent. In particular a split with a singleton side never balances.

**Lemma 5.** For a split with sides of sizes $s,t\ge2$, the fraction of orderings balanced for that split is at most
$$
\frac{2}{st+2}\ \le\ \frac{1}{n-1}.
$$
The second inequality is strict if $s,t>2$.

**Proof.** Fix the split and let $G$ of the $N=n!$ orderings balance it. Each balanced ordering has $st$ swaps across the split, all leading to unbalanced orderings since the roots are distinct. From an unbalanced ordering whose sum on the first side is $d\ne0$, a restoring swap must move out a root $u$ and bring in a root $v$ with $u-v=d$.

There are at most two such ordered pairs. In fact $\overline d\,uv=v-u=-d$, so both $u-v$ and $uv$ are fixed. The equation $u(u-d)=uv$ leaves at most two possibilities for $u$. Each root occurs once. Counting the swaps from both ends gives $stG\le2(N-G)$. The second inequality follows from $st+2-2(n-1)=(s-2)(t-2)$.

Suppose now that $m<n$ products suffice. Proposition 3 covers all orderings. Lemma 5 forces $m=n-1$, each split balances exactly $N/(n-1)$ orderings, and every ordering is balanced for exactly one split. Both sides have size at least two and one side has size exactly two. A balanced pair consists of opposite roots, forcing $n$ even. This proves the parity bounds, including the exclusion of a short decomposition at $n=2$.

Choose a two-element side for each split and view it as an edge on the row labels. The edges are distinct. Two disjoint edges could be assigned two disjoint pairs of opposite roots simultaneously, contradicting uniqueness. Thus every two edges meet.

For $n\ge6$, take any edge $\{a,b\}$. If some edge misses $a$, every edge through $a$ must meet that other edge, so there are at most two through $a$. The same holds for $b$. If neither vertex were common to all edges, the family would contain at most four edges. There are $n-1\ge5$. At $n=4$ choose any $a$ and take the side containing $a$ in each split. The sides are still distinct by uniqueness. In all cases we have exactly the pairs through one row.

## 5. What the two-row factors imply

Write $a$ for the common row and $T=[n]\setminus\{a\}$ for the other rows. We call these rows leaves. A short decomposition now has the form
$$
F(x)=\sum_{i\in T} B_i(x_a,x_i)\,G_i(x), \tag{4}
$$
where $G_i$ ignores both $a$ and $i$. Each $B_i$ is a matrix indexed by two columns.

**No zero columns.** Suppose $B_i(u,b)=0$ for all $u$. Fix row $i$ at column $b$ and restrict every other row to columns different from $b$. The result has full permutation support on $n-1$ rows and columns. The $i$th term disappears. Each remaining product still has a proper split, with two rows on one side and $n-3\ge1$ on the other. This gives $n-2$ terms in odd size $n-1$, contradicting Section 4.

Introduce indeterminates $Y_b$ and contract the common row with this vector. Denote replacement at one position by $x[i\gets b]$. In the integral domain $K[Y]$ put
$$
L_i(b)=\sum_u B_i(u,b)Y_u,\qquad
H(x)=\sum_u F(x[a\gets u])Y_u=\sum_{i\in T} L_i(x_i)G_i(x).
$$
Every $L_i(b)$ is nonzero. Also $H(x)=0$ whenever two leaves have equal columns.

### A replacement identity

Fix a column $b$. Define
$$
D_b=\prod_{i\in T} L_i(b),\qquad
U_i^b(d)=L_i(d)\prod_{k\in T\setminus\{i\}} L_k(b).
$$
We claim
$$
D_bH(x)=\sum_{i\in T} U_i^b(x_i)\,H(x[i\gets b]). \tag{5}
$$

Here is a general elimination argument. Suppose $P(x)=\sum_{i\in S}L_i(x_i)P_i(x)$ with $P_i$ independent of $x_i$ and with $P$ vanishing whenever any $x_i=b$ for $i\in S$. Then $P=0$. Induct on $|S|$, the empty sum being zero. For $j\in S$, express $L_j(b)P(x)$ as
$$L_j(b)P(x)-L_j(x_j)P(x[j\gets b]).$$
The $j$th term cancels. Each remaining term is still $L_i(x_i)$ times a function independent of $x_i$, and the vanishing condition persists. Induction and $L_j(b)\ne0$ give the conclusion.

Apply this observation to the difference in (5). Both sides have the required sum form, because $H(x[i\gets b])$ ignores $x_i$. If $x_j=b$, all terms on the right except $j$ vanish by a repeated column, and $U_j^b(b)=D_b$. Thus the difference vanishes as required.

### Duplicating a column

Fix a permutation $\sigma$, two different leaves $i,j$, and put $b=\sigma(i)$, $d=\sigma(j)$, $\tau=\sigma\circ(i\,j)$. Change row $i$ of $\sigma$ to $d$. The resulting assignment has a duplicate, so the left side of (5) vanishes. On the right only $i$ and $j$ can repair the duplicate. They restore $\sigma$ and $\tau$, respectively. Cancel the common indeterminate $Y_{\sigma(a)}$ to get
$$
F(\sigma)U_i^b(d)+F(\tau)U_j^b(d)=0. \tag{6}
$$

This already settles the permanent when $2\ne0$. Fix any $b\ne d$. Every ordered pair of distinct leaves can be sent to $b,d$ by a permutation. Therefore the nonzero quantities $U_i^b(d)$ are pairwise negatives. With three leaves, adding two such equations and subtracting the third gives $2U_i^b(d)=0$, a contradiction. Characteristic two will follow from the determinant construction.

## 6. Recovering the weights over the ground field

Fix a reference leaf $t$ and a reference column $c$. For each leaf $i$ and column $d$ there is a scalar $r_i(d)\in K^\times$ such that
$$
U_i^c(d)=r_i(d)\,U_t^c(d).
$$
Take $r_i(d)=1$ for $i=t$ or $d=c$. Otherwise choose any permutation sending $i,t$ to $c,d$. Equation (6) gives the scalar $-F(\sigma\circ(i\,t))/F(\sigma)$. It is unique since $U_t^c(d)$ is nonzero.

For clarity, work in the fraction field of $K[Y]$ in the next calculation. Dividing by $D_c$ gives
$$
L_i(d)=r_i(d)L_i(c)\frac{L_t(d)}{L_t(c)}.
$$
Divide (6) by $D_b$ and use this formula in both ratios $L_i(d)/L_i(b)$ and $L_j(d)/L_j(b)$. The common factor $L_t(d)/L_t(b)$ cancels. Clearing denominators gives
$$
F(\sigma)r_i(d)r_j(b)+F(\tau)r_j(d)r_i(b)=0. \tag{7}
$$
This is an equality in $K$. Equivalently the entire computation can be performed by clearing the polynomial factors first.

Define
$$
A(\sigma)=\frac{F(\sigma)}{\operatorname{sgn}(\sigma)\prod_{i\in T}r_i(\sigma(i))}.
$$
A swap of two leaves reverses the sign and exchanges the two corresponding columns in the product. Thus (7) says exactly $A(\sigma)=A(\tau)$. Two permutations agreeing on $a$ differ by a sequence of such swaps. One may correct one mismatched leaf at a time by swapping with the current holder of its desired column, disturbing no correct leaf.

Set $w_{a,b}$ equal to the common value of $A$ on permutations sending $a$ to $b$, and $w_{i,b}=r_i(b)$ for every other row. All these values are nonzero and lie in $K$. This gives the required factorization.

## 7. A decomposition by paired columns

The descriptions of [4, Section 4] include a Pfaffian expansion with the columns paired by alternating blocks. We verify the corresponding construction directly on coefficient tables.

Let $D(x)$ be the determinant table, given by the sign on permutations and zero elsewhere. For any two columns $v,d$ one has
$$
\sum_{j:\,x_j=v} D(x[j\gets d])=\mathbf1_{v=d}D(x). \tag{8}
$$
For $v=d$ this follows because a permutation uses $v$ once. If $v\ne d$ and a term is nonzero, $x$ has exactly two occurrences of $v$, and replacing either by $d$ yields permutations differing by a transposition. Their signs cancel.

Suppose $n\ge4$ is even. Pair the columns by a fixed-point-free involution $\pi$ and let $U$ contain one representative of each pair. Put $\epsilon(u)=1$ for $u\in U$ and $-1$ otherwise. Fix a row $a$. For $i\ne a$ define
$$
B_i(u,v)=\epsilon(u)\mathbf1_{v=\pi(u)},\qquad
G_i(x)=\sum_{b\in U}D(x[a\gets b,i\gets\pi(b)]).
$$

To check (4) for $D$, fix $u=x_a$ and $b\in U$. Apply (8) to $y=x[a\gets b]$ with $v=\pi(u)$ and $d=\pi(b)$. The right side is $\mathbf1_{u=b}D(x)$. Row $a$ contributes exactly $\mathbf1_{u=\pi(b)}D(x)$ on the left. Hence
$$
\sum_{i\ne a:\, x_i=\pi(u)}D(x[a\gets b,i\gets\pi(b)])
=\big(\mathbf1_{u=b}-\mathbf1_{u=\pi(b)}\big)D(x).
$$
Summing over $b\in U$ gives $\epsilon(u)D(x)$. Multiplication by $\epsilon(u)$ proves the identity. Each complementary factor uses $n-2$ rows, so these $n-1$ products are allowed.

Finally multiply each term by $\prod_j w_{j,x_j}$, distributing the weights to the two factors according to their row sets. This constructs every exceptional tensor. In characteristic two, $D$ itself equals the permanent. Together with the lower bounds and row expansion this proves Theorem 1 and Corollary 2.

### Example at size four

Take $a=1$ and pair columns $1,2$ and $3,4$ with representatives $1,3$. In matrix variables put
$$
[ij]=X_{i1}X_{j2}-X_{i2}X_{j1}+X_{i3}X_{j4}-X_{i4}X_{j3}.
$$
Then the construction gives
$$
\det X=[12][34]-[13][24]+[14][23].
$$
Indeed, setting the first two rows to the first two coordinate vectors leaves the minor on columns $3,4$ of the last pair of rows. Setting them to the last two vectors leaves the minor on columns $1,2$. Moving the second chosen row from position two to three or four accounts for the signs. This uses the three partitions into pairs. Lampert and Moshkovitz [2] already gave a three-term expansion at this size.

## Verification and scope

The [versioned repository](https://github.com/joshnunley/permutation-support-partition-rank/tree/v0.1.0) contains the Lean 4 proofs, instructions, exact dependency versions and axiom reports. The statements in [Explicit.lean](https://github.com/joshnunley/permutation-support-partition-rank/blob/v0.1.0/lean/Explicit.lean) express both ranks as least elements of sets of natural numbers. The sets quantify directly over the splits and the two independent coefficient tables of each term. The two statements require only the standard types and predicates of Lean and Mathlib. The matching statement assumes the support condition. The permanent statement gives the coefficients explicitly.

| Argument | Selected Lean files |
| --- | --- |
| Hilbert functions and annihilators | Sheets, PairStep, Obstruction |
| Leading positions and interpolation | JointDegrees, Specialize, RootCover |
| Cover and common row | TensorCuts, SwapCount, Tight, Hub |
| Contraction and duplicate columns | Restriction, Eliminate, SwapEquation |
| Recovery of the scalars | Proportions, Signs, Normalize |
| Construction and least lengths | Cofactor, PairedColumns, Classification, Tables, Explicit |

The proof of the parity lower bound is included. The verification uses no assumption of a result from the literature. Lean checks the formal statements. Readers should independently check their interpretation and the argument given here. The theorem requires every permutation coefficient to be nonzero and every other coefficient to vanish. Questions about limits of short decompositions are separate.

## References

[1] Eric Naslund. [The partition rank of a tensor and $k$-right corners in $\mathbb F_q^n$](https://arxiv.org/abs/1701.04475). Journal of Combinatorial Theory, Series A 174 (2020), 105190.

[2] Amichai Lampert and Guy Moshkovitz. [Slice rank and partition rank of the determinant](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITCS.2026.90). ITCS 2026, article 90.

[3] Qiyuan Chen and Yuhao Zhao. [Lower bounds on the strength of the determinant](https://arxiv.org/abs/2607.21015). Preprint, July 2026.

[4] Neil Krishnan and Guy Moshkovitz. *Optimal partition rank bounds for the determinant and other multilinear polynomials.* October 2026, submission 631 in the [STOC 2027 catalog](https://yuvalfilmus.github.io/stoc-2027-catalog/). The comparison uses the public abstract and [indexed theorem descriptions](https://prove2.me/missions/Optimal_partition_rank_bounds_for_the_determinant_and_other_multilinear_polynomials). We could not inspect the complete submission. We make no priority claim.

[5] Lluis Eriksson. [Permanent vs. determinant in modern tensor ranks](https://airr.science/papers/ARR-2026-3BEVVH0J1V9PH884/). AIRR manuscript, 5 December 2026.

[6] Yilin Liu. [The tensor rank of the permanent](https://hexagonmath.org/2611.01113v1). Hexagon manuscript, 26 November 2026.

[7] Cornelius Brand, Petteri Kaski and Jiaheng Wang. [Partition rank and algebraic circuit lower bounds](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ESA.2026.63). ESA 2026, article 63.
