# Uniform sums when at most one label is lighter

**Theorem.** Let $X,Y$ be independent integer-valued random variables with finite supports. Suppose $X+Y$ is uniform on its support. If at most one point of the support of $X$ has probability strictly below the maximum probability of $X$, then **both variables are uniform on their respective supports**.

The supports may have gaps. The hypothesis counts labels, so several labels sharing a lower probability count separately. There is no restriction on the number of probability values for $Y$.

The Lean statement is `Letac.FinitePMF.Independent.uniform_of_at_most_one` in [OneLight.lean](Letac/OneLight.lean). The same file proves the polynomial form, `Letac.one_light_obstruction`. For any nonempty finite $E\subseteq\mathbb N$, $t\in\mathbb N\setminus E$, $0<a<1$ and nonzero real polynomial $B$ with nonnegative coefficients, some coefficient of
$$
  \left(\sum_{u\in E} z^u + a z^t\right)B(z)
$$
lies outside $\lbrace 0,1\rbrace$.

## Proof guide

### Normalize at the endpoints

Translate each support to start at zero and divide its probabilities by its mass at zero. The least sum has one representation, so every attainable sum now has weight one. Pairing a label with zero shows that its weight is at most one. The largest sum also has one representation, forcing both right endpoint weights to be one.

If a weight lies strictly between zero and one, take the first such offset across both laws. Every interior contribution at that sum is an integer. Consequently the two weights at this offset must both be fractional and add to one. In particular, fairness of either law implies fairness of the other. See [Endpoints](Letac/Endpoints.lean) and [First](Letac/First.lean).

Assume for contradiction that exactly one label is lighter, with normalized weight $a$ in $(0,1)$. Write $U=\sum_{u\in E}z^u$ for the maximum labels of the first law, $m=\deg U$, and $B=\sum b_i z^i$ for its partner. With the lighter label at $s$, we have
$$
 C_n=\sum_{u\in E} b_{n-u}+a b_{n-s}\in\lbrace 0,1\rbrace.
$$
Missing coefficients are zero. Since $b_0=1$, every nonzero difference of elements of $E$ has partner weight zero.

### Factor the maximum labels

[Symmetry](Letac/AP/Sym.lean) gives $E=m-E$, so we can reverse both lists to take $2s\ge m$ without changing $U$. The key structural result, [`Flat.factor_maxima`](Letac/Main.lean), gives
$$
 U=\prod_{i=1}^h [L_i]_{r_i},\qquad [L]_r=\sum_{j=0}^{L-1}z^{jr},
 \qquad h\ge2,\quad L_i\ge2,\quad r_{i+1}>L_i r_i
$$
with positive integer strides. The [single progression exclusion](Letac/AP/Finish.lean) gives the lower bound on $h$.

Here is the mechanism behind the iteration. After some factors have been removed, write $U=P\sum_{j=0}^n z^{u_j}$ with $0=u_0<\cdots<u_n$ symmetric, and put $V=PB$. The light term still uses $B$. At sums $s+u_j$, form the matrix $V_{s+u_j-u_i}$ with row $j$ and column $i$. The recurrence makes all $b_i$ below $s$ binary, so the diagonal is $1-a$ and the integer entries above it vanish. In row $j>0$ the light term is zero since $b_{u_j}=0$. Thus each row after the first has total $a$ below the diagonal. Reflection gives the same total in each column except the last, forcing all the mass onto the first subdiagonal.

The [matrix argument](Letac/StageMatrix.lean) shows that every gap is at least $u_1$. A second comparison at the first missing step after each run of gap $u_1$ forces [equal run lengths](Letac/StageRuns.lean). Thus a common progression factors out, and [the same argument applies to the run starts](Letac/Compress.lean). Maximality of the runs gives strict separation.

### The first progression has length two

The [two-window argument](notes/FirstReturn.md) supplies the details of this step.

Write $r=r_1$, $L=L_1$ and $c=a(1-a)$. Select the last progression $[Q]_v$, and put $V=(U/[Q]_v)B=[L]_r G$. Then
$$
 C_n=\sum_{j=0}^{Q-1} V_{n-jv}+a b_{n-s},\qquad V_n+V_{n+v}\le1 .
$$
When $V_n>0$, both totals at $n,n+v$ are one. Subtraction gives
$$
 V_{n+v}=V_{n+v-Qv}+a(b_{n-s}-b_{n+v-s}).                 \tag{1}
$$
The term at $n+v-Qv$ matters even when there are only two progressions.

Suppose $L\ge3$. [FirstHalf](Letac/FirstHalf.lean) gives $a<1/2$, hence $c>a^2$. The [first cycle](Letac/FirstCycle.lean) and [window comparison](Letac/FirstReturn.lean) give, at $q=2s+Lr$,
$$
 G_q>0,\qquad G_{q+v}\ge c.
$$
Both entries persist in the sums defining $V$ for the next two shifts by $r$. At one of $n=q+r,q+2r$ the earlier block $V_{n-Qv}$ is integral and $b_{n-s-v}=0$. Subtracting the totals at $n$ and $n-v$ makes $V_n+a b_{n-s}$ an integer. It is positive and less than two, so $V_n=1-a b_{n-s}$. The first cycle gives $b_{s+Lr}=1-a$, which shares a block with $b_{n-s}$ and forces $b_{n-s}\le a$. This contradicts $V_n+V_{n+v}\le1$ since $1-a^2+c>1$. Thus [`Flat.first_two`](Letac/FirstExclude.lean) forces $L=2$.

### Reverse and compare three adjacent sums

The coefficient calculations are given for the [longer offset](notes/BinarySquare.md) and [shorter offset](notes/BinaryShort.md) separately.

The midpoint is impossible since $b_{2s}>0$ by [`One.second_positive`](Letac/FirstHalf.lean), while $b_m=0$. Reverse both laws and write $t=m-s<m/2$, reusing $B$ for the reversed partner. [BinaryNear](Letac/BinaryNear.lean) also supplies $a<1/2$ and $3a\ne1$ here. Equality $t=r$ is impossible since $r$ is a maximum label.

Use the last progression in (1) if $r<t$, and the second if $t<r$, now with $t$ replacing $s$. In both cases $V=(1+z^r)G$ with $G$ nonnegative. The [second translate](Letac/BinarySecond.lean) and its [first-gap version](Letac/BinaryShort.lean) give
$$
 b_{2t}=1-c,\qquad b_{2t+r}=d=a-2a^2,\qquad
 b_{2t+2r}=\beta=1-2a+3a^2 .
$$
At the next translate put $H_j=V_{3t+jr+v}$. The arguments for [the last stride](Letac/BinarySquare.lean) and [the second stride](Letac/BinaryShort.lean) give the same three bounds.
$$
 H_1\le ad,\qquad H_2\ge a(\beta-c),\qquad H_3\le a(1-\beta).
$$
For instance $V_{2t+2r}\ge d+\beta=1-c$ leaves at most $c$ for $b_{2t+2r+v}$. Applying (1) at the positive block $V_{3t+2r}$ gives the middle bound.

Each of the two terms of $H_2$ occurs in a neighbor by $V_i=G_i+G_{i-r}$. Thus $H_2\le H_1+H_3$, which gives
$$
 (1-3a)^2=2\beta-1-c-d\le0 .
$$
This contradicts $3a\ne1$. [BinaryExclude](Letac/BinaryExclude.lean) assembles both orders of $t$ and $r$.

## Consequence for isolated parts

Any counterexample to the unrestricted problem would need at least two lighter labels **on each side**. More generally, [`Flat.two_lighter_in_part`](Letac/OneLight.lean) gives the same requirement in any nonempty part of one support whose sums with the other support are disjoint from all sums made by the remaining labels.
