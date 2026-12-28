# The two windows at the far end

Suppose the sum is uniform on its support, and the first die has
exactly one label of less than maximum probability. Normalize each
die by its left endpoint weight, translate, and if necessary reverse
both dice. The maximum labels have indicator
$$
 U=\prod_{i=1}^h [L_i]_{r_i},\qquad
 [L]_r=\sum_{j=0}^{L-1}X^{jr},\qquad r_{i+1}>L_i r_i .
$$
See the [factorization proof](../Letac/Main.lean). We show that
**if $h\ge2$, then $L_1=2$**. The proof is verified in Lean from
the finite probability laws.

## The first cycle

Assume $L=L_1\ge3$. Write $r=r_1$, $v=r_h$, $Q=L_h$, $N=Qv$,
$m=\deg U$, and $s$ for the light position in the orientation where
$m\le2s$. Thus $C=(U+aX^s)B$ is binary with $b_0=1$, $0\le b_j\le1$,
and $0<a<1$. The bounds
$$
 v>Lr,\quad N>m+r,\quad m\ge (L-1)r+r_2,\quad s>(L-1)r
$$
follow by adding spans. In particular $s+r<N$.

Two preliminary facts are used here.

* $a<1/2$ by [FirstHalf](../Letac/FirstHalf.lean). The proof
  rules out an integral monic quadratic relation for $a$ by summing
  over differences. If $b_{2s}=0$, the binary convolution at $2s$
  gives just such a relation, since all earlier weights are affine
  in $a$ over the integers. Thus $b_{2s}>0$. A full block at
  $2s-r$ would erase the block at $2s+2r$ containing this weight.
  Its absence forces the lower block at $2s$ to be retained at
  $2s+r$, giving $a^2\le a(1-a)$. Equality is excluded by the
  rational weight obstruction.
* Write $x_j=s+jr$. By [FirstCycle](../Letac/FirstCycle.lean)
  and the first translated matrix,
  $b_{x_0}=b_{x_L}=1-a$, $b_{x_1}=a$,
  $b_{x_{L-1}}=b_{Lr}=b_r=0$. The key is excluding the marker
  $b_{Lr}=1$ by the no-return argument in [Return](../Letac/Return.lean).
  Even if $s\le Lr$ the weight $b_{Lr}$ is binary. In this case
  $0\le Lr-s<r$. A unit there would propagate by $r_2-Lr$
  to a unit at $r_2-s<Lr$, forbidden because the total at $r_2$
  is already full. Thus $b_{Lr-s}=0$ and the convolution at $Lr$
  has no light contribution. This proves the binary assertion.
  With the marker excluded, the initial window repeats because
  all later factors have stride greater than $Lr$.

## Two windows

Put $G=UB/([L]_r[Q]_v)$, $V=[L]_rG$,
$q_j=s+x_j$, $A_j=V_{q_j}$, $H_j=V_{q_j+v}$.
Then $A_j+H_j\le1$. Differencing the $Q$-term window gives
$$
 V_{s+x}-V_{s+x-N}=C_{s+x}-C_{s+x-v}-a b_x+a b_{x-v}.
$$
For $x<N+v$ with $b_{x-v}=0$, this implies
$$
                   V_{s+x}+a b_x+a b_{x-N}\in\{0,1\}.
$$
Indeed $V_{s+x-N}+a b_{x-N}$ is binary because the remaining
terms are integral below $s$. The new sum is integral, nonnegative
and at most $1+2a<2$.

If also $b_{x+v}=b_{x+v-N}=0$ and $V_{s+x}>0$, then
$V_{s+x}+V_{s+x+v}=1$. Apply the difference formula at $x,x+v$
and $x+v-N$. Modulo the integers the sum equals
$V_{s+x-N}+a b_{x-N}+V_{s+x+v-2N}$, which is integral since
$N\ge2v$. Now use positivity and the upper bound one.

For $x=x_0$ all three zeros follow from the first translated
matrix. For $x=x_1,x_L$ they follow from $V_x=1$, because
$b_x>0$, $x-s<v$ and $b_{x-s}=0$. For $j=L-1$ we only need
$b_{x_j-v}=0$, which holds since $V_{x_j}$ retains $b_s$
and $x_j-v<s$.

## The contradiction

Write $c=a(1-a)>a^2$. We obtain
$$
            A_0=1-c,\quad H_0=c,\quad A_1=1-a^2,\quad H_1\le a^2 .
$$
Also $A_{-1}$ is integral by the translated zeros at $s-r,s-r-v$.
If it were one then $H_{-1}=0$, so all $c$ in $H_0$ would
be newly inserted and retained at $H_1$. Thus $A_{-1}=0$ and
$G_{q_0}=1-c$.

This weight persists in $A_{L-1}$. Its correction $b_{x_{L-1}-N}$
is binary, and $1-a<1-c$. Consequently $A_{L-1}=1$ and $H_{L-1}=0$.
Now
$$
    A_L=1-c-a b_{x_L-N}>0,\qquad H_L=1-A_L\ge c .
$$
The departing weight is $1-c$, giving
$G_{q_L}\ge1-2c-a=(1-a)(1-2a)>0$ and $G_{q_L+v}\ge c$.

Put $y=x_{L+k}$, choosing $k=1$ if $b_{x_{L+1}-N}=0$ and $k=2$
otherwise. Both candidate indices $y-N$ are below $s$.
In the latter case $b_{y-r-N}=1$. Saturation at differences
$r$ and $r-v$ gives $b_{y-N}=b_{y-N-v}=0$. In the former case
the second zero follows from $y-N-v<0$.

Both new entries persist for $k$ shifts as $L\ge3$, so
$A_{L+k}>0$ and $H_{L+k}\ge c$. Also $V_y\ge1-a$ and $b_y\le a$
since the block at $y$ retains $b_{x_L}=1-a$.
Now $V_{y-v}\le a$, while $y-v<s+v$ implies that this block,
if positive, is at least $1-a$. Thus $V_{y-v}=b_{y-v}=0$.
Since $y<2N$, the difference formula at $y-N$ together with
the two zeros shows that $V_{s+y-N}$ is integral.
Apply the formula at $y$. We get $A_{L+k}+a b_y=1$, so
$A_{L+k}\ge1-a^2$, a contradiction.

[Window argument](../Letac/FirstReturn.lean) ·
[Spacing](../Letac/FirstRoom.lean) ·
[Probability theorem](../Letac/FirstExclude.lean)
