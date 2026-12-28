# The first gap in the binary case

Assume the light weight lies strictly inside the first gap. The normalized
equation is
$$
 C=(U+aX^t)B,\qquad
 U=(1+X^r)[Q]_v R,\qquad [Q]_v=1+X^v+\cdots+X^{(Q-1)v},
$$
where $0<t<r$, $Q\ge2$, $2r<v$, $0<a<1/2$ and $3a\ne1$. The coefficients
of $C$ are binary, $B$ is nonnegative with $b_0=1$ and all sequences vanish
at negative indices. Take $v$ to be the **second** stride. The remaining
unit factors form $R$, with constant coefficient one and all positive
exponents greater than $4r$, by strict separation. In particular, with
$G=RB$ and $V=(1+X^r)G$ we have $G_i=b_i$ through $4r$. This includes
the case $R=1$. The strict half bound is supplied independently by
`One.chain_half`, applied in the farther orientation.

## Windows

Write $N=Qv$. We repeatedly use
$$
 C_n=\sum_{j=0}^{Q-1}V_{n-jv}+a b_{n-t},\qquad
 V_n=G_n+G_{n-r},\qquad
 V_n+V_{n+v}\le1,\qquad V_n+V_{n+v-N}\le1 .
$$
Whenever $V_n>0$, both $C_n$ and $C_{n+v}$ equal one. Subtraction gives
$$
 V_{n+v}=V_{n+v-N}+a(b_{n-t}-b_{n+v-t}).                         \tag{1}
$$
Below $t$ the $b_i$ are binary. For $x<v$, every preceding block in
$C_{t+x}$ is binary, so $V_{t+x}+a b_x$ is also binary.

Two related facts handle the third translate. For $n<3v$ with
$b_{n-v-t}=b_{n-2v-t}=0$, the blocks at $n-2v$ and then $n-v$ are
binary, by reading their totals in that order. Thus if $V_n>0$ or
$b_{n-t}>0$,
$$
 V_n=1-a b_{n-t}.                                                  \tag{2}
$$
Also, for $n<2v+t$ with $V_n>1/2$ we have $b_{n-v}=0$. Indeed if
$V_{n-v}>0$ then $V_{n-v}=1-a b_{n-v-t}>1/2$ by the observation for
$x<v$. When $n-v<t$, even $V_n>0$ suffices.

## The first two steps

Saturation at $r$ gives $V_r=1$ and $b_r=0$. The totals at $t,t+r$
give $b_t=1-a$, $b_{t+r}=a$, $V_{t+r}=1$. Hence
$$
 G_{t+2r}=1-a-a b_{2r}>0.
$$
Suppose $b_{2r}>0$. Then $V_{2r}=b_{2r}>1/2$ by $2r<v$. Since
$V_{t+r+v}=0$, all of $V_{t+2r+v}$ is in $G_{t+2r+v}$ and lifts by
$r$. Consequently
$$
 a(b_{2r}-b_{2r+v})\le V_{t+2r+v}\le V_{t+3r+v}\le a b_{3r}.
$$
For the last inequality put $y=3r+v-N<r$. The end blocks at $3r$
give $b_y+b_{2r}\le1$. If $V_{t+y}>0$, then $V_{t+y}=1-a b_y$ and
$$
 V_{t+y}+V_{t+3r}\ge1-a b_y+1-a-a b_{2r}\ge 2-2a>1 ,
$$
impossible. Now (1) applies at $t+3r$ since $G_{t+2r}>0$.
But $b_{2r}+b_{3r}+b_{2r+v}\le V_{3r}+V_{3r+v}\le1$, contradicting
$b_{2r}>1/2$. This proves
$$
 b_{2r}=0,\qquad b_{t+2r}=1-a.
$$

## The second translate and one possible wrap

At $2t$ the light contribution is $c=a(1-a)>0$. The other first-digit
term $b_{2t-r}$ is binary and hence zero. At $2t+r$ the preceding
light input $b_{t+r-v}$ vanishes. At $2t+2r$ the corresponding
$b_{t+2r-v}$ vanishes by $t+2r-v<t$ and $b_{t+2r}>0$.
Reading (2) successively yields
$$
 b_{2t}=1-c,\qquad b_{2t+r}=d=a-2a^2>0,\qquad
 b_{2t+2r}=\beta=1-c-d=1-2a+3a^2>1/2 .
$$

The only double backward shift left for (2) is
$x=2t+3r-2v<t$. Suppose $b_x=1$ and set $y=x+v-2r=2t+r-v<t$.
The positive contributions from $x$ force $b_{x+r}=b_{x+v}=0$.
Then $V_{t+x}=G_{t+x}=1-a$ since $G_{t+x-r}$ is binary.
Thus $V_{t+x+r}=1$, and (1) and capacity give $V_{t+x+v}=a$.
As $V_{t+x+r+v}=0$, this means $G_{t+y+r}=a$.
Consequently $G_{t+y}=1-a-a b_{y+r}>0$. If $b_y=0$ then
$V_{t+y}=1$ and the binary $G_{t+y-r}$ would force $G_{t+y}=1$,
a contradiction. Thus $b_y=1$, which overfills $2t+2r=y+r+v$ beside
$\beta$. We have proved $b_x=0$. This also works for $Q=2$.

## The common square argument

Set $H_j=V_{3t+jr+v}$. We establish
$$
 H_1\le ad,\qquad H_2\ge a(\beta-c),\qquad H_3\le a(1-\beta).       \tag{3}
$$
The inputs $b_{2t+jr-v}$ needed in (2) vanish for $j=0,1,2,3$.
The first is at a negative index. For $j=1$ the index is below $t$
and $V_{2t+r}>0$. For $j=2,3$ we have $V_{2t+jr}\ge\beta>1/2$ and
$2t+jr<2v+t$. The double shifts vanish by negativity for $j\le2$
and by the preceding argument for $j=3$. Also $3t+3r<3v$.

For $j=0,1,2$ the positive light term gives
$V_{3t+jr}=1-a b_{2t+jr}>1/2$. Capacity gives the first bound of (3).
The second follows from (1) since $V_{2t+2r}=1-c$, so
$b_{2t+2r+v}\le c$. By (1) again,
$$
 H_0\ge a(2b_{2t}-1)> ad\ge H_1.
$$
Here $2b_{2t}-1-d=1-3a+4a^2>0$. The positive excess requires
$G_{3t-r+v}>0$. Since $3t-r<v$ and $b_{2t-r}=0$, the binary
$V_{3t-r}$ is zero. Therefore $G_{3t}=V_{3t}>1/2$, forcing
$G_{3t+r}<1/2$ and then $G_{3t+2r}>0$. Thus $V_{3t+3r}>0$
and (2) applies, giving $H_3\le a b_{2t+3r}\le a(1-\beta)$.

Every contribution to $H_2$ enters either $H_1$ or $H_3$.
Substituting (3) into $H_2\le H_1+H_3$ yields
$0\ge 2\beta-1-c-d=(1-3a)^2$, which is impossible.

## Lean coverage and comparison

* `BinaryWeak.lean` supplies the local window structure and inequalities.
  `BinaryLow.lean` proves the first two steps and the wrap.
  `BinaryShort.lean` proves (2), the exact second values and (3).
* `BinaryExclude.lean` uses the second progression for this branch,
  so $G=B$ through $4r$ by `BinaryEnd.spread_base`. The other branch
  uses the last progression and `Strip.binary_square_all` in
  `BinarySquare.lean`. Both arguments use the same final inequality (3).
  The short proof handles early overlapping windows by (2), so it needs
  neither the assumption $r<t$ in `One` nor a bound $4r<v$.
