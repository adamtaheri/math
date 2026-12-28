# A square contradiction at the third translate for first length two

Suppose that the normalized pair of finite polynomials satisfies
$$
 C=(U+aX^t)B,\qquad U=[2]_r\prod_{i=2}^h [L_i]_{d_i},
 \qquad h\ge2.
$$
Assume the separated-stride hypotheses in the near orientation,
with nonnegative integral exponents, $b_0=1$, and
$d_{i+1}>L_i d_i$ for all $i<h$ (write $L_1=2$, $d_1=r$).
All strides are positive, all lengths at least two. Let $m=\deg U$
and assume the light label is distinct from the unit labels.
The case $t<r$ is treated separately in §5. The second stride is $D>2r$, the last
stride is $v\ge D$ of length $Q$, the span below it is $p<v$,
and $g=v-p>r$. Thus
$$
 N=Qv=m+g,\qquad m=2t+\delta,\qquad r<t,\qquad \delta>0 .
$$
Write $P=U/[Q]_v$, $V=PB$, $G=(P/[2]_r)B$
and $\rho_i=\sum_{j=0}^i(-a)^j$. We use $0<a<1/2$ irrational,
$0\le B\le1$ coefficientwise and binary $C$.
Recall
$$
       V=\frac{1-X^v}{1-X^N}(C-aX^t B),\qquad
       V_i=G_i+G_{i-r}.                                        \tag{1}
$$
In particular a positive $V_i$ at an index $i$ cannot coexist
with an integral positive $V_{i+v}$, since they occur together
at the latter total.

## 1. The first two steps

We give an argument valid also for the variant $0<t<r$ in §5.
In this section use the *second* stride $D$ (of length $M$) as the
top digit in (1). Denote the corresponding blocks by $V',G'$.
For all $x<D$, $V'_{t+x}+a b_x$ is binary, since all other
$D$-digits sample binary entries. Also $V'_{n}=G'_n+G'_{n-r}$.
The first block gives $G'_t=1-a$, since $G'_{t-r}$ is binary.
As $V'_r=1$ via zero, $G'_r=b_r=0$, forcing
$V'_{t+r}=1$ and $G'_{t+r}=a$. Thus
$$
                G'_{t+2r}=1-a-a b_{2r}>0.
$$
Suppose $b=b_{2r}>0$. Since $G'_r=0$, $V'_{2r}=G'_{2r}=b$
(the remaining strides exceed $2r$), so $b\ge1-a>1/2$.

Put $y=3r+D-MD<r$. We have $b_y\le1-b$ by capacity at $3r$.
Consequently $V'_{t+y}$ is zero or at least $1-a(1-b)$.
The second choice is impossible beside $G'_{t+2r}=1-a-a b$
at $t+3r$ since $2-2a>1$.
Therefore subtracting the occupied totals at each $t+jr$
and $t+jr+D$ for $j=2,3$ yields
$$
 a(b-b_{2r+D})\le V'_{t+2r+D}\le V'_{t+3r+D}\le a b_{3r}.
$$
For the middle inequality, $V'_{t+r}=1$ forces $V'_{t+r+D}=0$,
so the entire middle-left block is $G'_{t+2r+D}$.
But $b+b_{2r+D}+b_{3r}\le1$ by capacity at $3r+D$, impossible.
Thus $b_{2r}=0$ and $G'_{t+2r}=1-a$. This last entry is raw
because every remaining positive stride exceeds $2r$, so any
such digit samples a binary entry. The same holds for $t,t+r$.
We have proved
$$
 b_t=1-a,\quad b_{t+r}=a,\quad b_{2r}=0,\quad b_{t+2r}=1-a.
$$

## 2. Exact weight two steps after the second translate

We give the argument for $r<t$. Apply (1) at each of
$x=t,t+r,t+2r$. In all three cases $x<N$ and
$b_{x-v}=b_{x+v}=b_{x-(Q-1)v}=0$. For $x=t$ these are
the first-translate zeros, since $v$ is a unit larger than $r$.
For $x=t+r,t+2r$, the two weights $b_x,b_{x-r}$ already
supply one at $x$ via zero and $r$ and also at $x+v$ via
$v,v+r$. Thus
$$
             V_{t+x}=1-a b_x,\qquad V_{t+x+v}=a b_x.             \tag{2}
$$
Indeed the first block differs from $-a b_x$ by an integer,
so all positive top digits must vanish at $t+x$. The second
block differs from $a b_x$ by an integer. To check this,
the earlier block at $t+x+v-N$ is integral by (1) with the
two light samples zero and $x+v-N<N$.

For each intermediate stride $d$ strictly between $r$ and $v$,
the blocks $V_{t+x-d}$ and $V_{t+x+v+d}$ are integral.
The required light samples are
$$
 b_{x-d},\ b_{x-d-v},\ b_{x+v+d},\ b_{x+d},\ b_{x+d-(Q-1)v}.
$$
For $x=t$ all five vanish by the first-translate zeros, using the
units $d,d+v,(Q-1)v$. Otherwise the full pair $b_x,b_{x-r}$
forces these zeros, since it also fills $x+d,x+v+d$ via the
same pair of digits with the added strides. In particular
$x+d-(Q-1)v$ would contribute to $x+d$. No further light
samples occur since
$$
             x+d\le t+2r+p-r<2t+r+\delta/2<N .
$$
Whenever $b_{t+x}$ or $b_{t+x-r}$ is positive, every contribution
of $V_{t+x+v}$ has maximal $d$-digit. Otherwise simultaneous
increase by $d$ places a positive lower block beside the
positive integral upper block. Since $V_{t+x+v}>0$,
simultaneous decrease then forces every contribution to
$V_{t+x}$ to have zero $d$-digit. Thus $G_{t+x}=b_{t+x}$.

Begin at $x=t$, where $b_{2t}>0$ by the quadratic obstruction
(FirstHalf.lean, theorem One.second_positive). Also
$V_{2t+v}=a(1-a)>a^2=V_{2t+r+v}$. Hence $G_{2t+v-r}>0$.
But $V_{2t-r}$ is integral by the first-translate zeros
$b_{t-r}=b_{t-r-v}=0$, so capacity forces $V_{2t-r}=0$.
We obtain $b_{2t}=\rho_2=1-a+a^2$.
At $x=t+r$ the positive weight $b_{2t}$ now supplies the needed
term, giving $b_{2t+r}=1-a^2-\rho_2=a-2a^2>0$.
Finally at $x=t+2r$ this last weight supplies the term.
Writing $c=a(1-a)$ and $d_0=a-2a^2$, we have
$$
       \beta:=b_{2t+2r}=1-c-d_0=1-2a+3a^2>1/2.                  \tag{3}
$$

## 3. Two wrap indices

We have
$$
                     b_{2t+jr-N}=0\qquad (j=2,3).              \tag{4}
$$
First, if $z+N\le2t+3r$ and $b_{z+N-2r}>0$ then $b_z\ne1$.
Indeed otherwise $z\ge0$, so $m+r\le N\le 2t+3r$.
Every lower stride $d$ with successor $d'$ satisfies $d<t$,
since either $d=r$ or $m\ge r+d+d'>r+3d$.
Apply the single-step argument of Propagation (Strip.propagate in Cross.lean)
successively to adjacent factors. This is valid in the current
orientation, since for a pair of strides $d<d'$ with first length $M$
the argument only needs $d<t$ and a new offset below $Md$.
The increments telescope to $g-r$. Every new offset is at most
$w=z+N-m-r<2r$, so $b_w=1$.
But $m+w=z+N-r$ already receives a positive entry
via $r$, which is impossible.

Take $z=t+3r-N<r$. As $b_{t+r}=a>0$, the argument gives
$b_z\ne1$, hence $b_z=0$ since $z<t$. Thus $b_{2t+3r-N}$
is binary, since at that total the light term vanishes and all
positive units sample below $t$. Also $2t+2r-N<r<t$.
Applying the same argument at both offsets now gives (4),
using the positive weights $b_{2t}=\rho_2$ and $b_{2t+r}=d_0$.

It follows also that
$$
                     b_{2t+3r-(Q-1)v}=0.                       \tag{5}
$$
Indeed write $y=2t+3r-(Q-1)v<N$ using $2r<v$ and $2t+r<N$.
By (1), $V_y+a b_{y-t}$ is integral, since
$b_{y-t-v}=b_{t+3r-N}=0$ and the earlier block at $y-N$ vanishes.
Thus $V_y$ is either zero or at least $1-a>1/2$. It occurs at
$2t+3r$ beside $\beta>1/2$ via $r$, so is zero.

## 4. Three upper blocks

Write $H_j=V_{3t+jr+v}$. We claim
$$
          H_1\le a d_0,\qquad H_2\ge a(\beta-c),\qquad
          H_3\le a(1-\beta).                                  \tag{6}
$$

At $3t$ and $3t+r$ we have $V_{3t}=\rho_3$ and
$V_{3t+r}=1-a d_0$ by (1), using
$b_{2t-v}=b_{2t+r-v}=0$ by (2) and $2t+r<N$.
Thus $H_1\le a d_0$ by capacity. We also have
$$
 V_{3t+v}\ge a(\rho_2-b_{2t+v})\ge a(2\rho_2-1)>a d_0 .
$$
Indeed subtract the occupied totals at $3t$ and $3t+v$,
and use capacity at $2t+v$.
Consequently $G_{3t+v-r}>0$ as $V_{3t+v}>V_{3t+v+r}$.
Since $V_{3t-r}$ is integral by (1) and
$b_{2t-r}=b_{2t-r-v}=0$, this forces $V_{3t-r}=0$.
It follows that $G_{3t}=V_{3t}=\rho_3>1/2$.

At $3t+2r$, (1) gives $V_{3t+2r}=1-a\beta$,
using (4) and $b_{2t+2r-v}=0$ by §2.
In the latter equality use $V_{2t+2r}=1-c$ from (2),
which already fills the total with its light contribution.
Subtracting the occupied totals as for $V_{3t+v}$ gives
$$
                H_2\ge a(\beta-b_{2t+2r+v})\ge a(\beta-c),
$$
using $b_{2t+2r+v}\le c$ by (2) and $\beta>c$.

Finally $G_{3t+r}\le1-G_{3t}<1/2$, since at $3t+r$ it shares
the lower block with $G_{3t}=\rho_3>1/2$ via $r$.
Therefore $G_{3t+2r}>0$ from $V_{3t+2r}=1-a\beta>1/2$.
This proves $V_{3t+3r}>0$.
The block $V_{3t+3r-(Q-1)v}$ is integral by (4), (5)
and the strip formula since $2t+3r-(Q-1)v<N$.
It must vanish since it shares the total with $V_{3t+3r}>0$.
Subtracting the occupied totals at $3t+3r$ and $3t+3r+v$ gives
$$
        H_3\le a b_{2t+3r}\le a(1-\beta)
$$
by the capacity at $2t+3r$ beside $\beta$ via $r$.

As $V=(1+X^r)G$, every contribution to $H_2$ occurs in
$H_1$ or $H_3$. Substitution of (6) in $H_2\le H_1+H_3$
therefore gives
$$
       0\ge 2\beta-1-c-d_0=(1-3a)^2,
$$
contradicting irrationality.

## 5. If the extra label precedes the first positive unit

Suppose $0<t<r$. Take the second stride as the selected stride
$v=D$, with length $Q$. Any additional stride exceeds $4r$.
Consequently $G_i=b_i$ for $i\le2t+2r$, and no bound on the
total span $m$ is necessary. Section 1 still applies.
Here $V_{2t}=1-a(1-a)$, so the binary entry $b_{2t-r}$ vanishes
and $b_{2t}=\rho_2$. For $j=1,2$, the two terms at $t+jr$ in
the lower block fill their total, so $b_{t+jr-v}=0$.
At $2t+jr<2v$ it follows that
$V_{2t+jr}=1-a b_{t+jr}$, giving $b_{2t+r}=d_0$ and
$b_{2t+2r}=\beta$ as above.

Now $2t+2r-N<0$, and $2t+3r-N<0$ unless $Q=2$.
We show $b_x=0$ for $x=2t+3r-2v<t$. Otherwise $b_x=1$,
so $G_{t+x}=V_{t+x}=1-a$ and $V_{t+x+r}=1$ by the initial
argument in §1 shifted to $x$, since $x+r<v$. Also $b_{x+v}=0$
by saturation, so $V_{t+x+v}\ge a$ by subtracting totals,
with equality by capacity. Since $V_{t+x+r+v}=0$, this gives
$G_{t+y+r}=a$ where $y=x+v-2r=2t+r-v<t$. If $b_y=0$,
then $V_{t+y}$ and $G_{t+y-r}$ are binary, so $G_{t+y}$ is
binary. But $V_{t+y+r}=a+G_{t+y}$ lies between $1-a$ and one,
impossible. Thus $b_y=1$, contradicting the presence of $\beta$
at $2t+2r=y+v+r$. This proves (4), and (5) follows since
$t+3r-N<0$. The proof in §4 now applies without changes to
the estimates.

For the Lean implementation see the modules BinaryCycle,
BinaryMiddle, BinarySecond and BinarySquare for $r<t$,
and BinaryWeak, BinaryLow and BinaryShort for $t<r$.
The first steps in BinaryCycle use a separate direct argument
with simultaneous shifts in the two selected progressions.
