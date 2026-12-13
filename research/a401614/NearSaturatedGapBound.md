# A cost bound for near-saturated gaps in A401614

AI-assisted research for @evch40. **Status:** Independently reviewed paper proof of a partial result. Not Lean-formalized, and not a proof of the A401614 conjecture.

## Statement

Two roofs see each other when the intermediate roofs lie on or below their connecting segment. A skyline is valid when each nonnegative integer height equals the corresponding visibility degree. Take consecutive global maxima of height $H$ at positions $0$ and $m+1$, with $m\ge1$ ordinary roofs of heights $h_i<H$ between them. Write $S=\sum_{i=1}^m h_i$, and let $q=2m-d_L-d_R$, where $d_L,d_R$ count the ordinary roofs seen by the left and right maxima. Call a roof clean if it is seen by both maxima. At most $q$ ordinary roofs are not clean. Each ordinary roof has no contacts beyond either maximum, since that maximum strictly blocks such a sightline.

**Theorem.** If $R=\lfloor m^{2/3}\rfloor$ and $H\le m+R$, then
$
S\ge\frac{m^{4/3}}{24576(q+1)^2}.
$

### Clean monotone runs

A consecutive clean monotone run of length $D\ge1$ implies $S\ge(D-2)_+^2/7$, where $x_+=\max(x,0)$. Reflect to make the run nonincreasing. Set aside the first equal-height block of length $b\ge1$. List the repeated plateaus remaining, with levels $c_1>c_2>\cdots$ and lengths $b_1,b_2,\ldots$. Between consecutive repeated plateaus $j,j+1$, write $d$ for the number of singleton levels and $\Delta=c_j-c_{j+1}\ge d+1$.

Let $x<y$ be the first and last positions on plateau $j$. Its last roof sees every member of the next plateau at distance $\ell\ge\Delta$: the $u$-th intervening singleton is at most $c_j-u$, below or on the ray of slope $-\Delta/\ell$. The earlier roofs of the next plateau are also below this ray. This yields $C_j=\max(0,d+b_{j+1}-\Delta+1)$ lower targets seen by $y$ but not $x$. The endpoint $y$ inherits each earlier contact of $x$: earlier targets of height at least $c_j$ have their chord raised by moving its lower endpoint right, and any lower target outside the run is blocked for $x$ by the removed plateau. A same-height right contact of $x$ is also seen by $y$, and neither loses its own plateau contacts or either maximum. Equal degrees therefore force at least $C_j$ higher ordinary targets seen by $x$ but not $y$, all beyond the run.

No target can compensate twice. A ray from the end of an earlier higher plateau to a target seen by a later lower plateau clears the intervening nonincreasing run and dominates the later ray thereafter. It would contradict the earlier plateau's loss of that target. Nor can two distinct compensating targets have equal height: the nearer blocks the farther from every plateau whose height is below theirs. The $K=\sum_j C_j$ selected targets cost at least $K^2/2$.

For a height cutoff $U\ge0$, the remaining roofs of height at most $U$ form a suffix. If it has repeated plateaus, preceding singletons number at most $U-c_{\rm first}$, the first plateau has length at most $c_{\rm first}+1$ by clique degree, and following transitions satisfy $d+b_{j+1}\le c_j-c_{j+1}-1+C_j$. Trailing singletons number at most $c_{\rm last}$. This bounds the suffix length by $2U+1+K$, also valid if there are no repeated plateaus. Hence the $r$-th smallest remaining height is at least $\max(0,(r-1-K)/2)$. Set $A=(D-b-1-K)_+$; summation gives remaining-run cost at least $A^2/4$. By the first plateau's clique cost and weighted Cauchy–Schwarz,
$
S\ge (b-1)^2 + A^2/4 + K^2/2 \ge \frac{(b-1+A+K)^2}{7}\ge (D-2)_+^2/7.
$

### Two clean windows

Every ordinary roof has positive height, so $S\ge m$. The theorem follows immediately if $m^{1/3}\le64$, or if $q>m/(128R)$: in the latter case, $m^{1/3}/(q+1)^2\le m^{1/3}/(1+m^{1/3}/128)^2\le32$. Otherwise let $w=m^{1/3}>64$, so $w^2/2\le R\le m/64$, $q\le w/64$, and $q+1\le w/32$. Set $L=\lfloor R/(8(q+1))\rfloor$. Then $L\ge2$ and $L\ge R/(16(q+1))$. Since $192q(q+1)\le3w^2/32\le R$, we have $q\le L/12$.

In $[2R,4R]$ at least $R$ indices are clean and partition into at most $q+1$ runs. Since $8L(q+1)\le R$, there is a clean window $[a,a+8L-1]$, and there is another in the same index range in the reflected orientation. They are disjoint and separated by more than one roof. Within either window in its orientation rises are at most one: a rise of at least two at $i\le4R$ and visibility of $i$ from the far maximum would require $H\ge h_{i+1}+2(m-i)>m+R$.

A break at $i\in[a+1,a+4L]$ means a unit rise from $P=i$ to $Q=i+1$ followed by a flat or falling step. Every earlier contact of $P$ is inherited by $Q$: the secant arriving at $P$ clears $i-1$, so its slope is at most $h_i-h_{i-1}\le1$. Both maxima are shared. If $P$ sees a later ordinary roof $z>i+1$, its sightline clears $Q$, requiring $h_z\ge h_i+z-i$. The break and unit rise bound exclude such $z$ through the end of the window. In particular $z-i>L$.

Whenever $z-u$ is seen from the far maximum and $u$ is a nonnegative integer, the sightline gives
$
h_{z-u}\ge h_z-u\frac{H-h_z}{m+1-z}.
$
This only requires visibility of $z-u$, not visibility of $z$ from the maximum. If $z\le m/2$, the slope factor is at most $3$, and $h_z>L$. In $0\le u\le L/6$, at least $L/12$ such predecessors lie in the gap and are seen from the maximum, each with height at least $L/2$, giving $S\ge L^2/24$. If $z>m/2$, then $h_z\ge z-4R\ge m/4$ and the slope factor is at most $1+5R\le6R$. For $0\le u\le m/(48R)$, at least $m/(48R)-q\ge5m/(384R)$ in-gap predecessors are seen, each of height at least $m/8$. Then $S\ge5m^2/(3072R)\ge R^2/640\ge L^2/10$, using $R^3\le m^2$. Both predecessor counts use $\lfloor x\rfloor+1\ge x$ and at most $q$ missed contacts.

Suppose now $S<L^2/24$. At a break, $P$ sees no later ordinary roof except $Q$. Since $Q$ inherits all earlier contacts and shares the maxima, its degree $h_i+1$ leaves room for only one ordinary contact after $Q$, its immediate successor. Every roof beyond the successor is strictly lower than $Q$: the first roof at least as high as $Q$ would otherwise be visible, as all intervening roofs are at most as high. A break in each orientation would therefore force each break's $Q$ to be strictly higher than the other, impossible.

In the orientation without breaks, $[a+1,a+4L]$ is nonincreasing and then strictly increasing. At least one clean monotone piece has length at least $2L$, costing at least $(2L-2)^2/7\ge L^2/7$, a contradiction. Thus $S\ge L^2/24\ge m^{4/3}/(24576(q+1)^2)$.
