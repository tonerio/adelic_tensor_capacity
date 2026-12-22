# Order-three bounds and the adjustable spectral fee

The equation labels in Sections 1–3 refer to the December 14 preprint *Beal’s conjecture and primes of order three*. This note **takes the local comparisons as inputs**. In particular it does not prove a comparison of adelic measurements. The Lean theorem `orderThreeBound` proves the final scalar implication, with its premises displayed in `comparisons`. The logarithmic endpoint checks and the interpretation of these premises are given here, outside that theorem.

## 1. The nonmaximal term

In the notation of the archimedean lemma, take $N(u)=1-3u^2$, $D(u)=N(u)+2u^3$. On $0\le u\le 1/2$, both are positive. If $4r^2+r=1$ and $r\ge0$, then $D(r)=2(1-r)N(r)$ and
$$
 N(r)D(u)^2-D(r)^2N(u)=N(r)\big((D(u)-D(r))^2+
                      2D(r)(u-r)^2(2u+r)\big).
$$
Thus the exact maximum is attained only at $r=(\sqrt{17}-1)/8$. The change of variable in the paper, $u=h/(1+h^2)$, covers the open interval as the normalized nonmaximal magnitude runs from zero to one. There is no assertion about equality on integer inputs. Further,
$$
 256(1983D(r)^2-1600N(r))=145475-372639r>0
$$
since $r<0.39039$. Accordingly $\exp(12R_X^*)\le64N(r)/D(r)^2<79.32$ and $R_X^*<0.36446$. This replaces the bound 80 of lem:arch. Lean proves the cross-multiplied inequality and equality case in `sharpArch`, and the ratio bound by the exact rational $1983/25$ in `root_product`. The logarithmic estimate for $R_X^*$ is an external interval calculation.

**Numerical values, not Lean statements.** Python rational-interval arithmetic encloses the maximum in $[79.319596726625,79.319596726626]$ and $C_*$ in $[4.5263450192165,4.5263450192166]$. The proofs use the exact expressions, not these enclosures. The decimal constants in the Lean comparison hypotheses denote exact rationals; verifying that the analytic inputs meet those hypotheses is a separate step.

## 2. The product of all three terms

Write $P(T)=\prod_{p\ge5,\ v_p(T)=3}p$, $\sigma(T)=3\log P(T)$. For a primitive sum of three 3-full rational integers order the terms by increasing magnitude, writing the normalized magnitudes as $a,1-a,1$, with $0<a\le1/2$. Let $H$ be the logarithm of the largest magnitude, $L=\log2$, and $\Sigma$ the sum of the three masses. Set
$$
 \Delta=7187/300000,\quad b=517/15000,\quad
 \alpha=1933/4680,\quad \gamma=4362877/5850000,\quad
 (x,y,z)=b(\sigma_1,\sigma_2,\sigma_3),\quad s=x+y+z.
$$
Here $b=1/24-0.00720$; $z$ is a scaled mass, not the paper's coefficient. Put $V=0.67496,\ W=0.6785$. These include the fee $0.31050$. The claim conditional on Dsum and Xrat is
$$
 H<41L+\Sigma/\gamma,
 \qquad M<2^{41}P(T_1T_2T_3)^{17550000/4362877}.
$$
The equality of the total mass with $3\log P(T_1T_2T_3)$ uses pairwise coprimality.

**Prime gaps.** A positive scaled mass is greater than $0.166$. Below $0.247$ the only possible nontrivial products are 5 and 7, since $3b\log11>0.247$. If both larger terms have positive masses below this cutoff, they represent different primes. Their sum is less than $0.368$ and the larger exceeds $0.201$.

**Small $a$.** Take $a\le0.11$. In the cubic $Z^3=3a^{2/3}Z+4-2a$, the positive root increases with $a$ as in the paper. Upper tests $a^{2/3}\le0.229577043,\ Z<1.70472718$ at $0.11$ give $R_D<0.2668$. Also $-\log(1-a)<0.11654$. Let $D_0=\alpha H-(y+z)/b$. Dsum bounds it by
$$
  [2(0.2668+C_*)+0.17311\cdot0.11654]/0.0312.
$$
Use $(C_*,S)=(-0.096,0)$ for the smallest term even and $(-0.072,0.0945)$ otherwise. Xrat at the two larger terms bounds $2\Delta H+y+z-(1250/517)s$ by $V+W-S+0.10729\cdot0.11654$. The two pairs of outward bounds are respectively $(11.596,1.36597)$ and $(13.134,1.27147)$. Combining with $2\Delta+b\alpha=\gamma/12$ gives the result in both cases.

**Remaining $a$.** Let $A=V-41\Delta L-0.10729\log a,\ B=V-41\Delta L-0.10729\log(1-a),\ C=W-41\Delta L$. Assign $0.0945$ to the unique even term and zero elsewhere, calling these savings $e,f,g$. With $X=\Delta(H-41L)-(625/517)s$, Xrat gives
$$
             x+e+X<A,\qquad y+f+X<B,\qquad z+g+X<C.
$$
Here $C<0,\ C\le B$. The following are strict upper bounds at the indicated endpoints.

| $a$ | $B+0.277(A+B+C-0.0945)/0.169$ | $0.384A+B$ | $A$ |
|---:|---:|---:|---:|
| .11 | .23736 | .09533 | .23096 |
| .15 | .19584 | .08749 | .19768 |
| .32 | .12578 | .08021 | .11639 |
| .50 | .13436 | .09481 | .06851 |

Each expression is convex: only nonnegative multiples of $-\log a,-\log(1-a)$ and constants occur. Hence the first two columns are below $0.238,0.0954$ throughout. On $[0.15,0.32]$ the latter two are below $0.088,0.198$; above $0.32$, $A<0.117$. Below $0.15$, the paper's $R_D<0.277$ at $1/6$ and $C_*=-0.072$ give $D_0<14.05$.

To see why the gaps matter, suppose $H\ge41L+s/(b\gamma)$, so $X\ge-0.277s$. Adding the three X inequalities gives $0.169s<A+B+C-0.0945$. Thus $y+f,z+g<0.238$. Combining the first X inequality with each of the others gives
$$
 \max(y+f,z+g)+0.384e<0.0954+0.384(y+z).
$$
A single positive mass among $y,z$ is impossible. With two, $f=g=0$, and the right side minus $0.384e$ is at most $0.0954+0.384(0.368-0.0945)<0.201$, again impossible. Thus $y=z=0$. The third X inequality forces $x>0$. In the first subinterval the lower bound on $H$ now contradicts $D_0<14.05$. In the middle subinterval the new $0.088$ cap forces $f=g=0$, so $0.723x+0.0945<0.198$, impossible. In the last, $0.723x<0.117$ is already impossible. No finite-search result is used in this argument.

### Refined X weights

One can change just $G(3)$. In gainX take $c=3,d=2$ and the short and long weights $1.36426,1.03661$. Both breakpoints $2/w,4/w$ are interior; the gain is
$$
 \tfrac23\left[w\left(\log(2/w^2)-S_j\right)+2w-\tfrac32\right].
$$
The two values exceed $0.81901546909$ and $0.38215286615$, so their sum divided by twelve exceeds $G'(3)=0.10009736$. The increment rule and the targets at 2 and 3 are unchanged. Put $b'=1/24-(0.10729-G'(3))=161597/4687500$. With $\gamma'=(2\Delta+b'\alpha)/(2/24)=1363465751/1828125000$, the same mass argument works: $3b'\log35<0.368$, all the lower gaps persist and $(1/24-\Delta/\gamma')/b'<0.277$. The two small-interval upper bounds on $(H-\Sigma/\gamma')/L$ are $40.987$ and $40.024$. Thus the refined exponent of the total prime product is $5484375000/1363465751$.

For a specified pair with $M'$ the logarithm of its prime product, use the paper's switch at $0.455$. Below it the D intercept is at most $0.474-0.17311\log(0.545)<0.57908$. Above it the X intercept is at most $\max(0.6757-G'(3)\log(0.455),0.6785)<0.75453$. The respective coefficients of $M'$ before division by the height excess are $3\cdot0.03120$ and $1/8$. This gives $H<65L+(4687500/628651)M'$. The Comparator targets `refinedOrderBound` and `refinedPairBound` prove the refined linear implications, conditional on the indicated branches.

## 3. The special pair and powers

The following gives the additional inputs to the elementary `power_switch` implication. This is a separate calculation using the paper's local estimates and the single-point comparison. Suppose two terms are 4-full away from 3, and let $T$ be the remaining term, $a=|T|/M$. For $a<1$ write $T=B+C$ with $B$ largest. Then $BC<0$, which suffices in the nonrationality proof for D: $r$ is real and nonzero, so $|1+r|\ne |1-r|$. The height calculation and local estimates use no ordering of absolute magnitudes. Thus one may repeat the derivation of Drat for this orientation even when $a>1/2$, **not** invoke the smallest-term formulation directly. The sign condition cannot just be deleted: $343=243+100$ gives a rational D mark $[1:2]$ from $U=(2-\zeta)/(2-\zeta^2)$.

The single D test with $B$ largest gives
$$
 (0.17311-1/6)H < R_D+C_D(q_2)-0.05112\log(1-a).
$$
At the other end use $(0.10009-1/12)H<R_X^*+C_X-0.10009\log a$, with the savings below. The X bound for $a=1$ uses $0.368$, not $0.36446$.

**Even $T$.** On D take $q_2=4/13$. On X use $C_X=0.216$ and $\sigma(T)\le\log|T|-mL$, where $m=v_2(T)$. Retain the increment saving $(m-3)(0.1162675-0.10729)L$ in Xtwo. At $m=3$ the two positive-contact quarters have $c=1,d=w=0$; read both lower layers first. By Fextra the first upper pivot is at least one. The upper second pivot is nonnegative, since the isolated second pivot is zero and restriction cannot lower it. The improvement over the whole fibre is $ (1/2)(1/2)(1/2)/(3/2)=1/12$ in units of $L$. Consequently the total additional saving is always at least $(0.1162675-0.10729+4\cdot0.00720)L$.

**Even $B$ or $C$.** On X take $C_X=0.224$. On D write $m\ge4$ for the even order, $c=1+m/2$, and $x=wu$ locally. For the long flag $C$, let $s'=(m-4)/2,\ w=0.34(1+s'),\ d=1+s'$. For $1\le u\le5/4,\ \delta\ge d$, `long_fourth` gives $J_4-\min(x,\delta)=c/4-x/2$. The increment of this quantity is exactly the isolated fourth-slot increment, since $4(0.34u)\ge1$. Apply F4inc to the paired lower slots. At $m=4$ integration gives a saving greater than $0.364$; hence the same holds for all larger $m$ against $mG_1(4)$.

For $B$ even of order four, $z^2=2^4$ times an unramified unit in the notation of Dtwo. The logarithmic coefficient of $z^2$ is integral by Fcoefficient; compatibility gives valuation at least $-1$ for that of $z$. Since $v(z)=2$, the coefficient of $1-z$ is integral. Apply twochart to $2z/(1-z)$ with $h=1$, giving $c=3,d=2$. Taking $w=1.47$ gives a saving greater than $0.374$. For $m\ge5$ keep Dtwo's full increment: the saving exceeds $0.3065+0.024755(m-4)$.

For clarity the base integrations here use $J_2$ on $[1,2)$, adding $J_4-\min(x,\delta)$ on $[1,5/4)$, and subtract $wS_j$ before division by $13/10$. At the long base the integrand is $\min(1.5+x/2,1+3x/2)$ plus the indicated fourth slot on its interval. At the short base one can simply use $J_2(x;3,2)=\min(1.5+x/2,4-x/2)$ and the isolated $3/4-x/2$ on the fourth slot. Integrate $au+b$ against $du/u^2$ by $a\log u-b/u$. The latter short test alone suffices.

Thus one may take $q_2=0.325$ for the pair. If both terms in the pair are powers with assigned exponent at least four, take $0.356$: only $B$ even of order five needs explanation. Its exponent must be five, and either $|B|=32$ or another prime has order at least five. At that prime F4good or Dthree saves at least $0.024755\log3$ in addition to the saving at two. The small value 32 needs no estimate.

| Case | switch $a_0$ | D upper bound on $H/L$, $a\le a_0$ | X upper bound on $H/L$, $a\ge a_0$ |
|---|---:|---:|---:|
| even $T$ | .45 | 54.400 | 54.603 |
| odd $T$, full pair | .545 | 55.686 | 55.896 |
| odd $T$, power pair | .61 | 53.769 | 54.925 |

For the D rows, upper tests $(a_0^{2/3},Z)$ are respectively $(.587230147,1.85322657),(.667212748,1.88329553),(.719261074,1.90239334)$. The same monotonicity proof works throughout $a<1$. The special-pair conclusion is $M<2^{56}$; for an assigned power pair it is $M<2^{55}$. These are implications from the local inputs, not formalizations of the number-field argument.

All displayed decimal comparisons can be checked using rational arithmetic. Reduce logarithms by powers of two to $1\le t\le2$. With $y=(t-1)/(t+1)$, use $2\sum_{i=0}^{31} y^{2i+1}/(2i+1)$ and an upper remainder $2 y^{65}/(65(1-y^2))$.

## 4. The same optimizer in the conjugate-window estimate

This section concerns the displayed infimum in equation A-adjustable of *Absolute spectral height inequalities on the projective line*. It uses no conclusion about the underlying tensors. Write $x=Z^2>0$, $h=\lfloor(N-1)/M\rfloor$ with $M,N$ positive integers, $y\ge1$, and
$$
 E=Mx\exp\!\left(\frac{y^2+h(\sqrt{2x+h^2}+h)}x-1\right).
$$
The exact least uniform coefficient for $\inf_{M,Z} E\le y^2+C(N-1)y$ is
$$
 C_*=\sqrt{7+12r}\exp(2r-1/2)
     =\sqrt{(11+3\sqrt{17})/2}\exp((\sqrt{17}-3)/4).
$$
Here $r$ is the maximizer in Section 1. The upper choice is attained as an inequality, and the lower obstruction has a positive gap uniform over all choices of $M,Z$ at a single pair $N,y$.

**Lower bound.** Let $s=y^2/x$, $t=h(\sqrt{2x+h^2}+h)/x$, $u=2r$, $K=7+12r$. Then $0<u<1$, $2u^2+u=2$, $Ku^2=4(1+u)$, and $t^2x=2h^2(1+t)$. The identity
$$
 (1+t)u^2(1+t-u)^2-(1+u)t^2
      =(t-u)^2(u^2t+(1-u)^2)
$$
and $e^{t-u}\ge1+t-u>0$ give $Kh^2\le2x e^{2(t-u)}$. Also $2y^2\le x e^{2s-1}$. Multiply and take square roots: $E\ge C_*Mhy$. Both tangent inequalities are tight at $s=1/2,t=u$. Independently, $E\ge My^2$ by $e^{s+t-1}\ge s+t$. Since $Mh\ge N-M$, combining gives
$$
 E\ge C_*Ny^2/(y+C_*).
$$
At $N=n^2+1,\ y=n$, the difference between this lower bound and the proposed expression with coefficient $C$ is
$$
 \frac{n^3}{n+C_*}\big((C_*-C)n-1-CC_*\big).
$$
For every $C<C_*$ choose an integer $n>1$ large enough to make this positive. The argument also excludes an unattained infimum at the smaller coefficient.

**Upper bound.** Use $a=\sqrt K/2,\ M=\lfloor a(N-1)/y\rfloor+1,\ q=(N-1)/M,\ D=aqy,\ x=y^2+D$. Then $h\le q,\ aq\le y,\ a^2u^2=1+u$. Squaring gives $\sqrt{2x+h^2}+h\le2uay$. The exponent is at most $\lambda(u-1/2)$ for $\lambda=2D/x\in[0,1]$. The exponential secant bound now gives
$$
 E\le M(y^2-D+2D e^{u-1/2})\le y^2+C_*(N-1)y.
$$
In particular an exact integer boundary for the sublist choice causes no exception. The Lean proof uses exponential coordinates throughout; the external decimal enclosures do not enter it.

## 5. Integral cuts and the rank factor

For sorted positive $a,b,c$ and integer $0\le h\le a$, consider

$$
f(h)=(a-h)(b-h)+ch=ab-h(a+b-c-h).
$$

Completing the square and checking both parities gives $\min f=ab-\lfloor\max(0,a+b-c)^2/4\rfloor=w$. A minimizing index is $\lfloor\max(0,a+b-c)/2\rfloor$. This is the content of `width_min`. In the box with indices starting at zero the layer $i+j+k=\lfloor(a+b+c-3)/2\rfloor$ has exactly $w$ points by counting the two omitted corner triangles.

For $D=2^n$ consider the **integer cut problem**: minimize $C\ge0$ subject to $D-C\le f(h)$ for each permitted $h$. The lower bound at a minimizing index is attained by $C=\max(0,D-w)$. There are $D-C$ distinct pairs in a suitable subset of the central layer. The sum of the three routing exponents is $q(i+j+k-t)^2$ at level $t$, zero precisely at a matching label and at least $q$ otherwise. The statements about the minimum and the routing rule are separate. To apply the lower bound to a tensor construction one still needs the geometric argument that the cut inequalities hold.

For arbitrary positive rank $q$, the product of squared factors is bounded by $(F/q)^q$ under the stated determinant and energy hypotheses. This is not merely a bound in the dimension of a chosen square matrix. Using the finite-place product identity in `smith_loss` gives the correction with $F/q$ instead of $F$. In logarithmic units, for $F=\|T\|_{\mathrm F}^2$ and the nonnegative power map of exponent $\lambda$, the change is a subtraction of $(\lambda/2)\log q$. The construction of the Smith factors and the analytic translation into logarithms are not part of that algebraic theorem.

## 6. Quotients and latent grids

If two lifts induce commuting maps on a quotient, their two evaluation orders have the same observation. Coordinates separating points within each fibre distinguish unequal endpoints, even after subtraction of an arbitrary function of the observation. For the projection $P(n)=d\lfloor n/d\rfloor$ and $G(n)=\min(n,c)$ the difference $GP(n)-PG(n)$ equals $c\bmod d$ when $c<P(n)$ and is zero otherwise. For a polynomial commutator on a residue ring the constant coefficient matters: testing variation alone is not enough.

For real latent inputs within $R$ of $U,V,W$, let the three required affine readings lie in $(L-q,L],(M-q,M],(N-q,N]$. Assume positive slope, unrestricted intercept, $W>U$, $R\ge0$ and both gaps at least $q>0$. Feasibility is equivalent to

$$
|(V-U)(N-M)-(W-V)(M-L)| < q(W-U)+2R(N-L).
$$

The strict sign comes from the open sides of the cells. The converse uses the endpoint secant, shifting the two endpoints equally and the middle point in the opposite direction.

Now use unit cells with upper ends $4M+3,8M+2,12M+3$ about inputs $1,2,3$, where $M\ge2$ is integral. Require nonnegative inputs and intercept and slope at least one. For grid denominator $t\ge1$ write the inputs as $x/t,y/t,z/t$ and use an integer radius $R$. The constraints imply $z-y>y-x\ge M$, hence $(3+R)t\ge 2M+1$. Radius zero is impossible because the two gaps would agree.

Conversely, let $m=\max(M,t)$ and $s=2m+1$. Use inputs $(0,m,s)/t$, slope $8Mt/s$ and intercept $4M+3-\max(0,s-4M)/s$. The endpoint deficits are $\max(0,s-4M)/s$ and the middle deficit is $\max(0,4M-s)/s$. All lie in $[0,1)$. The radius test is therefore precisely $R\ge1$ and $(3+R)t\ge2M+1$. Fixing $t=1$ gives threshold $2M-2$; permitting any positive denominator gives threshold $1$.
