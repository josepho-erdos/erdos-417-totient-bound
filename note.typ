#set document(title: "Comparing least preimages of Euler's totient function", author: "Josepho")
#let ink = rgb("#172c40")
#let teal = rgb("#056760")
#let muted = rgb("#4c6172")
#let hair = rgb("#b9c9cc")
#let sans = "Segoe UI"
#let ui(body, size: 9pt, fill: muted, weight: "regular") = text(font: sans, size: size, fill: fill, weight: weight, body)
#let tag(body) = ui(body, size: 8.5pt, fill: teal, weight: "bold")
#let ref(url, body) = link(url, text(fill: teal, body))
#let oa = "https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/An-asymptotic-formula-for-the-number-of-totients-September-25-2026/An-asymptotic-formula-for-the-number-of-totients-September-25-2026.pdf"
#let prior = "https://github.com/LeanMeanBean/417/blob/main/417.pdf"
#let ep = "https://github.com/google-deepmind/formal-conjectures/blob/7db2ea3b91bfbd0ab620215163e6c488bbb916d5/FormalConjectures/ErdosProblems/417.lean"
#let thinrule() = line(length: 100%, stroke: (paint: hair, thickness: 0.55pt))
#set page(paper: "a4", margin: (x: 22mm, top: 24mm, bottom: 23mm),
  header: context [
    #tag[ERDŐS PROBLEM 417] #h(1fr) #ui[Number theory   /   Euler’s totient function]
    #v(-4pt)
    #thinrule()
  ],
  footer: context [
    #thinrule()
    #v(-3pt)
    #ui[Research draft   ·   30 December 2026] #h(1fr) #ui[Page #counter(page).display("1") of #counter(page).final().first()]
  ],
)
#set text(font: "Libertinus Serif", size: 12.2pt, fill: ink, lang: "en")
#set par(justify: true, leading: .69em, spacing: 1.05em)
#set math.equation(numbering: none)
#show math.equation.where(block: true): set block(above: 1em, below: 1em)
#show heading.where(level: 1): it => block(above: 13pt, below: 7pt, ui(it.body, size: 15pt, fill: ink, weight: "bold"))
#show heading.where(level: 2): it => block(above: 10pt, below: 5pt, ui(it.body, size: 11.5pt, fill: teal, weight: "bold"))
#let claim(name, body) = block(inset: (x: 12pt, y: 10pt), fill: rgb("#edf6f4"), stroke: (left: 2pt + teal), width: 100%)[
  #tag[#name] #v(2pt) #body
]
#let title(body) = block(above: 0pt, below: 10pt)[
  #set par(leading: 3pt, justify: false)
  #text(font: "Libertinus Serif", weight: "bold", size: 25pt, fill: ink, body)
]
#let av = math.op("E")
#let T = $cal(T)$
#let S = $cal(S)$
#let A = $cal(A)$
#title[Comparing least preimages of Euler’s totient function]
#ui[Josepho    /    Mathematics, text and code by ChatGPT (OpenAI)]

Let $T = {phi(n) : n in NN, n >= 1}$ and $ell(v) = min {n >= 1 : phi(n) = v}$. Write
$ V(x) = #sym.hash {v in T : v <= x}, quad V'(x) = #sym.hash {v in T : ell(v) <= x}. $
Erdős asked whether $frac(V(x),V'(x))$ has a limit and whether that limit exceeds one #ref(ep)[[1]]. The Lean statement in [1] also counts $phi(0)=0$ in the numerator. The extra $1/V'(x)$ tends to zero since powers of two give arbitrarily many distinct totients.

#claim[PROPOSITION  ·  PARTIAL RESULT][
  Assuming the common-prefix estimates and scale law in #ref(oa)[[2]], we have
  $ limsup_(x -> infinity) frac(V(x),V'(x)) <= 1.187406707 < 19/16 . $
  With Theorem 2.2 of the same preprint, $liminf_(x -> infinity) frac(V(x),V'(x)) > 1$. The existence of the limit remains open.
]

The upper bound is the contribution of this note. A previous argument #ref(prior)[[3]] gives $2.195202$ as a strict upper bound by charging primes separately. We compare the least preimages of $u$ and $t u$. A replacement at one value restricts the replacements that are possible at the other. The resulting inequalities admit a finite certificate with nonnegative weights.

The lower bound follows directly from [2]. The value $2$ has $ell(2)=3>2$, so Theorem 2.2 with $k=1$ gives $#sym.hash{v <= x : v in T, x < ell(v) <= 2x} asymp V(x)$. This set lies in the difference counted by $V(x)-V'(x)$.

= 1   Averaging over distinct values

Put $r(v)=v/ell(v)$ and write $av_x g = V(x)^(-1) sum_(v in T, v<=x) g(v)$. For a fixed integer $y>=2$, let $a_v$ be the full part of $ell(v)$ supported on primes at most $y$, and let $d_v=phi(a_v)$. We use two consequences of [2]. For a fixed $t>=1$ and any fixed bounded function $f$ of this state,
$  frac(V'(x),V(x)) = av_x r + o(1), quad
  1/V(x) sum_(v in T, v<=x/t) f(d_v) = 1/t av_x f(d_v) + o(1). $ <averages>
The second assertion compares two cutoffs using the very same set of representations. It requires no limiting distribution of $d_v$. The first is also used in [3]. We give the common argument on the next page.

#pagebreak()
= 2   What is used from the totients preprint

== The two averages

Fix a sufficiently large auxiliary integer $H$ in [2]. By Proposition 5.3 at $x$ and the normalization (3.4), we can replace distinct values up to $x$ by the tuples of that proposition with error at most $(epsilon_H+o_(x;H)(1))V(x)$ in counts with weights of absolute value at most one. Here $epsilon_H -> 0$ after $x -> infinity$. The proposition bounds both exceptional values and the tuples above them. This is important even for the restricted count up to $x/t$.

As in §6.1 and the proof of Lemma 7.1 of [2], fix all data except the largest prime $p$. For these data write
$ v = M(p-1), quad ell(v)=A_0 p, quad x^0.9 <= p <= 1+x/M . $
Here $M=d_0 product_(i=1)^R (p_i-1)$ and $A_0=ell(d_0) product_(i=1)^R p_i$ in terms of the remaining primes and the tail totient $d_0$ of [2]. The preimage identity is (5.13) off the exceptional set. On exceptional tuples use the displayed expressions as surrogate values. The remaining conditions are independent of $p$. The bounds of (3.11) give $1<=M<=A_0<=x^(o_H (1))$ uniformly as $x$ grows with $H$ fixed. In particular $p>y$, so the surrogate state is constant as $p$ varies.

The prime number theorem counts primes in this interval as $(1+o_H (1))x/(M log x)$ uniformly. Replacing the upper endpoint by $1+x/(t M)$ multiplies this count by $1/t+o_H (1)$. For $V'$ the endpoint is $x/A_0$, giving $(1+o_H (1))x/(A_0 log x)$. The same main term is obtained by summing $M(1-1/p)/A_0$ over the original interval. In each case the lower cutoff contributes a negligible error because the upper endpoints are $x^(1-o_H (1))$.

The original tuple count is $O(V(x))$ by Proposition 5.3. We can therefore sum the uniform errors, then let $H$ tend to infinity. This proves both formulas of §1, by rescaling $f$ if necessary.

== The cost of the large primes

Let $b_v=ell(v)/a_v$. Multiplicativity and $1-product (1-z_i)<= sum z_i$ for $0<=z_i<=1$ give
$ 1-r(v) <= 1-d_v/a_v + sum_(p>y, p divides b_v) 1/p . $
Here and below $p$ denotes a prime. Removing the exact prime power $p^e parallel ell(v)$ leaves a preimage of $v/phi(p^e)$. For each fixed $p,e$ this division is injective. Thus
$ limsup_(x -> infinity) av_x sum_(p>y, p divides b_v) 1/p
  <= sum_(p>y) sum_(e>=1) 1/(p phi(p^e)) = sum_(p>y) 1/(p-1)^2 =: P_y . $

To justify the limit, [2, Theorem 2.1] gives $frac(V(x slash k),V(x)) -> 1/k$ for fixed $k>=1$. Iterating $frac(V(z slash 2),V(z))<=2^(-1/2)$ above a fixed threshold, with monotonicity below it, gives $frac(V(x slash k),V(x)) << k^(-1/2)$ uniformly for $x,k>=1$. When $k>x$ the numerator vanishes. The resulting majorant $sum_(p>y,e>=1) 1/(p sqrt(phi(p^e)))$ converges.

#pagebreak()
= 3   Comparing two least preimages

Call an integer $y$-smooth if it has no prime factor exceeding $y$. For a fixed positive integer $D$ let
$ S = {d<=D : d=phi(a) " for some positive " y"-smooth " a}, $
$ a(d)=min {a>=1 : a " is " y"-smooth and " phi(a)=d} quad (d in S). $
If $d_v in S$, then $a_v=a(d_v)$. Indeed replacing $a_v$ by the smaller choice would preserve coprimality with $b_v$ and contradict the minimality of $ell(v)$. Collapse all $d_v>D$ to a single state $star$. We denote the resulting state by $s(v)$.

== The comparison

Fix an integer $t>=2$. Whenever $c,t c in S$, write $h_t (c)=a(c)/a(t c)$. Suppose $v=t u$, $s(v)=t c$, and $s(u)=d$. If $d,t d in S$ then
$ h_t (d) <= ell(u)/ell(v) <= h_t (c) . $
In fact $a(t d)b_u$ is a preimage of $v$, and $a(c)b_v$ is a preimage of $u$. If the outer quantities are equal then the two replacement preimages are minimal. In particular $ell(u)=a(c)b_v$, so uniqueness of the smooth part forces $d=c$. This treatment of ties will matter.

== A family of inequalities

A selector $F=F_(t,j)$ is a zero-one function on $S union {star}$. With $j=0$ it is identically one. Otherwise choose $j,t j in S$. Set $F(star)=1$ and use the rule
$ F(d)=1 quad "if and only if" quad t d in.not S quad "or" quad d=j quad "or" quad h_t (d)<h_t (j), $
where the comparison is made only when $t d in S$. Define $G(t c)=F(c)$ when $c,t c in S$, and put $G=0$ everywhere else, including at $star$.

#claim[KEY INEQUALITY][
  $ av_x G(s(v)) <= 1/t av_x F(s(v)) + o(1) . $
  Indeed, if $G(s(v))=1$, then $s(v)=t c$. Replacing $a(t c)$ by $a(c)$ shows $u=v/t in T$. Write $d=s(u)$. If $j=0$, $d=star$, or $t d in.not S$, then $F(d)=1$ by definition. Otherwise $h_t (d)<=h_t (c)$. Either $h_t (c)<h_t (j)$, or $c=j$ and equality is allowed only at $d=c$. Hence $F(s(u))=1$ in all cases. The map $v mapsto u$ is injective. Now apply the second formula of §1.
]

For example, if $y>=7$, $D>=8$ and $t=2$, then $a(1)=1$, $a(2)=3$, $a(4)=5$ and $a(8)=15$. Hence $h_2(1)=h_2(4)=1/3$. A value with state $2$ cannot project to one with state $4$ under division by two, even though the two ratios agree.

#pagebreak()
= 4   From the inequalities to a finite bound

On $S$ set $L(d)=1-d/a(d)$ and put $L(star)=1$. Take finitely many selectors $F_i$ with multipliers $t_i$, the associated $G_i$, nonnegative weights $w_i$ and a number $0<=alpha<=1$. Put
$ C=sum_i w_i/t_i, quad
  E(d)=L(d)-alpha + sum_i w_i ( frac(F_i (d), t_i) - G_i (d) ). $
By §3 the mean of the sum in $E$ is bounded below by $-o(1)$. If $s(v)=d in S$ then $v/d=phi(b_v)$ is a totient, so this state occurs at most $V(x/d)$ times. By the scale law its proportion is at most $1/d+o(1)$. Also $E(star)=1-alpha+C$. If $B$ bounds the limiting upper proportion of $star$, then
$ limsup_(x -> infinity) av_x (1-r(v))
  <= alpha + P_y + sum_(d in S) max(E(d),0)/d + (1-alpha+C)B . $ <master>
We used only finitely many selectors and states. In particular, no error term in the scale law is needed uniformly across a growing table.

== Bounding the missing states

Order the primes up to $y$ increasingly. For a prime $p$ let $S_(<p)$ be the set of values at most $D$ attainable using only primes strictly below $p$, including $1$. For $d in S_(<p)$ define $z(p,d)$ as the first $d phi(p^e)>D$ with $e>=1$, starting at $e=2$ if $p=2$. One admissible bound is
$ B = sum_(p<=y) sum_(d in S_(<p)) p/((p-1) z(p,d)) . $
Indeed, an isolated factor $2$ in $ell(v)$ is impossible since $phi(2n)=phi(n)$ for odd $n$. If $s(v)=star$, insert the exact prime powers of $a_v$ in increasing prime order and stop at the first prime that makes the partial totient exceed $D$. Immediately before this prime the value is some $d in S_(<p)$. Immediately after it the value is $z(p,d) p^j$ for some $j>=0$. The entire prefix can be deleted, leaving a totient after division by this value.

For fixed $p,d,j$ this counts at most $V(x/(z(p,d)p^j))$ possibilities. Use the same uniform majorant as in §2 to pass through the geometric sum over $j$. Its limiting upper contribution is $p/((p-1) z(p,d))$. There is no multiplicity factor for the earlier prefix because the division depends only on its totient.

== Computing the table

Start with $a(1)=1$. At each prime keep a copy of the old table and try the transitions $d mapsto d phi(p^e)$ from old entries only, minimizing the candidate $a_"old" (d)p^e$ at every new index at most $D$. This is exhaustive by unique factorization. The first rejected exponent for each source supplies $z(p,d)$.

#pagebreak()
= 5   Numerical certificate

Take $y=257$, $D=10^9$, $N=10^5$, and $alpha=154625/10^6$. The table has 283,995 entries. Each triple below gives $(t,j,10^6 w)$ in the notation of §§3–4. The weights were found by linear programming on a smaller table. Their validity requires only the displayed formulas and integer arithmetic.

#let coeffs = (
  (2,12,8883),(2,24,52300),(2,96,3799),(2,100,109089),(2,110,9040),
  (2,136,23384),(2,160,2173),(4,1,45672),(4,8,2706),(4,22,5933),
  (4,28,7284),(4,42,25599),(4,58,1442),(4,110,11702),(4,126,31150),
  (4,130,21393),(6,1,19235),(16,12,3740),(16,32,32770),(44,4,2860),
  (46,0,1229),(54,6,179532),(64,1,51181),(64,8,3365),(92,0,13949),
  (104,0,13887),(148,0,5991),(164,0,12153),(166,0,8456),(172,0,8258),
  (178,0,8010),(184,1,38479),(184,0,10488),(190,0,5007),(196,0,4901),
  (208,1,38819),(208,0,9513),(212,0,10014),(226,0,7379),(228,0,4428),
  (294,1,98961),(328,1,44610),(342,1,22470),(348,1,9134),(424,1,44587),
  (460,1,4011),(468,1,2152),(476,1,2824),(486,1,181902),(492,1,28554),
)
#align(center, table(
  columns: (1fr,)*5, inset: (x: 2pt, y: 3.2pt), stroke: none, align: center,
  fill: (x,y) => if calc.even(y) {rgb("#f0f5f5")},
  ..coeffs.map(z => text(font: "DejaVu Sans Mono", size: 8.5pt, "(" + z.map(str).join(",") + ")"))))
For $P_y$ sum over $y<p<=N$ and add $1/(N-1)$, which bounds $sum_(m>=N) m^(-2)$ by integration. Upward rounding in units of $10^(-18)$ gives the following upper bounds.

#align(center, table(
  columns: (2fr, 1fr), align: (left,right), stroke: none, inset: (x: 6pt, y: 4.5pt),
  table.hline(stroke: .6pt + teal),
  [Weight cost $C$], [0.154624748493262276],
  [Proportion bound $B$], [0.000610328818840238],
  [Finite sum $sum_(d in S) max(E(d),0)/d$], [0.001999028971844092],
  [Missing states $(1-alpha+C) B$], [0.000610328665338428],
  [Large primes $P_y$], [0.000594215811250371],
  table.hline(stroke: .5pt + hair),
  [*Total loss including $alpha$*], [*0.157828573448432891*],
  table.hline(stroke: .6pt + teal),
))
The last number $U$ is strictly less than $3/19$. By §1 and §4,
$ limsup_(x -> infinity) frac(V(x),V'(x)) <= 1/(1-U) < 1.187406707 < 19/16 . $
All comparisons of $h_t$ use integer cross-products. The sum over $S$ can be computed by adding $w_i/t_i$ at each selected $d$ and subtracting $w_i$ at $t_i d$ when that state belongs to $S$. Only positive final residuals are charged. The scripts #raw("verify.py") and #raw("audit.py") check the certificate with the Python standard library. The second uses common denominators and a separate Euler sieve on smaller ranges. Neither script verifies the analytic inputs from [2]. A second instance of ChatGPT tested the argument. Human review is pending.

== Sources
#block[
  #set text(size: 10.2pt)
  #set par(leading: .47em, spacing: .58em)
  \[1\] Formal Conjectures, #ref(ep)[Erdős Problem \#417], parts (i) and (ii).\
  \[2\] OpenAI, #ref(oa)[_An asymptotic formula for the number of totients_], preprint, 25 September 2026. See Theorems 2.1–2.2, (3.4), (3.11), Proposition 5.3, §6.1 and Lemma 7.1.\
  \[3\] LeanMeanBean, #ref(prior)[_An explicit bound for Erdős problem 417_], online note, October 2026.
]
