# Comparing least preimages of Euler's totient function

**Josepho** · Research draft for Erdős problem 417 · 30 December 2026

## 1. Statement and scope

Let $\mathcal T$ be the set of positive values of Euler's totient function. For $v\in\mathcal T$ let $\ell(v)$ be the smallest positive $m$ such that $\varphi(m)=v$. Set

$$
V(x)=\#\{v\in\mathcal T:v\le x\},\qquad
V'(x)=\#\{v\in\mathcal T:\ell(v)\le x\}.
$$

[Erdős problem 417 in Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/7db2ea3b91bfbd0ab620215163e6c488bbb916d5/FormalConjectures/ErdosProblems/417.lean) asks whether $V(x)/V'(x)$ tends to a limit and whether that limit is greater than one. In the Lean expression the range of `Nat.totient` also contains $\varphi(0)=0$. This adds $1/V'(x)$ to the quotient. That term tends to zero since powers of two give arbitrarily many distinct totients.

**Proposition.** Assuming the common-prefix estimates and scale law in [1],

$$
\limsup_{x\to\infty} \frac{V(x)}{V'(x)}
\ \le\ 1.187406707 < \frac{19}{16}.
$$

This is a partial result. The previous explicit bound located in [2] is $2.195202$. We use its averaging observation and add a comparison between the least preimages of two different totients, followed by a weighted finite inequality. We do not settle convergence.

The strict inequality $\liminf V(x)/V'(x)>1$ is a consequence of [1, Theorem 2.2] alone. Indeed $\ell(2)=3>2$, so the set of totients $v\le x$ with $x<\ell(v)\le2x$ has size $\gg V(x)$ and contributes to $V(x)-V'(x)$.

## 2. Analytic inputs and two averages

For any function $g$ on the totients let

$$
\mathbb E_x g=\frac{1}{V(x)}\sum_{\substack{v\in\mathcal T\\ v\le x}}g(v),
\qquad r(v)=\frac{v}{\ell(v)}.
$$

Fix $y\ge2$ and factor $\ell(v)=a_v b_v$ by putting the full powers of primes at most $y$ in $a_v$ and all the remaining prime powers in $b_v$. Write $d_v=\varphi(a_v)$. For every fixed $t\ge1$ and fixed bounded function $f$ of the state we have

$$
\frac{V'(x)}{V(x)}=\mathbb E_x r+o(1),\qquad
\frac{1}{V(x)}\sum_{\substack{v\in\mathcal T\\v\le x/t}}f(d_v)
=\frac1t\mathbb E_x f(d_v)+o(1). \tag{1}
$$

The first assertion is used in [2]. The second does not require the frequencies of the states to converge.

**Proof of (1).** Fix the auxiliary integer $H$ of [1] sufficiently large. By Proposition 5.3 and (3.4) there, replacing distinct values up to $x$ by that proposition's tuples changes counts with weights of absolute value at most one by at most $(\epsilon_H+o_{x\to\infty,H}(1))V(x)$, allowing a constant factor in $\epsilon_H\to0$. The proposition controls both the exceptional values and the tuples above them. This applies also to the restriction $v\le x/t$ within the same table at $x$.

As in §6.1 and the proof of Lemma 7.1 of [1], fix all data but the largest prime $p$. With tail totient $d_0$ and remaining primes $p_1,\ldots,p_R$, put

$$
M=d_0\prod_{i=1}^R(p_i-1),\qquad A=\ell(d_0)\prod_{i=1}^R p_i.
$$

The parameterization is $v=M(p-1)$, $\ell(v)=Ap$ and $x^{0.9}\le p\le1+x/M$. The least-preimage formula is (5.13) outside the exceptional set. On exceptional tuples use the same expressions as surrogate data. Importantly, the other requirements on a tuple are independent of $p$ in this interval. By (3.11) and the bounded tail at fixed $H$ we have $1\le M\le A\le x^{o_H(1)}$ uniformly. For large $x$ the prime $p$ exceeds $y$, so the state computed from $Ap$ is constant over this interval.

By the prime number theorem the number of primes in the original interval is asymptotic to $x/(M\log x)$, uniformly in the remaining data. Replacing the upper endpoint by $1+x/(tM)$ multiplies this count by $1/t+o_H(1)$. For $V'$ the endpoint is $x/A$, giving a count asymptotic to $x/(A\log x)$. The same main term is obtained by summing $M(1-1/p)/A$ over the original interval. The lower cutoff is negligible since all upper endpoints are $x^{1-o_H(1)}$.

The original tuple count is $O(V(x))$. Thus these uniform errors can be summed. First let $x$ tend to infinity with $H$ fixed, then let $H$ tend to infinity, rescaling $f$ if necessary. This proves (1).

We also use [1, Theorem 2.1], which yields $V(x/k)/V(x)\to1/k$ for fixed $k\ge1$. Uniformly for $x,k\ge1$,

$$
V(x/k)/V(x)\ll k^{-1/2}. \tag{2}
$$

Indeed $V(z/2)/V(z)\le2^{-1/2}$ above a fixed threshold. If $k\le x$, iterate along the dyadic scales from $x$ to $x/2^{\lfloor\log_2 k\rfloor}$ and use monotonicity. Only a bounded number of steps can lie below the threshold. For $k>x$ the numerator vanishes.

## 3. Comparing two preimages

Fix a positive integer $D$. Let $S$ contain all $d\le D$ of the form $\varphi(a)$ with $a$ a positive integer supported on primes at most $y$. For $d\in S$, write $a(d)$ for the least such $a$. If $d_v\le D$ then $a_v=a(d_v)$ since $a(d_v)b_v$ is another preimage of $v$. Define $s(v)=d_v$ when $d_v\le D$, and $s(v)=\star$ otherwise.

Fix an integer $t\ge2$. For $c,tc\in S$ put $h_t(c)=a(c)/a(tc)$.

**Comparison lemma.** Let $v=tu$, $s(v)=tc$ and $s(u)=d$, with $c,tc,d,td\in S$. Then

$$
h_t(d)\le\frac{\ell(u)}{\ell(v)}\le h_t(c). \tag{3}
$$

Equality of the outside quantities forces $d=c$.

**Proof.** The integers $a(td)b_u$ and $a(c)b_v$ have totients $v$ and $u$ respectively by coprimality. By minimality,

$$
\ell(v)\le a(td)b_u,\qquad \ell(u)\le a(c)b_v .
$$

Since $\ell(u)=a(d)b_u$ and $\ell(v)=a(tc)b_v$, these are precisely (3). If the two outer ratios agree then $\ell(u)=a(c)b_v$. The full part of this integer supported on primes up to $y$ is $a(c)$, forcing $d=c$.

For example, $h_2(1)=h_2(4)=1/3$ for $y\ge7$ and $D\ge8$, since $a(1),a(2),a(4),a(8)$ are $1,3,5,15$. A value with state 2 cannot have its half in state 4 despite the tie.


## 4. A finite inequality

For fixed $t$, choose either $j=0$ or $j,tj\in S$. Define a function $F=F_{t,j}$ taking values zero and one on $S\cup\{\star\}$. Set $F(\star)=1$. If $j=0$, use $F\equiv1$. Otherwise for $d\in S$, let $F(d)=1$ precisely when one of the following holds.

- $td\notin S$.
- $d=j$.
- $td\in S$ and $h_t(d)<h_t(j)$.

Define $G(tc)=F(c)$ when $c,tc\in S$. Set $G=0$ at every other state, including $\star$. We claim

$$
\mathbb E_x G(s(v)) \le \frac{1}{t}\mathbb E_x F(s(v))+o(1). \tag{4}
$$

Indeed if $G(s(v))=1$, then $s(v)=tc$ and $F(c)=1$. Replacing $a(tc)$ by $a(c)$ shows that $u=v/t$ is a totient. Write $d=s(u)$. If $j=0$, $d=\star$, or $td\notin S$, then $F(d)=1$ automatically. In the remaining cases (3) gives $h_t(d)\le h_t(c)$. Either $h_t(c)<h_t(j)$, or $c=j$ and a tie forces $d=c$. Hence $F(s(u))=1$ in every case. The map $v\mapsto u$ is injective into the corresponding values at most $x/t$. Apply (1).

Set $L(d)=1-d/a(d)$ for $d\in S$ and $L(\star)=1$. Use finitely many pairs $F_i,G_i$ as above with nonnegative weights $w_i$ and a fixed $0\le\alpha\le1$. Define

$$
C=\sum_i\frac{w_i}{t_i},\qquad
E(d)=L(d)-\alpha+\sum_iw_i\left(\frac{F_i(d)}{t_i}-G_i(d)\right).
$$

By (4), $\mathbb E_x L(s(v))\le\alpha+\mathbb E_x E(s(v))+o(1)$. A value with $s(v)=d\in S$ satisfies $v/d=\varphi(b_v)$, so there are at most $V(x/d)$ such values. Their proportion is at most $1/d+o(1)$. Since $E(\star)=1-\alpha+C\ge0$, any upper bound $B$ for the limsup of the proportion of $\star$ gives

$$
\limsup_{x\to\infty}\mathbb E_x L(s(v))
\le\alpha+\sum_{d\in S}\frac{\max(E(d),0)}{d}+(1-\alpha+C)B. \tag{5}
$$

The set of states and the family of inequalities are fixed before taking the limit.

## 5. The two tails

**Crossing the cutoff.** Write $S_{<p}$ for the values at most $D$ attainable using only primes strictly below $p$, including 1. For $p\le y$ and $d\in S_{<p}$, let $z(p,d)$ be the first $d\varphi(p^e)>D$ with $e\ge1$, starting at $e=2$ if $p=2$. An admissible bound in (5) is

$$
B=\sum_{p\le y}\sum_{d\in S_{<p}}\frac{p}{(p-1)z(p,d)}. \tag{6}
$$

In fact $2$ cannot divide $\ell(v)$ exactly once since $\varphi(2m)=\varphi(m)$ for odd $m$. If $s(v)=\star$, insert the full prime powers of $a_v$ in increasing prime order and stop at the first prime that makes the partial totient exceed $D$. Let $d$ be the totient of the preceding product. The new totient is $z(p,d)p^j$ for some integer $j\ge0$. This entire prefix is coprime to the remaining factors of $\ell(v)$, so deleting it leaves $v/(z(p,d)p^j)\in\mathcal T$.

For fixed $p,d,j$ there are at most $V(x/(z(p,d)p^j))$ such $v$. The division depends only on the prefix totient, so no additional multiplicity is needed. By (2) we can pass to the limit through the geometric sum over $j$, obtaining (6).

**Primes above the cutoff.** Multiplicativity implies

$$
1-r(v)\le L(s(v))+\sum_{\substack{p>y\\p\mid\ell(v)}}\frac1p .
$$

If $p^e$ exactly divides $\ell(v)$, deleting this full prime power shows that $v/\varphi(p^e)$ is a totient. Thus the limsup of the mean of the sum over primes is at most

$$
P_y=\sum_{p>y}\sum_{e\ge1}\frac{1}{p\varphi(p^e)}
=\sum_{p>y}\frac{1}{(p-1)^2}. \tag{7}
$$

The exchange follows from (2) and the convergence of $\sum_{p>y,e\ge1}1/(p\sqrt{\varphi(p^e)})$. These two tails may overlap, which only increases the upper bound.

## 6. Reproducible certificate

Use $y=257$, $D=10^9$, $\alpha=154625/10^6$ and the 50 triples $(t,j,10^6w)$ in [weights.json](certificates/weights.json). The same triples appear on page 5 of [the note](note.pdf). Linear programming helped select the weights. Optimality is not required.

Start the table with $a(1)=1$. At each prime keep the old table and try each transition $d\mapsto d\varphi(p^e)$ from the old entries only, minimizing the candidate $a_{\mathrm{old}}(d)p^e$ at every index at most $D$. The first rejected exponent supplies $z(p,d)$. Unique factorization proves the recurrence. The omitted case $p=2,e=1$ cannot improve any minimum.

For each triple, add $w/t$ at every selected $d$ and subtract $w$ at $td$ if present. Evaluate only the positive final residuals. Use integer cross-products for strict comparisons. For (7), sum over $y<p\le N=100000$ and add $1/(N-1)$, an upper bound on $\sum_{m\ge N}m^{-2}$ by integration.

Run `python -I verify.py`. Each reported upper bound is rounded up in units of $10^{-18}$.

| Quantity | Upper bound |
| --- | ---: |
| Weight cost $C$ | 0.154624748493262276 |
| Missing proportion $B$ | 0.000610328818840238 |
| Finite sum in (5) | 0.001999028971844092 |
| Contribution $(1-\alpha+C)B$ | 0.000610328665338428 |
| Large primes $P_y$ | 0.000594215811250371 |
| **Total loss including $\alpha$** | **0.157828573448432891** |

By (5) and (7), the last number $U$ bounds $\limsup\mathbb E_x(1-r(v))$. We obtain $19\cdot157828573448432891=2998742895520224929<3\cdot10^{18}$. By (1),

$$
\limsup_{x\to\infty}\frac{V(x)}{V'(x)}
\le\frac{1}{1-U}<1.187406707<19/16.
$$

The second calculation, `python -I audit.py`, uses common denominators for the finite smooth-state sums and a separate Euler sieve on smaller ranges. It finds 94,497 positive residuals among 283,995 states. The auxiliary script `python -I stress.py` checks (3), its tie case, the projection in (4), and first crossings on a finite range. These checks cover the numerical certificate and finite test cases. The deduction above depends on [1] and has not been formalized in Lean.

## Sources and credit

1. OpenAI, [*An asymptotic formula for the number of totients*](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/An-asymptotic-formula-for-the-number-of-totients-September-25-2026/An-asymptotic-formula-for-the-number-of-totients-September-25-2026.pdf), 25 September 2026. See Theorems 2.1 and 2.2, (3.4), (3.11), Proposition 5.3, §6.1 and the proof of Lemma 7.1. The [Lean scope document](https://github.com/openai/math/blob/main/lean/docs/024.md) describes the corresponding project.
2. LeanMeanBean, [*An explicit bound for Erdős problem 417*](https://github.com/LeanMeanBean/417/blob/main/417.pdf), October 2026. Its Theorem 1 gives the comparison bound $2.195202$. We credit this note for the least-preimage averaging argument and the prime deletion estimate.

ChatGPT (OpenAI, GPT-6 in Codex) developed the proposed comparison, wrote the paper and code, and ran the checks. A separate instance of the same model attempted to refute the proof and wrote the stress test. Independent human review is pending.
