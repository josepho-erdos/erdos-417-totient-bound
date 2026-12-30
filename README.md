# Erdős #417 · A 19/16 upper bound for the ratio of two totient counts

**Partial result, conditional on the cited results of OpenAI's totients preprint.** The proposed contribution is a stronger upper bound on the limit superior. Whether the limit exists remains open.

For Euler's totient function let

$$
V'(x)=\#\{\varphi(m):1\le m\le x\},\qquad
V(x)=\#\{\varphi(m)\le x:1\le m\}.
$$

[Erdős problem 417, parts (i) and (ii)](https://github.com/google-deepmind/formal-conjectures/blob/7db2ea3b91bfbd0ab620215163e6c488bbb916d5/FormalConjectures/ErdosProblems/417.lean) asks whether $\lim_{x\to\infty} V(x)/V'(x)$ exists and whether it is greater than one. Both counts are of **distinct values**.

Using the common-prefix estimates and scale law of [OpenAI, *An asymptotic formula for the number of totients*](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/An-asymptotic-formula-for-the-number-of-totients-September-25-2026/An-asymptotic-formula-for-the-number-of-totients-September-25-2026.pdf), we obtain

$$
\limsup_{x\to\infty}\frac{V(x)}{V'(x)}
\ \le\ 1.187406707\ <\ \frac{19}{16}.
$$

[LeanMeanBean's earlier note](https://github.com/LeanMeanBean/417/blob/main/417.pdf) gives the upper bound 2.195202 using the same preprint. The new step compares the least preimages of $u$ and $tu$ simultaneously. An integer certificate combines 50 resulting inequalities. A strict lower bound on the limit inferior above one already follows from Theorem 2.2 of the OpenAI preprint.

## Check the certificate

From the repository root, with Python 3.9 or later and no third-party packages, run

    python -I verify.py

Expected final line

    OK   Numerical certificate for limsup V(x)/V'(x) < 19/16.

The check rebuilds the table of 283,995 states, bounds both infinite tails, and tests the final rational inequalities. A failure exits with a nonzero code. The scripts do not prove the analytic estimates in the preprint.

- [WRITEUP.md](WRITEUP.md) and [note.pdf](note.pdf) give the proof, attribution and scope. The [Typst source](note.typ) includes all weights.
- [certificates/weights.json](certificates/weights.json) contains the 50 triples used by the checker.
- [audit.py](audit.py) recomputes the bound using exact common denominators and checks four small tables by a direct Euler sieve. Run `python -I audit.py`.
- [stress.py](stress.py) tests the comparison, ties, projections and first crossings on all totients up to 40,000 using a separate sieve. Run `python -I stress.py`.
- [RESEARCH.md](RESEARCH.md) records the search and adversarial checks in Spanish.

**Josepho.** Mathematics, code and draft by ChatGPT (OpenAI, GPT-6 in Codex). A second instance of the same model performed an adversarial review. This is a research draft for independent review. There is no claim of a Lean verification of the new argument.
