# Positive cycles of the Yolcu–Aaronson–Heule map $H$ have more than 1100 ascending blocks

**konan108** · Draft v0.1 · 8 December 2026

## Abstract

Yolcu, Aaronson and Heule reduce their Conjecture 4.14 to the convergence of the partial map $H(n)=3n/4$ for $n\equiv0\pmod 4$, $H(n)=(9n+1)/8$ for $n\equiv7\pmod 8$. A positive cycle of $H$ splits into $k$ blocks $B^{l_i}A^{j_i}$. We prove two short inequalities for every such cycle with minimum $m$: $(2^p-3^q)(m+1)<k\,2^p$, and $\log(x_{i+1}+1)\le(1+\lambda)\log(x_i+1)$ for consecutive block starts, with $\lambda=\log(9/8)/\log 8\approx0.0566$. Together they bound the total length by $p<c_1S_k\log_8(m+1)+1$, where $S_k=((1+\lambda)^k-1)/\lambda$. Combining this with Rhin's lower bound for $|p\log2-q\log3|$, the continued fraction of $\log_32$ and an exhaustive search for cycle minima up to $2^{X_0}$ gives: **no positive $H$-cycle has at most $K$ blocks**, with $K=919$ for $X_0=92$, $K=1102$ for $X_0=110$ and $K=1311$ for $X_0=126$. The previous exclusion bound is $409$ blocks (pseudonymous preprint [rS77], which also certifies a minimum size up to $983$ blocks). The block inequalities are elementary and suitable for formalisation in Lean; the remaining steps are a finite certificate.

## 1. Setting

Let $A(n)=3n/4$ for $n\equiv0\pmod4$ and $B(n)=(9n+1)/8$ for $n\equiv7\pmod8$; $H$ is undefined elsewhere ([YAH], Prop. 4.15). Conjecture 4.14 of [YAH] is equivalent to every positive $H$-orbit leaving the domain after finitely many steps; in particular it implies that $H$ has no positive cycle.

A positive cycle $x_0\mapsto\cdots\mapsto x_{n-1}\mapsto x_0$ has a cyclic word over $\{A,B\}$ with $a$ letters $A$ and $b$ letters $B$. Put
$$p=2a+3b,\qquad q=a+2b,\qquad \Delta=2^p-3^q,\qquad \delta=p\log2-q\log3=a\log\tfrac43-b\log\tfrac98 .$$
Since $A$ decreases and $B$ increases, $a,b\ge1$; the product formula below gives $\delta>0$. Group the word cyclically into maximal runs. A *block* is a maximal $B$-run followed by the maximal $A$-run after it, $B^{l_i}A^{j_i}$ with $l_i,j_i\ge1$. Let $k\ge1$ be the number of blocks, $x_i$ the value entering the $i$-th $B$-run (block start) and $y_i$ the value entering the following $A$-run.

**Lemma 0 (minimum at a block start).** The minimum $m$ of the cycle is a block start.

*Proof.* If the step out of $m$ were $A$, then $H(m)=3m/4<m$. If the step into $m$ were $B$ from $x$, then $m=(9x+1)/8>x$. So $m$ is entered by $A$ and left by $B$. $\square$

We number blocks cyclically so that $x_1=m$.

**Block arithmetic.** $B$ acts on $x+1$ by multiplication with $9/8$, and $A$ acts on $x$ by multiplication with $3/4$. Hence, with positive integers $u_i,v_i$,
$$x_i+1=8^{l_i}u_i,\qquad y_i+1=9^{l_i}u_i,\qquad y_i=4^{j_i}v_i,\qquad x_{i+1}=3^{j_i}v_i. \tag{1}$$
The divisibility $8^{l_i}\mid x_i+1$ holds because each of the $l_i$ consecutive $B$-steps needs its input $\equiv7\pmod8$; similarly for $4^{j_i}\mid y_i$.

## 2. Two block inequalities

**Lemma 1 (minimum bound).** $\displaystyle \frac{\Delta}{2^p}<\sum_{i=1}^k\frac{1}{x_i+1}\le\frac{k}{m+1}$, i.e. $\Delta\,(m+1)<k\,2^p$.

*Proof.* Going once round the cycle, $\prod(\text{step factors})=1$, with factor $3/4$ for $A$ and $\tfrac98(1+\tfrac1{9x})$ for $B$ with input $x$. Hence $3^q/2^p=\prod_B (1+\tfrac1{9x})^{-1}$. Inside the $i$-th $B$-run the inputs $x$ satisfy $9x+1=8\,H(x)$, so the product telescopes:
$$\prod_{\text{run } i}\Bigl(1+\frac1{9x}\Bigr)=\Bigl(\frac89\Bigr)^{l_i}\frac{y_i}{x_i}.$$
Therefore $3^q/2^p=\prod_{i=1}^k(1-t_i)$ with
$$t_i=1-\Bigl(\frac98\Bigr)^{l_i}\frac{x_i}{y_i}=1-\frac{(y_i+1)\,x_i}{(x_i+1)\,y_i}=\frac{y_i-x_i}{(x_i+1)\,y_i}\in\Bigl(0,\frac1{x_i+1}\Bigr),$$
using (1) for $(9/8)^{l_i}=(y_i+1)/(x_i+1)$. Since $1-\prod(1-t_i)\le\sum t_i$ for $t_i\in[0,1]$, we get $\Delta/2^p<\sum_i 1/(x_i+1)$, and $x_i\ge m$. $\square$

Lemma 1 is the block analogue of the bound $(9m+1)\Delta\le b\,2^p$ (Lean: `MinBound.closed_min_bound`). It replaces the letter count $b$ by the block count $k$.

**Lemma 2 (block growth).** $x_{i+1}+1\le y_i+1\le(x_i+1)^{1+\lambda}$ with $\lambda=\log(9/8)/\log8$.

*Proof.* By (1), $x_{i+1}=3^{j_i}v_i<4^{j_i}v_i=y_i$ and $y_i+1=(9/8)^{l_i}(x_i+1)$. As $u_i\ge1$, $8^{l_i}\le x_i+1$, so $(9/8)^{l_i}=(8^{l_i})^{\lambda}\le(x_i+1)^{\lambda}$. $\square$

**Theorem 1 (length bound).** Every positive $H$-cycle with $k$ blocks and minimum $m$ satisfies
$$m+1<\frac{k}{1-e^{-\delta}}\qquad\text{and}\qquad p=c_1b+\frac{2\delta}{\log(4/3)},\quad b\le S_k\log_8(m+1),$$
where $c_1=3+2\log(9/8)/\log(4/3)\approx3.8188$ and $S_k=\sum_{i=0}^{k-1}(1+\lambda)^i$.

*Proof.* The first claim is Lemma 1, because $\Delta/2^p=1-e^{-\delta}$. The identity for $p$ follows from $\delta=a\log\frac43-b\log\frac98$ and $p=2a+3b$. By (1), $l_i\le\log_8(x_i+1)$. By Lemma 2 and induction from $x_1=m$, $\log(x_i+1)\le(1+\lambda)^{i-1}\log(m+1)$. Summing over $i$ gives $b=\sum l_i\le S_k\log_8(m+1)$. $\square$

The exponent $\lambda\approx0.0566$ is what makes the method reach far. For the Collatz map, the analogous exponent is $\log(3/2)/\log2\approx0.585$.

## 3. From Theorem 1 to a finite check

**Hypothesis R (Rhin [Rh]).** For integers $p\ge2$, $q\ge1$: $|p\log2-q\log3|\ge p^{-13.3}$. (Rhin's estimate for $|u_0+u_1\log2+u_2\log3|$ with height $\max(|u_1|,|u_2|)$, here $u_0=0$ and $\max(p,q)=p$. Used as an explicit hypothesis, as in the Lean module `RhinBound`.)

**Hypothesis V$(X)$.** No positive $H$-cycle has minimum $m\le X$.

**Theorem 2.** Assume R and V$(X)$. Let $g_k(d)=k/(1-e^{-d})$. Suppose that for every $k\le K$ no lower best approximation $q'/p'$ of $\beta=\log_32$ (convergent or intermediate fraction with $q'/p'<\beta$) satisfies both
$$p'<c_1S_k\log_8 g_k(\delta')+1\qquad\text{and}\qquad g_k(\delta')>X+1,\qquad \delta'=p'\log2-q'\log3 .$$
Then $H$ has no positive cycle with at most $K$ blocks.

*Proof.* Take a cycle with $k\le K$ blocks. By V$(X)$, $m>X$, so Theorem 1 gives $1-e^{-\delta}<k/(X+1)$; hence $\delta<1$ is tiny and $2\delta/\log(4/3)<1$. Thus $p<c_1S_k\log_8(m+1)+1<c_1S_k\log_8 g_k(\delta)+1$, and $g_k(\delta)>m+1>X+1$.

*Reduction to best approximations.* $\delta=\log3\,(p\beta-q)$, so minimising $\delta>0$ over denominators $\le p$ is one-sided best approximation of $\beta$ from below. Every such minimiser is a convergent or an intermediate fraction ([Kh], Ch. II). So there is a listed $q'/p'$ with $p'\le p$ and $0<\delta'\le\delta$. As $g_k$ is decreasing, $p'\le p<c_1S_k\log_8g_k(\delta')+1$ and $g_k(\delta')\ge g_k(\delta)>X+1$, which the hypothesis excludes.

*Finiteness.* The list to check is finite. By R applied to the cycle itself, $g_k(\delta)\le k/(1-e^{-p^{-13.3}})<2k\,p^{13.3}$, so $p<c_1S_k\log_8(2kp^{13.3})+1$. This forces $p\le P_k$, an explicit bound, and only $p'\le P_k$ need be checked. $\square$

## 4. Computations

**Search for minima (V$(X)$).** We use the prefix sieve of [rS62]/[MV3] in a C implementation `hverify.c` (exact 256-bit arithmetic, no external libraries, OpenMP). It searches each dyadic level $s\in(2^{k-1},2^k]$ for forward orbit minima. A prefix $v$ is cut when $2^p-3^q>0$ and $2N(v)\le2^k(2^p-3^q)$; this follows from $2^pH^v(s)=3^qs+N(v)\ge2^ps$. At $2^p>2^k$ the unique candidate $r=-N\,3^{-q}\bmod2^p$ is followed exactly until it leaves the domain or drops below $r$. A cycle minimum would be a forward minimum that never does either.

*Validation.* The node, leaf and candidate counts are identical to the Python reference `verify_minima.py` for every level $k\le44$. Level 92 has 31 760 527 nodes, and there are 11 520 322 candidates in total for $k\le92$, identical to the earlier Python run. That run had been reproduced on a second machine and by an independent implementation.

| $X_0$ | open candidates | time (2 threads) |
|---|---|---|
| 92 | 0 | 13 s |
| 103 | 0 | 150 s |
| 110 | 0 | 622 s |
| 126 | *pending (local run, est. 1 h on 8 threads)* | |

So V$(2^{110})$ holds unconditionally (computationally; level 110 alone: 1.53·10^9 nodes, 7.4·10^7 candidates); V$(2^{92})$ is independently reproduced. Via the transfer $n\mapsto8n+1$, the verification in [rS186] would give V$(2^{126})$; we do not rely on it.

**Certificate (Theorem 2).** `kblock_cert.py` (mpmath, 600 digits) lists the lower best approximations of $\log_32$ up to $P_K$ (convergents and intermediate fractions). It checks the dominance property directly against brute force for $p\le2\cdot10^4$, and tests the two conditions for every $k\le K$.

| $X_0$ | largest $K$ | first critical pair ($k=K+1$) |
|---|---|---|
| 92 | 919 | $p'\approx1.93\cdot10^{25}$ |
| 100 | 1002 | |
| 103 | 1034 | $p'\approx1.33\cdot10^{28}$ |
| 110 | 1102 | |
| 120 | 1234 | |
| 126 | 1311 | |

**Corollary.** Under Hypothesis R, $H$ has no positive cycle with at most 1102 blocks. With V$(2^{126})$ the bound becomes 1311.

## 5. Formalisation status

Lemma 0, the arithmetic (1), Lemma 1 (integer form $\Delta(m+1)<k\,2^p$) and Lemma 2 are elementary statements about natural numbers and fit the existing Lean library (`trace_affine`, `MaxBound.trace_growth`, `B_block_le`, `MinBound`). Theorem 1 then needs only `Real.log` monotonicity and a geometric sum. The continued-fraction step and V$(X)$ remain external certificates; R is an explicit hypothesis. See `LEAN_AUFTRAG_BLOCKBOUND.md`.

## 6. Relation to prior work

- Steiner [St] excluded 1-cycles of the Collatz map. Simons and de Weger [SdW] excluded $m$-cycles for $m\le68$ via linear forms in logarithms, and Hercher [He] extended this to $m\le91$.
- $H$-cycles correspond to Collatz "dimer" cycles via $x=6n+1$; blocks correspond to dimer circuits. The pseudonymous preprint [rS77] excludes up to 409 circuits and certifies a minimum size up to 983; our Theorem 2 gives 407 blocks for $X_0=50$ and 412 for $X_0=51$, so 409 corresponds to a search bound of about $2^{50.3}$, which suggests the same mechanism with a smaller search bound.
- What is new here is (a) the explicit block inequalities (Lemma 1 with $k$ instead of $b$, Lemma 2 with the small exponent $\lambda$), with a self-contained proof; (b) an own verification to $2^{110}$, extendable to $2^{126}$; (c) the resulting bound $K\ge1102$, resp. $1311$.

*Limitations.* The result is conditional on R, a published but not formalised estimate, and on a computation. It says nothing about cycles with many blocks, and nothing about divergent orbits.

## References

- [YAH] E. Yolcu, S. Aaronson, M. J. H. Heule, An automated approach to the Collatz conjecture, J. Automated Reasoning 67 (2023); arXiv:2105.14697.
- [Rh] G. Rhin, Approximants de Padé et mesures effectives d'irrationalité, Progr. Math. 71 (1987), 155–164.
- [SdW] J. L. Simons, B. M. M. de Weger, Theoretical and computational bounds for m-cycles of the 3n+1 problem, Acta Arith. 117 (2005), 51–70.
- [St] R. P. Steiner, A theorem on the Syracuse problem, Proc. 7th Manitoba Conf. Numer. Math. (1977), 553–559.
- [He] C. Hercher, There are no Collatz m-cycles with m ≤ 91, J. Integer Seq. 26 (2023).
- [Kh] A. Ya. Khinchin, Continued Fractions, Ch. II (best approximations).
- [rS62], [rS77], [rS186] rStation Collatz papers 62, 77 (v2), 186 (v2).
- [MV3] konan108, internal report MATH-V3 (26 Nov 2026), `verify_minima.py`.
