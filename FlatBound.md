# The largest multiplicity of a flat multiperfect number is four

Private research note, December 12, 2026

Write $\sigma(N)$ for the sum of all positive divisors of $N$, including $N$ itself. Call $N$ flat if no odd prime occurs twice in its prime factorization. For example, $120=2^3\cdot3\cdot5$ is flat and its divisors sum to $360$, giving multiplicity 3.

**Theorem.** If $N$ is flat and $\sigma(N)=kN$ for an integer $k$, then $k\le4$. The maximum is attained.

Broughan and Zhou asked for an upper bound in [Section 5, page 9](https://cs.uwaterloo.ca/journals/JIS/VOL13/Broughan/broughan17d.pdf#page=9) of their 2010 paper. Their example $d_7$ on page 2 attains the bound. This argument answers the mathematical question as stated. Priority has not been established.

## Proof

Write $N=2^a\prod_{p\in S}p$ for a finite set of odd primes. By multiplicativity of the divisor sum on coprime factors,
$$
k\,2^a\prod_{p\in S}p=(2^{a+1}-1)\prod_{p\in S}(p+1).
$$

The key step is to change the value assigned to each prime on both sides of this integer identity. Choose the values so replacing $p$ by $p+1$ usually decreases the product, while every possible integer $k\ge5$ still has a large value.

Define $G(1)=1$ and extend the following weights completely multiplicatively, counting prime factors with repetition.

| Prime $p$ | 2 | 3 | 5 | 7 | 13 | Other primes |
|---|---:|---:|---:|---:|---:|---:|
| $G(p)$ | 2 | $5/2$ | $39/8$ | $51/8$ | $51/4$ | $p-1$ |

Each prime weight lies between 2 and the prime itself. Thus $1\le G(n)\le n$ for positive $n$. Also $G(k)\ge39/8$ for $k\ge5$. Indeed, a prime factor at least 5 suffices. Otherwise $k$ has only factors 2 and 3, so one of 6, 8 or 9 divides $k$. Their weights are $5,8,25/4$ respectively.

Applying $G$ to the identity and cancelling positive factors gives
$$
G(k)\le 2\prod_{p\in S} R(p),\qquad R(p)=\frac{G(p+1)}{G(p)}.
$$

**Small primes.** For odd primes below 103, the only values above 1 are the first five entries in the table. The last entry treats 127 separately.

| $p$ | 3 | 5 | 7 | 19 | 31 | 127 |
|---|---:|---:|---:|---:|---:|---:|
| $R(p)$ | $8/5$ | $40/39$ | $64/51$ | $13/12$ | $16/15$ | $64/63$ |

For a direct check, the other odd primes below 103 are 11, 13, 17, 23, 29, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97 and 101. Factor each successor and multiply its weights. For instance $G(14)=2(51/8)=G(13)$. Lean checks the entire finite range by kernel reduction.

**Large primes with an odd factor in their successor.** Suppose $p\ge103$ and $p+1=qm$ with $q$ an odd prime. Then $m\ge2$. If $q$ has its usual weight $q-1$, then
$$
G(p+1)\le(q-1)m=p+1-m\le p-1.
$$
For $q\in\{3,5,7,13\}$, the largest ratio $G(q)/q$ is $51/52$. Since $p+1\ge104$, we get $G(p+1)\le(51/52)(p+1)\le p-1$. In either case $R(p)\le1$.

**Powers of two.** If $p\ge103$ and $p+1=2^j$, then either $p=127$ or $j\ge11$, since 255, 511 and 1023 are composite. Set $B_j=2^j/(2^j-4)$ for $j\ge11$. This decreases toward 1. With $x=2^j$, we have
$$
R(p)=\frac{x}{x-2}\le\frac{x-2}{x-4}=\frac{B_j}{B_{j+1}},
$$
since $(x-2)^2-x(x-4)=4$. Distinct primes give distinct exponents. Filling gaps with factors at least 1 makes this finite product telescope, giving at most $B_{11}=512/511$. This step requires no hypothesis about how many Mersenne primes exist.

Every prime in the table occurs at most once. Consequently
$$
G(k)\le2\cdot\frac85\cdot\frac{40}{39}\cdot\frac{64}{51}\cdot\frac{13}{12}
\cdot\frac{16}{15}\cdot\frac{64}{63}\cdot\frac{512}{511}
=\frac{1073741824}{221648805}<\frac{39}{8}.
$$
This rules out $k\ge5$.

Finally $N=2^8\cdot3\cdot5\cdot7\cdot19\cdot37\cdot73=1,379,454,720$ has divisor sum $511\cdot4\cdot6\cdot8\cdot20\cdot38\cdot74=5,517,818,880=4N$. This proves sharpness.

## Checks and unsuccessful approaches

- Bounding each ordinary factor $(p+1)/p$ independently loses the condition that the final ratio is integral. Even taking $2^8$ and every odd prime through 73 gives a ratio greater than 5, with a nonzero remainder on division.
- The simpler weights $G(2)=2$ and $G(p)=p-1$ for every odd prime fail to separate 5. They give $G(5)=4$, while the factor 2 and the contribution from 3 alone already give an upper estimate of 4 before including 7. The adjusted weights raise the threshold and limit the exceptional factors.
- Reducing infinitude to a sufficient condition involving infinitely many Mersenne primes leaves an unproved premise. The proof above instead bounds the total contribution of any finite selection.
- FlatChecks.js covers every subset of the 20 odd primes up to 73 with exponents $0\le a\le24$. It excludes a candidate immediately if its divisor sum has too few factors of 2. The 26,214,400 candidates yield one ratio of 1, three of 2, four of 3 and one of 4. This search tests examples independently of the proof.

## Formal verification and scope

Lean v4.37.0-rc2 with Mathlib at https://live.lean-lang.org/ accepted FlatBound.flat_bound and FlatBound.sharp. Both axiom reports listed only propext, Classical.choice and Quot.sound. The source uses Mathlib's sigma 1 and proves its product formula for this family. The two final print commands reproduce the audits.

The browser export session disconnected after checking. The accompanying source was reconstructed from the editor inputs and matches the checked character and line counts. A separate recompile of the saved copy is outstanding.

The [Left to Solve protocol](https://lefttosolve.com/join.txt) requires the exact assigned statement for official verification. The assigned OEIS A007691 question asks about infinitude of multiperfect numbers. The present theorem restricts the multiplicity of numbers with squarefree odd part. It neither counts them nor bounds numbers with repeated odd prime factors. No project checker verdict or publication is claimed.

Reference. Kevin A. Broughan and Qizhi Zhou, “Divisibility by 3 of Even Multiperfect Numbers of Abundancy 3 and 4,” Journal of Integer Sequences 13 (2010), Article 10.1.5, Definition 1 and Section 5.
