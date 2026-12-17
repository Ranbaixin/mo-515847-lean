# How large can the least absolute signed prefix sum be?

Ranbaixin · [Independent statements](Challenge.lean) · [Parameterized examples](FixedK.lean) · [Bounds](Bounded.lean) · [Sources and attribution](formalization.yaml)

Consider a sequence of nonnegative integers. Write $P_n=a_1+\cdots+a_n$, $P_0=0$, and

$$M_n=\min_{\epsilon_i\in\{-1,1\}}\left|\sum_{i=1}^n\epsilon_i a_i\right|.$$

One may choose fresh signs for each prefix. [MathOverflow 515847](https://mathoverflow.net/questions/515847) asks about an eventual bound of one under a growth condition and a lattice condition. The [previous entry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-12-000050&version=1) refutes that bound. Here we separate two quantifiers. **Every sequence satisfying the growth condition and having positive first term has its own finite bound. No finite eventual bound works across all admissible sequences**, even for strictly increasing ones with ratio limsup exactly one half.

## A. A prescribed minimum at every third prefix

For every positive integer $K$, begin with $K$ and append triples

$$(x_j,x_j+1,2x_j+1),\qquad x_0=K+1,\quad x_{j+1}=3x_j+2.$$

The sequence is strictly increasing. If $S_j=P_{1+3j}$ is the sum immediately before triple $j$, induction gives $x_j+1=(K+2)3^j$ and $2x_j-S_j=K+2+2j$. A triple contributes zero under the signs $(+,+,-)$. Any nonzero signed contribution has magnitude at least $2x_j$. Considering the last nonzero triple shows that the magnitude in that case exceeds $K$. Consequently $M_{1+3j}=K$ for every $j\ge0$.

For any real spacing $\lambda>1$, the distances of consecutive integers to $\lambda\mathbb Z$ add to at least the distance from 1 to that lattice, which is positive. Each triple supplies such a pair. Therefore the sum of distances diverges for each fixed spacing. Since $S_j/x_j\to2$, the successive term-to-preceding-sum ratios along the three positions tend to $1/2,1/3,1/2$. Taking $K=C+1$ defeats any proposed common eventual bound $C$.

## B. An exact test for a bound at all prefixes

For every nonnegative integer $C$, without a monotonicity hypothesis,

$$\big(\forall n\ge0,\ M_n\le C\big)\quad\Longleftrightarrow\quad
\big(\forall n\ge0,\ a_{n+1}\le P_n+C\big).$$

Necessity follows since the preceding terms can cancel at most $P_n$ of the next term. For sufficiency, inductively approximate every integer $t$ in $[-P_n,P_n]$ to within $C$ by a signed sum. To append $x=a_{n+1}$, symmetry lets us take $0\le t\le P_n+x$. If $t-x\ge-P_n$, approximate $t-x$ and append $+x$. Otherwise the signed sum $x-P_n$ lies above $t$ by at most $C$. The empty prefix starts the induction. Taking $t=0$ proves the bound.

If $a_1>0$ and $\limsup a_{n+1}/P_n<1$, then $a_{n+1}\le P_n$ eventually. The positive excesses on the finitely many earlier prefixes have a finite maximum after adjoining zero. This gives a bound for that sequence, with no lattice assumption.

## Map to the six compared theorems

The root namespace is `MO515847Extensions`. The comparison uses [comparator-prefix.json](comparator-prefix.json) with [PrefixSolution.lean](PrefixSolution.lean) importing both proof modules.

| Declaration | Mathematical content |
| --- | --- |
| `FixedK.source_fixed_K` | The explicit sequence, strict increase, positivity at positive indices, divergence for every spacing, exact ratio limsup and all prescribed prefix minima in A |
| `FixedK.no_uniform_final_bound` | No common eventual bound, even allowing the threshold to depend on the sequence |
| `signedSum_approx_of_excess_le` | Approximation of every integer in the signed interval, assuming the excess bounds in B |
| `signedMinimum_all_le_iff` | Equivalence in B for every nonnegative integer sequence and every natural bound |
| `source_signedMinimum_bounded` | A bound at all prefixes depending on the given sequence |
| `source_signedMinimum_limsup_lt_top` | Finiteness of the extended-real upper limit for that sequence |

The source-facing statements index terms from one. The witness has a dummy zero at index zero. The ratio at an empty denominator uses Lean division by zero and has no effect on the limsup. The two general excess lemmas index from zero, so `a n` there is the next entry after a prefix of length $n$. [SignedPrefixes.lean](SignedPrefixes.lean) relates Boolean signs to the minimum over integer signs. The minimum is attained on a finite set. The lattice distance is the infimum over all integer multiples.

## Provenance and scope

Daily knowledge suggested the parameterization of the earlier triple construction. The [original Lean counterexample and statement audit](https://github.com/Ranbaixin/mo-515847-lean/tree/dd776f869cee8a08d4c2be5f19201292b144317d) are reused unchanged as dependencies. The previous comparison selected only the refutation. Its witness and the new family have different recurrences.

For nondecreasing positive terms and $C\ge1$, the sufficient bound in B also follows from [Bruno and O’Shea, Theorem 2.1](https://arxiv.org/html/1010.5485v2#S2) with $r=1$ and $e=C-1$. The subset sums have gaps at most $C$, so some subset sum is within $C/2$ of the midpoint. Passing to signed sums doubles the error. The formal proof here works directly in the supplied order and includes $C=0$. We make no priority claim for the construction or the criterion.

OpenAI Codex assisted with the mathematics, Lean proofs, verification and exposition. Ranbaixin maintains this repository. The license is [Apache-2.0](LICENSE).

## Reproduction

Use the pinned Lean toolchain and Mathlib revision. From the root run

```sh
lake exe cache get
lake build PrefixSolution Challenge
lake comparator --config=comparator-prefix.json --paranoid
```

Only the independent challenge uses placeholders, one for each comparison. No solution module imports the challenge. The permitted axioms are propositional extensionality, classical choice and quotient soundness.
