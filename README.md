# A strictly increasing counterexample to MathOverflow 515847

Let $a_0,a_1,\ldots$ be positive integers. John C asked whether the following
two hypotheses guarantee that every sufficiently long prefix admits signs
whose sum has absolute value at most one. For each real $\lambda>1$, write
$d_\lambda(t)=\min_{k\in\mathbb Z}|t-k\lambda|$. The first hypothesis is
$\sum_{n\ge0}d_\lambda(a_n)=+\infty$ for all $\lambda>1$. The second is
$\limsup_{n\to\infty} a_n/(\sum_{i<n}a_i)<1$.
[MathOverflow question 515847](https://mathoverflow.net/questions/515847)

The conjecture is false. Take $a_0=2$ and append blocks $(x_j,x_j+1,2x_j+1)$
with $x_0=3$ and $x_{j+1}=3x_j+4$. The sequence is strictly increasing and
satisfies the hypotheses, with the ratio eventually at most $3/4$. For
every $j\ge0$, the minimum absolute signed sum of the first $1+3j$ terms
is exactly $2$.

## Proof

Let $S_j$ be the sum preceding block $j$. It satisfies $S_0=2$ and
$S_{j+1}=S_j+4x_j+2$, so $2x_j-S_j=4+6j$. The possible signed contributions
of block $j$ are $0,\pm2x_j,\pm2(x_j+1),\pm2(2x_j+1)$. The formal proof
uses induction on the number of complete blocks. A zero contribution
preserves the prefix bound by induction. A nonzero one has magnitude at
least $2x_j$ and exceeds the possible preceding magnitude $S_j$ by at
least $4$. Choosing $+,+,-$ in every block leaves the initial $2$.

Taking nearest lattice points for $x_j$ and $x_j+1$ and subtracting gives
$d_\lambda(x_j)+d_\lambda(x_j+1)\ge d_\lambda(1)>0$. Each block therefore
contributes a fixed positive lower bound to the partial sums for a fixed
$\lambda>1$. For the ratio, $3S_2\ge4x_2$ and the recurrence preserves
$3S_j\ge4x_j$ from that point. The denominators in block $j$ are
$S_j,S_j+x_j,S_j+2x_j+1$, which give the bound $3/4$ at each position.

## Relation to completeness

A signed sum of a prefix of total $S$ has the form $S-2t$, where $t$ is
a subset sum of that prefix. Thus the conjecture concerns the attainable
subset sums at the centre of every sufficiently long prefix. The
counterexample separates the two stated hypotheses from this central
coverage, even for distinct terms and with a quantitative ratio bound.
Fan's sufficient conditions for strong completeness combine lattice
divergence with a density hypothesis. Geneson obtains central prefix
intervals under a prior completeness hypothesis and a growth condition.
[Fan, Corollary 1.3](https://arxiv.org/html/2607.14071v7) ·
[Geneson, Theorem 2](https://arxiv.org/abs/2609.25107v1)

## Formalization

The checked declaration is `MO515847.disproof : ¬ MO515847.Conjecture`.
`Fin n → Bool` supplies one sign per term in the length-`n` prefix.
Indexing starts at zero. The ratio hypothesis requires a real constant
$c<1$ that bounds every sufficiently late ratio. This is equivalent to an
extended-real limsup below one. The first ratio has an empty preceding
sum, and the eventual bound depends only on later ratios.

`StatementAudit.lean` states the original conjecture with one-based indices,
minima over the lattice and over integer signs, and an extended-real limsup.
`MO515847Audit.sourceStatement_iff` proves both directions of its equivalence
with the Comparator statement, and `MO515847Audit.source_disproof` derives its
negation. The Solution proves the exact block-prefix minimum in
`MO515847.completed_prefix_minimum`. The refutation uses
`propext`, `Classical.choice` and `Quot.sound`.

Build with Lean 4.35.0 and the Mathlib revision in the Lake manifest.

```sh
lake exe cache get
lake build
lake comparator
```

The prior public version of this proof was a Lean 4.33.1 development
prepared for Ranbaixin with OpenAI Codex (GPT-6).
This project ports the proof to Lean's module system and supplies the statement
for Comparator. John C is credited as the proposer. The code in this project
is licensed under Apache-2.0.
[Prior formalization](https://github.com/Ranbaixin/open-math-agents/tree/d8379a2af668fd685a82bd3c0f4489c8212c5e76/research/mo-515847)
