For total relator length, $f$ is **not computable**. It has Turing degree $\mathbf 0'$. If $S(n)$ is the longest finite run from a blank tape of a two-symbol machine with at most $n$ working states, then for suitable $c,C>0$ and all large $n$,

$$
S(\lfloor cn\rfloor)\le f(n)\le S(\lceil Cn\rceil).
$$

The lower bound holds even for perfect groups. [Paper](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/papers/short-groups/paper.pdf) · [Lean proof](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/ShortGroups/FixedRules.lean#L123-L180)

The key is [Hamkins's suggestion](https://mathoverflow.net/questions/480631/function-related-to-length-of-group-presentations-is-it-computable#comment1251342_480631). From a program $p$ we construct a group $G_p$ which is infinite if $p$ runs forever, and finite of order at least $t$ if $p$ halts at time $t$. If the presentation uses $n$ letters, **we need only run $p$ for $f(n)$ steps**.

As HJRW and Hamkins observed, we must write the presentation before we know $t$. Now a word of length $t$ already has $t+1$ prefixes. To keep them distinct, work in an algebra over $\mathbf F_2$ with length-preserving substitutions and forbidden subwords set equal to zero. If no substitutions expose a forbidden subword, the word survives, and so do its prefixes, in distinct degrees.

The hard part is making *every sufficiently long word* notice a halt. Adapting [§2 of the periodic-group paper](https://github.com/openai/math/blob/main/preprints/An-infinite-finitely-presented-periodic-group-September-23-2026/paper.pdf), I encode $p$ periodically along the word. A block of $2^h+1$ letters of width $h$ represents one letter of width $2h$. A survivor expands to a survivor. Conversely, we can read a survivor one level up after losing at most two blocks at each end.

If $p$ halts, eventually every admissible letter sees the whole program and detects the halt. Setting these letters to zero bounds surviving lengths all the way down. Yet at the last width $h<t$ (or the bottom if necessary), deleting both ends of an idle block leaves $2^h-1\ge t$ letters on which no check can start. If $p$ runs forever, this works at every level.

Take $G_p=\operatorname{St}_5(R)$ for the resulting algebra. It contains $(R,+)$, and [finite rings give finite groups](https://arxiv.org/abs/0904.3153). Splitting $m$ bits into rows of about $\frac{1}{2}\log_2 m$ bits and building each possible row once costs $O(\frac{m}{\log m})$ relator letters. An $s$-state machine takes $O(s\log s)$ bits, hence $O(s)$ letters.

Conversely, search in parallel over $N$ for a quotient of order $N$ and $N$ words including the identity, provably closed under right multiplication by signed generators. Together they give the exact order. Up to renaming and erasing empty relators there are finitely many presentations to try, since unused generators force infinitude. A halting oracle decides which searches finish. For the upper bound, [print](https://doi.org/10.1007/s00224-001-1052-0) the $O(n\log n)$ presentation bits with $O(n)$ states, run the search and wait another $N$ steps.
