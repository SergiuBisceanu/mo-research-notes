The function is **not computable**. Counting [total relator length](https://mathoverflow.net/questions/480631/function-related-to-length-of-group-presentations-is-it-computable#comment1252613_480631), it has Turing degree $\mathbf 0'$. If $S(n)$ is the longest finite run of a two-symbol machine with at most $n$ working states on a blank tape, then for suitable $c,C>0$ and all large $n$,

$$
 S(\lfloor cn\rfloor)\le f(n)\le S(\lceil Cn\rceil).
$$

Even the lower bound holds for perfect groups. Here are the [details](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/papers/short-groups/paper.pdf) and the [Lean proof](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/ShortGroups/FixedRules.lean).

[Hamkins](https://mathoverflow.net/questions/480631/function-related-to-length-of-group-presentations-is-it-computable#comment1251342_480631) suggested building $G_p$ infinite if program $p$ runs forever, finite of order at least $t$ if $p$ halts at time $t$. A bound on the order would tell us **how long to run the program**. [HJRW’s example](https://mathoverflow.net/questions/480631/function-related-to-length-of-group-presentations-is-it-computable#comment1251484_480631) $C_N\times(Q*Q)$, with $Q$ trivial precisely when $p$ halts, works for any prescribed $N$. The difficulty is that we must write the presentation before we know $t$.

A word of length $t$ already has $t+1$ prefixes. We want them distinct, yet **every sufficiently long word** should vanish if $p$ halts. Use reversible length-preserving substitutions and forbidden subwords. A word survives if no substitutions expose a forbidden subword. In the algebra over $\mathbf F_2$ identify the two sides of each rule and set forbidden words equal to zero. The surviving classes form a basis. All prefixes of a survivor survive, in different degrees.

The main step adapts [§2 of the periodic-group paper](https://github.com/openai/math/blob/main/preprints/An-infinite-finitely-presented-periodic-group-September-23-2026/paper.pdf). Each letter carries a fixed window of signs. A block of $L=2^h+1$ letters of width $h$ represents one letter of width $2h$, taking the first sign from each of its first $2h$ children.

At the bottom prescribe the first signs periodically. Pad $W=\sharp p1$ with zeros to a power-of-two length $P$. Each grouping multiplies the stride by $L$. These odd strides stabilize modulo $P$, say at $d$. Put $W_i$ at place $di\bmod P$. A window seeing two marks already reads in the right order, since $P<2h\le 2^h$ and all further multipliers are $1\bmod P$. Above the bottom, forbid a letter of width $w$ if it reads a complete program between marks and sees it halt within $w$ steps.

For words with the prescribed windows the construction gives two implications.

* A survivor upstairs expands to a survivor downstairs.
* A survivor of length $N$ downstairs gives one of length $r$ upstairs with $N\le L(r+4)$.

To check a substitution upstairs, keep both versions and guess a computation verifying the rule. A fixed-point program decides the rules at twice the width. Checking *one step* of its computation never requires running it. Only success can flip the bit selecting which version to read. A failed guess can be undone. A head found just beyond a failed test is forbidden. This lets us undo unfinished checks, losing at most two blocks at either end.

At any higher level of width at least $\max(2P,t)$ every admissible letter is forbidden. The second implication bounds all surviving lengths below. Conversely, take the last width $h<t$, or the bottom if there is none. Positions $2,\ldots,2^h$ of an idle block survive since no check can start there. This gives $2^h-1\ge 2h\ge t$ letters to expand. With no halt it works at every level.

A binary counter enforces the signs. The resulting algebra $R$ is spanned by surviving words with a starting place. A survivor $u$ fitting at $i$ stays nonzero, witnessed by the $(i,i+|u|)$ entry of its matrix on the circle. Take $G_p=\operatorname{St}_5(R)$. One root subgroup is $(R,+)$, and [Kassabov–Sapir, Lemma 17](https://arxiv.org/abs/0904.3153) gives finiteness for finite $R$.

Split each sign’s indicator table into rows of about $\frac{1}{2}\log_2 P$ bits. Precomputing every possible row once lets us specify the table in $O(\frac{P}{\log P})$ ring operations. Each costs bounded relator length. For instance $x_{12}(uv)=[x_{13}(u),x_{32}(v)]$ costs five letters with a new name on the left. An $s$-state machine needs $O(s\log s)$ bits, hence $O(s)$ letters.

Finally, search in parallel over $N$ for a quotient of order $N$ and $N$ words including the identity, provably closed under right multiplication by signed generators. Together they give the exact order. Up to renaming and erasing empty relators there are finitely many presentations to try, since unused generators force infinitude. A halting oracle decides which searches finish. A machine that [prints](https://doi.org/10.1007/s00224-001-1052-0) the $O(n\log n)$ presentation bits, runs the search and spends $N$ extra steps needs only $O(n)$ states.
