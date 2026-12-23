For total relator length, $f$ is **not computable**. It has Turing degree $\mathbf 0'$ and, for some $c,C>0$ and all large $n$,

$$
S(\lfloor cn\rfloor)\le f(n)\le S(\lceil Cn\rceil),
$$

where $S$ counts steps in the two-symbol busy beaver problem. [Paper](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/papers/short-groups/paper.pdf) · [Lean proof](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/ShortGroups/FixedRules.lean#L123-L180)

[Hamkins's idea](https://mathoverflow.net/questions/480631/function-related-to-length-of-group-presentations-is-it-computable#comment1251342_480631) is to make $f(n)$ a deadline. Given $p$, construct a presentation of length $n$ whose group, if $p$ halts at time $t$, is finite of order at least $t$.

In $\mathbf F_2[x]$ impose $x^{r+1}=0$ whenever $p$ halts within $r$ steps. A first halt at $t$ leaves $1,x,\ldots,x^t$. The trouble is knowing when to stop looking for the relation.

Use noncommuting letters instead. A word *survives* if no length-preserving substitutions expose a subword declared zero. Every piece survives too, so we can't leave long stretches of blank tape.

Put $W=\sharp p1\,00\ldots0$ on a circle of $P=2^k$ places. A $k$-bit counter advances once per letter and wraps round. Even starting just after $\sharp$, we find a mark in the first $P$ signs and its successor in the next $P$. Strip the trailing zeros and final $1$ to recover $p$.

![Two periods for p = 110](https://raw.githubusercontent.com/SergiuBisceanu/mo-research-notes/main/papers/short-groups/periods.png)

Give each letter a window of $h$ signs. Group $2^h$ letters and a stop into one letter whose window takes the first signs of the first $2h$ letters. If it sees a whole program halting within $2h$ steps, it vanishes. Repeat, doubling $h$.

Grouping makes us read in jumps. At bottom width $H$, let counter value $i$ prescribe $W_{(1-2^H)i\bmod P}$. Successive width-$h$ letters then advance through $W$ by $1-2^h$, since

$$
(1-2^h)(1+2^h)=1-2^{2h}.
$$

The stride is odd, so marks are $P$ apart. Two marks require $P<2h\le 2^h$, hence the stride is already $1\bmod P$. We read the right program.

Mark the head's square with its state and the tape becomes a cellular automaton. The $O(h^2)$ squares recording $2h$ steps fit in the block. Fix the top row. A wrong square in the first wrong row has three *correct* squares above it, so a local test catches it.

![One local update](https://raw.githubusercontent.com/SergiuBisceanu/mo-research-notes/main/papers/short-groups/tape.png)

*Only the bottom rules are written down.* Adapting [§2 of the periodic-group paper](https://github.com/openai/math/blob/main/preprints/An-infinite-finitely-presented-periodic-group-September-23-2026/paper.pdf), use one polynomial-time rule checker $\mathcal A(h,r)$. A block verifies a guessed accepting run of $\mathcal A(2h,r)$ square by square. Even if $r$ is one step in a further check, we can verify that step alone.

Row zero needs $\mathcal A$'s text. Write $u[v]$ for $u$ with $v$ attached as quoted data. First write a checker $B$ which, given $x$, expects $x[x]$ there. Then set $\mathcal A=B[B]$. The second $B$ supplies $x$. Copying it verbatim and in quotes reconstructs $\mathcal A$ without calling it.

To avoid passing through $ad=0$ on the way from $ab$ to $cd$, store both pairs and switch one bit after a reversible check. A bad guess stops before a failed test. Put zero just beyond it, so any obstruction to retracing a check already kills the word.

Trim off checks cut short at the ends, losing at most two blocks per end. In a survivor we can undo the rest. The blocks spell a survivor since any path to zero upstairs could be replayed below. Conversely, survivors expand to survivors. Every switch is legal upstairs and any halt seen below is visible upstairs too.

![Whole blocks and the interior of one block](https://raw.githubusercontent.com/SergiuBisceanu/mo-research-notes/main/papers/short-groups/blocks.png)

Arbitrarily long survivors would persist at every fixed level. But once $h\ge\max(2P,t)$ above the bottom, every letter detects the halt.

Yet *one long word survives*. At the last $h<t$ (or the bottom, where we omit the test), cut both ends off an idle block. This level can't detect the halt and the next check needs cell $1$. The remaining $2^h-1\ge 2h\ge t$ letters expand to a survivor.

Take surviving word classes with a permitted starting position as a basis over $\mathbf F_2$. Concatenate when endpoints match, giving zero on a mismatch or a dead word. This finite algebra $R$ has $t+1$ independent prefixes in different degrees.

The Steinberg group $\operatorname{St}_5(R)$ contains $(R,+)$, is [finite for finite $R$](https://arxiv.org/abs/0904.3153), and satisfies $x_{13}(ab)=[x_{12}(a),x_{23}(b)]$. If $x,y$ name the two factors, $xyx^{-1}y^{-1}z^{-1}$ names their commutator $z$. Five letters once, then one per use.

For an $s$-state machine the counter table takes $O(s\log s)$ bits. Split it into rows of $q$ bits, rounding $\frac{1}{2}\log_2 s$ down to a power of two. Naming all $2^q\le\sqrt s$ patterns costs $O(\sqrt s\log s)=o(s)$ letters. One name per row gives $O(s)$ letters.

Conversely, seek a quotient of $G$ of order $N$ and $N$ words including $1$, provably closed in $G$ under appending signed generators. They represent every element, so $N\le |G|\le N$. For finite $G$ take $G$ itself and one word per element. A halting oracle selects the successful searches, giving $f(n)$.

To [print the presentation](https://doi.org/10.1007/s00224-001-1052-0), split its $O(n\log n)$ bits into $O(n)$ rows of $b=\lfloor\log_2 n\rfloor$ bits. Each row gets a state pointing into a shared binary tree of $2^{b+1}-1<2n$ states. The path from the chosen leaf to the root spells the row. Run the search, wait another $N$ steps and halt.
