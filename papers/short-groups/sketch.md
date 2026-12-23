For total relator length, $f$ is **not computable**. It has Turing degree $\mathbf 0'$. Writing $S(n)$ for the longest halting time on a blank tape among two-symbol machines with at most $n$ working states, we have, for some $c,C>0$ and all large $n$,

$$
S(\lfloor cn\rfloor)\le f(n)\le S(\lceil Cn\rceil).
$$

The lower bound holds even for perfect groups. [Paper](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/papers/short-groups/paper.pdf) · [Lean proof](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/ShortGroups/FixedRules.lean#L123-L180)

I used [Hamkins's idea](https://mathoverflow.net/questions/480631/function-related-to-length-of-group-presentations-is-it-computable#comment1251342_480631). Before running a program $p$, write down a presentation in $n$ relator letters such that if $p$ halts at time $t$, the group is finite of order at least $t$. Then **we can stop watching $p$ after $f(n)$ steps**.

Try it first for rings. In $\mathbf F_2[x]$ impose, for each $r\ge0$,

$$
x^{r+1}=0\quad\text{if }p\text{ halts within }r\text{ steps}.
$$

If $p$ runs forever we keep the whole ring. If it first halts at time $t$, the quotient has basis $1,x,\ldots,x^t$. At most one relation was needed, but we cannot tell when to stop looking for it.

The trick is to let **long words supply the space for their own tests**. Replace powers of $x$ by words, allow length-preserving substitutions and declare certain subwords zero. Putting $p$ at the left end won't do. A long stretch of blank tape is itself a word, and would survive even if $p$ halted.

So write $p$ periodically along the word. Group letters into blocks, read each block as a single letter, and repeat. Each grouping doubles both the number of program bits we can see and the number of steps we can check.

The hard part, adapting [§2 of the periodic-group paper](https://github.com/openai/math/blob/main/preprints/An-infinite-finitely-presented-periodic-group-September-23-2026/paper.pdf), is to do this with fixed local rules. A surviving word can be read one level up by undoing unfinished checks and trimming at most two blocks at each end. Thus once every block can detect the halt, all sufficiently long words vanish. Only finitely many words remain to span the algebra over $\mathbf F_2$.

Yet *one long word must survive*. Even before we allow $t$ steps, a block is already so long that cutting off both ends leaves at least $t$ letters. No check can start without the first cell. This piece survives even when expanded back into ordinary letters, giving $t+1$ nonzero prefixes of distinct degrees.

Pass from this algebra $R$ to its Steinberg group $\operatorname{St}_5(R)$. It contains $(R,+)$, and [finite rings give finite groups](https://arxiv.org/abs/0904.3153). By naming short strings once and reusing them we fit $m$ bits into $O(\frac{m}{\log m})$ relator letters. An $s$-state machine takes $O(s\log s)$ bits, hence $O(s)$ letters.

Conversely, search in parallel over $N$ for a quotient of order $N$ and a list of $N$ words containing the identity and provably closed under right multiplication by signed generators. These give matching lower and upper bounds. A halting oracle decides which searches finish. For the upper bound on $f$, [print](https://doi.org/10.1007/s00224-001-1052-0) the $O(n\log n)$ presentation bits with $O(n)$ states, run the search and wait another $N$ steps.
