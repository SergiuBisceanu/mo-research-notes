For total relator length, $f$ is **not computable**. It has Turing degree $\mathbf 0'$. For the two-symbol busy beaver function $S(n)$ (steps on a blank tape with $n$ working states),

$$
S(\lfloor cn\rfloor)\le f(n)\le S(\lceil Cn\rceil)
$$

for some $c,C>0$ and all large $n$. [Paper](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/papers/short-groups/paper.pdf) · [Lean proof](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/ShortGroups/FixedRules.lean#L123-L180)

I followed [Hamkins's suggestion](https://mathoverflow.net/questions/480631/function-related-to-length-of-group-presentations-is-it-computable#comment1251342_480631). Before running a program $p$, construct a presentation of length $n$ such that if $p$ halts at time $t$, the group is finite of order at least $t$. We can then stop watching $p$ after $f(n)$ steps.

In $\mathbf F_2[x]$ impose $x^{r+1}=0$ whenever $p$ halts within $r$ steps. A first halt at $t$ leaves the basis $1,x,\ldots,x^t$. One relation suffices, but we cannot tell when to stop looking for it.

Instead let long words do the checking. Replace powers of $x$ by words. A word survives if no sequence of length-preserving substitutions exposes a subword declared zero. Repeat $p$ along the word, using a binary counter to keep our place.

Group letters into blocks, read each block as a single letter, and repeat. Each time, double both the number of signs visible and the time allowed. A letter that sees all of $p$ and detects a halt is zero.

To go from $h$ to $2h$ steps, give each block $2^h$ cells and a stop sign. In $2h$ steps the head visits only $O(h)$ squares. Even writing out the tape after every step takes just $O(h^2)$ entries. Each new entry depends on just three above it.

![Checking one tape square](https://raw.githubusercontent.com/SergiuBisceanu/mo-research-notes/main/papers/short-groups/tape.png)

This leaves ample room to check the next level's rules. The key lemma, adapting [§2 of the periodic-group paper](https://github.com/openai/math/blob/main/preprints/An-infinite-finitely-presented-periodic-group-September-23-2026/paper.pdf), lets us undo unfinished checks and read any survivor one level up, losing at most two blocks at each end. Conversely, survivors expand to survivors.

![Complete blocks and a block without its ends](https://raw.githubusercontent.com/SergiuBisceanu/mo-research-notes/main/papers/short-groups/blocks.png)

If arbitrarily long words survived, they would do so at every fixed level. But if $p$ halts, eventually every letter sees the whole program and detects the halt.

Yet *one long word survives*. Take the last level with $h<t$ (or the bottom, where we omit the test). Cut both ends off an idle block. This level cannot detect the halt. A check for the next must start at cell $1$, which is missing. The remaining $2^h-1\ge 2h\ge t$ letters expand to a word whose prefixes are nonzero in distinct degrees.

Thus finitely many words span the algebra $R$ over $\mathbf F_2$, and $|R|\ge t$. Its [Steinberg group](https://arxiv.org/abs/0904.3153) $\operatorname{St}_5(R)$ is finite and contains $(R,+)$. Reusing names for short strings fits the $O(s\log s)$ bits of an $s$-state machine into $O(s)$ relator letters.

Conversely, seek a quotient of order $N$ and a list of $N$ words containing the identity and provably closed under right multiplication by signed generators. These give matching lower and upper bounds. A halting oracle decides which searches finish. For the upper bound, [encode](https://doi.org/10.1007/s00224-001-1052-0) the presentation in $O(n)$ states, run the search and wait another $N$ steps.
