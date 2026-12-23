For total relator length, $f$ is **not computable**. It has Turing degree $\mathbf 0'$, and for the two-symbol busy beaver function $S(n)$ counting steps,

$$
S(\lfloor cn\rfloor)\le f(n)\le S(\lceil Cn\rceil)
$$

for some $c,C>0$ and all large $n$. [Paper](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/papers/short-groups/paper.pdf) · [Lean proof](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/ShortGroups/FixedRules.lean#L123-L180)

I followed [Hamkins's suggestion](https://mathoverflow.net/questions/480631/function-related-to-length-of-group-presentations-is-it-computable#comment1251342_480631). Before running $p$, construct a presentation of length $n$ such that a halt at time $t$ gives a finite group of order at least $t$. Then we need only run $p$ for $f(n)$ steps.

In $\mathbf F_2[x]$ impose $x^{r+1}=0$ whenever $p$ halts within $r$ steps. A first halt at $t$ leaves the basis $1,x,\ldots,x^t$. One relation suffices, but we cannot tell when to stop looking for it.

To get a fixed finite set of rules, use several noncommuting variables. Monomials are words. Allow length-preserving substitutions and declare certain subwords zero. A word survives if no sequence of substitutions exposes a zero. Its prefixes then survive in distinct degrees.

Repeat $p$ along the word, using a binary counter to keep our place. Give each letter a window of $h$ signs. If it sees a complete copy of $p$, test it for $h$ steps. A halt makes the letter zero.

Now read a whole block as one letter, doubling both the window and the time allowed. The block itself supplies the workspace. With $h$ bits we can number $2^h$ cells, followed by a stop sign. Even writing down the tape after each of $2h$ steps takes only $O(h^2)$ entries, each determined by three just above it.

![Checking one tape square](https://raw.githubusercontent.com/SergiuBisceanu/mo-research-notes/main/papers/short-groups/tape.png)

The key lemma, adapting [§2 of the periodic-group paper](https://github.com/openai/math/blob/main/preprints/An-infinite-finitely-presented-periodic-group-September-23-2026/paper.pdf), lets us undo unfinished checks and read any survivor one level up, losing at most two blocks at each end. Conversely, survivors expand to survivors.

![Complete blocks and a block without its ends](https://raw.githubusercontent.com/SergiuBisceanu/mo-research-notes/main/papers/short-groups/blocks.png)

If arbitrarily long words survived, they would do so at every fixed level. But if $p$ halts, eventually every letter sees the whole program and detects the halt.

Yet *one long word survives*. Cut both ends off an idle block at the last $h<t$ (or the bottom, where we omit the test). This level cannot detect the halt, and the next check cannot start without cell $1$. The $2^h-1\ge 2h\ge t$ remaining letters expand to a survivor.

Thus finitely many words span the algebra $R$ over $\mathbf F_2$. Its additive group needs at least $t+1$ generators since the prefixes are independent. To exploit multiplication too, use the Steinberg group $\operatorname{St}_5(R)$. It contains $(R,+)$, is [finite for finite $R$](https://arxiv.org/abs/0904.3153), and satisfies the elementary matrix identities

$$
x_{12}(a+b)=x_{12}(a)x_{12}(b),\qquad
x_{13}(ab)=[x_{12}(a),x_{23}(b)].
$$

If $x,y$ name $x_{12}(a),x_{23}(b)$, we can name their commutator $z$ by adding the relator $xyx^{-1}y^{-1}z^{-1}$. That's five letters once, then one per use.

This pays off when we write the $O(s\log s)$ bits of an $s$-state machine in rows of $q$ bits, rounding $\frac{1}{2}\log_2 s$ down to a power of two. There are $O(s)$ rows but at most $2^q\le\sqrt s$ distinct patterns. Naming them all costs $O(\sqrt s\log s)=o(s)$ letters. Selecting each row's pattern by name costs $O(1)$ more per row, hence $O(s)$ letters in all.

Conversely, seek a quotient of order $N$ and a list of $N$ words containing the identity and provably closed under right multiplication by signed generators. These give matching bounds. A halting oracle decides which searches finish. For the upper bound, [encode](https://doi.org/10.1007/s00224-001-1052-0) the presentation in $O(n)$ states, run the search and wait another $N$ steps.
