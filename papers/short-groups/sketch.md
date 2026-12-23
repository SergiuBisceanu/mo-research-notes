For total relator length, $f$ is **not computable**. It has Turing degree $\mathbf 0'$ and satisfies

$$
S(\lfloor cn\rfloor)\le f(n)\le S(\lceil Cn\rceil)
$$

for some $c,C>0$ and all large $n$, where $S$ is the two-symbol busy beaver function counting steps. [Paper](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/papers/short-groups/paper.pdf) · [Lean proof](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/ShortGroups/FixedRules.lean#L123-L180)

I followed [Hamkins's suggestion](https://mathoverflow.net/questions/480631/function-related-to-length-of-group-presentations-is-it-computable#comment1251342_480631). Before running $p$, construct a presentation of length $n$ such that a halt at time $t$ gives a finite group of order at least $t$. Then we need only run $p$ for $f(n)$ steps.

In $\mathbf F_2[x]$ impose $x^{r+1}=0$ whenever $p$ halts within $r$ steps. A first halt at $t$ leaves the basis $1,x,\ldots,x^t$. One relation suffices, but we cannot tell when to stop looking for it.

With noncommuting variables, monomials are words and the word itself can do the checking. Allow length-preserving substitutions and declare certain subwords zero. A word survives if no sequence of substitutions exposes a zero. Its prefixes then survive in distinct degrees.

Repeat $p$ along the word, keeping our place with a binary counter. Each letter sees $h$ signs. If it sees a whole copy of $p$ and detects a halt within $h$ steps, it vanishes.

Group letters into blocks, read each block as one letter and repeat, doubling $h$ each time. The block itself supplies the workspace. With $h$ bits we can number $2^h$ cells, followed by a stop sign. Even recording all $2h$ steps takes just $O(h^2)$ entries since the head visits only $O(h)$ squares. Each new entry depends on three above it.

![Checking one tape square](https://raw.githubusercontent.com/SergiuBisceanu/mo-research-notes/main/papers/short-groups/tape.png)

The key lemma, adapting [§2 of the periodic-group paper](https://github.com/openai/math/blob/main/preprints/An-infinite-finitely-presented-periodic-group-September-23-2026/paper.pdf), gives fixed finite rules for undoing unfinished checks and reading a survivor one level up, losing at most two blocks at each end. Conversely, survivors expand to survivors.

![Complete blocks and a block without its ends](https://raw.githubusercontent.com/SergiuBisceanu/mo-research-notes/main/papers/short-groups/blocks.png)

If arbitrarily long words survived, they would do so at every fixed level. But if $p$ halts, eventually every letter sees all of $p$ and detects the halt.

Yet *one long word survives*. Cut both ends off an idle block at the last $h<t$ (or the bottom, where we omit the test). This level cannot detect the halt, and without cell $1$ the next check cannot start. The remaining $2^h-1\ge 2h\ge t$ letters expand to a survivor.

So finitely many words span the algebra $R$ over $\mathbf F_2$. Its additive group needs at least $t+1$ generators since the prefixes are independent. To use multiplication too, take the Steinberg group $\operatorname{St}_5(R)$. It contains $(R,+)$, is [finite for finite $R$](https://arxiv.org/abs/0904.3153), and satisfies

$$
x_{12}(a+b)=x_{12}(a)x_{12}(b),\qquad
x_{13}(ab)=[x_{12}(a),x_{23}(b)].
$$

If $x,y$ name $x_{12}(a),x_{23}(b)$, the relator $xyx^{-1}y^{-1}z^{-1}$ names their commutator $z$. Five letters once, then one per use.

Write the $O(s\log s)$ bits of an $s$-state machine in rows of $q$ bits, rounding $\frac{1}{2}\log_2 s$ down to a power of two. There are $O(s)$ rows but only $2^q\le\sqrt s$ possible patterns. Naming them all costs $O(\sqrt s\log s)=o(s)$ letters. Selecting a pattern by name costs $O(1)$ per row, hence $O(s)$ letters in all.

Conversely, given a presentation of $G$, enumerate finite quotients $Q$ and finite lists $W$ of words containing $1$, provably closed in $G$ under appending generators and their inverses. Then $|Q|\le |G|\le |W|$. Indeed, $G$ maps onto $Q$, and we can read any word one letter at a time without leaving the list. For finite $G$ the bounds meet at $Q=G$ with one word per element. A halting oracle tells us which searches finish, so we can take the maximum.

To print a presentation, use the [same dictionary idea](https://doi.org/10.1007/s00224-001-1052-0). Number the generators and split the $O(n\log n)$ bits into $O(n)$ rows of $b=\lfloor\log_2 n\rfloor$ bits. A chain of states reads the row number $i$ in unary and jumps to a leaf of a shared binary tree of depth $b$. Walking to the root prints row $i$, one bit per edge. That costs one state per row and $2^{b+1}-1<2n$ for the tree. Run the search until the bounds meet, wait another $|G|$ steps and halt.
