For total relator length, $f$ is **not computable**. It has Turing degree $\mathbf 0'$. For the two-symbol busy beaver function $S(n)$ counting steps,

$$
S(\lfloor cn\rfloor)\le f(n)\le S(\lceil Cn\rceil)
$$

for some $c,C>0$ and all large $n$. [Paper](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/papers/short-groups/paper.pdf) · [Lean proof](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/ShortGroups/FixedRules.lean#L123-L180)

I followed [Hamkins's suggestion](https://mathoverflow.net/questions/480631/function-related-to-length-of-group-presentations-is-it-computable#comment1251342_480631). Before running a program $p$, construct a presentation of length $n$ such that a halt at time $t$ gives a finite group of order at least $t$. Then we need only run $p$ for $f(n)$ steps.

In $\mathbf F_2[x]$ impose $x^{r+1}=0$ whenever $p$ halts within $r$ steps. A first halt at $t$ leaves the basis $1,x,\ldots,x^t$. One relation suffices, but we cannot tell when to stop looking for it.

Now $x^r$ is a word on one letter. With several noncommuting variables, monomials are words and multiplication is concatenation. Impose relations $u=v$ with $|u|=|v|$, and $u=0$. A word survives if no sequence of substitutions exposes a subword declared zero. Its prefixes survive in distinct degrees.

Repeat $p$ along the word, using a binary counter to keep our place. Group letters into blocks and read each block as a letter. A letter sees $h$ signs and can test a complete copy of $p$ for $h$ steps. Each grouping doubles $h$. A detected halt makes the letter zero.

A block has $2^h$ cells and a stop sign, ample room to check $2h$ steps. Only $O(h)$ squares are visited, so the entire history takes $O(h^2)$ entries. Each new entry depends on just three above it.

![Checking one tape square](https://raw.githubusercontent.com/SergiuBisceanu/mo-research-notes/main/papers/short-groups/tape.png)

The key lemma, adapting [§2 of the periodic-group paper](https://github.com/openai/math/blob/main/preprints/An-infinite-finitely-presented-periodic-group-September-23-2026/paper.pdf), lets us undo unfinished checks and read any survivor one level up, losing at most two blocks at each end. Conversely, survivors expand to survivors.

![Complete blocks and a block without its ends](https://raw.githubusercontent.com/SergiuBisceanu/mo-research-notes/main/papers/short-groups/blocks.png)

If arbitrarily long words survived, they would do so at every fixed level. But if $p$ halts, eventually every letter sees all of $p$ and detects the halt.

Yet *one long word survives*. At the last level with $h<t$ (or the bottom, where we omit the test), cut both ends off an idle block. This level cannot detect the halt, and the next check cannot start without cell $1$. The remaining $2^h-1\ge 2h\ge t$ letters expand to a survivor.

So finitely many words span the algebra $R$ over $\mathbf F_2$. Its additive group needs at least $t+1$ generators since the prefixes are independent. To use multiplication too, recall that the elementary matrices $e_{ij}(a)=I+aE_{ij}$ satisfy

$$
e_{12}(a+b)=e_{12}(a)e_{12}(b),\qquad
e_{13}(ab)=[e_{12}(a),e_{23}(b)].
$$

Taking these identities and the usual commutations as defining relations gives the Steinberg group $\operatorname{St}_5(R)$. It contains $(R,+)$ and is [finite for finite $R$](https://arxiv.org/abs/0904.3153). Naming a product costs five letters per position. Reusing names for short strings fits the $O(s\log s)$ bits of an $s$-state machine into $O(s)$ letters.

Conversely, seek a quotient of order $N$ and a list of $N$ words containing the identity and provably closed under right multiplication by signed generators. These give matching bounds. A halting oracle decides which searches finish. For the upper bound, [encode](https://doi.org/10.1007/s00224-001-1052-0) the presentation in $O(n)$ states, run the search and wait another $N$ steps.
