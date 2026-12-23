For total relator length, $f$ is **not computable**. It has Turing degree $\mathbf 0'$ and satisfies

$$
S(\lfloor cn\rfloor)\le f(n)\le S(\lceil Cn\rceil)
$$

for some $c,C>0$ and all large $n$, where $S$ counts steps in the two-symbol busy beaver problem. [Paper](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/papers/short-groups/paper.pdf) · [Lean proof](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/ShortGroups/FixedRules.lean#L123-L180)

I followed [Hamkins's suggestion](https://mathoverflow.net/questions/480631/function-related-to-length-of-group-presentations-is-it-computable#comment1251342_480631). Before running $p$, construct a presentation of length $n$ whose group, if $p$ halts at time $t$, is finite of order at least $t$. We can stop watching $p$ after $f(n)$ steps.

In $\mathbf F_2[x]$ impose $x^{r+1}=0$ if $p$ halts within $r$ steps. A first halt at $t$ leaves $1,x,\ldots,x^t$ as a basis. One relation suffices, but we cannot tell when to stop looking for it.

With noncommuting variables, monomials are words. Allow length-preserving substitutions and declare certain subwords zero. A word survives if no sequence of substitutions exposes a zero. Its prefixes survive in distinct degrees.

Repeat $p$ along the word, keeping our place with a binary counter. Each letter sees $h$ signs and tests any complete copy of $p$ for $h$ steps. A halt makes the letter zero.

Group $2^h$ cells and a stop sign into one letter and repeat, doubling $h$. The block supplies the workspace. Recording $2h$ steps on $O(h)$ tape squares takes only $O(h^2)$ entries, each new one determined by three above it.

![Checking one tape square](https://raw.githubusercontent.com/SergiuBisceanu/mo-research-notes/main/papers/short-groups/tape.png)

*Only the bottom rules are written down.* Following [§2 of the periodic-group paper](https://github.com/openai/math/blob/main/preprints/An-infinite-finitely-presented-periodic-group-September-23-2026/paper.pdf), make the width an input. One program $\mathcal A(h,r)$ decides whether rule $r$ is legal at width $h$. A block checks a guessed accepting run of $\mathcal A(2h,r)$ square by square using the same finite transition table.

Now $r$ might itself be *one step* in checking a rule at width $4h$. We can verify that the head moved correctly without finishing that check. The fixed-point trick gives $\mathcal A$ its own text to check the first row. Reading a bit of code requires no recursive call. The computation takes polynomial time in $h$, so its history fits.

Suppose $ab\leftrightarrow cd$ and $ad=0$. Changing $b$ first would kill $ab$. Store both pairs and use one bit to select which to read. Only a verified move can flip it.

One path to zero kills a word, so a wrong guess must be harmless. Make each step reversible. A failed test blocks passage, and we put the zero just *beyond* it. A bad guess can turn back safely. Run a half-finished check backwards. If a failed test bars the way, we are already at zero.

Each check uses at most two blocks. Trim off any checks cut short at the ends. In a survivor we can undo the rest. The blocks spell a survivor one level up, since any path to zero upstairs could be replayed below.

Conversely, *survivors expand to survivors*. Starting with idle blocks, every change of reading is legal upstairs. A verified zero would also be a zero upstairs, and any halt seen below is visible at twice the width.

![Complete blocks and a block without its ends](https://raw.githubusercontent.com/SergiuBisceanu/mo-research-notes/main/papers/short-groups/blocks.png)

If arbitrarily long words survived, they would do so at every fixed level. But if $p$ halts, eventually every letter sees the whole program and detects the halt.

Yet *one long word survives*. Cut both ends off an idle block at the last $h<t$ (or the bottom, where we omit the test). This level cannot detect the halt, and without cell $1$ the next check cannot start. The remaining $2^h-1\ge 2h\ge t$ letters expand to a survivor.

So finitely many words with their starting positions span the algebra $R$ over $\mathbf F_2$. The independent prefixes force at least $t+1$ additive generators. To use multiplication too, take the Steinberg group $\operatorname{St}_5(R)$. It contains $(R,+)$, is [finite for finite $R$](https://arxiv.org/abs/0904.3153), and satisfies

$$
x_{12}(a+b)=x_{12}(a)x_{12}(b),\qquad
x_{13}(ab)=[x_{12}(a),x_{23}(b)].
$$

If $x,y$ name $x_{12}(a),x_{23}(b)$, the relator $xyx^{-1}y^{-1}z^{-1}$ names their commutator $z$. Five letters once, then one per use.

Split the $O(s\log s)$ bits of an $s$-state machine into rows of $q$ bits, rounding $\frac{1}{2}\log_2 s$ down to a power of two. There are $O(s)$ rows but only $2^q\le\sqrt s$ patterns. Naming them all costs $O(\sqrt s\log s)=o(s)$ letters. One name per row brings the total to $O(s)$.

Conversely, given a presentation of $G$, enumerate finite quotients $Q$ and finite lists $W$ of words containing $1$, provably closed in $G$ under appending generators and their inverses. Then $|Q|\le|G|\le|W|$ since any word can be read one letter at a time without leaving the list. For finite $G$ the bounds meet with $Q=G$ and one word per element. A halting oracle tells us which searches finish, so we can take the maximum.

To [print the presentation](https://doi.org/10.1007/s00224-001-1052-0), split its $O(n\log n)$ bits into $O(n)$ rows of $b=\lfloor\log_2 n\rfloor$ bits. A chain of states reads the row number $i$ in unary and jumps to a leaf of a shared binary tree. The path to the root spells row $i$, one bit per edge. That costs one state per row and $2^{b+1}-1<2n$ for the tree. Run the search until the bounds meet, wait another $|G|$ steps and halt.
