For total relator length, $f$ is **not computable**. It has Turing degree $\mathbf 0'$. For the two-symbol busy beaver function $S$ (steps versus states), there are $c,C>0$ with
$$
 S(\lfloor cn\rfloor)\le f(n)\le S(\lceil Cn\rceil)
$$
for all large $n$. The lower bound already holds for perfect groups. [Paper](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/papers/short-groups/paper.pdf) · [Lean proof](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/ShortGroups/FixedRules.lean#L146-L235)

Following [Hamkins](https://mathoverflow.net/questions/480631/function-related-to-length-of-group-presentations-is-it-computable#comment1251342_480631), construct from a program $p$ a presentation of length $n$ such that if $p$ halts at time $t$, the group is finite of order at least $t$. Then we need only run $p$ for $f(n)$ steps.

**The lower bound.** In $\mathbf F_2[x]$ impose $x^{r+1}=0$ whenever $p$ halts within $r$ steps. A first halt at $t$ leaves $1,x,\ldots,x^t$. One relation suffices, but we can't tell when to stop looking for it.

Use several letters, so the word itself supplies working space. Allow length-preserving substitutions and declare certain factors zero. We want *all sufficiently long words to vanish, yet one word of length $t$ to be nonzero*.

Every factor of a nonzero word is nonzero. To recover $p$ even with both ends missing, use a binary counter to repeat it with padding and one delimiter per period $P$, a power of two.

Start with input windows of width $H$ and double repeatedly. Group $2^h$ cells and an end marker into one letter of width $2h$. Read the first symbol of each of the first $2h$ cells. A complete program halting within $2h$ steps makes the new letter zero. The whole block is available for this test. Even the space-time diagram needs only $O(h^2)$ squares, each new square determined by the three above it.

![A local update](https://raw.githubusercontent.com/SergiuBisceanu/mo-research-notes/main/papers/short-groups/tape.png)

Successive blocks start $1+2^h$ places apart. Modulo $16$, jumping by $9$ gives $0,9,2,11,\ldots$ — one step plus a half turn. Undo the half turn in storage. In general store with stride $1-2^h$ since
$$
 (1-2^h)(1+2^h)=1-2^{2h},
$$
just the stride needed next. Odd strides keep delimiters $P$ apart. Two in a new window imply $P<2h\le 2^h$, so the stride is already $1$ modulo $P$.

![Reading every ninth entry](https://raw.githubusercontent.com/SergiuBisceanu/mo-research-notes/main/papers/short-groups/jumps.png)

Only the initial rules are written down. As in [§2 of the periodic-group paper](https://github.com/openai/math/blob/main/preprints/An-infinite-finitely-presented-periodic-group-September-23-2026/paper.pdf), each block checks a proposed accepting run of one polynomial-time algorithm deciding the next level's rules. A rule may describe a step of another check. Verifying that step alone never requires finishing the check.

There is a trap. With $ab=ba$ and $aa=0$, we have $aba=baa=0$, but $bab\ne0$. Try swapping the last two letters of $bab$, changing the final $b$ first. Halfway through we get the very same $baa$!

Keep $ab$ and $ba$ on separate tracks. Only a verified move can flip the bit selecting the track for *both* blocks.

![One switch for both blocks](https://raw.githubusercontent.com/SergiuBisceanu/mo-research-notes/main/papers/short-groups/tracks.png)

Each test is reversible. Failure blocks the forward move. Declare the state just beyond the obstruction zero, so in a nonzero word nothing can obstruct retracing a check.

Let $M_h$ be the supremum of nonzero word lengths compatible with the input. For $L=2^h+1$,
$$
 LM_{2h}\le M_h\le L(M_{2h}+4).
$$
On the left, expand a nonzero word into blocks. Every switch decodes to a legal substitution and any halt seen at width $h$ is seen at $2h$ too. On the right, trim at most two blocks per end (a check can span two), undo unfinished checks and decode. Any derivation of zero could be replayed in the blocks.

![Complete blocks and the interior of one block](https://raw.githubusercontent.com/SergiuBisceanu/mo-research-notes/main/papers/short-groups/blocks.png)

After a halt, sufficiently wide windows contain two delimiters and allow enough time. Thus eventually $M_h=0$, so $M_H<\infty$ at the initial width $H$.

Yet at the last width $h<t$ (or $H$ if $t\le H$), the interior of an idle block can't detect the halt. We omit the test at $H$, and the next check needs the missing cell $1$. Thus $M_H\ge 2^h-1\ge 2h\ge t$.

**The group.** Take nonzero word classes with permitted starts as a basis over $\mathbf F_2$. Concatenate, giving zero for mismatched endpoints or vanishing words. For a halt at $t$ this algebra $R$ is finite, with $t+1$ independent prefixes in different degrees.

The additive group alone needs at least $t+1$ generators. To recover multiplication put $X=I+uE_{12}$ and $Y=I+vE_{23}$. Only $XY$ picks up the cross term $uvE_{13}$, so
$$
 [X,Y]=XY(YX)^{-1}=I+uvE_{13}.
$$
The Steinberg group $\operatorname{St}_5(R)$ takes these identities as relations, contains $(R,+)$ and is [finite for finite $R$](https://arxiv.org/abs/0904.3153). By the short presentation in §17 we can charge by arithmetic operation. Naming a commutator costs five letters $xyx^{-1}y^{-1}z^{-1}$, then one per use.

To specify the counter table, split an $s$-state machine's $O(s\log s)$ bits into rows of $q$ bits, rounding $\frac{1}{2}\log_2 s$ down to a power of two. High and low counter bits select rows and columns. For instance, rows reading $1010$ all use the same sum $\gamma_0+\gamma_2$ selecting columns $0$ and $2$. Multiply by $\rho_i$ to restrict it to row $i$.

![One column sum used three times](https://raw.githubusercontent.com/SergiuBisceanu/mo-research-notes/main/papers/short-groups/patterns.png)

Naming all $2^q\le\sqrt s$ patterns costs $O(\sqrt s\log s)=o(s)$ letters. Sharing binary prefixes gives the selectors in $O(s)$ operations. Each row then costs one product and one sum, hence $O(s)$ letters altogether.

**Conversely**, given a presentation of $G$, seek a quotient of order $N$ and $N$ words including $1$, provably closed in $G$ under appending generators and inverses. They represent every element, so $N\le |G|\le N$. For finite $G$ take $G$ itself and one word per element. Unused generators force infinitude, so up to renaming and deleting empty relators the list is finite. A halting oracle selects the successful searches, giving $f(n)$.

To [print the presentation](https://doi.org/10.1007/s00224-001-1052-0), split its $O(n\log n)$ bits into $O(n)$ rows of $\lfloor\log_2 n\rfloor$ bits. One state per row points to a leaf in a shared binary tree of fewer than $2n$ states. The path to the root spells the row. Run the search, wait another $N$ steps and halt.
