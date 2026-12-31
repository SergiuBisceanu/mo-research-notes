A presentation of a finite group determines its order effectively. Its length alone gives no computable upper bound for the order.

Let $f(n)$ be the largest finite order obtainable with $n$ relator letters or fewer. Let $S(n)$ be the longest halting run on a blank tape of a two-symbol machine with at most $n$ working states. For some integer $C$ and every $n\ge1$,

$$
 S(n)\le f(Cn),\qquad f(n)\le S(Cn).
$$

Each function computes the other. In fact each has Turing degree $\mathbf 0'$. Its values let us decide which programs halt, and knowing which programs halt lets us compute its values. Both comparisons still hold for the maximum over perfect groups. [Paper](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/papers/short-groups/paper.pdf) · [State bounds in Lean](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/ShortGroups/FixedRules.lean#L256-L278) · [Turing equivalence in Lean](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/ShortGroups/BeaverDegree.lean#L127-L179)

**One long word.** Take an $n$-state machine $p$. As [Hamkins observed](https://mathoverflow.net/questions/480631/function-related-to-length-of-group-presentations-is-it-computable#comment1251342_480631), we would like a presentation in $Cn$ letters such that

$$
 p\text{ halts at }t \quad\Longrightarrow\quad t\le |G_p|<\infty.
$$

Then $f(Cn)$ tells us how long to run $p$. The problem is to write down the presentation before knowing $t$.

With infinitely many relations we could impose in $\mathbf F_2[x]$

$$
 x^{r+1}=0\quad\text{if }p\text{ halts within }r\text{ steps}.
$$

For each $r$ the test is finite. A first halt at $t$ leaves $1,x,\ldots,x^t$. We could equally well keep *more* powers, provided we keep only finitely many.

Replace powers by words. One nonzero word of length $t$ gives $t+1$ nonzero prefixes. We need some finite bound on the lengths of *all* nonzero words. The two requirements use opposite directions of the same lemma.

**Doubling the time.** Use the word itself as tape. Impose relations $u=0$ and $u=v$ with $|u|=|v|$. A word vanishes precisely when substitutions can expose a forbidden factor. Indeed, each connected component of the substitution graph contributes one basis vector unless it contains a forbidden factor. Every factor of a nonzero word is nonzero, so leaving $p$ at the left would leave long stretches of tape independent of $p$. Repeat the program periodically, with a delimiter.

At width $h$ a letter reads $h$ input symbols. If it sees a whole program halting within $h$ steps, declare it zero. At the initial width $H$ we prescribe only the first symbol and omit this test.

Use $h$ bits to number $2^h$ cells. These and an end marker form one letter of width $2h$. Take one symbol from each of the first $2h$ cells. Even the whole space-time diagram of $2h$ steps takes only $O(h^2)$ squares.

Following [the periodic-group construction](https://github.com/openai/math/blob/main/preprints/An-infinite-finitely-presented-periodic-group-September-23-2026/paper.pdf), use the spare space to check a computation deciding whether a proposed rule at width $2h$ is legal. Each new square is determined by the three above it. Only the rules at $H$ are written down. They let us carry out any legal move at $2H$. A check at $4H$ is a sequence of just such moves. Put the program text on the first row twice, once as instructions and once as input. Take the program to decide legality of a single move. It can check even a move concerning its own text, since it can read that text from the second copy.

**Reading in jumps.** The next grouping reads the first cells of successive blocks. For blocks of nine cells and period $16$ these are $0,9,2,11,\ldots$. Put the first program symbol at $0$, the second at $9$, the third at $2$, and so on.

![Adjacent places and block starts](https://raw.githubusercontent.com/SergiuBisceanu/mo-research-notes/main/papers/short-groups/jumps.png)

Generally, pad the period $P$ to a power of two. Each grouping multiplies our step by $1+2^h$. These factors are odd and eventually all $1$ modulo $P$. Store the symbols in the order of the final walk. Even the early walks meet a delimiter exactly every $P$ steps. As soon as two delimiters fit in a window, $P<2h\le 2^h$, so $P$ divides $2^h$ and the step has already stabilized. The program between them is therefore $p$.

**The [block lemma](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/ShortGroups/Transfer.lean#L365-L399).** Write $M_h$ for the supremum of nonzero word lengths compatible with the input. For $L=2^h+1$ we have

$$
 LM_{2h}\le M_h\le L(M_{2h}+4).
$$

For the left inequality expand each letter into an idle block. Follow *any* path of substitutions, reading the word after every move. With $ab=ba$ and $aa=0$, changing the last pair of $bab$ one letter at a time risks passing through $baa=0$.

![One bit switches both letters](https://raw.githubusercontent.com/SergiuBisceanu/mo-research-notes/main/papers/short-groups/tracks.png)

Keep both pairs on separate tracks. One bit selects the pair to read. Only a verified move can flip it. On deleting repetitions we therefore read a [path of legal substitutions](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/ShortGroups/Transfer.lean#L165-L194). Verifying a zero relation would expose a forbidden factor in the original word after those substitutions. A halt detected in a smaller window would be detected in every larger one. Hence a nonzero word expands to a nonzero word.

For the other inequality start with an arbitrary nonzero word. The numbering forces the blocks to line up. Discard at most two blocks per end to remove truncated checks. The remaining checks can be retraced. At a failed test we can turn back. The state just *beyond* the test, where we could get stuck on the way back, is forbidden. We recover one letter per block, giving a nonzero word since any proof of zero could be repeated on the blocks.

Thus arbitrarily long words would survive at every width. If $p$ halts, this is impossible. Eventually every window sees the whole program and the halt.

![The interior of an idle block](https://raw.githubusercontent.com/SergiuBisceanu/mo-research-notes/main/papers/short-groups/blocks.png)

Yet at the last width $h<t$ (or $H$ if $t\le H$) cells $2,\ldots,2^h$ of an idle block survive. The current test stops too soon or is omitted. Only the missing cell $1$ could start the next test. No move at all is possible. Expanding down to $H$ gives length at least $2^h-1\ge t$. If $p$ never halts, this works at every width.

**The group.** Put a binary counter between letters to record the position in the input. Use nonzero word classes with permitted starting positions as a basis over $\mathbf F_2$. Concatenate when endpoints match. The product is zero if they fail to match or if the concatenation vanishes. On halting the algebra $R$ is finite and the $t+1$ prefixes are linearly independent by degree.

The additive group already has the desired size, but needs at least $t+1$ generators. Take $G_p=\operatorname{St}_5(R)$, which contains $(R,+)$ and is [finite for finite $R$](https://arxiv.org/pdf/0904.3153#page=7). In this group

$$
 [x_{12}(u),x_{23}(v)]=x_{13}(uv).
$$

Naming a product by $z=[x,y]$ costs five letters $xyx^{-1}y^{-1}z^{-1}$, then one per use. [Lemma 8.1](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/papers/short-groups/paper.pdf) gives the presentation bound. For the free algebra we need only the unit and the generators in each root. Indeed

$$
 [x_{12}(u),[x_{23}(1),x_{35}(v)]]
   =[[x_{12}(u),x_{23}(1)],x_{35}(v)].
$$

Collapsing the inner commutator on each side shows that the product $uv$ can be formed through index $2$ or $3$ with the same result. Replacing $1$ by a word moves the cut as well. This is the induction in §22. The [Lean proof in rank five](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/ShortGroups/Algebra.lean) gives an explicit bound of $20000(1+r)^2+100s+20b$ letters for $r$ generators, $s$ arithmetic operations and $b$ outputs set to zero.

Split the $O(n\log n)$ input bits into rows of $\frac{1}{2}\log_2 n$ bits, rounded down to a power of two. There are at most $\sqrt n$ possible patterns. Name them all. The high counter bits select a row and the low ones a column. Every row reading $1010$, for instance, uses the same sum selecting columns $0,2$.

![Rows 0, 3 and 6 use the same sum](https://raw.githubusercontent.com/SergiuBisceanu/mo-research-notes/main/papers/short-groups/patterns.png)

Sharing prefixes of binary addresses gives all the selectors in $O(n)$ operations. Form the pattern sums in order of increasing subset size, adding one column to a sum already formed. Each row then needs one product and one sum. This costs $O(n)$ letters altogether.

**The reverse bound.** For a presentation of length at most $n$, search for an isomorphism to a finite group table. A generating tuple in the table satisfying the relators gives a quotient. To prove the reverse inequality, give one representative per table entry and proofs that appending each generator or inverse gives the indicated representative. Such a search succeeds for every finite group. On success wait another $|G|$ steps.

An unused generator forces infinitude, so we need at most $n$ generator indices. To [print the presentation](https://doi.org/10.1007/s00224-001-1052-0), let one state per occurrence select the leaf for its generator in a shared binary tree. The walk to the root prints the index. The sign and relator boundaries cost a constant number of states per occurrence. This takes $O(n)$ states.

Thus $S(Cn)$ bounds every successful search. Drop empty relators and number the generators. Only finitely many presentations remain. Run each search for that long and take the largest order. In the other direction $f(Cn)$ bounds every halting run of an $n$-state machine. Run all of them for that long and take the latest halt. In either direction an upper bound in place of the exact value works just as well.

For [Rauzy's variant](https://mathoverflow.net/questions/480631/function-related-to-length-of-group-presentations-is-it-computable#comment1252632_480631), [Theorem B](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/ShortGroups/TheoremB.lean#L20-L42) gives finitely presented residually finite $2$-groups with property (T), a uniform solution to the word problem and undecidable finiteness.
