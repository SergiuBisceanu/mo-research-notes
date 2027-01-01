Given a presentation of a finite group we can compute its order. Its length alone gives no computable upper bound.

Let $f(n)$ be the largest finite order obtainable with $n$ relator letters or fewer. Let $S(n)$ be the longest halting run on a blank tape of a two-symbol machine with at most $n$ working states. For some integer $C$ and every $n\ge1$,

$$
 S(n)\le f(Cn),\qquad f(n)\le S(Cn).
$$

Both functions have Turing degree $\mathbf 0'$. Either one lets us decide which programs halt, and knowing which programs halt lets us compute both functions. The same comparisons hold if we take the maximum over perfect groups. [Paper](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/papers/short-groups/paper.pdf) · [State bounds in Lean](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/ShortGroups/FixedRules.lean#L256-L278) · [Turing equivalence in Lean](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/ShortGroups/BeaverDegree.lean#L127-L179)

**One long word.** Encode the $2n$ transitions of an $n$-state machine in $O(n\log n)$ bits as a program $p$ for a fixed universal machine. Each simulated step takes at least one step. Following [Hamkins](https://mathoverflow.net/questions/480631/function-related-to-length-of-group-presentations-is-it-computable#comment1251342_480631), we seek a presentation in $Cn$ letters with

$$
 p\text{ halts at }t \quad\Longrightarrow\quad t\le |G_p|<\infty.
$$

Then $f(Cn)$ tells us how long to run $p$. The presentation must be given before we know $t$.

We shall embed the additive group of an algebra in $G_p$ in such a way that $G_p$ is finite whenever the algebra is. With infinitely many relations we could simply impose in $\mathbf F_2[x]$

$$
 x^{r+1}=0\quad\text{if }p\text{ halts within }r\text{ steps}.
$$

Each test is finite. A first halt at $t$ leaves the basis $1,x,\ldots,x^t$. The last nonzero power could just as well be $x^M$ for any $M\ge t$.

Replace powers by words. If $p$ halts at $t$, we want every sufficiently long word to vanish and one word of length $t$ to survive. Its $t+1$ prefixes will take the place of the powers above.

Allow relations $u=0$ and $u=v$ with $|u|=|v|$. Join two words whenever a substitution takes one to the other. Each component contributes one basis vector unless it contains a word with a forbidden factor. Thus to prove vanishing we need *one* path to a forbidden factor. For nonvanishing we must consider *every* path.

We shall use a fixed finite alphabet and fixed relations on one or two letters. Each letter carries an input symbol unchanged by substitutions. The program enters only through the sequence of permitted symbols.

**Doubling the time.** Use the word itself as tape. When $p$ runs forever we want arbitrarily long nonzero words. Writing $p$ just once at the left would then give arbitrarily long nonzero factors on blank tape, available even to a program halting at once. Repeat the input with period $\sharp\,p\,1\,0\cdots0$. Strip off the trailing zeros and the last $1$ to recover $p$.

At width $h$ a letter reads $h$ input symbols. If it sees a whole program halting within $h$ steps, declare it zero. At the initial width $H$ we prescribe only the first symbol and omit this test.

Use $h$ bits to number $2^h$ cells. These and an end marker form one letter of width $2h$. Take one input symbol from each of the first $2h$ cells, always the first symbol of its window. Even writing out the entire tape at each of the $2h$ steps takes only $O(h^2)$ squares.

Following [the periodic-group construction](https://github.com/openai/math/blob/main/preprints/An-infinite-finitely-presented-periodic-group-September-23-2026/paper.pdf), we guess a computation verifying a proposed rule at width $2h$ and check its space-time diagram one square at a time. After the first row each square is determined by the three above it. Deciding one move takes polynomial time in $h$, so the whole diagram fits in the block for large $h$.

Only the rules at the initial width $H$ are written down. They let us carry out any one move at $2H$. This includes every step of a check at $4H$, since moving the head one place involves only two neighbours at $2H$.

The program deciding whether a move is legal may need to check a bit of its own text. Put that text on the first row twice, once as instructions and once as input. The program simply reads the bit from the second copy.

**Reading in jumps.** The next grouping reads only the starts of blocks. For blocks of nine cells and period $16$ these are $0,9,2,11,\ldots$. Put the delimiter at $0$, the first bit of $p$ at $9$, the second at $2$, and so on.

![Adjacent places and block starts](https://raw.githubusercontent.com/SergiuBisceanu/mo-research-notes/main/papers/short-groups/jumps.png)

In general pad to the least power of two $P\ge\max(16,|p|+2)$. Each grouping multiplies our step by $1+2^h$. These factors are odd and eventually all $1$ modulo $P$. Store the symbols in the order of the final walk. Even the early walks meet a delimiter exactly every $P$ steps. If two delimiters fit in a window of width $2h$, $P<2h\le 2^h$, so $P$ divides $2^h$ and the step has already stabilized. The program between them is therefore $p$.

**The [block lemma](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/ShortGroups/Transfer.lean#L365-L399).** Write $M_h$ for the supremum of nonzero word lengths compatible with the input. For $L=2^h+1$ we have

$$
 LM_{2h}\le M_h\le L(M_{2h}+4).
$$

For the left inequality expand each letter into an idle block. Follow *any* path of substitutions, reading the word after every move. With $ab=ba$ and $aa=0$, changing the last pair of $bab$ one letter at a time risks passing through $baa=0$.

![One bit switches both letters](https://raw.githubusercontent.com/SergiuBisceanu/mo-research-notes/main/papers/short-groups/tracks.png)

Keep both pairs on separate tracks. One bit selects the pair to read. Only a verified move can flip it. On deleting repetitions we therefore read a [path of legal substitutions](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/ShortGroups/Transfer.lean#L165-L194). A successful zero test exposes a forbidden factor in the word we read. A halt detected at width $h$ requires two delimiters, so $P<h$. Then every window at $2h$ sees it too. Hence a nonzero word expands to a nonzero word.

For the right inequality start with an arbitrary nonzero word. The numbering forces the blocks to line up. Discard at most two blocks per end to remove truncated checks. A head in the remaining word may be halfway through a check. A failed test blocks the forward move but leaves the head free to turn back. A head already *past* the test could get stuck on returning. We declare the state just beyond the failed test zero.

Thus in a nonzero word we can retrace every remaining check, leaving the selected bits in place. Read one letter per idle block. If this word vanished, we could perform the same substitutions and the final zero test on the blocks.

Unbounded lengths would persist at every width. But if $p$ halts, eventually every window sees the whole program and the halt.

![The interior of an idle block](https://raw.githubusercontent.com/SergiuBisceanu/mo-research-notes/main/papers/short-groups/blocks.png)

Yet at the last width $h<t$ (or $H$ if $t\le H$) cells $2,\ldots,2^h$ of an idle block survive. The current test stops too soon or is omitted. No move is possible, since only the missing cell $1$ could start the next test. Expanding down to $H$ gives length at least $2^h-1\ge t$. If $p$ never halts, this works at every width.

**The algebra.** Count positions modulo $P=2^k$ in binary. Adjoin commuting idempotents $z_0,\ldots,z_{k-1}$. To select position $s$, form $e_s$ by multiplying the $z_i$ for the set bits of $s$ and the $1+z_i$ for the others. For a letter $a$ carrying symbol $\lambda$, impose

$$
 a z_i=\Big(z_i+\prod_{j<i}z_j\Big)a,\qquad
 D_\lambda a=a,\qquad D_\lambda=\sum_{w(s)=\lambda}e_s,
$$

where $w$ is the input table. The product is the carry. Bit $i$ flips precisely when all lower bits are set. Thus $e_s a=a e_{s+1}$, and $e_s a=0$ for a wrong symbol.

The elements $e_s u$, one per nonzero word class $u$ and permitted start $s$, form a basis for the resulting algebra $R$. Moving the bits left proves spanning. For independence, represent $e_s u$ by the matrix with $u$ in position $(s,s+|u|)$ and zeros elsewhere. Matrix multiplication concatenates paths with matching endpoints. If $p$ halts, $R$ is finite and our $t+1$ prefixes are independent by degree.

**The group.** The additive group has the desired size but needs at least $t+1$ generators. As an algebra $R$ needs only the alphabet and the $k$ counter bits. Take $G_p=\operatorname{St}_5(R)$, which contains $(R,+)$ and is [finite for finite $R$](https://arxiv.org/pdf/0904.3153#page=7). In this group

$$
 [x_{12}(u),x_{23}(v)]=x_{13}(uv).
$$

Taking $v=1$ and varying the indices writes every generator as a commutator, so $G_p$ is perfect. Naming a product by $z=[x,y]$ costs five letters $xyx^{-1}y^{-1}z^{-1}$, then one per use. [Lemma 8.1](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/papers/short-groups/paper.pdf) gives the presentation bound. For the free algebra we need only the unit and the generators in each root. Indeed

$$
 [x_{12}(u),[x_{23}(1),x_{35}(v)]]
   =[[x_{12}(u),x_{23}(1)],x_{35}(v)].
$$

Collapsing the inner commutator on each side shows that the product $uv$ can be formed through index $2$ or $3$ with the same result. Replacing $1$ by a word moves the cut as well. This is the induction in §22. The [Lean proof in rank five](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/ShortGroups/Algebra.lean) gives an explicit bound of $20000(1+r)^2+100s+20b$ letters for $r$ generators, $s$ arithmetic operations and $b$ outputs set to zero.

The counter costs $O(k^2)$ operations apart from the three sums $D_\lambda$. To form $D_\lambda$, mark the places where $\lambda$ occurs. Arrange these $P=O(n\log n)$ bits in rows. Rows of length $\log_2 P$ give $P$ possible patterns. Halving the length reduces this to $\sqrt P$ patterns and only doubles the number of rows. Round down to a power of two, so the high counter bits select a row and the low ones a column.

Take $P=256$ and $\lambda=1$. If the input starts with $\sharp\,110$, the first row is $0110$. Write $\rho_i$ for the selector of row $i$ and $\gamma_j$ for that of column $j$. Rows $0,3,6$ use the same sum $B=\gamma_1+\gamma_2$. Row $3$ contributes $\rho_3B=e_{13}+e_{14}$, selecting positions $13$ and $14$.

![Rows 0, 3 and 6 use the same sum](https://raw.githubusercontent.com/SergiuBisceanu/mo-research-notes/main/papers/short-groups/patterns.png)

Sharing prefixes of binary addresses gives all the selectors in $O(n)$ operations. Build the pattern sums in order of increasing subset size, adding one column to a sum already formed. Each row then needs one product and one sum. The cost in letters is

$
 O\left(k^2+\sqrt P+\frac{P}{\log_2 P}\right)=O(n).
$

**The reverse bound.** Given a presentation of length at most $n$, enumerate finite group tables with generating tuples satisfying the relators. Each gives a quotient. To prove the opposite inequality on orders, look for a representative of each entry, with the empty word for the identity, and proofs that appending any generator or inverse gives the indicated representative. Every word then equals one of the representatives. Enumerate tables, tuples, words and proofs together, since the search for a given quotient may never finish. For a finite group its own table will do. On success wait another $|G|$ steps and halt.

An unused generator gives a map onto $\mathbf Z$, so we need at most $n$ generator indices. To [print the presentation](https://doi.org/10.1007/s00224-001-1052-0), let one state per occurrence select the leaf for its generator in a shared binary tree. The walk to the root prints the index. Keep the occurrence number in unary on tape. At the root increment it and scan the marks along a chain of states to select the next occurrence. Including signs and relator boundaries, this takes $O(n)$ states.

Thus $S(Cn)$ bounds every successful search. Drop empty relators and number the generators consecutively. Only finitely many presentations remain. Run each search for that long and take the largest order. In the other direction $f(Cn)$ bounds every halting run of an $n$-state machine. Run all of them for that long and take the latest halt. In either direction an upper bound in place of the exact value works just as well.

For [Rauzy's variant](https://mathoverflow.net/questions/480631/function-related-to-length-of-group-presentations-is-it-computable#comment1252632_480631), [Theorem B](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/ShortGroups/TheoremB.lean#L20-L42) gives finitely presented residually finite $2$-groups with property (T), a uniform solution to the word problem and undecidable finiteness.
