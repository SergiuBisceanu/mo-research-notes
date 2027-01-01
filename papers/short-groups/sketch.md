Given a presentation of a finite group we can compute its order. The length of the presentation alone gives no computable upper bound.

Let $f(n)$ be the largest finite order obtainable with $n$ relator letters or fewer. Let $S(n)$ be the longest halting run on a blank tape of a two-symbol machine with at most $n$ working states. For some integer $C$ and every $n\ge1$,

$$
 S(n)\le f(Cn),\qquad f(n)\le S(Cn).
$$

The same holds for perfect groups. In either direction one value on the right suffices to compute the value on the left. Both functions have the Turing degree of the halting problem.

[Paper](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/papers/short-groups/paper.pdf) · [State bounds in Lean](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/ShortGroups/FixedRules.lean#L256-L278) · [Turing equivalence in Lean](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/ShortGroups/BeaverDegree.lean#L127-L179)

**One long word.** Encode the $2n$ transitions of an $n$-state machine in $O(n\log n)$ bits as a program $p$ for a fixed universal machine. Arrange that the simulation takes at least as long as the original run. Following [Hamkins](https://mathoverflow.net/questions/480631/function-related-to-length-of-group-presentations-is-it-computable#comment1251342_480631), we seek a presentation in $Cn$ letters with

$$
 p\text{ halts at }t \quad\Longrightarrow\quad t\le |G_p|<\infty.
$$

Then $f(Cn)$ tells us how long to run $p$. We must give the presentation before we know $t$.

We shall put the additive group of an algebra inside $G_p$, keeping $G_p$ finite whenever the algebra is. With infinitely many relations we could impose in $\mathbf F_2[x]$

$$
 x^{r+1}=0\quad\text{if }p\text{ halts within }r\text{ steps}.
$$

A first halt at $t$ leaves the basis $1,x,\ldots,x^t$. If we test only at powers of two, a halt at $13$ leaves $1,x,\ldots,x^{16}$. All we ask of the last surviving power $x^M$ is $t\le M<\infty$.

Pass from powers to words. We want *one* word of length $t$ to survive and *all* sufficiently long words to vanish. The prefixes of that one word will take the place of $1,x,\ldots,x^t$.

In the free associative algebra, $u=0$ forbids the factor $u$ and $u=v$ with $|u|=|v|$ permits substitution in either direction. Join words related by one substitution. With $ab=ba$ and $aa=0$, for instance,

$$
 aab\longleftrightarrow aba\longleftrightarrow baa,\qquad
 abb\longleftrightarrow bab\longleftrightarrow bba.
$$

The first component vanishes. The second gives one basis vector, as does each component free of forbidden factors. To prove vanishing we need *one* path to a forbidden factor. For nonvanishing we must consider *every* path.

We use a fixed finite alphabet and fixed rules on one or two letters. Each letter carries an input symbol unchanged by substitutions. Only the prescribed sequence of symbols depends on $p$.

**Doubling the time.** Use the word as tape. Every factor of a nonzero word is nonzero. If we wrote $p$ just once at the left, a nonhalting program would give arbitrarily long nonzero factors on blank tape, available even to a program halting at once. So we repeat the input. One period in reading order is $W=\sharp\,p\,1\,0\cdots0$. Between two delimiters strip off the trailing zeros and final $1$ to recover $p$.

Consider cells of widths $H,2H,4H,\ldots$ for a large fixed $H$. A cell of width $h$ has $h$ input symbols and $O(h)$ further bits. At $H$ prescribe just the first symbol. Above $H$ declare the cell zero if it sees a whole program halting within $h$ steps.

Use $h$ bits per cell to number $2^h$ consecutive cells. These and a marker form one cell at $2h$. Read its input from the first symbols of cells $1,\ldots,2h$. Even copying the tape at every step of the longer test uses only $O(h^2)$ squares.

Following [the periodic-group construction](https://github.com/openai/math/blob/main/preprints/An-infinite-finitely-presented-periodic-group-September-23-2026/paper.pdf), let the block verify *any* rule at $2h$. A fixed program decides membership in the rule table in time polynomial in $h$. Its space-time diagram therefore fits in the block. Guess the diagram and check one square at a time. After the first row each square is determined by the three above it.

Write down only the rules at $H$. They let us carry out any one move at $2H$. This includes every step of a check at $4H$, since moving the head one place involves only two neighbours at $2H$.

One such step may involve reading a bit of the checking program itself. Give the program an extra string argument $a$ from which to read that bit. Then take $a$ to be the program's own text. The first row contains the text twice, as instructions and as input.

**Reading in jumps.** The next grouping reads only the starts of blocks. For blocks of nine cells and period $16$ these are $0,9,2,11,\ldots$. Put the delimiter at $0$, the first bit of $p$ at $9$, the second at $2$, and so on.

![Adjacent places and block starts](https://raw.githubusercontent.com/SergiuBisceanu/mo-research-notes/main/papers/short-groups/jumps.png)

In general pad to the least power of two $P\ge\max(16,|p|+2)$. Measure the step $d_h$ between the first symbols of consecutive cells of width $h$ in the coordinates of $W$. Grouping multiplies this step by $1+2^h$. We would like it to become $1$ modulo $P$. The identity

$$
 (1+2^h)(1-2^h)=1-2^{2h}
$$

suggests taking $d_H=1-2^H$. Writing $w(s)=W_{(1-2^H)s\bmod P}$ at the outset gives $d_h\equiv1-2^h\pmod P$ throughout. In the example $d_3\equiv9$ and $d_6\equiv1\pmod{16}$.

The step is odd, so delimiters are exactly $P$ steps apart. If two fit in a window of width $2h$, then $P<2h\le 2^h$. Thus $P$ divides $2^h$ and the window already reads in steps of $1$. The program between the delimiters is $p$.

At $H$ prescribe $w$ periodically. Group the entire doubly infinite sequence of windows, choosing the origin freely at each stage. A word is compatible if its windows form a segment of one such sequence.

**The [block lemma](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/ShortGroups/Transfer.lean#L365-L399).** Write $M_h$ for the supremum of nonzero word lengths compatible with the input. For $L=2^h+1$ we have

$$
 LM_{2h}\le M_h\le L(M_{2h}+4).
$$

For the left inequality expand each letter of a nonzero word into an idle block, with no check in progress. Read the word after every move. Changing the last $ab$ of $bab$ to $ba$ one letter at a time risks passing through $baa=0$.

![One bit switches both letters](https://raw.githubusercontent.com/SergiuBisceanu/mo-research-notes/main/papers/short-groups/tracks.png)

Keep both pairs on separate tracks. The checking head carries one bit selecting which pair to read. Marks on neighbouring cells point towards the head. During verification both tracks and the proposed diagram stay fixed. Only success permits a switch.

On deleting repetitions we read a [path of legal substitutions](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/ShortGroups/Transfer.lean#L165-L194). A successful zero test exposes a forbidden factor in this word. If a cell detects a halt, its window contains two delimiters, so $P<h$. Every window at $2h$ then sees the halt too. Thus a nonzero word expands to a nonzero word.

Conversely, take an arbitrary nonzero word. The numbering forces the blocks to line up. Each check occupies at most two blocks, so discarding at most two per end removes all truncated checks.

To check a square, the head reads the relevant bits by adding them modulo two to its registers. A second reading undoes the first. A failed test prevents the head from advancing but leaves it free to turn back. A head already *past* the test would retrace its steps to the state just beyond it. We declare that state zero.

In a nonzero word, then, we can always return to idle blocks. Even after switching from $ab$ to $ba$ we are in the very state reached by starting with $ba$ and guessing $ab$ on the other track. The tests ignore which track is selected.

Read one letter per block. If the decoded word vanished, we could perform the same substitutions and the final zero test on the blocks.

It follows that unbounded lengths at $H$ would persist at every width. But if $p$ halts, eventually every window sees the whole program and the halt.

![The interior of an idle block](https://raw.githubusercontent.com/SergiuBisceanu/mo-research-notes/main/papers/short-groups/blocks.png)

Take the last width $h<t$, or $H$ if $t\le H$. Even if every complete block vanishes, its interior survives. The current test stops too soon or is omitted. Only the missing cell $1$ could start the longer test. Expanding down to $H$ gives length at least $2^h-1\ge 2h\ge t$. If $p$ never halts, this works at every width.

**The algebra.** To impose the input table $w$ remember where a word starts. For a letter $a$ carrying $\lambda$, draw an arrow $s\xrightarrow{a}s+1$ whenever $w(s)=\lambda$, counting modulo $P=2^k$. Represent a path with word $u$ from $s$ to $t$ by a matrix with the class of $u$ in entry $(s,t)$ and zeros elsewhere. For example,

$$
 (E_{12}a)(E_{23}b)(E_{34}c)=E_{14}\,abc.
$$

Multiplication concatenates paths with matching endpoints. Put $e_s=E_{ss}$ and let $a$ denote the sum of all arrows labelled $a$. A basis for the span $R$ of the path matrices consists of the $e_s u$, one per nonzero word class and permissible start. If $p$ halts, $R$ is finite and our $t+1$ prefixes are independent by degree.

We can replace the $P$ idempotents $e_s$ by $k$ diagonal matrices $z_i$ reading the bits of $s$. They commute and square to themselves. To recover $e_s$, multiply the $z_i$ for the ones of $s$ and the $1+z_i$ for the zeros. Impose

$$
 a z_i=\Big(z_i+\prod_{j<i}z_j\Big)a,\qquad
 D_\lambda a=a,\qquad D_\lambda=\sum_{w(s)=\lambda}e_s.
$$

The product is the carry. Bit $i$ flips when all lower bits are set. Thus $e_s a=a e_{s+1}$, and $e_s a=0$ for a wrong symbol. Moving the bits left gives precisely the spanning set above.

**The group.** The additive group of $R$ already has the desired size, but needs at least $t+1$ generators. As an algebra $R$ needs only the alphabet and the $k$ counter bits. For elementary matrices $t_{ij}(u)=1+uE_{ij}$ one computes

$$
 [t_{12}(u),t_{23}(v)]=t_{13}(uv).
$$

Keep the addition, commutation and product relations on formal generators $x_{ij}(u)$, $1\le i\ne j\le5$. The resulting Steinberg group $G_p=\operatorname{St}_5(R)$ may be larger than its matrix image. The map $x_{ij}(u)\mapsto t_{ij}(u)$ is injective on each copy of $(R,+)$, and $G_p$ is [finite for finite $R$](https://arxiv.org/pdf/0904.3153#page=7). Taking $v=1$ and varying the indices writes every generator as a commutator.

Naming a product by $z=[x,y]$ costs five letters $xyx^{-1}y^{-1}z^{-1}$, then one per use. To see why short relators suffice, start with the free algebra. In each root take just the unit and the algebra generators. Set their squares equal to $1$, impose the commutations and prescribe only multiplication by $1$. The key step of [§22](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/papers/short-groups/paper.pdf) is to deduce by induction

$$
 [x_{12}(u),[x_{23}(1),x_{35}(v)]]
   =[[x_{12}(u),x_{23}(1)],x_{35}(v)].
$$

Collapsing the inner commutators shows that we can form $uv$ through index $2$ or $3$ with the same result. Replacing $1$ by a word moves the cut as well. For $r$ generators, $s$ arithmetic operations and $b$ outputs set to zero the [Lean proof in rank five](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/ShortGroups/Algebra.lean#L17-L27) gives a bound of $20000(1+r)^2+100s+20b$ relator letters.

**The cost.** Only the sums $D_\lambda$ remain. Write the $P=O(n\log n)$ bits $[w(s)=\lambda]$ in rows. Rows of length $\log_2 P$ give $P$ possible patterns. Halving the length reduces this to $\sqrt P$ patterns and only doubles the number of rows. Round down to a power of two, so the high bits select a row and the low bits a column.

Take $P=256$ and $\lambda=1$. If the input starts with $\sharp\,110$, the first row is $0110$. Write $\rho_i$ for the selector of row $i$ and $\gamma_j$ for that of column $j$. In the figure rows $0,3,6$ use the same sum $B=\gamma_1+\gamma_2$. Row $3$ contributes $\rho_3B=e_{13}+e_{14}$, selecting positions $13$ and $14$.

![Rows 0, 3 and 6 use the same sum](https://raw.githubusercontent.com/SergiuBisceanu/mo-research-notes/main/papers/short-groups/patterns.png)

Sharing prefixes of binary addresses gives all selectors in $O(n)$ operations. Build the pattern sums in order of increasing subset size, adding one column to a sum already formed. Each row then needs one product and one sum. Including the $O(k^2)$ cost of the counter, the length is

$$
 O\left(k^2+\sqrt P+\frac{P}{\log_2 P}\right)=O(n).
$$

**The reverse bound.** Given a presentation of $G$ of length at most $n$, search for a finite group $Q$ given by a table and generated by elements satisfying the relators. This gives a quotient. At the same time seek representatives $w_q$ for the entries, with $w_1=1$, and proofs that appending any generator or inverse gives the prescribed representative. Then every word equals some $w_q$, so $|G|=|Q|$. Enumerate tables, tuples, words and proofs together. For a finite group its own table will do. On success wait another $|Q|$ steps and halt.

An unused generator gives a map onto $\mathbf Z$, so a finite group needs at most $n$ indices. To [print the presentation](https://doi.org/10.1007/s00224-001-1052-0), let one state per occurrence select the leaf for its generator in a shared binary tree. The walk to the root prints the index. Keep the occurrence number in unary on tape. Increment it and scan the marks along a chain of states to select the next occurrence. Including signs and relator boundaries, $O(n)$ states suffice.

Thus $S(Cn)$ bounds every successful search. After dropping empty relators and numbering generators consecutively there are only finitely many presentations to try. Run each search for that long and take the largest order. Conversely run all $n$-state machines for $f(Cn)$ steps and take the latest halt. An upper bound in place of either value works just as well.

For [Rauzy's variant](https://mathoverflow.net/questions/480631/function-related-to-length-of-group-presentations-is-it-computable#comment1252632_480631), [Theorem B](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/ShortGroups/TheoremB.lean#L20-L42) gives finitely presented residually finite $2$-groups with property (T), a uniform solution to the word problem and undecidable finiteness.
