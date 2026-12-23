Given a presentation of a finite group, I can compute its order. Given just the length, I can't even give a computable upper bound.

For total relator length, $f$ has Turing degree $\mathbf 0'$. For some $c,C>0$ and all large $n$,

$$
 S(\lfloor cn\rfloor)\le f(n)\le S(\lceil Cn\rceil),
$$

where $S(n)$ is the longest halting run of an $n$-state two-symbol machine on a blank tape. The lower bound holds already for perfect groups. [Paper](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/papers/short-groups/paper.pdf) · [Lean](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/ShortGroups/FixedRules.lean#L190-L243)

[Hamkins's suggestion](https://mathoverflow.net/questions/480631/function-related-to-length-of-group-presentations-is-it-computable#comment1251342_480631) works. From an $s$-state machine $p$ make a group in $O(s)$ letters which, if $p$ stops at time $t$, is finite of order at least $t$. One value of $f$ then tells us when we may stop watching $p$.

I'd like to impose in $\mathbf F_2[x]$

$$
 x^{r+1}=0\quad\text{if }p\text{ stops within }r\text{ steps}.
$$

Each power can decide its own fate. A first halt at $t$ leaves $1,x,\ldots,x^t$. The trouble is to say this with finitely many relations.

Use words as workspace. A word vanishes if length-preserving substitutions expose a forbidden factor. Every factor of a nonzero word is nonzero, so we can't leave $p$ at one end. Repeat it with a delimiter. Any two periods contain a whole copy.

Give a letter a window of $h$ input symbols. Group $2^h$ cells and a marker into one new letter. One symbol from each of the first $2h$ cells doubles the window. Use the *whole block* to check $2h$ steps. Even the space-time diagram needs only $O(h^2)$ squares.

Declare a letter of width $h$ zero if it sees a whole program halting within $h$ steps. Omit the test at the initial width $H$, where only the first input symbol is prescribed.

**Reading in jumps.** The first cells of successive blocks are $1+2^h$ places apart. Modulo $16$, jumping by $9$ gives $0,9,2,11,\ldots$, one step plus a half turn. Undo the half turn in storage.

![Reading every ninth entry](https://raw.githubusercontent.com/SergiuBisceanu/mo-research-notes/main/papers/short-groups/jumps.png)

The general trick is to cancel the two terms in $2^h$ by storing with stride $1-2^h$. Indeed,

$$
 (1-2^h)(1+2^h)=1-2^{2h}.
$$

That's the same prescription at twice the width. Pad the period $P$ to a power of two. Odd strides keep delimiters $P$ apart. Two in the new window imply $P<2h\le 2^h$, so $P\mid 2^h$. As soon as a whole program is visible we read it in order.

**Finitely many rules.** One algorithm decides whether a proposed rule is legal, given the width. As in [the periodic-group construction](https://github.com/openai/math/blob/main/preprints/An-infinite-finitely-presented-periodic-group-September-23-2026/paper.pdf), write down just the rules at the initial width $H$. These let a block check a space-time diagram of the algorithm approving a rule at $2H$. Each new square is determined by the three above it.

Now try $4H$. The check is a sequence of moves at $2H$, and we have just seen how to carry out *each one* at $H$. To approve one step of a checking head the algorithm need only inspect two adjacent cells. It need never finish that head's check.

Even the algorithm's own text can occur in the diagram. Give a template $B(x)$ its own text as $x$. It can print $B$ with $B$ attached as data without running the copy.

**Reading halfway through a check.** Take $ab=ba,\ aa=0$. We have $aba=baa=0$ but $bab\ne0$. Swap the last pair one letter at a time, changing the last $b$ first, and we'd pass through $baa=0$!

Keep $ab$ and $ba$ on separate tracks. One bit selects the reading of *both* blocks. Only a verified move can flip it. We may even guess $aa$ on the other track. We can never switch to it.

![One switch for both blocks](https://raw.githubusercontent.com/SergiuBisceanu/mo-research-notes/main/papers/short-groups/tracks.png)

Let $M_h$ be the supremum of nonzero lengths compatible with the input. For $L=2^h+1$,

$$
 LM_{2h}\le M_h\le L(M_{2h}+4).
$$

For the left inequality expand a nonzero word into blocks. Follow *any* path, reading the word after every move. Cross out consecutive repetitions. Only the switches remain, each a legal substitution. A verified zero would therefore give a path to zero in the original word. So would a halt detected by a finer cell, since every wider window would detect it too. This is the [projection argument](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/ShortGroups/Transfer.lean#L165-L194).

For the right inequality start with an arbitrary nonzero word. Trim at most two blocks per end, since a check can span two. Each test is reversible. On failure the forward move is missing, so we can retreat. Declare the state just *beyond* the missing move zero. That state is unreachable from the start, and now even a check found halfway through a nonzero word can be retraced. Decode the remaining blocks. Any proof of zero there could be replayed in the blocks.

![The interior of a block](https://raw.githubusercontent.com/SergiuBisceanu/mo-research-notes/main/papers/short-groups/blocks.png)

If $p$ stops, at width $h>H$ with $h\ge\max(2P,t)$ every window sees the program and has time to see it stop. Thus $M_h=0$. Lengths are therefore bounded all the way down.

Yet at the last width $h<t$ (or $H$ if $t\le H$), cut both ends off an idle block. The current test runs out of time (at $H$ we omit it). The next one can't start without cell $1$. This gives a nonzero word of length $2^h-1\ge t$, which we can expand back down. If $p$ runs forever we can do this at *any* width.

**The group.** Put a binary counter between letters to record our place in the periodic input. Take nonzero word classes with permitted starts as a basis over $\mathbf F_2$. Concatenate when endpoints match, giving zero otherwise. On halting we get a finite algebra $R$ with $t+1$ independent prefixes in different degrees.

Presenting $(R,+)$ would cost at least $t+1$ generators. Use $\operatorname{St}_5(R)$, which contains it and is [finite for finite $R$](https://arxiv.org/abs/0904.3153). Put $X=I+uE_{12}$ and $Y=I+vE_{23}$. Only $XY$ picks up the term $uvE_{13}$. The Steinberg relation is

$$
 [x_{12}(u),x_{23}(v)]=x_{13}(uv).
$$

Naming a product by $z=[x,y]$ costs five letters $xyx^{-1}y^{-1}z^{-1}$, then one per use.

Split the $O(s\log s)$ input bits into rows of $\frac{1}{2}\log_2 s$ bits, rounded down to a power of two. At most $\sqrt s$ patterns, so name them all. High and low counter bits select row and column. Each row reading $1010$, say, uses the same sum selecting columns $0,2$. Sharing prefixes of binary addresses gives all the selectors in $O(s)$ operations. Each row then needs just a product and a sum, hence $O(s)$ letters altogether (§§14–18).

![Three rows use the same sum](https://raw.githubusercontent.com/SergiuBisceanu/mo-research-notes/main/papers/short-groups/patterns.png)

**Conversely**, seek a finite quotient $Q$ of $G$ and a finite list $W$ of words containing $1$, provably closed in $G$ under appending generators and inverses. Every group element is represented on the list, so $|Q|\le|G|\le|W|$. For finite $G$ take $Q=G$ and one word per element. When the bounds meet, wait $|Q|$ steps and halt.

An unused generator forces infinitude. Thus we need at most $n$ generators. Number them and drop empty relators. [Print](https://doi.org/10.1007/s00224-001-1052-0) the $O(n\log n)$ presentation bits in rows of $\lfloor\log_2 n\rfloor$ bits. One state per row points to a leaf in a shared binary tree. The walk to the root prints the row. The tree has fewer than $2n$ states, so $O(n)$ states suffice.

Run all the searches of budget $n$ together. Write down each new record. The last is $f(n)$. The difficulty is knowing it was the last. A halting oracle picks out precisely the searches that finish.

For [Rauzy's variant](https://mathoverflow.net/questions/480631/function-related-to-length-of-group-presentations-is-it-computable#comment1252632_480631), [Theorem B](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/ShortGroups/TheoremB.lean#L20-L42) gives finitely presented residually finite $2$-groups with property (T), a uniform solution to the word problem and undecidable finiteness.
