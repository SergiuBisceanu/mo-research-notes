For total relator length, $f$ is **not computable**. It has Turing degree $\mathbf 0'$ and satisfies

$$
S(\lfloor cn\rfloor)\le f(n)\le S(\lceil Cn\rceil)
$$

for some $c,C>0$ and all large $n$, where $S$ counts steps in the two-symbol busy beaver problem. [Paper](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/papers/short-groups/paper.pdf) · [Lean proof](https://github.com/SergiuBisceanu/mo-research-notes/blob/main/ShortGroups/FixedRules.lean#L123-L180)

[Hamkins's idea](https://mathoverflow.net/questions/480631/function-related-to-length-of-group-presentations-is-it-computable#comment1251342_480631) is to make $f(n)$ a deadline. From $p$ construct a presentation of length $n$ whose group, if $p$ halts at time $t$, is finite of order at least $t$.

In $\mathbf F_2[x]$ impose $x^{r+1}=0$ whenever $p$ halts within $r$ steps. A first halt at $t$ leaves the basis $1,x,\ldots,x^t$. One relation suffices, but we cannot tell when to stop looking for it.

Now use words in noncommuting variables. Allow length-preserving substitutions and declare certain subwords zero. A word survives if no sequence of substitutions exposes a zero. Its prefixes survive in distinct degrees.

Repeat $p$ along the word using a binary counter. Each letter sees $h$ signs and vanishes if it sees a whole copy of $p$ halting within $h$ steps.

Group $2^h$ cells and a stop sign into one letter and repeat, doubling $h$. The block easily holds the $O(h^2)$ entries recording $2h$ steps on $O(h)$ squares. Each new entry depends on three above it.

![Checking one tape square](https://raw.githubusercontent.com/SergiuBisceanu/mo-research-notes/main/papers/short-groups/tape.png)

*Only the bottom rules are written down.* Following [§2 of the periodic-group paper](https://github.com/openai/math/blob/main/preprints/An-infinite-finitely-presented-periodic-group-September-23-2026/paper.pdf), make the width an input to one polynomial-time rule checker $\mathcal A(h,r)$. A block verifies a guessed accepting run of $\mathcal A(2h,r)$ square by square. Even if $r$ is one step in a check at width $4h$, we can verify that step without finishing the check.

The first row must contain $\mathcal A$'s own text. Write $u[v]$ for program $u$ with $v$ attached as quoted data. First write a checker $B$ which, given $x$, expects $x[x]$ there. *Only then* set $\mathcal A=B[B]$. The first $B$ supplies the instructions, the second the value of $x$. Copying $x$ once verbatim and once in quotes reconstructs $\mathcal A$ without calling it.

Suppose $ab\leftrightarrow cd$ and $ad=0$. Changing $b$ first would kill $ab$. Store both pairs. One bit selects which to read, and only a verified move can flip it.

One path to zero kills a word. Make each step reversible and put the zero just *beyond* a failed test. A bad guess stops short and can turn back. Going backwards, if a failed test bars the way, we are already at zero.

Trim off any checks cut short at the ends, losing at most two blocks per end. In a survivor we can undo the rest. The blocks spell a survivor, since any path to zero upstairs could be replayed below.

Conversely, *survivors expand to survivors*. Starting with idle blocks, every change of reading is legal upstairs. A verified zero or a halt detected below would also give a zero upstairs.

![Complete blocks and a block without its ends](https://raw.githubusercontent.com/SergiuBisceanu/mo-research-notes/main/papers/short-groups/blocks.png)

If arbitrarily long words survived, they would do so at every fixed level. But if $p$ halts, eventually every letter detects it.

Yet *one long word survives*. Cut both ends off an idle block at the last $h<t$ (or the bottom, where we omit the test). This level cannot detect the halt, and the next check needs cell $1$. The remaining $2^h-1\ge 2h\ge t$ letters expand to a survivor.

Thus the word algebra $R$ over $\mathbf F_2$ is finite, but its additive group needs at least $t+1$ generators since the prefixes are independent. To exploit multiplication, take the Steinberg group $\operatorname{St}_5(R)$. It contains $(R,+)$, is [finite for finite $R$](https://arxiv.org/abs/0904.3153), and satisfies

$$
x_{12}(a+b)=x_{12}(a)x_{12}(b),\qquad
x_{13}(ab)=[x_{12}(a),x_{23}(b)].
$$

If $x,y$ name $x_{12}(a),x_{23}(b)$, the relator $xyx^{-1}y^{-1}z^{-1}$ names their commutator $z$. Five letters once, then one per use.

An $s$-state machine takes $O(s\log s)$ bits. Make rows of $q$ bits by rounding $\frac{1}{2}\log_2 s$ down to a power of two. There are $O(s)$ rows but only $2^q\le\sqrt s$ patterns. Naming them costs $O(\sqrt s\log s)=o(s)$ letters. One name per row brings the total to $O(s)$.

Conversely, enumerate finite quotients $Q$ of $G$ and finite lists $W$ of words containing $1$, provably closed in $G$ under appending generators and their inverses. Then $|Q|\le|G|\le|W|$ since we can read any word within $W$, letter by letter. For finite $G$ take $Q=G$ and one word per element. A halting oracle selects the terminating searches, giving $f(n)$.

To [print the presentation](https://doi.org/10.1007/s00224-001-1052-0), split its $O(n\log n)$ bits into $O(n)$ rows of $b=\lfloor\log_2 n\rfloor$ bits. Each row gets one state pointing to a leaf of a shared binary tree. The path to the root spells the row, one bit per edge. The tree has $2^{b+1}-1<2n$ states. Run the search, wait another $|G|$ steps and halt.
