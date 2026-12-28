# Gauss’s cubic units and a lattice sum

[Paper](paper.pdf) · [Lean by statement](PROOFS.md) · [MathOverflow question](https://mathoverflow.net/q/322954) · [Answer](https://mathoverflow.net/a/506658) · [Theorem guide](../../THEOREMS.md#gausss-cubic-units-and-a-lattice-sum)

The [lattice plate](lattice.pdf) and §5 use the same [TikZ drawing](rows.tex). To typeset the plate by itself, run `tectonic lattice.tex` in this directory.

## The manuscript details

The six details come from the Niedersächsische Staats- und Universitätsbibliothek Göttingen. Its IIIF manifests carry the [Public Domain Mark 1.0](https://creativecommons.org/publicdomain/mark/1.0/). The page labels follow the library. Each region link specifies the left and top offsets, width and height in pixels. In the paper the first two details are cropped along the lower edge.

**Cod. Ms. Gauß Handb. 5.** The [catalogue](https://resolver.sub.uni-goettingen.de/purl?DE-611-HS-3351872) calls the notebook *Mathematische Brouillons, Oktober 1805*. The [manifest](https://gdz.p.sub.uni-goettingen.de/de/iiif/presentation/DE-611-HS-3351872/manifest) dates the volume as a whole to 1805–1814.

| Detail | Page | Scan | Contents | IIIF region |
| --- | --- | ---: | --- | --- |
| [first.jpg](figures/first.jpg) | p. 155 | 161 | Opening rows of the computation | [`151,226,650,358`](https://gdz.p.sub.uni-goettingen.de/iiif/image/gdz:DE-611-HS-3351872:00000161/151,226,650,358/full/0/default.jpg) |
| [powers.jpg](figures/powers.jpg) | p. [154] | 160 | Nine rows headed *n* = 2, *D* = 1 | [`248,1190,695,611`](https://gdz.p.sub.uni-goettingen.de/iiif/image/gdz:DE-611-HS-3351872:00000160/248,1190,695,611/full/0/default.jpg) |
| [mean.jpg](figures/mean.jpg) | p. [154] | 160 | Decimal ratios and their means | [`306,1800,741,278`](https://gdz.p.sub.uni-goettingen.de/iiif/image/gdz:DE-611-HS-3351872:00000160/306,1800,741,278/full/0/default.jpg) |
| [ratios.jpg](figures/ratios.jpg) | p. [154] | 160 | Identity for the three ratios and the marginal correction | [`97,1044,1525,378`](https://gdz.p.sub.uni-goettingen.de/iiif/image/gdz:DE-611-HS-3351872:00000160/97,1044,1525,378/full/0/default.jpg) |
| [substitution.jpg](figures/substitution.jpg) | p. [154] | 160 | *Forma ternaria per subst.*, immediately below the decimals | [`154,2052,464,268`](https://gdz.p.sub.uni-goettingen.de/iiif/image/gdz:DE-611-HS-3351872:00000160/154,2052,464,268/full/0/default.jpg) |

**Cod. Ms. Gauß Math. 11.** The [manifest](https://gdz.p.sub.uni-goettingen.de/de/iiif/presentation/DE-611-HS-3376629/manifest) credits the title [*Kubische Reste*](https://resolver.sub.uni-goettingen.de/purl?DE-611-HS-3376629) to Theo Gerardy’s catalogue. The leaf is undated.

| Detail | Folio | Scan | Contents | IIIF region |
| --- | --- | ---: | --- | --- |
| [series.jpg](figures/series.jpg) | fol. 15r | 27 | Note connecting the equation with summation of a series | [`148,102,730,445`](https://gdz.p.sub.uni-goettingen.de/iiif/image/gdz:DE-611-HS-3376629:00000027/148,102,730,445/full/0/default.jpg) |

## Readings

**The step at 41.** Compare [p. 155](https://gdz.p.sub.uni-goettingen.de/iiif/image/gdz:DE-611-HS-3351872:00000161/full/full/0/default.jpg) with the prescription on [p. 156](https://gdz.p.sub.uni-goettingen.de/iiif/image/gdz:DE-611-HS-3351872:00000162/full/full/0/default.jpg). [Fricke, *Werke* VIII, p. 25](https://gdz.p.sub.uni-goettingen.de/iiif/image/gdz:PPN236010751:00000031/full/full/0/default.jpg), says that Gauss left the purpose of the successive quotients unstated. The centered representative in (1) is a convenient choice for the proof. The fourth multiplier at 41 already falls outside this interval. The example of a nonterminating iteration at 3 is mine. The computation starting at $\sqrt[3]{2}$ is the example in my answer.

**The denominator 58.** Fricke identifies the nine pairs of powers on [p. 154](https://gdz.p.sub.uni-goettingen.de/iiif/image/gdz:DE-611-HS-3351872:00000160/full/full/0/default.jpg). [Lemmermeyer, pp. 4–5 and Fig. 2](https://arxiv.org/pdf/2510.11559v2#page=4), gives the twelve fractions and their arithmetic means. Keeping $58/46$ unreduced links his reading to Fricke’s. The three expansions on [p. 153](https://gdz.p.sub.uni-goettingen.de/iiif/image/gdz:DE-611-HS-3351872:00000159/full/full/0/default.jpg) use the same three letters in cyclically permuted order. The marginal note names $\nu$ and gives a quantity to subtract. Its application to the mean is my reading, supported by (2) and (3).

**The substitution.** Below the decimal columns Gauss writes *Forma ternaria per subst.* followed by three lines. In matrix notation they read

$$
\begin{pmatrix}x\\y\\z\end{pmatrix}=
\begin{pmatrix}a&b&c\\nc&a&b\\nb&nc&a\end{pmatrix}
\begin{pmatrix}x'\\y'\\z'\end{pmatrix}.
$$

[Fricke, p. 25](https://gdz.p.sub.uni-goettingen.de/iiif/image/gdz:PPN236010751:00000031/full/full/0/default.jpg) prints the unfinished sentence and explains that this substitution multiplies $n^2x^3+ny^3+z^3-3nxyz$ by $D$. Indeed the coordinates are the coefficients of $x\nu^2+y\nu+z$ in descending order. For $n=2$ take the multiplier $a+b\nu+c\nu^2$ from the first line of the left half of the table. The output is $(y'-x',z'-y',2x'-z')$.

I apply these lines to the table above them. In the fourth row the manuscript has $46,58,73$. The bracketed $92$ comes from the numerator $nA$ in Gauss’s third quotient. Subtracting consecutive terms now gives $12,15,19$. Reading the lowercase triple backwards puts it in the same coefficient order. The two halves list powers of reciprocal units, so multiplication by $\alpha-1$ moves down the left half and up the right. The specialization and its use to read the table are my reconstruction. Gauss gives no instruction here to perform this step.

The juxtaposition of the table and the operation in §3 was suggested by Minh-Tâm Quang Trinh’s [*What Gauss Knew about Knots & Braids*, slides 8–9](https://math.mit.edu/classes/18.095/2021IAP/trinh.pdf#page=9), where the crossings in a sketch of a braid are read against the adjoining columns of figures.

**The series.** [Folio 15r](https://gdz.p.sub.uni-goettingen.de/iiif/image/gdz:DE-611-HS-3376629:00000027/full/full/0/default.jpg) has an apparent fourth power and no visible right-hand side. [Diary entry 137](https://gdz.p.sub.uni-goettingen.de/iiif/image/gdz:PPN236018647:00000596/full/full/0/default.jpg) gives the cubic equation with right-hand side 1. I follow [user2554’s question and update](https://mathoverflow.net/q/322954) in reading the cubic, taking a primitive cube root of unity for the weight and omitting the origin. I sum in symmetric rows. Gauss’s words *cohaerere debet* express the expectation of a connection. The derivation in §§5–6 is a reconstruction. The fourth power removes $3^{1/4}$ from the exponential of the sum and recovers the three coefficients on p. [154]. The two manuscripts leave open whether Gauss himself made this calculation.

The two product formulas occupy consecutive entries in *Werke* III, [p. 440](https://gdz.p.sub.uni-goettingen.de/iiif/image/gdz:PPN235999628:00000448/full/full/0/default.jpg) and [p. 441](https://gdz.p.sub.uni-goettingen.de/iiif/image/gdz:PPN235999628:00000449/full/full/0/default.jpg). [Schering’s tentative dating on p. 494](https://gdz.p.sub.uni-goettingen.de/iiif/image/gdz:PPN235999628:00000502/full/full/0/default.jpg) concerns this group of notes. It leaves the date of the separate folio open.

## Related results

[Borwein, Borwein and Garvan](https://qseries.org/fgarvan/papers/cubic.pdf), (2.1), Proposition 2.2 and Theorem 2.3, give the product specialization by way of the cubic theta functions. For the comparison in §6 use their product formulas

$$
b(u)=\frac{P(u)^3}{P(u^3)},\qquad
c(u)=3u^{1/3}\frac{P(u^3)^3}{P(u)},\qquad
a(u)=b(u)+3c(u^3).
$$

To obtain $b$, compare coefficients of $X^{3k}$ in

$$
\prod_{j=0}^{2k-1}\prod_{i=0}^2(1+\zeta^i X u^j)
=\prod_{j=0}^{2k-1}(1+X^3u^{3j}).
$$

For $0<\lvert u\rvert<1$, cancel $u^{3\binom{k}{2}}$ on both sides. After centring the three indices at $k$, the offsets are $-m-n,m,n$. Their quadratic contribution is $m^2+mn+n^2$ and their weight is $\zeta^{m-n}$. Each centred Gaussian coefficient tends to $1/P(u)$. The [finite calculation](../../Gauss/ThetaFinite.lean) and the [limit](../../Gauss/ThetaLimit.lean) give $b(u)/P(u)^3=1/P(u^3)$.

For $Q(m,n)=m^2+mn+n^2$, the map $(p,k)\mapsto(2p+k+1,k-p)$ parametrizes $m-n\equiv1\bmod 3$. The quadratic form pulls back to $3Q(p+1/3,k+1/3)$. Negation gives the other nonzero coset. Thus $b(u)-b(\zeta u)=(\zeta-1)c(u^3)$. Substitution of the dissection in §6 gives the product for $c$. The [series proof](../../Gauss/ThetaAC.lean) now identifies the three sums with the [products](../../Gauss/PaperCubic.lean) before imposing (5).

For the forms of discriminant $-108$ in the background of §7, see [Rouse’s discussion](https://mathoverflow.net/q/238646) and [Huber, Liu, McLaughlin, Ye, Yuan and Zhang, (2.19)](https://www.wcupa.edu/sciences-mathematics/mathematics/jMcLaughlin/documents/Huber_Liu_McLaughlin_Ye_Yuan_Zhang_CM_eta_quotients_r2.pdf#page=6).

For the recurrence and the ratios of coefficients, compare [McLaughlin and Sury, §2](https://www.wcupa.edu/sciences-mathematics/mathematics/jMcLaughlin/documents/3x3appapril01a.pdf) and [Barbero, Cerruti and Murru, Theorems 1–2](https://arxiv.org/abs/2003.03965). [Hinkel, Lemma 2.1.27](https://arxiv.org/pdf/1412.3936#page=29), gives the density argument. Proposition 2 concerns the joint error curve and the choice of fixed weights on the three corrections along the same powers of a unit. The paper makes no claim of priority.
