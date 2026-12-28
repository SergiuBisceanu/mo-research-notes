# The Riemann mapping theorem from three exit probabilities

[Paper](paper.pdf) · [LaTeX](paper.tex) · [MathOverflow question](https://mathoverflow.net/questions/515949) · [Lean imports](../../BrownianGeometry.lean)

The main theorem is [`BrownianGeometry.Jordan.riemann_mapping`](../../BrownianGeometry/Mapping.lean). It gives a holomorphic bijection $F$ (called `G` in the statement) onto the unit disk with nonzero derivative and a homeomorphism of the closures. It sends the three marked points to $1,\omega,\omega^2$, where $\omega=\exp(\frac{2\pi i}{3})$.

The theorem specifies the graph of $F$. For interior points $y$ of the domain and $x$ of the disk,

$$
 x=F(y) \quad\Longleftrightarrow\quad
 \mathbb P_x\{B_{\tau_{\mathbb D}}\in D_j\}
 =\mathbb P_y\{B_{\tau_\Omega}\in A_j\}
 \quad\text{for each }j.
$$

Here $A_j$ and $D_j$ are the corresponding open arcs. The definition [`chance`](../../BrownianGeometry/Mapping.lean) uses the infimum of the nonnegative times at which the translated motion leaves the domain. The theorem [`unique_disk_match`](../../BrownianGeometry/Mapping.lean) states existence and uniqueness directly.

## Inputs

* [`PlanarMotion`](../../BrownianGeometry/Motion.lean) is a supplied planar Brownian motion from zero on a filtered probability space. Its paths are almost surely continuous. It is adapted, and the filtration contains null events. The horizontal displacement at time $t$ has law $N(0,t)$. Rotations are realized by measure-preserving transformations of the sample space. At each deterministic nonnegative time, the recentered future has the original path law and is independent of the past. The construction of Wiener measure lies outside the proof. [Strong Markov](../../BrownianGeometry/Markov.lean) at almost surely finite stops and the [stopped expectations](../../BrownianGeometry/Steps.lean) used below are proved.
* The domain comes in Jordan–Schoenflies coordinates. A plane homeomorphism $e$ presents $\Omega=e^{-1}(\mathbb D)$. The first two marks go to $-i,i$. The third goes to $\frac{-1+ia}{\sqrt{1+a^2}}$ for a real parameter $a$. The right semicircle gives the first arc. Cutting the left semicircle at the third mark gives the other two. [`Positive e`](../../BrownianGeometry/Sense.lean) means the inverse image of the counterclockwise unit circle has total change of argument $2\pi$ about $e^{-1}(0)$. This states the orientation of the given boundary. The presentation need only be topological. The Jordan–Schoenflies theorem producing it from a bare simple closed curve is outside the formalization.
* [The marked disk](../../BrownianGeometry/SupportDisk.lean) is constructed explicitly. An isotopy proves positivity, and Lean checks all three marks.

Neither the strip coordinates nor their boundary correspondence occur among the assumptions of the mapping theorem.

## Guide to the proof

| Paper | Formal argument |
| --- | --- |
| 1 | [Strip probabilities](../../BrownianGeometry/WallProfile.lean) determine a unique strip point. Vertical translation changes the cut on the left wall. Polarity and positive probability of passage through open tubes give a diffuse exit law with full support on every wall interval. |
| 2 | [Boundary concentration](../../BrownianGeometry/SupportBoundary.lean) and [the Jordan presentation](../../BrownianGeometry/SupportJordan.lean) supply the limits on both arcs. The [signed crossing](../../BrownianGeometry/RegressionSweep.lean) is weighted by [the eventual exit of the same motion](../../BrownianGeometry/RegressionRetained.lean). [Balance on each face](../../BrownianGeometry/RegressionFace.lean) and [winding-number levels](../../BrownianGeometry/RegressionJordan.lean) prove cancellation even for a walk that intersects or retraces itself. |
| 3 | [Two concentric hits](../../BrownianGeometry/RegressionSymmetry.lean) give the [directional regression](../../BrownianGeometry/RegressionProjection.lean). A [linear change of variables](../../BrownianGeometry/RegressionSweep.lean) and [circle smoothing](../../BrownianGeometry/Smoothing.lean) identify the crossing density with a normal derivative. [The height](../../BrownianGeometry/RegressionHeight.lean) is path independent. Its derivative gives the Cauchy–Riemann equations. |
| 4 | [Angular differentiation](../../BrownianGeometry/Angular.lean) proves the circle mean identity. [Stopped powers](../../BrownianGeometry/Walk.lean) and [Fourier uniqueness](../../BrownianGeometry/Uniform.lean) prove uniform first contact. The [joint law of the successive contacts](../../BrownianGeometry/ImageLaw.lean) and [control between contacts](../../BrownianGeometry/Schedules.lean) give the [strip exit law](../../BrownianGeometry/ImageExit.lean) before injectivity is known. |
| 5 | [Horizontal passages](../../BrownianGeometry/Horizontal.lean) reach either wall away from finitely many endpoints. [Vertical passages](../../BrownianGeometry/Passages.lean) reach arbitrarily high or low levels. [Separation](../../BrownianGeometry/Cuts.lean) and [the middle crossing](../../BrownianGeometry/Bands.lean) force the order of the exits. |
| 6 | [Equal ranks](../../BrownianGeometry/Order.lean) match the two exits for every start. [The returned law](../../BrownianGeometry/WallBridge.lean) recovers the inverse by its mean. |
| 7 | [The variance](../../BrownianGeometry/Recovery.lean) and density imply surjectivity. [The extension](../../BrownianGeometry/WallExtension.lean) transports all three marks. [Orientation](../../BrownianGeometry/Sense.lean) rules out an opposite similarity. |

## The signed count

[`Jordan.signed_count`](../../BrownianGeometry/Count.lean) gives the identity in the normalization of the paper. Choose the starting point by normalized area, independently of the motion. Discard a trial if its closed disk does not fit, and retain the step only on exit through the first arc. For every oriented polygonal path $P$ from $a$ to $b$ in $\Omega$ and all sufficiently small $r>0$,

$$
 v(b)-v(a)=\frac{4|\Omega|}{r^2}\,\mathbb E N_r(P).
$$

Lean proves that the height is unique up to an additive constant and that $H=u+iv$ is a holomorphic bijection onto the strip. [`Jordan.crossing_bijection`](../../BrownianGeometry/SupportMap.lean) fixes the constant by setting the height at $e^{-1}(0)$ to zero. [`Jordan.probability_triangle`](../../BrownianGeometry/Mapping.lean) gives bijectivity of the probability triple onto the open simplex.

## Two details of the formal proof

On page 3, reflection of the motion reverses the angular increment. [The Lean proof](../../BrownianGeometry/RegressionSymmetry.lean) deduces the symmetry of its law from the stopped Fourier moments. This avoids an additional assumption about how to reflect the sample space.

On page 5, the paper extracts a simple arc from each path joining the two sides. [The separation argument in Lean](../../BrownianGeometry/Cuts.lean) works directly with the paths, including their self-intersections. The same two outer paths bound a region whose closure misses the two marked ends. The height is bounded on the portion of its closure over the interval $I$.

## Verification

The project pins Lean and mathlib to 4.24.0. With Lean, Lake and Make installed, run the following at the repository root.

```sh
lake exe cache get
make replay-brownian-geometry
```

[Audit](../../checks/brownian-geometry/Audit.lean) rejects new axioms, unsafe or partial declarations and dependencies outside `propext`, `Classical.choice` and `Quot.sound`. It also traces the proof term of the disk theorem through 60 named results and checks that the earlier conditional mapping and crossing lemmas do not supply the conclusion. [Replay](../../checks/brownian-geometry/Replay.lean) replays every project declaration in a fresh Lean kernel environment containing the external imports. [The transcript](../../checks/brownian-geometry/replay.txt) records the verified statements and the result.

## Figures

The first drawing follows [@nihilunbounded’s sketch](https://x.com/nihilunbounded/status/2109322783071338606), which prompted the MathOverflow question. The figures in this edition are original vector drawings. Run `python3 diagrams.py` in [figures](figures/) with ReportLab installed to regenerate them. The labels are set in [the paper](paper.tex).

On page 4 the first two panels show a single path in two coordinate systems. The [drawing code](figures/diagrams.py) uses an explicit conformal map to place the two traces and checks the first contacts. The proof of the first-contact law works before an inverse is available. The diagram on page 5 shows the order that the proof rules out.
