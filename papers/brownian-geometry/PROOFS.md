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
| 1 | [Strip probabilities](../../BrownianGeometry/WallProfile.lean) determine a unique strip point. Vertical translation changes only which part of the left wall a path hits. |
| 2 | The [signed crossing](../../BrownianGeometry/RegressionSweep.lean) is weighted by [the eventual exit of the same motion](../../BrownianGeometry/RegressionRetained.lean). [Balance on each face](../../BrownianGeometry/RegressionFace.lean) and [winding-number levels](../../BrownianGeometry/RegressionJordan.lean) prove cancellation on closed paths. The symmetry of [two concentric hits](../../BrownianGeometry/RegressionSymmetry.lean) gives the [conditional expectations](../../BrownianGeometry/RegressionProjection.lean) relating the two radii. |
| 3 | A [linear change of variables](../../BrownianGeometry/RegressionSweep.lean) accounts for the signed area and the factor $\frac{r^2}{4}$. [The height](../../BrownianGeometry/RegressionHeight.lean) is path independent. [Circle smoothing](../../BrownianGeometry/Smoothing.lean) identifies the slope of the height along an edge with the derivative of the exit probability to its right. [Boundary concentration](../../BrownianGeometry/SupportBoundary.lean) and [the Jordan presentation](../../BrownianGeometry/SupportJordan.lean) supply the limits on both arcs. [Angular differentiation](../../BrownianGeometry/Angular.lean), [stopped powers](../../BrownianGeometry/Walk.lean) and [Fourier uniqueness](../../BrownianGeometry/Uniform.lean) give uniform first contact. |
| 4 | The [joint law of the stops](../../BrownianGeometry/ImageLaw.lean) and [control between stops](../../BrownianGeometry/Schedules.lean) give the [strip exit law](../../BrownianGeometry/ImageExit.lean) and both [horizontal](../../BrownianGeometry/Horizontal.lean) and [vertical passages](../../BrownianGeometry/Passages.lean). [Separation](../../BrownianGeometry/Cuts.lean) and [the middle crossing](../../BrownianGeometry/Bands.lean) force the order of the exits. [Equal ranks](../../BrownianGeometry/Order.lean) define the boundary correspondence at a single starting point. |
| 5 | [Order](../../BrownianGeometry/Order.lean) identifies the paired exits for every start. [The mean](../../BrownianGeometry/WallBridge.lean) recovers the inverse. [The variance](../../BrownianGeometry/Recovery.lean) and density imply surjectivity. [The extension](../../BrownianGeometry/WallExtension.lean) takes marks to marks. [Orientation](../../BrownianGeometry/Sense.lean) rules out an orientation-reversing differential. |

## The signed count

[`Jordan.signed_count`](../../BrownianGeometry/Count.lean) gives the identity in the normalization of the paper. Choose the starting point by normalized area, independently of the motion. Discard a trial if its closed disk does not fit, and retain the step only on exit through the first arc. For every oriented polygonal path $P$ from $a$ to $b$ in $\Omega$ and all sufficiently small $r>0$,

$$
 v(b)-v(a)=\frac{4|\Omega|}{r^2}\,\mathbb E N_r(P).
$$

Lean proves that the height is unique up to an additive constant and that $H=u+iv$ is a holomorphic bijection onto the strip. [`Jordan.crossing_bijection`](../../BrownianGeometry/SupportMap.lean) fixes the constant by setting the height at $e^{-1}(0)$ to zero. [`Jordan.probability_triangle`](../../BrownianGeometry/Mapping.lean) gives bijectivity of the probability triple onto the open simplex.

## Two details of the formal proof

On page 2, reflection of the motion reverses the angular increment. [The Lean proof](../../BrownianGeometry/RegressionSymmetry.lean) deduces the symmetry of its law from the stopped Fourier moments. This avoids an additional assumption about how to reflect the sample space.

On page 4, the paper extracts a simple arc from each path joining the two sides. [The separation argument in Lean](../../BrownianGeometry/Cuts.lean) works directly with the paths, including their self-intersections. The same two outer paths bound a region whose closure misses the two marked ends. The height is bounded on the portion of its closure over the interval $I$.

## Verification

The project pins Lean and mathlib to 4.24.0. With Lean, Lake and Make installed, run the following at the repository root.

```sh
lake exe cache get
make replay-brownian-geometry
```

[Audit](../../checks/brownian-geometry/Audit.lean) rejects new axioms, unsafe or partial declarations and dependencies outside `propext`, `Classical.choice` and `Quot.sound`. It also traces the proof term of the disk theorem through 60 named results and checks that the earlier conditional mapping and crossing lemmas do not supply the conclusion. [Replay](../../checks/brownian-geometry/Replay.lean) replays every project declaration in a fresh Lean kernel environment containing the external imports. [The transcript](../../checks/brownian-geometry/replay.txt) records the verified statements and the result.

## Figures

The first drawing follows [@nihilunbounded’s sketch](https://x.com/nihilunbounded/status/2109322783071338606), which prompted the MathOverflow question. The figures in this edition are original vector drawings. Run `python3 diagrams.py` in [figures](figures/) with ReportLab installed to regenerate them. The labels are set in [the paper](paper.tex).

On page 3 the first two panels show a single path in two coordinate systems. The [drawing code](figures/diagrams.py) uses an explicit conformal map to place the two traces and checks the first contacts. The proof of the first-contact law works before an inverse is available.

Page 4 illustrates the order ruled out in the proof. If the middle cut mapped highest, the blue path could stay between the black cuts while its image climbed to any height. On page 5 the two blue traces show a single path in the two coordinates. The function `rank` maps the vertices of the strip path into a deformed disk. Only the drawing uses this explicit map.
