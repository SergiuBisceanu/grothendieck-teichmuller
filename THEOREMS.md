# What Lean verifies

[Torsion](#torsion-paper) · [Arithmeticity](#arithmeticity-paper) · [Replay](#replay)

The main statement for the torsion paper is [GT.FiniteOrder.theoremA](GT/FiniteOrder.lean). It gives both conclusions of [Theorem A](papers/lochak-schneps/paper.pdf) under the inputs below, continuity of the multiplier, the compact Hausdorff group hypotheses and the [centralizer result of Lochak and Schneps](https://webusers.imj-prg.fr/~pierre.lochak/textes/inventiones.pdf#page=11). Lean constructs the residue-one subgroup modulo four and proves it is closed.

The proof in [GT/Assembly.lean](GT/Assembly.lean) quantifies over a group P, an element c of order two and a multiplicative map χ to the product of the rings of p-adic integers. Given the two families of hypotheses below, it proves that the nonidentity elements of finite order in P are precisely the conjugates of c.

* `localData` provides `PrimeData` for prime-order elements. Its fields encode the high-degree restriction consequences, the meridians and their characters, and the cover tests of Proposition 2.1.
* `geometry` provides `Charts c u` for every involution u of multiplier −1. It encodes the action on generators, the two section problems, rigidity of loops, equivariance of substitution, deletion identities and the passage from coherent generators to a presented tower.

These are substantial hypotheses. The abstract group is not instantiated with profinite GT. The axiom report counts logical dependencies of the proofs **with their hypotheses**. It does not certify that the geometric hypotheses hold. In particular the proof of `classification` does not itself call every lemma below.

## Torsion paper

| Part | Checked declarations | Inputs still supplied on paper |
| --- | --- | --- |
| §§1–2 | [Multiplier](GT/Multiplier.lean) · `prime_sign`, `finite_order`, `finite_subgroup` | Faithful based action, cohomological restrictions, peripheral groups, characters and geometry of the tripod and the odd cyclic cover |
| Lemma 3.1 | [Signs](GT/Signs.lean) · `handle_trace`, `fixed_killed`, `saturated`, `class_bound` and [Assembly](GT/Assembly.lean) · `fixed_cusp_bound` | Surface presentation and the trace formula, identification of the sign subspace, and the kernel inclusion from Henn and Hochschild–Serre |
| Definition 3.2 and Lemma 3.3 | [Incidence](GT/Incidence.lean) · `Peripheral.exhaust`, `Data.separation`, `Data.degree_eq_two` | Existence of meridians and inverters, the character differences and the upper bound on the number of classes |
| Proposition 3.4 and Theorem B | [Incidence](GT/Incidence.lean) · `Level.record_bijective`, `lift_by_power`, `Covers.fixed_trivial` | The actual cofinal covers, their residues and the maps of incidences. The finite argument treats both ends even for a loop. |
| Corollary 3.5 | [Evaluation](GT/Evaluation.lean) · `Signs.evaluation_exact`, `Signs.evaluation_equiv` | The trace identity with equal section and cusp counts, sign subspace, evaluation and the detection implication. Lean constructs the induced linear equivalence. |
| §4 | [Braids](GT/Braids.lean) · `Reflection.fixed_of_sections`, `Exchange.twist`, `SectionData.of_labels`, `Reflection.rigid_of_fiber` and [Assembly](GT/Assembly.lean) · `labelledSection` | Full twist quotient, winding coordinates, section labels and the equivariant forgetful fiber in the profinite braid groupoids |
| Proposition 5.1 | [Braids](GT/Braids.lean) · `Lift.agree`, `two_hexagons`, `pentagon`, `conjugate_of_sections` | Groupoid action, rigid loops, exchange, cabling and the two deletion diagrams. The abstract hexagons are conclusions. |
| Lemma 5.2 | [Units](GT/Units.lean) · `Sphere.odd_bijective`, `hopfian`, `tower_bijective` and [Assembly](GT/Assembly.lean) · `Presented.realize` | Exact tower, meridian and covering data for the fibers and the identification of an invertible operad map with an element of the acting group |
| Theorem A | [Assembly](GT/Assembly.lean) · `Charts.conjugacy`, `classification` | Both families above. This step concerns conjugacy. |
| Theorem A, normalization | [FiniteOrder](GT/FiniteOrder.lean) · `mem_positive_iff`, `closed_positive`, `normalize`, `theoremA` | Same inputs, compact Hausdorff group structure, continuous multiplier and the centralizer theorem. |
| Proposition 5.3 and Corollary 5.4 | [RealPlaces](GT/RealPlaces.lean) · `normalized_homeomorph`, `arithmetic_iff`, `fixed_coset_iff`, `unique_fixed_coset`, `point_surjective`, `point_constant_iff` | The centralizer theorem, ambient and arithmetic conjugacy and the choice of a compact subgroup selecting one of the two conjugators. Lean proves the topological and coset assertions from the relevant inputs. |

## Arithmeticity paper

[Recognizing arithmetic elements of the profinite Grothendieck–Teichmüller group](papers/arithmeticity/paper.pdf) · [Source](papers/arithmeticity/paper.tex)

The four theorems assume the local equality (L) from Mochizuki and Tsujimura, Theorem 4.29. The 35 new declarations check parts of the proofs. The action of profinite GT, semistable comparison, graphicity, the local equality and the geometric constructions remain on paper. There is no Lean proof of Theorems A–D in full or of global arithmeticity.

| Part | Checked in Lean | Inputs still supplied on paper |
| --- | --- | --- |
| Theorem A, §2 | [Place](GT/Place.lean) · `square_mul`, `triple`, `dichotomy`, `recovered`, `proper`, `stable` | Marked spheres and Frobenius give additive subgroups with the reciprocal relation (4), closure under halving, properness, and invariance. Lean constructs the valuation subring from those data. Its restriction to the rationals and the return to (L) are on paper. |
| Theorem B, §3 | [LocalDegree](GT/LocalDegree.lean) · `Leading.cube`, `return_iff`, `unmarked_degree` | A primitive vector and a near-identity operator with a nonzero transverse term, a normal 3-subgroup on the finite orbit, and a bound on the number of markings. Lean proves the exact projective period and the divisibility remaining after forgetting markings. The link to the fields of moduli uses decomposition and inertia groups. |
| Theorem C, §6 | [MatrixCount](GT/MatrixCount.lean) · `fiber_card`, `block_bound`, `product_bound`, `tests_bound`, `conditioned_bound`, `short_word_bound`, `exists_avoiding` | The representation argument supplies the coordinates and the necessary column conditions of `Test.of_blocks`. Lean proves the finite counts, allows these coordinates to vary by test and bounds the cost of conditioning. The asymptotic choices and rank comparison are on paper. |
| Theorem D, §7 | [Binary](GT/Binary.lean) · `walsh_bound`, `affine_bound`, `slice_size`, `corrected_average` | Lemma 5.1 and the linear splitting give the parity equations. Lean proves the bound in (11) on the conditional slice with overlapping vertex corrections. Averaging, removing the zero character and Fourier inversion on the pair of residues are on paper. |

The simultaneous choice in §8 uses compactness and the uniformity of the proof of Theorem C. No construction of a nonarithmetic element or effective enumeration of the detecting covers is claimed.

## Replay

[Audit.lean](Audit.lean) imports the project and checks 71 declarations. It fails on any axiom other than `propext`, `Classical.choice` and `Quot.sound`. The [log](audit.txt) includes the hypotheses of selected Lean statements from both papers. The files introduce no new axioms or proof placeholders. The Lean proofs were produced with LLM assistance.

Run these commands from the repository root with the pinned Lean toolchain.

```sh
lake exe cache get
make audit
make papers
```

The first command downloads the mathlib cache. The second builds the modules with warnings as errors and checks the axioms. The third uses Tectonic to build the papers. For a separate clean compilation with the dependencies already on `LEAN_PATH`, run `./check.sh --cached`.
