# Singularity of a random symmetric Bernoulli matrix

Let $A_n$ be an $n$ by $n$ real symmetric matrix. Independently at each position on and
above the diagonal, choose $+1$ or $-1$ with equal probability. Write $D_n$ for the
event that two distinct rows are equal or opposite. This Lean 4 project proves

$$\lim_{n\to\infty}\frac{\Pr(\det A_n=0)}{n^2 2^{-n}}=1,\qquad
\lim_{n\to\infty}\frac{\Pr(\det A_n=0,\ D_n^c)}{n^2 2^{-n}}=0.$$

Both limits run over all natural dimensions. They have no additional hypotheses.
In dimension zero the normalizing denominator vanishes and Lean's real division
returns zero. This single value has no effect on either limit.

| Statement | Declaration in the namespace `Bernoulli` |
| --- | --- |
| Leading term for all singular samples | `symmetric_bernoulli_singularity` |
| Negligible contribution without a repeated pair | `symmetric_bernoulli_residual` |

The [statements](Challenge.lean) use Mathlib directly. A sample is a function
`Sym2 (Fin n) → Bool`. Unordered pairs with repetition give exactly one bit
for each independent entry. Each probability is the cardinality of the event
divided by the cardinality of this entire sample space. The [proofs](Bernoulli/Singularity.lean)
specialize an internal probability model to these explicit counting ratios.

## Proof guide

1. A prescribed signed pair of rows agrees with probability $2^{-n}$,
   including the two constraints on its principal block. The union of these
   events has probability $n(n-1)2^{-n}+O(n^4 4^{-n})$. This gives the lower
   bound and reduces the upper bound to the second limit.
2. Switch signs using the first row and take a Schur complement. The residual
   event becomes singularity of a symmetric zero-one matrix one dimension
   smaller with no zero or repeated rows. A bordering argument reduces the
   asymptotic problem to corank one. Deleting a nonzero kernel coordinate
   then leaves an invertible principal block.
3. For a fixed ordered triple, [ReadyLimit](Bernoulli/ReadyLimit.lean)
   bounds the probability of a light completion satisfying the qualification
   tests. Its inputs include estimates for exceptional cores, counts of
   admissible columns organized by integral lattices, and a change of two
   basis vectors with bounded reverse multiplicity.
4. [TripleReduction](Bernoulli/TripleReduction.lean) averages over triples.
   It suffices to find a positive fraction of qualifying triples in every
   remaining corank-one sample, outside a controlled exceptional event.
   [FamilyReduction](Bernoulli/FamilyReduction.lean) obtains many regular
   coordinates and a uniform lower bound on the mass of linear combinations
   of two inverse columns on dense coordinate sets.
5. [TripleCount](Bernoulli/TripleCount.lean) proves this deterministic
   covering assertion. If too few triples pass, most pairs at a suitable
   pivot fail a two-by-two determinant test. Normalize the columns by the
   square roots of their diagonal magnitudes. On a large subset the relative
   sign is nearly constant across pairs. A positive sign forces contraction
   at a pair of maximal distance. For a negative sign, changing the pivot
   gives a determinant close to $4abc(a+b+c)$ for three positive magnitudes.
   Its error and the upper bound from failure together contradict the lower
   bound for this expression.

## Build and audit

The project pins Lean and Mathlib v4.35.0. The proof also imports the
[PFR formalization](https://github.com/teorth/pfr/tree/ebe2d96230b1abb190f74592aace441a0f10fe09).
The [manifest](lake-manifest.json) records the dependency revisions.

```sh
lake exe cache get
lake build
```

[Challenge](Challenge.lean) has two intentional statement placeholders.
[Solution](Solution.lean) imports the proof library independently.
The [Comparator configuration](comparator.json) selects both displayed
theorems. Their Lean axiom reports contain only `propext`, `Classical.choice`
and `Quot.sound`. To inspect them, run Lean on the following file in the
Lake environment after building.

```lean
import Solution
#print axioms Bernoulli.symmetric_bernoulli_singularity
#print axioms Bernoulli.symmetric_bernoulli_residual
```

## Scope and provenance

Yuhao Lei ([@yuhaolei-ctrl](https://github.com/yuhaolei-ctrl)) is the responsible
maintainer. OpenAI Codex contributed substantial mathematical reasoning,
designed and wrote the Lean development, ran checks and prepared documentation.
The project does not claim independent human review or priority.

The starting point was a private December 2026 working manuscript,
*对称随机符号矩阵奇异概率的首项* (The leading term of the singularity
probability for symmetric random sign matrices). It states a stronger
$O_\varepsilon(n^{1+\varepsilon}2^{-n})$ remainder for each fixed
$\varepsilon>0$. The formalization establishes the two limits above. It
develops its own estimates for exceptional sets and a deterministic
three-position argument. The stronger rate in the draft and a second
exponential term for the full singularity probability remain outside
these claims.

The [fair](https://github.com/openai/math/tree/main/preprints/The-sharp-exponential-rate-of-singularity-for-symmetric-Bernoulli-matrices-October-3-2026)
and [biased](https://github.com/openai/math/tree/main/preprints/The-sharp-singularity-rate-for-biased-symmetric-sign-matrices-October-4-2026)
symmetric sign preprints by OpenAI provide background on inverse forms,
finite groups and the exponential-rate problem. All estimates used here
are derived within the pinned Lean environment.

Licensed under [Apache-2.0](LICENSE).

## Detailed development map

<details>
<summary>Expand the module-by-module guide</summary>

- [Model](Bernoulli/Model.lean) defines the sample, matrix, events, and normalization.
- [Sample](Bernoulli/Sample.lean) proves the sample size and the bijection
  that exposes a chosen row and leaves a smaller symmetric sample.
- [Match](Bernoulli/Match.lean) and [Pairs](Bernoulli/Pairs.lean) count
  individual signed equalities and their pairwise intersections, including
  shared endpoints. [Probability](Bernoulli/Probability.lean) proves the
  two-term Bonferroni bound used to combine them.
- [Leading](Bernoulli/Leading.lean) proves the repeated-pair asymptotic,
  the lower bound, and the equivalence of the target to
  $r_n=o(n^2 2^{-n})$, where $r_n$ excludes all equal or opposite pairs.
- [Transport](Bernoulli/Transport.lean), [Switch](Bernoulli/Switch.lean)
  and [Bits](Bernoulli/Bits.lean) give an exact reduction to a smaller
  zero-one matrix with no zero or repeated row.
- [Schur](Bernoulli/Schur.lean), [Mean](Bernoulli/Mean.lean) and
  [Extensions](Bernoulli/Extensions.lean) prove that the probability
  of a singular extension at a fixed index, with an invertible core
  and an arbitrary test on the new column, is exactly the expected
  admissible column count times $2^{-(n+1)}$ for a core of size $n$.
- [Kernel](Bernoulli/Kernel.lean), [Hit](Bernoulli/Hit.lean),
  [HitProbability](Bernoulli/HitProbability.lean) and
  [Descent](Bernoulli/Descent.lean) reduce the full upper-bound question to
  corank one. For corank at least two, at most a quarter of new columns
  can be orthogonal to the whole kernel. Each of the others decreases
  corank by exactly one and preserves the row exclusions. A finite
  induction on the corank cutoff gives the reduction.
- [Pivot](Bernoulli/Pivot.lean), [Weights](Bernoulli/Weights.lean) and
  [WeightedCount](Bernoulli/WeightedCount.lean) identify the exact
  remaining first moment. For an invertible zero-one core $B$, sum
  $1/(1+\Vert B^{-1}x\Vert_2^2)$ over zero-one columns $x$ other
  than zero and the old columns, subject to $x^T B^{-1}x$ being a bit.
  Take zero on singular cores. Write $W_n$ for the uniform average.
  The nontrivial corank-one probability in order $n+1$ equals
  $(n+1)2^{-n-1}W_n$. Thus the target is equivalent to $W_n=o(n)$.
- [Truncation](Bernoulli/Truncation.lean) shows that the weighted
  criterion is unchanged if one restricts to
  $1+\Vert B^{-1}x\Vert_2^2\le 2(n+1)$.
- [Support](Bernoulli/Support.lean), [ThreeBits](Bernoulli/ThreeBits.lean),
  [Resample](Bernoulli/Resample.lean) and [Sparse](Bernoulli/Sparse.lean)
  prove that after ruling out zero and repeated rows, a nonzero kernel
  vector of support at most $n/128$ costs at most $(9/20)^n$ in the
  zero-one model. [FreshCount](Bernoulli/FreshCount.lean) deduces the
  equivalent unweighted criterion: the mean number of admissible new
  columns, excluding zero and the old columns, must be $o(n^2)$.
- [Collision](Bernoulli/Collision.lean) through [AtomSum](Bernoulli/AtomSum.lean)
  prove an atom sum for two disjoint sets of selected coefficients.
  [Height](Bernoulli/Height.lean) and [SmallKernel](Bernoulli/SmallKernel.lean)
  imply that for sufficiently large $n$ the probability of a nontrivial
  zero-one singularity with an integer kernel vector of nonzero height
  at most $2^{\lfloor\sqrt n/2^{20}\rfloor}$ is bounded above by
  $(9/20)^n+(1/4)^n$. Height here is the largest absolute coordinate.
- [Levels](Bernoulli/Levels.lean) through [AmplifyMass](Bernoulli/AmplifyMass.lean)
  prove a weighted sumset inequality over prime fields, including a bound
  on the total loss when it is applied along successive coordinates.
  [Phase](Bernoulli/Phase.lean) through [PivotCost](Bernoulli/PivotCost.lean)
  apply this to independent lazy random signs. For a subspace of
  codimension $k$ over a prime field of order $2^{4m}\le q\le 2^{5m}$,
  the probability of membership with nonzero probability $1/4$ per
  coordinate is bounded by $(1000/1001)^k$ times the analogous probability
  for $1/64$, plus $2^{-2mk}$.
- [SpanAppend](Bernoulli/SpanAppend.lean) through [Moment](Bernoulli/Moment.lean)
  bound the fourth moment of the kernel size of a square matrix $Z$ of
  independent lazy signs with nonzero probability $1/4$. In the same field
  range and for side length $h\ge40000m$, the bound is $2\cdot4^h$.
  [BothKernels](Bernoulli/BothKernels.lean) applies it to the two kernel
  conditions $Zy=0$ and $Z^Tx=0$ on one and the same matrix.
- [Domination](Bernoulli/Domination.lean) through [Charge](Bernoulli/Charge.lean)
  use the joint kernel estimate on one square cross block. The equations
  in all outside rows are unchanged when the block is resampled.
  [ExponentialHeight](Bernoulli/ExponentialHeight.lean) extends the
  integer height cutoff to $2^{\lfloor n/2^{36}\rfloor}$ with the same
  probability bound $(9/20)^n+(1/4)^n$. For support larger than $n/128$,
  even the sum of the atom probabilities with arbitrary vector-dependent
  right hand sides is at most $(1/4)^n$.
- [IntegralKernel](Bernoulli/IntegralKernel.lean) and [Minor](Bernoulli/Minor.lean)
  give an integral factorization of the adjugate in corank one.
  [Deep](Bernoulli/Deep.lean) restricts the truncated criterion to cores
  whose nonzero determinant is divisible by a square larger than
  $2^{2\lfloor(n+1)/2^{36}\rfloor}/(2(n+1))$. The loss in the
  mean is at most $(9/10)^{n+1}+(1/2)^{n+1}$ for sufficiently large $n$.
- [ModPeriods](Bernoulli/ModPeriods.lean) through [RichSystem](Bernoulli/RichSystem.lean)
  control solutions to a shifted binary system with a fixed target over
  a prime field. A solution is called rich if two independent uniformly
  random subset sums of its entries agree with probability at least $2^{-2m}$.
  Under the explicit size hypotheses of `rich_solution_bound` the probability
  of any nonzero rich solution is at most $(3/5)^n+(1/4)^n$.
- [PrimitiveMod](Bernoulli/PrimitiveMod.lean) and [Reduction](Bernoulli/Reduction.lean)
  show that for $m=\lfloor n/2^{36}\rfloor$ the probability of a nonzero
  rich real null vector without a zero or repeated row is at most
  $(9/20)^n+(1/4)^n$ for sufficiently large $n$. This holds in all coranks.
  A homomorphism on the group generated by the coordinates preserves all
  subset-sum equalities while keeping at least one coordinate nonzero.
- [Decouple](Bernoulli/Decouple.lean) through [InverseAtom](Bernoulli/InverseAtom.lean)
  estimate a shifted inverse quadratic form by resampling a subset of the
  new column and testing the difference of two inverse images.
- [FieldBorder](Bernoulli/FieldBorder.lean) through [Exponential](Bernoulli/Exponential.lean)
  prove $p_n\le 2^{-\lfloor n/2^{41}\rfloor}$ for all sufficiently large $n$.
  The proof gives an exponential bound also for a symmetric zero-one
  matrix plus an arbitrary fixed symmetric integral matrix. The bound is
  uniform in the size of the entries of the shift.
- [PowerMoment](Bernoulli/PowerMoment.lean) through [RealDefect](Bernoulli/RealDefect.lean)
  control all coranks by testing tuples on a common random block.
  For order $n$ and any integral shift, the probability of real corank
  at least $k$ in the zero-one model is at most
  $2^{-n\lfloor k/200000\rfloor}$. For symmetric integral shifts
  and sufficiently large $n$, a second bound is
  $2^{-\lfloor nk/2^{60}\rfloor}$, valid also at small positive $k$.
- [LatticeStep](Bernoulli/LatticeStep.lean) and [Saturation](Bernoulli/Saturation.lean)
  enlarge an integral column lattice until the generators retain full
  column rank modulo every prime. [PrincipalBits](Bernoulli/PrincipalBits.lean)
  through [RestrictionTail](Bernoulli/RestrictionTail.lean) then prove the
  same two tail bounds for restrictions to fixed rational subspaces,
  with $n$ the dimension of the subspace. Neither the ambient dimension
  nor the heights of the chosen generators enter these estimates.
- [FixedQuad](Bernoulli/FixedQuad.lean) through [FixedBound](Bernoulli/FixedBound.lean)
  prove that the probability that $B$ is invertible and
  $y^T B^{-1}y=t$ is at most $2^{-\lfloor n/2^{42}\rfloor}$ for all
  sufficiently large $n$, uniformly over nonzero integral vectors $y$
  and real targets $t$. Here $B$ is the symmetric zero-one model.
  An integer identity identifies a common target after reduction,
  without a height bound on either input.
- [Thin](Bernoulli/Thin.lean), [NarrowArc](Bernoulli/NarrowArc.lean) and
  [Peaked](Bernoulli/Peaked.lean) control all nonzero solutions of a
  shifted system with an anomalously large Fourier coefficient. The
  count works even when the selected sumset fills the prime field.
- [FlatLinear](Bernoulli/FlatLinear.lean) gives near-uniformity of dot
  products after fixing a small block of bits. [UniformVariance](Bernoulli/UniformVariance.lean)
  and [QuadUniform](Bernoulli/QuadUniform.lean) turn this into a centered
  variance estimate for the inverse quadratic form. The test on the
  invertible core may be arbitrary.
- [MixRange](Bernoulli/MixRange.lean) and [UniformStep](Bernoulli/UniformStep.lean)
  estimate a failed corank drop on any specified event on the old core.
  [TailStep](Bernoulli/TailStep.lean), [TailRate](Bernoulli/TailRate.lean)
  and [PrimeTail](Bernoulli/PrimeTail.lean) imply
  $\Pr(\operatorname{corank}_{\mathbb F_q}(B+T)\ge r)
  \le (q-1)^{-r}+(1+5n)2^{-k}$ for every fixed symmetric shift $T$
  and every $r$ under the hypotheses of `prime_tail`.
- [SmallDouble](Bernoulli/SmallDouble.lean) proves the subgroup
  alternative for small difference sets. [CyclicLayer](Bernoulli/CyclicLayer.lean)
  and [ProductCost](Bernoulli/ProductCost.lean) control the two kernel
  counts at a product modulus, with no coprimality assumption.
  [ProductSpan](Bernoulli/ProductSpan.lean), [ProductPeak](Bernoulli/ProductPeak.lean)
  and [ProductUniform](Bernoulli/ProductUniform.lean) give inverse quadratic
  form probabilities modulo $pq$ within $4\cdot 2^{-k}$ of
  $\Pr(E)/(pq)$ for any event $E$ on cores invertible modulo $pq$,
  under `PairRange`. The two primes may coincide.
- [SquareStep](Bernoulli/SquareStep.lean) and [SquareBound](Bernoulli/SquareBound.lean)
  prove a prime-square divisibility bound by separating old cores of
  corank zero, one and at least two. [PrimeRange](Bernoulli/PrimeRange.lean)
  and [SquareSieve](Bernoulli/SquareSieve.lean) give an absolute integer
  $C>0$ such that, for all sufficiently large $n$, all $H\ge65536$
  and every fixed symmetric integral shift $T$ of order $n+1$,
  the probability that some prime $q$ in $[H+2,2^{\lfloor n/C\rfloor}]$
  satisfies $q^2\mid\det(B+T)$ is at most $4/H$.
- [SmoothCount](Bernoulli/SmoothCount.lean) encodes the prime exponents
  of smooth integers in successive parity layers. [Dictionary](Bernoulli/Dictionary.lean)
  rules out primitive null vectors with all but a sixteenth of their
  coordinates in a fixed set of smooth integers times bounded factors,
  outside an error of at most $(9/20)^n+4^{-n}$ for nontrivial samples.
  [LargeCount](Bernoulli/LargeCount.lean) and
  [LargeTail](Bernoulli/LargeTail.lean) prove an equivalent criterion.
  Only count fresh admissible columns on cores whose determinant has a
  prime square divisor with prime at least $L(n)$, where $L(n)/n\to\infty$.
  One may further require either a prime square above the sieve range
  or more than $(n+1)^3$ fresh admissible columns. The remaining mean
  must be $o(n^2)$.
- [Dissociation](Bernoulli/Dissociation.lean) and
  [GiantAtom](Bernoulli/GiantAtom.lean) give a deterministic bound.
  If the order-$n$ bit core is invertible over the reals and $v$ is
  nonzero in its kernel modulo a prime $q>(n+1)^{4k}$, then each atom
  of the random bit sum with coefficients $v_i$ is at most $2^{-k}$.
  [GiantPath](Bernoulli/GiantPath.lean) and [GiantDecay](Bernoulli/GiantDecay.lean)
  bound the probability of a modular kernel with a zero coordinate at
  **any** prime above the exponential cutoff by $\exp(-\Omega(n/\log n))$.
  [TwoCases](Bernoulli/TwoCases.lean) and [HardLimit](Bernoulli/HardLimit.lean)
  reduce the leading term to nontrivial corank-one bit matrices of order
  $N$ with at least $N/64$ coordinates carrying distinct private primes
  above that cutoff, or at least $N/64$ deletions leaving invertible cores
  with a large prime square and more than $N^3$ fresh admissible columns.
  A private prime divides the given coordinate of the primitive generator
  and no other coordinate.
- [ParityGrowth](Bernoulli/ParityGrowth.lean) applies the polynomial
  Freiman-Ruzsa covering theorem of Gowers, Green, Manners and Tao
  ([Lean formalization](https://github.com/teorth/pfr/blob/ebe2d96230b1abb190f74592aace441a0f10fe09/PFR/Main.lean))
  to every linear quotient of a binary vector space. [ParityFill](Bernoulli/ParityFill.lean)
  raises a lower bound $\rho=1/M$ on the fraction of log-cardinality
  in each quotient to $1-1/M$ in the full space with $M^{20}$ summands.
  Here $M$ is a power of two and the final additive loss in natural
  log-cardinality is at most $M^{20}$.
- [ParityInterpolate](Bernoulli/ParityInterpolate.lean) uses real
  polynomial interpolation on bounded integer lifts. The
  [character rank estimate](Bernoulli/CoordinateSigns.lean) and a
  [translation argument](Bernoulli/TranslateRank.lean) give a large
  [principal block](Bernoulli/EvenBlock.lean) with even mixed differences.
  [ZeroBlock](Bernoulli/ZeroBlock.lean) proves an explicit bound on the
  logarithmic loss in selecting a block where every mixed difference
  $M_{ij}-M_{i\ell}-M_{kj}+M_{k\ell}$ is zero. The input is any square
  integer matrix with bounds on the entries and the real rank.
- [GridSlice](Bernoulli/GridSlice.lean) selects a subset whose
  differences are spread modulo twice their own integer lattice.
  The proof keeps [short coset representatives](Bernoulli/CosetStep.lean)
  through successive restrictions. [GridPacking](Bernoulli/GridPacking.lean)
  constructs bounded, distinct lattice vectors using binary digits
  at arbitrarily many scales, with an explicit cardinality bound.
- [PackedHeight](Bernoulli/PackedHeight.lean) bounds the squared
  covolume using [short coset representatives](Bernoulli/RoundGrid.lean)
  and a [Gram determinant expansion](Bernoulli/GramMinors.lean).
  [ManyPairings](Bernoulli/ManyPairings.lean) combines this bound with
  the principal block lemma. A sufficiently large family of distinct
  bounded integer vectors with bounded integral pairings for a real
  bilinear form gives a totally isotropic lattice with explicit rank,
  generator and height bounds.
- [Submodular](Bernoulli/Submodular.lean) proves the squared-covolume
  inequality by splitting off one generator at a time. [NearGrid](Bernoulli/NearGrid.lean)
  compares an optimal lattice and its competitors. [ColumnRule](Bernoulli/ColumnRule.lean)
  proves that a coordinate with a small increase in cost is determined
  by a short integer linear functional on a common lattice and a bounded
  positive denominator.
- [GramCell](Bernoulli/GramCell.lean) obtains a large, small-diameter
  subset of a lattice by approximating a real Gram factor with integer
  matrices and counting a fiber in a box. [ResidueVolume](Bernoulli/ResidueVolume.lean)
  bounds the number of attainable binary residues by iterating on
  diameters. [RuleBudget](Bernoulli/RuleBudget.lean) bounds the log of
  the number of different columns produced by short linear functionals
  with bounded denominators.
- [Encode](Bernoulli/Encode.lean) bounds the number of possible bounded
  tuples when each tuple fits in some lattice of bounded cost.
  [IsotropicRank](Bernoulli/IsotropicRank.lean) transfers inverse-form
  isotropy to a rank drop on the orthogonal complement. Combining the
  two gives [IsotropicTail](Bernoulli/IsotropicTail.lean), a probability
  bound that permits the lattice to depend on the random matrix.
- [PairTail](Bernoulli/PairTail.lean) specializes this estimate to
  all sets of distinct ternary vectors with bounded integral mutual
  pairings for the inverse of the bit matrix. For binary length
  $\ell$ of $n$ and $u$ a fixed positive integer multiple of the
  binary length of $\ell$, the probability of a set of size at least
  $\exp(n/2^u)$ with all pairings bounded by $n/2^{110u}$ in absolute
  value is at most $(n+1)^2 2^{-nu}$ for sufficiently large $n$.
- [SmallProjection](Bernoulli/SmallProjection.lean) controls the lower
  tail of a random bit vector's projected length by flipping one bit at
  a time. [BulkTail](Bernoulli/BulkTail.lean) uses deletion of principal
  rows and columns to bound the probability of a large subspace on which
  the matrix contracts all vectors. [ClusterBound](Bernoulli/ClusterBound.lean)
  then bounds the size of a family of short inverse images with integral
  pairings on differences. No prior bound on those pairings is needed.
- [CyclicIndex](Bernoulli/CyclicIndex.lean) considers any cyclic
  subgroup of the integer cokernel, of index $g$.
  [PairLabels](Bernoulli/PairLabels.lean) proves that $g^3$ labels
  suffice to make the mixed differences integral within each class.
  [SimpleBranch](Bernoulli/SimpleBranch.lean) bounds the logarithm of
  the count of bounded inverse images with integral quadratic values by $2n/2^u+3\log g$
  outside a specified exceptional event.
- [BranchEstimate](Bernoulli/BranchEstimate.lean) and [WordGain](Bernoulli/WordGain.lean) give a simultaneous bound with a factor of the binary length of the dimension. For a nonsingular bit matrix let `F` count binary columns satisfying `Bulk.Within` with integral inverse quadratic form and let `g` be the index remaining after adjoining any one integer column. For the parameters of [Window](Bernoulli/Window.lean), if `2^u log F ≥ 2n` then `l log F < 1.6 × 10^18 log g` except on a set of probability at most `(1+(n+1)^2) 2^(-nu)`. A single labeling controls all digit sums in a large cluster.
- [CarryChain](Bernoulli/CarryChain.lean), [BandGap](Bernoulli/BandGap.lean), and [MaskChoice](Bernoulli/MaskChoice.lean) compare character averages on an arbitrary subgroup in the modular kernel of a real nonsingular bit matrix. A record of centered binary carries determines a frequency. Counting paths with fixed affine corrections gives a decrease between two scales, and coordinate thinning yields two sets for row tests. The modulus need not be prime.
- [QuotientTail](Bernoulli/QuotientTail.lean) proves a uniform estimate for joint binary sums in a product of finite cyclic groups. With the explicit hypotheses of [TestBudget](Bernoulli/TestBudget.lean), the probability of a real nonsingular core admitting a family of modular null vectors above the size threshold with a common atom of mass at least `exp(-s)` is at most `exp(-ng/32)`. The proof samples ternary representations, records integer values only on bases of the tested relations, and exposes two independent blocks successively.
- [TorsionPrice](Bernoulli/TorsionPrice.lean) optimizes
  $\log |K[d]|-j\log d$ over positive $d$, for a finite abelian group $K$.
  [ProfileStep](Bernoulli/ProfileStep.lean) proves a one-border inequality
  at every modulus. It tests a single vector selected before the new
  row is exposed and charges twice the logarithm of a divisor.
- [ProfileIndex](Bernoulli/ProfileIndex.lean) links the modular kernel
  to the integer cokernel and the optimal cyclic index.
  [CornerTail](Bernoulli/CornerTail.lean) proves a simultaneous bound over
  all moduli by finding a principal block whose entries are forced
  when the kernel projects onto the corresponding coordinates.
- [DivisorPrice](Bernoulli/DivisorPrice.lean) and [SliceTest](Bernoulli/SliceTest.lean)
  count the possible divisors of a single query.
  [UniformMoment](Bernoulli/UniformMoment.lean) bounds a truncated exponential
  moment of the first profile uniformly over positive moduli.
  [Middle](Bernoulli/Middle.lean) controls the sixteenth moment of the number
  of short integral columns restricted to
  $2n/2^u\le \log F\le n/10^{320}$, where $u$ is any fixed positive multiple
  of the binary length of the binary length of $n$.
- [BranchGap](Bernoulli/BranchGap.lean) derives a deterministic gap
  below the full cube from a uniform large-order atom hypothesis and
  a lower bound on the exponent of the modular kernel. The atom
  hypothesis in this lemma is explicit.
- [FiberPlane](Bernoulli/FiberPlane.lean), [PlaneRows](Bernoulli/PlaneRows.lean), [OrderHeight](Bernoulli/OrderHeight.lean) and [ApartSize](Bernoulli/ApartSize.lean) recover a lattice from a short list of ternary differences. In a large-order modular null vector with a large binary atom, every bounded nonzero multiple admits many subset sums separated even modulo images of bounded lattice vectors.
- [CommonMask](Bernoulli/CommonMask.lean), [TestWeight](Bernoulli/TestWeight.lean), [WeightPeak](Bernoulli/WeightPeak.lean) and [AssembleScreen](Bernoulli/AssembleScreen.lean) construct a tuple of modular null vectors with small phases on a fixed family of independent rows. Every bounded nonzero integer combination has an exponentially small binary Fourier transform on a common small set of coordinates.
- [PivotLabels](Bernoulli/PivotLabels.lean), [PhaseGram](Bernoulli/PhaseGram.lean), [ScreenCount](Bernoulli/ScreenCount.lean) and [CubeTail](Bernoulli/CubeTail.lean) quantify the cost of rounding those tests and resampling a cross block. For each fixed modulus, an invertible binary matrix has an exceptional modular null vector of log order at least $n\ell/u$ and binary atom exceeding $e^{-0.69n}$ with probability at most $e^{-10n}$ for all sufficiently large $n$. Here $\ell$ and $u$ are successive binary lengths.
- [PaddedControl](Bernoulli/PaddedControl.lean), [Traceable](Bernoulli/Traceable.lean) and [EdgeTail](Bernoulli/EdgeTail.lean) propagate a stronger truncated profile moment along a sequence of principal deletions, including singular intermediate minors. The first profile tail bound requires an invertible principal deletion. A higher profile admits a stronger bound without that condition.
- [JointPivot](Bernoulli/JointPivot.lean) and [DoubleMean](Bernoulli/DoubleMean.lean) use a maximum off-diagonal cofactor to handle the case with no invertible principal deletion. [HugeLimit](Bernoulli/HugeLimit.lean) and [LargeContribution](Bernoulli/LargeContribution.lean) finish the contribution above every fixed logarithmic cutoff. For each fixed positive integer $D$ and all sufficiently large $n$, writing $u=D\,\mathrm{digits}(\mathrm{digits}(n))$ and $h=n/2^u$, the expected weighted contribution on $\log F\ge 2h$ is at most $2e^{-h}+e^{-0.05n}$.
- [SecondRound](Bernoulli/SecondRound.lean), [KeyCharge](Bernoulli/KeyCharge.lean) and [AtomScale](Bernoulli/AtomScale.lean) improve the integer atom sum by a second round of almost-period selection. For the height and support range of `Arc.refined_sum`, the sum over integer inputs has upper bound $(512/2^{\lfloor\ell/2\rfloor-4u})^n$ even with a separate target for each input.
- [SignTest](Bernoulli/SignTest.lean), [IntegerNet](Bernoulli/IntegerNet.lean) and [OperatorTail](Bernoulli/OperatorTail.lean) prove that the operator norm of the symmetric sign matrix exceeds $200\sqrt n$ with probability at most $e^{-60n}$.
- [TargetCount](Bernoulli/TargetCount.lean), [DenseInputs](Bernoulli/DenseInputs.lean), [SparseMod](Bernoulli/SparseMod.lean) and [ArcTail](Bernoulli/ArcTail.lean) give a Fourier estimate for shifted linear equations over arbitrary cyclic rings. For a fixed matrix shift, target and exceptional coordinate set, a nonzero solution carrying a large binary transform off that set occurs with probability at most $2^{-\lfloor n/4\rfloor}$ under the explicit size conditions in `Arc.fan_tail`.
- [TransformLaw](Bernoulli/TransformLaw.lean), [BorderModes](Bernoulli/BorderModes.lean) and [OrbitBudget](Bernoulli/OrbitBudget.lean) compare any nonnegative test invariant under adding old columns to the new basis vector. Under the ready-core conditions, the binary border costs a factor at most $1+2^{-3k}$ over its uniform modular average. [RegularTail](Bernoulli/RegularTail.lean) controls failure of the Fourier part of these conditions. The separate kernel-size condition is explicit.
- [ChartTest](Bernoulli/ChartTest.lean) and [ExtensionMass](Bernoulli/ExtensionMass.lean) give an invariant extension test for an integral factorization $A=R^T D R$ with $|\det R|=h$. Its uniform modular average is at most $1/(ht^2)$ for a new index factor $t$. [FitProjection](Bernoulli/FitProjection.lean) and [GridRecursion](Bernoulli/GridRecursion.lean) recover the test parameters of every extension and bound the count of distinct row lattices at each prescribed index.
- [IndexWeight](Bernoulli/IndexWeight.lean), [MomentStep](Bernoulli/MomentStep.lean) and [MomentChain](Bernoulli/MomentChain.lean) handle the weight $\sqrt{m}+p^2\mathbf{1}_{p\mid m}$ on a grid of index $m$. Given the stated failure bounds on the preceding minors, the weighted count up to the cutoff has expectation at most $8e^{17}$ on one event common to all primes.
- [KernelPrice](Bernoulli/KernelPrice.lean), [EligibleTail](Bernoulli/EligibleTail.lean) and [PrimeMass](Bernoulli/PrimeMass.lean) discharge the preceding failure hypotheses. For any fixed positive $D$, put $u=D\operatorname{digits}_2(\operatorname{digits}_2 n)$ and $M=2^{\lfloor n/2^{21u}\rfloor}$. For large $n$ there is a common event with failure probability at most $\exp(-n/2^{23u})$. On this event, the unnormalized expected number of grids with index at most $M$ divisible by $p$ is at most $8e^{17}/p^2$. The probability of a grid of index in $[K,M]$ on the same event is at most $8e^{17}/\sqrt{K}$.
- [IndexDivisor](Bernoulli/IndexDivisor.lean), [SmoothRecord](Bernoulli/SmoothRecord.lean) and [SheetForm](Bernoulli/SheetForm.lean) represent maximal integral extensions by actual integer factorizations. [RecordRigidity](Bernoulli/RecordRigidity.lean) and [MaximalCount](Bernoulli/MaximalCount.lean) show that the truncated count bounds the number of marked maximal extensions when the common denominator and index exclusion hypotheses hold.
- [RareIndex](Bernoulli/RareIndex.lean) controls the index left after adjoining a shifted bit column, for each fixed translation. [CyclicCover](Bernoulli/CyclicCover.lean) and [CoverBorder](Bernoulli/CoverBorder.lean) turn this into a common denominator for pairings across integral extensions. [ShiftedGood](Bernoulli/ShiftedGood.lean) proves a masked first-moment bound of $144e^{17}/p^2$ for maximal extensions admitting a nonintegral vector of order $p$ modulo the integer lattice. The exceptional probability is at most $\exp(-n/2^{34u})$ for each fixed integer shift of the last row and column, with the range of primes specified by `Zone.shifted_good`.
- [DatumTail](Bernoulli/DatumTail.lean) supplies simultaneous bounds for the number of divisors of the absolute determinant and the part of the cokernel left outside a cyclic subgroup, on a bit minor of order $n+1$. [SharedFactors](Bernoulli/SharedFactors.lean) controls primes common to two consecutive minors. [DivisorMean](Bernoulli/DivisorMean.lean) counts divisors coprime to the old determinant via a modular Schur complement.
- [SchurPair](Bernoulli/SchurPair.lean) gives a partition for the reverse count even when the new nonsingular matrix has a large cokernel. If the retained minor has the data in [BorderLabels](Bernoulli/BorderLabels.lean), one needs at most $4g^5\tau(|\det A|)^2$ labels to make inverse pairings of differences integral on each class. The proof uses [MatchedNumerators](Bernoulli/MatchedNumerators.lean) for a common denominator and [IntrinsicCode](Bernoulli/IntrinsicCode.lean) for the two remaining integer coordinates.
- [RankTwoTail](Bernoulli/RankTwoTail.lean) applies the isotropic lattice argument simultaneously to inverse matrices modified on two rational directions. [ColumnPrice](Bernoulli/ColumnPrice.lean) bounds the probability of a reverse column with fixed special entries by $\exp(3n/2^u)2^{-n}$ under the exact hypotheses in [ReverseCount](Bernoulli/ReverseCount.lean). These include the size of the ordinary solution and bounds on the change of the self-pairing at each extension.
- [PartialRate](Bernoulli/PartialRate.lean) controls vectors annihilated on all but two coordinates, assuming the visible columns are nonzero and distinct. [FixedCorner](Bernoulli/FixedCorner.lean) then bounds a reverse column orthogonality probability for arbitrary integral corner entries. [DegenerateStep](Bernoulli/DegenerateStep.lean) and [InvertibleStep](Bernoulli/InvertibleStep.lean) bound the cost of singular and nonsingular exchanges, respectively, under the stated column conditions.
- [TerminalCap](Bernoulli/TerminalCap.lean) constructs a common admissible set with a first moment bound for unmarked and prime-marked maximal extensions, uniformly in the prescribed corner. [TwoSteps](Bernoulli/TwoSteps.lean) bounds the probability of a failed exchange along either of two consecutive replacements satisfying the conditions in `Attempt`. The nested events swap the order of the two special coordinates between steps.
- [NoAnomaly](Bernoulli/NoAnomaly.lean) uses a fixed inverse quadratic form to rule out short integral coincidences supported on the two distinguished coordinates. [SourcePass](Bernoulli/SourcePass.lean) bounds the exceptional probability on the invertible source by $\exp(-n/2^{37u})$ in the specified range, and [SourceMean](Bernoulli/SourceMean.lean) gives a bounded first moment for the surviving maximal extensions.
- [PlaneScene](Bernoulli/PlaneScene.lean) defines finite families of points with pairwise bounds relative to the ordinary block. [FrameExchange](Bernoulli/FrameExchange.lean) verifies that each admissible ordered pair in a family on a passing source gives an invertible accepted matrix. [PlaneSize](Bernoulli/PlaneSize.lean) bounds the family size by $\exp(4n/2^u)$.
- [PlaneRecovery](Bernoulli/PlaneRecovery.lean) recovers the source and the chosen points from the target and the two old units. [PlaneCone](Bernoulli/PlaneCone.lean) and [PlaneClass](Bernoulli/PlaneClass.lean) group the possible reverse points by two logarithmic coordinates. This gives a bound of $((420l+3)^2 M)^2$ for each destination in [ReverseTrips](Bernoulli/ReverseTrips.lean) when all original families have size at most $M$. [AllTrips](Bernoulli/AllTrips.lean) sums this over the admissible targets.
- [DirectionForcing](Bernoulli/DirectionForcing.lean) projects a basis modulo a prime onto two coordinates to force a mark on the new lattice. [LayerCost](Bernoulli/LayerCost.lean) combines the forward choices and reverse multiplicities in each dyadic layer. [CapacitySum](Bernoulli/CapacitySum.lean) sums the largest family sizes over passing sources, with an explicit bound proportional to $(n+1)(420l+3)^4 n/2^u$ after division by the number of bit matrices, for fixed $K$.
- [CompletionCluster](Bernoulli/CompletionCluster.lean) embeds the qualified columns associated with a single source lattice in one family. [RetainedPairs](Bernoulli/RetainedPairs.lean) turns the capacity sum into an explicit probability bound for a passing frame with a qualified last row.
- [InverseCluster](Bernoulli/InverseCluster.lean) includes both the original short solutions and all solutions of norm at most the dimension. The projection argument and the estimates for the enlarged branch count use the same constants.
- [RareDeletion](Bernoulli/RareDeletion.lean) bounds the contribution of light completions on any sufficiently rare set of cores. [EligiblePairs](Bernoulli/EligiblePairs.lean) removes the pass condition. For every fixed budget at least 64, [ReadyLimit](Bernoulli/ReadyLimit.lean) proves that the probability of a qualified light completion at a fixed ordered triple is $o(N^2 2^{-N})$ in bit-matrix dimension $N=n+3$.
- [TripleAverage](Bernoulli/TripleAverage.lean) counts ordered witnesses with multiplicity. [TripleReduction](Bernoulli/TripleReduction.lean) proves the desired asymptotic conditional on an eventual covering property with fixed positive density. [TripleCount](Bernoulli/TripleCount.lean) supplies the remaining deterministic estimate via [FamilyReduction](Bernoulli/FamilyReduction.lean).
- [ShortInterval](Bernoulli/ShortInterval.lean) derives a concentration inequality for a Rademacher sum by testing with a clipped linear function. [TwoIntervals](Bernoulli/TwoIntervals.lean) handles a pair of intervals away from the coordinate axes. [RowTests](Bernoulli/RowTests.lean) multiplies the bounds across independent cross-block rows of a symmetric matrix.
- [SupportNet](Bernoulli/SupportNet.lean) constructs a net on each coordinate subspace with at most $(4096M)^d$ points at resolution $1/M$ in dimension $d$. [ThinUnion](Bernoulli/ThinUnion.lean) and [SparseGridCost](Bernoulli/SparseGridCost.lean) give the resulting two-interval union bound with separate budgets for sparse supports and exceptional rows.
- [Typical](Bernoulli/Typical.lean) treats two-valued images away from the coordinate axes. [UnitSpread](Bernoulli/UnitSpread.lean) proves that, outside a negligible event, every unit vector whose image under the bit matrix is supported on at most two positions has positive energy outside every small coordinate set. Both conclusions hold simultaneously over the indicated vectors.
- [NoGaps](Bernoulli/NoGaps.lean) proves that for each fixed positive density there is a positive constant such that, on a typical bit matrix, every vector mapped to at most two nonzero entries retains at least that fraction of its squared norm on every set of the prescribed density. The result applies simultaneously to all two-column combinations of the inverse of a nonsingular core.
- [AxisPattern](Bernoulli/AxisPattern.lean) and [AxisDistance](Bernoulli/AxisDistance.lean) bound the contribution of near-axis solutions using fixed inverse quadratic forms. [SolutionSpread](Bernoulli/SolutionSpread.lean) proves that every fresh admissible column whose deleted pivot has maximum absolute value satisfies a uniform energy bound away from small coordinate sets on typical cores.
- [RegularPool](Bernoulli/RegularPool.lean) finds a positive density of kernel coordinates bounded both above and below after normalization. [GoodDeletions](Bernoulli/GoodDeletions.lean) transfers the no-gaps bound to every such deletion. [FamilyReduction](Bernoulli/FamilyReduction.lean) reduces the asymptotic to a deterministic counting property of this family.
- [PivotMetric](Bernoulli/PivotMetric.lean) represents all normalized inverse entries by a single symmetric table. [LocalColumns](Bernoulli/LocalColumns.lean) and [RmsGaps](Bernoulli/RmsGaps.lean) transfer the energy bound to differences of normalized columns extended by zero at the deleted index.
- [SurfaceInverse](Bernoulli/SurfaceInverse.lean) proves the ordinary block is invertible using three vectors corrected off the exposed positions. [ReducedPoints](Bernoulli/ReducedPoints.lean) identifies the residuals with entries of the reduced matrix. [SurfaceReady](Bernoulli/SurfaceReady.lean) gives a sufficient criterion for the completion counted earlier.
- [TriangleRule](Bernoulli/TriangleRule.lean) gives an explicit test using the determinant and two adjugate combinations. [ThreeRatios](Bernoulli/ThreeRatios.lean) clears a common determinant from the residual estimates, and [TriangleWorks](Bernoulli/TriangleWorks.lean) proves that each passing triple contributes to the score.
- [QuietPivot](Bernoulli/QuietPivot.lean) bounds exceptional degrees under a small score hypothesis. [SharpLink](Bernoulli/SharpLink.lean) and [PeakColumn](Bernoulli/PeakColumn.lean) compare typical entries with the maximum edge. [DenseSeed](Bernoulli/DenseSeed.lean) extracts a large set where every vertex has very few small incident edges.
- [ColumnAnchor](Bernoulli/ColumnAnchor.lean) and [SeedPivot](Bernoulli/SeedPivot.lean) give a dense graph of failed triples at a common column scale. [LargeDiagonal](Bernoulli/LargeDiagonal.lean) and [DiagonalFloor](Bernoulli/DiagonalFloor.lean) control both ends of the diagonal range. [SignedSites](Bernoulli/SignedSites.lean) restricts to one sign.
- [EdgeTone](Bernoulli/EdgeTone.lean) factors a corner determinant using the relative sign of its off-diagonal entry. [RayIdentity](Bernoulli/RayIdentity.lean) rewrites the adjugate columns. [RelativeFit](Bernoulli/RelativeFit.lean) and [RayEntry](Bernoulli/RayEntry.lean) bound the error by the actual distance between normalized columns.
- [RelativeSign](Bernoulli/RelativeSign.lean) and [OppositeTones](Bernoulli/OppositeTones.lean) control sign differences on common neighbors. [SingleTone](Bernoulli/SingleTone.lean) selects an almost monochromatic set, [PositivePatch](Bernoulli/PositivePatch.lean) excludes the positive sign by a diameter argument, and [PatchTriangle](Bernoulli/PatchTriangle.lean) finds a second failed test.
- [MovedPivot](Bernoulli/MovedPivot.lean) bounds the new determinant. [IdealEdges](Bernoulli/IdealEdges.lean) and [AreaFloor](Bernoulli/AreaFloor.lean) control its perturbation and exclude the negative sign. [TripleCount](Bernoulli/TripleCount.lean) establishes the density bound and [Singularity](Bernoulli/Singularity.lean) concludes both limits.

</details>
