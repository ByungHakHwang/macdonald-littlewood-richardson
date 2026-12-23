# Macdonald structure constants and Littlewood–Richardson coefficients

This repository contains a Lean 4 formalization of theorems on products of Macdonald polynomials. They answer a question of Macdonald (1988) and prove two conjectures of Stanley (1989).

## The problem

Let $`P_\lambda(q,t)`$ be the Macdonald symmetric functions. Their structure constants $`f^\nu_{\lambda\mu}(q,t)`$ are the rational functions given by

```math
P_\lambda P_\mu=\sum_\nu f^\nu_{\lambda\mu}(q,t)\,P_\nu .
```

At $`q=t`$ the functions $`P_\lambda`$ become the Schur functions, and $`f^\nu_{\lambda\mu}`$ becomes the Littlewood–Richardson coefficient $`c^\nu_{\lambda\mu}`$, a nonnegative integer. Two questions ask how much of $`f^\nu_{\lambda\mu}`$ is controlled by this integer.

1. **Support.** Is $`f^\nu_{\lambda\mu}\ne0`$ exactly when $`c^\nu_{\lambda\mu}\ne0`$? Macdonald asked this in 1988. Stanley conjectured the analogous statement for Jack polynomials in 1989.
2. **Hook products.** If $`c^\nu_{\lambda\mu}=1`$, is $`f^\nu_{\lambda\mu}`$ a product of hook factors? Stanley conjectured this for Jack polynomials in 1989.

For the second question, let a cell $`s`$ of a Young diagram have $`a`$ cells to its right and $`l`$ cells below it, and put

```math
b(s)=b(a,l)=\frac{1-q^{a}t^{l+1}}{1-q^{a+1}t^{l}} .
```

The Macdonald form of the conjecture says that there are sets of cells $`S_\lambda\subseteq\lambda`$, $`S_\mu\subseteq\mu`$ and $`S_\nu\subseteq\nu`$ with $`|S_\nu|=|S_\lambda|+|S_\mu|`$ such that

```math
f^\nu_{\lambda\mu}=\frac{\prod_{s\in S_\nu}b(s)}{\prod_{s\in S_\lambda}b(s)\,\prod_{s\in S_\mu}b(s)} .
```

For example, for $`\lambda=\mu=(2,1)`$ and $`\nu=(3,3)`$ we have $`c^\nu_{\lambda\mu}=1`$ and

```math
f^\nu_{\lambda\mu}=\frac{b(0,1)}{b(0,0)}=\frac{(1-q)(1+t)}{1-qt} .
```

## The results

The answer to both questions is yes. The proof is geometric. The union graph is the closure of the set of triples $`(Z_1,Z_2,Z_1\cup Z_2)`$ in a product of Hilbert schemes of points in the plane, where $`Z_1`$ and $`Z_2`$ are disjoint. For $`|\nu|=|\lambda|+|\mu|`$, the three monomial ideals of $`\lambda`$, $`\mu`$ and $`\nu`$ give a point $`p`$ of this product.

1. **Support.** $`f^\nu_{\lambda\mu}\ne0`$ if and only if $`c^\nu_{\lambda\mu}>0`$, and if and only if $`p`$ lies on the union graph.
2. **Smoothness.** $`p`$ is a smooth point of the union graph if and only if $`c^\nu_{\lambda\mu}=1`$.
3. **Hook products.** If $`c^\nu_{\lambda\mu}=1`$, then $`f^\nu_{\lambda\mu}`$ is a hook product as above. The exponent of each $`b(a,l)`$ is read off from the tangent space of the union graph at $`p`$. These exponents describe all possible choices of the sets of cells.
4. **Computing the exponents.** The exponents are computed from Schur functions, by a formula for the $`t`$-derivative at $`t=q`$ of the coefficient of the horizontally stretched triple.
5. **A selection rule.** An explicit rule selects the cells by their contents. Transposing the three diagrams exchanges the selected cells with the others, except for the diagonal cells when all three diagrams are self-conjugate.

Specialization to Jack polynomials gives Stanley's two conjectures.

## The formalization

The theorems are stated in [`QtSelection/MainResults.lean`](QtSelection/MainResults.lean) and, for the selection rule, in [`QtSelection/MainContentRule.lean`](QtSelection/MainContentRule.lean). Their names are in the namespace `QtSelection.MainResults`. They have no hypotheses beyond those of the mathematical statements. The results from the literature that the proofs use are proved in this repository or in Mathlib, among them Haiman's theorem that the isospectral Hilbert scheme is flat over the Hilbert scheme.

| Result | Declarations |
|---|---|
| Support | `macdonaldSupport`, `monomialUnionGraphGeometry` |
| Smoothness | `monomialUnionGraphGeometry` |
| Hook products | `macdonaldHookFactorization`, `monomialUnionGraphEulerProduct`, `selectionBalance` |
| Computing the exponents | `macdonaldHookExponents`, `macdonaldHookReplication` |
| A selection rule | `contentSelectionRule`, `contentProjection`, `contentProjectionRecursion` |
| Jack polynomials | `jackSupport`, `jackCellSelection`, `integralJackPairing` |

In these statements `stableStructureCoeff` is $`f^\nu_{\lambda\mu}`$, `LR.coefficient` is $`c^\nu_{\lambda\mu}`$, and a `DiagramTriple` consists of the diagrams `left`, `right` and `output` of $`\lambda`$, $`\mu`$ and $`\nu`$. Rows and columns are numbered from zero.

| Directory of `QtSelection` | Contents |
|---|---|
| `Macdonald`, `Jack` | Macdonald and Jack polynomials and their structure constants |
| `LR` | Littlewood–Richardson coefficients, hives and Horn inequalities |
| `Geometry` | Hilbert schemes, isospectral Hilbert schemes, the union graph and its tangent spaces |
| `FirstOrder` | The derivative at $`t=q`$ |
| `ContentRule` | The selection rule and the computation of its projections |
| `Upstream` | Code from other projects, with their licenses and notices |

### Building

Install [elan](https://github.com/leanprover/elan) and run the following commands in the root of the repository. The first command downloads the compiled files of Mathlib.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean Checks.lean
```

`Audit.lean` checks that every declaration of the library depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`. `Checks.lean` computes the examples.

### Third-party code

The development depends on [Mathlib](https://github.com/leanprover-community/mathlib4) and [PartitionDivisionLean](https://github.com/PerAlexandersson/PartitionDivisionLean). The directory [`QtSelection/Upstream`](QtSelection/Upstream) contains adapted files from [NYLL](https://github.com/n-yamaguchi-0729/NYLL), [Stacks](https://github.com/AxiomMath/Stacks) and [Tau Ceti](https://github.com/TauCetiProject/TauCeti). All of this code is under the Apache License 2.0. The files keep their copyright headers, and adapted files outside this directory name their source or its license in the header.

## Authors

Byung-Hak Hwang, Chul-hee Lee and Chanho Min

## References

- I. G. Macdonald, *A new class of symmetric functions*, Sém. Lothar. Combin. 20 (1988), B20a.
- R. P. Stanley, *Some combinatorial properties of Jack symmetric functions*, Adv. Math. 77 (1989), 76–115.

The comments in the files refer to numbered statements of the following papers.

- C. Angiuli and H. Bercovici, *The number of extremal components of a rigid measure*, J. Combin. Theory Ser. A 118 (2011), 1925–1938.
- H. Bercovici, B. Collins, K. Dykema, W. S. Li and D. Timotin, *Intersections of Schubert varieties and eigenvalue inequalities in an arbitrary finite factor*, J. Funct. Anal. 258 (2010), 1579–1627.
- P. Bürgisser and C. Ikenmeyer, *Deciding positivity of Littlewood–Richardson coefficients*, SIAM J. Discrete Math. 27 (2013), 1639–1681.
- M. Haiman, *Hilbert schemes, polygraphs and the Macdonald positivity conjecture*, J. Amer. Math. Soc. 14 (2001), 941–1006.

## License

Released under the [Apache License 2.0](LICENSE).
