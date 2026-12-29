# A diagonal projection estimate and a common null carrier for scalar measures

Adam Henriksson · [Preprint](paper.pdf) · [Zenodo](https://zenodo.org/records/25673364) · [Statements](Challenge.lean) · [Proofs](Solution.lean)

A spectral partition can have many cells, each with a different error vector. Estimating all cells separately and adding their norms can lose a factor that grows with the partition. Orthogonality lets the estimate depend instead on the cost of a single series majorant. In the application, the coefficients may oscillate with energy, and the cost depends only on bounds for their absolute values.

## The projection estimate

[Section 2, Lemma 4, p. 5](paper.pdf#page=5) uses the spectral theorem to obtain bounds on a partition of the energy interval. [`Angular.diagonal`](AngularProof/Projection.lean) starts at the next step.

Let $E$ be a complex inner product space. For each positive integer $n$, suppose there are linear maps $P_i$ on $E$ with pairwise orthogonal ranges, satisfying $\sum_i\|P_i x\|^2\leq\|x\|^2$. The maps may depend on $n$. For a fixed source $f$, the sum $\sum_i P_i f$ must equal the same vector $z$ on every mesh. Suppose the errors have convergent expansions

$$
F_i=\sum_j c_{ij}v_j,\qquad |c_{ij}|\leq b_j,\qquad
\sum_j b_j\|v_j\|=B.
$$

The vectors $v_j$ and bounds $b_j\geq 0$ are common to all cells and meshes. The comparison allows an arbitrary index type for the series and assumes convergence explicitly. If $\|P_i(f+F_i)\|\leq D/n$ on every cell for a fixed $D$, then **$\|z\|\leq B$**.

Indeed, summing over the cells for a single $j$ costs at most $b_j\|v_j\|$ by orthogonality and Bessel’s inequality. Each cell map is continuous by the same inequality, so it preserves the indicated sums. The sum of the corrected residuals has squared norm at most $D^2/n$. Refining the mesh removes this last error.

## One carrier for every vector

[Section 7, p. 35](paper.pdf#page=35) uses small spectral projections on sets of nearly full Lebesgue measure. [`Angular.commonCarrier`](Solution.lean) gives an abstract criterion for this step.

On a measurable space with reference measure $m$, suppose $\mu_u(A)=\|P(A)u\|^2$ for every vector $u$ and measurable set $A$, where each $\mu_u$ is a measure and each $P(A)$ is a continuous linear map. Let $K_i$ be countably many measurable windows. Let $S_t$ be measurable sets such that $\sum_t m(K_i\setminus S_t)<\infty$ for each $i$.

For each member $f_j$ of a dense family, assume that all sufficiently late $P(S_t)f_j$ satisfy the mesh hypotheses above, now with series indexed by the natural numbers. The starting time and bounds may depend on $j$. For fixed $j$, the costs must satisfy $\sum_t B_{jt}^2<\infty$. The series data and the constant $D$ may vary with both $j$ and $t$.

The projection estimate gives $\sum_t\mu_{f_j}(S_t)<\infty$. By the [carrier argument](AngularProof/Carrier.lean), the union $N$ of the sets $\limsup_t(K_i\setminus S_t)$ is $m$-null. Every point of a window outside $N$ eventually lies in $S_t$, while $\limsup_t S_t$ has zero measure for each $\mu_{f_j}$. Thus $P((\bigcup_i K_i)\setminus N)$ vanishes on the dense family. Continuity makes it zero everywhere.

The **same measurable null set** carries every $\mu_u$ on the union of the windows. In particular any measure absolutely continuous with respect to $m$ and dominated by $\mu_u$ gives that union measure zero. No union of exceptional sets over the dense family is needed.

## Scope and sources

The scalar measures and mesh estimates are hypotheses. The cell maps may be zero and need not be idempotent. The hypotheses on $P$ do not require a projection-valued measure. The windows need not be nested or exhaust the entire space. The conclusion permits atoms and zero measures. In the preprint the argument fixes a coupling and an interior perturbation. Different choices may give different null sets.

The comparison leaves open the construction of the potential, the derivation of the mesh bounds from the differential equation, exclusion of eigenvalues and the sharp weighted threshold. In particular it gives no proof of pure singular continuity. The mathematical novelty of the abstract statements has not been assessed.

The two arguments draw on Adam Henriksson’s [preprint](paper.pdf) and the associated [Lean archive](https://doi.org/10.5281/zenodo.25673364). For context, the preprint discusses Simon’s Problem 8, the angular constructions of [Becker and Yang](https://arxiv.org/abs/2610.31637v1) and [Siraji](https://doi.org/10.5281/zenodo.21521842), and [Denisov’s work on sparse barriers](https://arxiv.org/abs/math-ph/0511008). The spectral theorem background is described in Reed and Simon, *Methods of Modern Mathematical Physics I*, Chapter VIII. Mathlib supplies the inner product, summability, continuity and Borel–Cantelli results used in Lean.

The [supporting library](AngularProof.lean) retains the ten archived modules and the 31 declarations listed in the original axiom report. It also covers transfer matrices, schedules and several scalar estimates. Only the two results above are selected for comparison. The first is one of the 31 archived declarations. The second joins the archived projection and carrier arguments with a summability comparison and an extension by density. The command `lake build AngularProof` builds the complete supporting library.

Adam Henriksson is the author of the preprint. Its disclosure credits AI assistance with the research, programs and drafting, and names GPT-6.3 Astra as the principal AI contributor to the proof. OpenAI Codex (GPT-6) prepared this Lean project, including the combined carrier argument. No independent review is claimed.

## Verification

[Challenge.lean](Challenge.lean) imports only Mathlib. [Solution.lean](Solution.lean) imports the diagonal estimate from the proof library and proves the common carrier criterion independently of the challenge. [comparator.json](comparator.json) lists the targets and permitted axioms. [formalization.yaml](formalization.yaml) records the correspondence with the paper.

The project uses Lean 4.37.1 and Mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. With Git, elan and Python 3.11 or later installed, run the following from the repository root.

```sh
python3 scripts/check.py
lake exe cache get
lake build Challenge Solution
python3 scripts/audit.py
```

The audit checks the transitive axiom dependencies of the comparison targets against `propext`, `Classical.choice` and `Quot.sound`. On Linux with Bubblewrap installed, `scripts/verify-comparator.sh` also runs Lean’s Comparator. The [preflight workflow](.github/workflows/preflight.yml) runs Palomar’s full mechanical checks.

[Sources and attribution](NOTICE.md) · [CC BY 4.0](LICENSE)
