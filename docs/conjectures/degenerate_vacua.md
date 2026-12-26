# The area law for several nearly degenerate ground states

**Status, 2026-12-26. Theorem A is proved in Lean for spins**, that is for finitely many states at a site, a Hamiltonian of finite range on any finite region of the plane, and an order parameter on a ball of fixed radius: `LGT.exists_regionEntropy_le_of_orderParameter` (`States/OrderParameterAreaLaw.lean`). **For gauge theories with canonical fermions on the torus Theorem A is proved in Lean too**, for every compact matrix group and without a cutoff of the link spaces: `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_vacua_torus` (`Examples/VacuumAreaLawTorus.lean`). Its hypotheses are the gap above `W`, a bound (M) of the mean electric energy of every link in every state of `W`, and the order parameter; none of them is proved there. Theorem B is proved in Lean for the parity of the fermions on lattices placed in the plane (`Examples/ParitySectorVacua.lean`), and so is the bound of the entropy of a superposition. Everything else for which no declaration is named is a paper argument. The area laws of `physical_gap.md` ask for *one* ground state with a gap above it. If a discrete symmetry is broken there are several vacua whose energies approach each other as the lattice grows, so that hypothesis fails with a `Δ` that does not depend on `L`. This is what one expects for massless staggered fermions.

## The question and the verdict

*Setting.* `W` is a space of gauge-invariant states, `dim W = q`, spanned by eigenvectors of `H` with energies in `[E₀, E₀ + δ]`, and `⟨y, H y⟩ ≥ (E₀ + Δ) ‖y‖²` for the physical `y ⟂ W`. `P` is the projection onto `W`. Is `S_φ(R) ≤ C |∂R|` for every unit vector `φ ∈ W`, with `C` independent of `L`?

1. **Yes, if a local observable tells the vacua apart** (Theorem A), for `δ ≤ c Δ`. `c` does not depend on `L`; the splitting need not go to zero. This is the case of a broken discrete symmetry with a local order parameter, also if the symmetry is a translation, as the chiral symmetry of staggered fermions is. The present theorem is used as it is, for a changed Hamiltonian.
2. **Yes, if the low states lie in different sectors of an on-site symmetry** (Theorem B), for every `δ < Δ`. No order parameter is needed. For staggered fermions this is *not* the relevant symmetry.
3. **Open** if the vacua are not distinguished by operators on balls of a fixed size, as with topological order. The proof of the area law cannot be used for `W` step by step: the amplification is false for a superposition of two vacua. No counterexample to the area law was found.

A gap above `W` is a hypothesis throughout. A broken *continuous* symmetry, such as that of several massless flavours, has gapless excitations and is excluded by it.

## Two lemmas on entropies

**Lemma 1.** If `ρ ≤ c σ` for two states, then `S(ρ) ≤ c S(σ)`.

*Proof.* `S(ρ) ≤ -tr ρ log σ`, since the relative entropy is not negative, and `-log σ ≥ 0`, so `-tr ρ log σ ≤ -c tr σ log σ`. ∎

**Lemma 2.** Let `χ_1, …, χ_q` be unit vectors with `P ≤ c Σ_j |χ_j⟩⟨χ_j|`. Then for every unit vector `φ ∈ W` and every region, `S_φ(R) ≤ c q (max_j S_{χ_j}(R) + log q)`.

*Proof.* `|φ⟩⟨φ| ≤ P ≤ c q σ` with `σ` the average of the `|χ_j⟩⟨χ_j|`. The partial trace preserves this. Lemma 1 and `S(σ_R) ≤ max_j S_{χ_j}(R) + log q`. ∎

**In Lean**, in a form with an additive constant (`Net/SuperpositionEntropy.lean`): for `Σ_j |z_j|² ≤ 1` and vectors of norm at most one, not necessarily orthogonal, `S(Σ_j z_j Ω_j) ≤ Σ_j S(Ω_j) + q log q`, in any number of dimensions (`LGT.SiteEntropy.entanglementEntropy_sum_smul_le`, and `LGT.BoxEntropy.configEntropy_sum_smul_le` for sets of sites). The proof does not use the relative entropy: the matrix of the superposition is that of all `Ω_j` side by side times a contraction.

So it is enough to have *some* basis of `W` with the area law, at the cost of the factor `q`. For an orthonormal basis `c = 1`.

## Theorem A: vacua that a local observable distinguishes

**Hypotheses.** Besides those on `W`: a self-adjoint `A` with `‖A‖ ≤ 1`, on a ball of radius `ℓ`, gauge invariant and even in the fermions, such that **the `q` eigenvalues of `P A P` on `W` are at distance at least `ε > 0` from each other**. And `δ ≤ c₀ min(ε, 1/q) Δ` with a small number `c₀`.

**Conclusion.** `S_φ(R) ≤ C |∂R|` for every unit vector `φ ∈ W`, where `C` depends on the bounds of the interaction, `Δ`, `q`, `ℓ` and `ε`, and not on `L`. The planar area law for a unique ground state is used once for each vacuum. It is needed for `H` with one more bounded term on a ball of fixed size.

*The case of interest.* For staggered fermions let the translation by one site be broken, with two vacua. Then `A` is the density `(-1)^v ψ†_v ψ_v` at one vertex, up to a factor. The eigenstates in `W` may be even and odd superpositions, but the eigenvalues of `P A P` are near `± σ`, with `σ` the condensate, so `ε` is of the order `σ`. That there are such vacua with a gap above them is an expectation and not proved.

**In Lean, for spins** (`LGT.exists_regionEntropy_le_of_orderParameter`). For numbers `q` of states at a site, `R`, `ℓ`, `k`, `J`, `Δ > 0` and `ε > 0` there are `C` and `δ₀ > 0` such that `S(D; φ) ≤ C (|∂D| + 1)` for every set `D` of sites and every unit vector `φ` in the span of the `v_1, …, v_k`, if `δ ≤ δ₀`, the energies on the span are in `[E₀, E₀ + δ]` and those on its complement at least `E₀ + Δ` (`LGT.IsGappedVacua`), and `A` on a ball of radius `ℓ` has `⟨v_i, A v_j⟩ = m_j δ_ij` with `|m_i - m_j| ≥ ε`. Two steps are simpler than below: the penalty is `(4Δ/ε²)(Ã_r - m_j)²`, so that no smooth function of an operator is needed (`Net/VacuumPenalty.lean`), and `P` is replaced by the filter itself in step 3 (`Net/FilteredIntertwiner.lean`). `δ₀` is not explicit.

### Step 1: an observable that maps `W` to itself

`P A² P` is not `(P A P)²`, since a local density fluctuates, so `A` itself cannot be used to select a vacuum. Let `τ_t` be the evolution under `H` and

`Ã = ∫ ĝ(t) τ_t(A) dt`, with `g` smooth of a Gevrey class, `g(0) = 1`, `g(ω) = 0` for `|ω| ≥ Δ - δ`.

- The matrix elements of `Ã` between `W` and `W^⊥` have frequencies at least `Δ - δ`, so they vanish: `Ã W ⊆ W`, and `P` commutes with `Ã`.
- `M = Ã|_W` differs from `P A P` by `∫ ĝ(t) (τ_t(PAP) - PAP) dt`, of norm at most `C δ/Δ ≤ ε/4`. So its eigenvalues `m_1, …, m_q` are at distance at least `ε/2`. Let `v_j ∈ W` be the unit eigenvectors.
- By the Lieb–Robinson bound `Ã` is within `C e^{-c r^α}` of an operator `Ã_r` on the ball of radius `ℓ + r`. The on-site energies do not enter.

### Step 2: a Hamiltonian for every vacuum

Let `h_j` be a smooth function, `0 ≤ h_j ≤ 1`, `h_j(m_j) = 0`, and `h_j = 1` at distance at least `ε/4` from `m_j`. Since `P` commutes with `Ã`, **the function of the operator is the function on `W`**: `h_j(Ã)|_W = h_j(M) = 1 - |v_j⟩⟨v_j|`. Put

`a_j = h_j(Ã_r)`, `H_j = H + Δ a_j`,

with `r` so large that `‖h_j(Ã) - h_j(Ã_r)‖ ≤ (C/ε) ‖Ã - Ã_r‖ ≤ η`. For this `r ~ (log(1/(ε η)))^{1/α}` is enough. `a_j` is strictly local, gauge invariant, and `0 ≤ a_j ≤ 1`.

- *Gap.* `H + Δ h_j(Ã)` preserves `W` and `W^⊥`. It is at least `E₀ + Δ` on `W^⊥` and on the vectors of `W` orthogonal to `v_j`, and its mean in `v_j` is at most `E₀ + δ`. So `H_j` has a unique ground state `χ_j`, with a gap of at least `Δ - δ - 2 η Δ ≥ Δ/2`.
- *The ground state is near `v_j`.* `H + Δ h_j(Ã) - E₀ ≥ Δ (1 - |v_j⟩⟨v_j|)`, so `1 - |⟨v_j, χ_j⟩|² ≤ δ/Δ + 2 η`.
- *They span `W`.* With the right phases and `δ/Δ, 2 η ≤ 1/(64 q)`, the operator `Σ_j |P χ_j⟩⟨v_j|` on `W` differs from the identity by at most `1/2`. Hence `P ≤ 4 Σ_j |P χ_j⟩⟨P χ_j|`.

**The area law for one ground state applies to `χ_j`**, with constants that depend on `ℓ + r` in addition: `S_{χ_j}(R) ≤ C |∂R|`. By Lemma 2 it remains to pass from `χ_j` to `P χ_j`.

### Step 3: from `χ_j` to `P χ_j`

Leave out `j`; `χ` has the energy `E'`. Let `f` be smooth, `f = 1` on `[0, δ]` and `f = 0` on `[Δ, ∞)`, so `P = f(H - E₀)`. Since `e^{-it(H_j - E')} χ = χ`,

`P χ = K χ`, `K = ∫ f̂(t) e^{it(E' - E₀)} V(t) dt`, `V(t) = e^{itH} e^{-itH_j}`.

`V(t)` is the evolution in the interaction picture. It is generated by `Δ τ_s(a_j)`, `|s| ≤ |t|`, which is local near the ball. With `H` restricted to the ball `B_r` of radius `r` around that of `a_j` one gets `K_r` on `B_r` with `‖K - K_r‖ ≤ C e^{-c r^α}`. Write `K = Σ_r D_r`, `D_0 = K_0`, `D_r = K_r - K_{r-1}` on `B_r`, `‖D_r‖ ≤ C e^{-c r^α}`.

Let `d` be the number of states of a site. With `w_r` proportional to `(1 + r)^{-2}` and of sum one, the inequality of Cauchy and Schwarz gives

`|Pχ⟩⟨Pχ| ≤ Σ_r w_r⁻¹ |D_r χ⟩⟨D_r χ|`.

On `R ∖ B_r` the reduced state of `D_r χ` is at most `‖D_r‖²` times that of `χ`. By Lemma 1, and since the sites of `B_r` change an entropy by at most `|B_r| log d`,

`‖D_r χ‖² S(R; D_r χ) ≤ ‖D_r‖² (S_χ(R) + 2 |B_r| log d)`,

where the entropy on the left is that of the normalized vector. Lemma 1 once more for the sum, with the entropy of the weights, gives

`S(R; P χ) ≤ C Σ_r (1 + r)² ‖D_r‖² (S_χ(R) + 2 |B_r| log d) + C ≤ C' (|∂R| + 1)`,

because `|B_r| ≤ C (1 + r)²` and `‖D_r‖²` decays faster than every power. This proves the theorem for spins. ∎

### What changes for the links of a gauge theory

- *The mean electric energy, (M).* On the torus `W` is invariant under the translations by the period, since they commute with `H`. So the maximally mixed state `P/q` is invariant, and the present argument bounds its mean energy of a link. For a unit vector `φ ∈ W` it follows that `⟨φ, u_e φ⟩ ≤ q tr(u_e P/q)`. **The factor `q` is the only change.** `H_j` is not translation invariant, but `χ_j` is close to `v_j`: `P_{χ_j}(u_e > s) ≤ 2 P_{v_j}(u_e > s) + 2 ‖χ_j - v_j‖² ≤ 1/4` for `s` large. So one uses the area law with (M) as a hypothesis (`LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_torus_of_electric_of_isFermionMatter` is that for `H` itself).
- *The penalty on infinitely many states of a link.* It has to be a finite sum of products and to change the heights by a bounded amount. Let `S` be the sites of the ball, `H_S` the on-site energies in `S` and the terms of `H` supported in `S`, and `X = ∫ ĝ(t) e^{itH_S} A e^{-itH_S} dt`. `X` acts on `S` exactly, is even and commutes with the gauge transformations, since each term and `A` do, and it is within `η` of `Ã` if the ball is large. Let `Q` be the restriction to the configurations in which all links of `S` have a height of at most `M₀`, `Y = X - m_j`, `y₀ ≥ ‖Y‖`, and

  `h_j = λ (Q Y² Q + y₀² (1 - Q))`, `λ = 8 Δ/ε²`.

  Then `h_j` commutes with `Q`, equals the number `λ y₀²` on the range of `1 - Q`, and `0 ≤ h_j ≤ λ y₀²`. **`h_j ≥ (λ/2) Y²` for every `M₀`**: `‖Y φ‖² ≤ 2 ‖Y Q φ‖² + 2 y₀² ‖(1 - Q) φ‖²`. So the lower bound of the energy needs no bound of the heights. The upper bound, for `v_j` only, is `⟨v_j, h_j v_j⟩ ≤ 2 λ ‖Y v_j‖² + 3 λ y₀² ‖(1 - Q) v_j‖²`, and the last term is small for a large `M₀` by (M) for `W` and Markov's inequality, since `S` has a bounded number of links. `λ y₀²` does not depend on `M₀`.
- *`log d` in step 3.* It is replaced by moments of the heights, see the next section.
- *Fermions.* `A` is even, so `Ã`, `a_j` and `K` are, and they are local in the same sense as the terms of `H`.

The third and the fourth of these points were thought through less carefully than the case of spins.

### The first step in Lean

For every compact matrix group with canonical fermions, on a finite lattice of any shape and dimension and on the untruncated link spaces, the following is proved with **the gap above `W` as a hypothesis** (`LGT.FluxTail.IsGappedGroundSpaceOn` on the gauge-invariant states).

- `LGT.YangMills.IsLinkBasis.exists_localOrderParameter`: `Ã W ⊆ W` exactly, `⟨Ψ_i, Ã Ψ_j⟩ = g(E_i - E_j) ⟨Ψ_i, A Ψ_j⟩`, and for every `R` a self-adjoint, gauge-invariant and even `X` on the sites within `R` steps with `‖Ã - X‖ ≤ ‖A‖ C e^{-c R^α}`. The constants do not depend on the lattice, the masses and the electric couplings. Here `X` is the integral of the evolutions with all on-site energies and the terms in the ball. The on-site energies outside of the ball commute with everything in it, so this is the `X` above.
- `LGT.YangMills.IsLinkBasis.exists_penalty_cutoff`: the term `h_j` with the cutoff `Q`, with all properties listed above. For a normalized `w ∈ W` it gives `‖(1 - Q) w‖² ≤ |Z| 16 q e^{-t (M₀ - m₀)}` if `δ ≤ Δ/4` and (M) holds **for every normalized state of `W`**: the energy of every link of the ball exceeds the level of `m₀` with probability at most `1/4`. (M) is a hypothesis.

*Why `Ã W ⊆ W` without a cutoff.* The vector `u = ∫ f(t) e^{it(H - E)} b dt` satisfies `‖(H - E) u‖ ≤ s ‖u‖` for every self-adjoint `H` (`ManyBody.UnitaryFlow.exists_mem_graph_filterVec`): for a bounded `H` by the functional calculus, and in general by a strong limit of the unitary groups. If `b` is the part of `A w` orthogonal to `W`, then `u` is orthogonal to `W`, and the gap gives `u = 0`.

*The tails for several vacua.* A function `g(f_e)` of a height can map one vacuum to another one. So the variance is replaced by `‖ψ‖² - ‖P_W ψ‖²`, `ψ = g(f_e) Ψ_j`, and `‖P_W ψ‖` is the overlap with a normalized vector of `W`, for which (M) is used (`LGT.LocalCutoff.exists_norm_cut_height_sq_le_of_gapAbove`).

*The gap of `H + h_j`* is proved in the general setting of `LGT.FluxTail.IsGappedGroundSpaceOn` (`LGT.FluxTail.IsGappedGroundSpaceOn.exists_isGappedGroundStateOn_penalty`): with `λ ≥ 4 Δ/ε²` and `σ = δ + λ η²/2 + ⟨v_j, h_j v_j⟩` there is a ground state `χ_j` on `K` with the gap `Δ - 2 σ`, and `Δ (1 - |⟨v_j, χ_j⟩|²) ≤ σ`. (M) passes from `v_j` to `χ_j` by `LGT.FluxTail.norm_sq_cut_le_of_overlap`.

*For gauge theories* these steps are put together in `LGT.YangMills.IsLinkBasis.exists_selected_vacuum` (`Examples/SelectedVacuum.lean`): for every `j` there is a term `h_j` on a bounded number of sites such that `H + h_j` has a gauge-invariant ground state near `v_j` with the gap `Δ/2`, in which the electric energy of every link is bounded with probability `3/4`. The constants do not depend on the lattice. Hypotheses: the gap above `W`, a small `δ`, (M) in every normalized state of `W`, and an order parameter with separate values `m_j`.

*The area law for `H + h_j`* on lattices placed in the plane is `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_selected` (`Examples/SelectedVacuumAreaLaw.lean`): the ground state `χ_j` of `H + h_j` satisfies the area law, with the same hypotheses. **It does not bound the entropy of `v_j`.**

*On the torus* the same is `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_selected_torus` (`Examples/SelectedVacuumTorus.lean`), for all rectangles `a' × b'`, with the bound `C (a' + b')`. The hypotheses on the low states have the form of the conclusions of `LGT.PatternGap.exists_isGappedGroundSpaceOn`: a gap above at most `q` states whose energies lie in a window of width `δ ≤ δ₀`, and a bound of the mean electric energy of every link in every state of `W`. For two vacua, `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_selected_torus_pair` asks only for two normalized states of `W` in which the expectation values of the order parameter differ by at least `ε`; the basis `v_1`, `v_2` is a conclusion. The gap, (M) and the order parameter remain hypotheses.

*The area law for all states of `W`* on the torus is `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_vacua_torus` (`Examples/VacuumAreaLawTorus.lean`), with the same hypotheses: the entropy of every `a' × b'` rectangle is at most `C (a' + b')` in every normalized state of `W`. For two vacua, `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_vacua_torus_pair` asks for two normalized states of `W` in which the expectation values of the order parameter differ by at least `ε`. The step from `χ_j` to `W` is the next section.

**Not in Lean** for gauge theories: (M) from the translations of the torus. For the low states of `LGT.PatternGap.exists_isGappedGroundSpaceOn` a bound of the local energies is part of the conclusion.

### Step 3 with infinitely many states at a site

*Proved in Lean, for even local terms of bosons and fermions*: `LGT.LocalCutoff.exists_signedEntropy_filterVec_le` (`Reduction/NearVacuumEntropy.lean`), and for gauge theories `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_filterVec_le` (`Examples/NearVacuumGauge.lean`). The argument is as follows. Let `χ` be the unique ground state of `H_j = H + h_j` on the physical states, `u = K χ ∈ W`, and `K = Σ_r D_r` with `D_r` on the ball `B_r`, `‖D_r‖ ≤ d_r = C e^{-c r^α}`. Let `f_e` be the height of the site `e`. A term changes a height by at most one and has norm at most `τ`, at most `n` terms act on a site, and the on-site energy satisfies `u_e ≤ c (1 + f_e)^a` and `tr e^{-β u_e} ≤ Z`. For a vector `y` that is not normalized let `S(R; y)` be `‖y‖²` times the entropy of the normalized vector. **Claim:** `S(R; u) ≤ C (S(R; χ) + 1)`.

*(a) What is needed.* As for spins, `S(R; D_r χ)` is at most `S(R ∖ B_r; D_r χ) + S(R ∩ B_r; D_r χ)`. The first summand is at most `d_r² S(R ∖ B_r; χ)`, which does not use the number of states, and `S(R ∖ B_r; χ) ≤ S(R; χ) + S(R ∩ B_r; χ)`. By the variational principle for the entropy,

`S(R ∩ B_r; y) ≤ Σ_{e ∈ B_r} (β ⟨y, u_e y⟩ + ‖y‖² log Z)`.

So it is enough that `⟨χ, u_e χ⟩` is bounded and that **`⟨D_r χ, u_e D_r χ⟩ ≤ C d_r` for `e ∈ B_r`**. Then all sums over `r` converge as before, since `|B_r| ≤ C (1 + r)²` and `d_r` decays faster than every power.

*(b) The heights in `χ`.* By (M) and the gap of `H_j` on the physical states, `‖1_{f_e > M} χ‖ ≤ C e^{-s M}` for some `s > 0` that does not depend on `L` ("The cutoff" in `physical_gap.md`; `LGT.LocalCutoff.exists_norm_cut_height_sq_le`). So `‖e^{s' f_e} χ‖ ≤ C` for `s' < s`.

*(c) The evolution raises the heights slowly.* Let `F = min(f_e, m)`. The on-site energies commute with `F`. A term `T` at `e` is the sum of its parts `T^{(k)}` that change `F` by `k`, and `e^{s' F} T e^{-s' F}` has norm at most `C τ e^{s'}`, for each `m`. So `e^{s' F} e^{itH_r} e^{-s' F}` solves the same equation with a perturbation of norm at most `C n τ e^{s'}`, and its norm is at most `e^{v |t|}` with `v = C n τ e^{s'}`. The same holds for `H_j` restricted to `B_r`: `h_j` maps the configurations with heights at most `M₀` in its ball to themselves and is a number on the others, so that `‖e^{s' F} h_j e^{-s' F}‖ ≤ e^{s' M₀} ‖h_j‖`. With `m → ∞`, for `V_r(t) = e^{itH_r} e^{-itH_{j,r}}`,

`‖e^{s' f_e} V_r(t) χ‖ ≤ C e^{v |t|}`, uniformly in `r` and `L`.

*(d) The tails of `D_r χ`.* `D_r = ∫ f̂(t) e^{it(E' - E₀)} (V_r(t) - V_{r-1}(t)) dt` with `|f̂(t)| ≤ C e^{-c |t|^α}`. For `|t| ≤ s' M / (2 v)` use (c), and for larger `|t|` the decay of `f̂`:

`‖1_{f_e > M} D_r χ‖ ≤ C e^{-s' M/2} + C e^{-c' M^α} ≤ C e^{-c'' M^α}`, uniformly in `r`.

On the other hand this norm is at most `d_r`. **The square is at most the product of the two bounds**, `‖1_{f_e > M} D_r χ‖² ≤ C d_r e^{-c'' M^α}`. Hence `⟨D_r χ, u_e D_r χ⟩ ≤ C d_r Σ_M (2 + M)^a e^{-c'' M^α} = C' d_r`, which is (a). ∎

`K_r` must here be the integral of the evolutions *with the terms in `B_r`*, and not a conditional expectation as for spins: there is no normalized trace on the operators of a link, and (c) uses the form of `V_r(t)`. That `V_r(t)` is near `V(t)` is the propagation bound for the evolved `h_j`, which does not see the on-site energies.

*Fermions.* `D_r` is even, so in an order of the vertices in which `R ∖ B_r` comes first and then `B_r`, it has no strings outside of `B_r` and acts on the second factor only. In the entropy of `R ∩ B_r` the order does not matter for (a), because the bound uses the heights only, which are diagonal, and the finite number of states of the matter.

*What does not work.* If one cuts off the heights in `B_r` at a level `M_r` that grows with `r`, the differences `Q_{r+1} K_{r+1} - Q_r K_r` are small on `χ` but not in norm. Then the factor `d_r²` in the first bound of (a) is lost: the state of `R ∖ B_r` conditioned on a rare event in `B_r` may have a large entropy.

*Where the steps are in Lean*, for general terms that change the heights by at most one, fermions included.

- (a) The entropy after an even operator on `B_r` and the sum over `r`: `LGT.ProductVacuum.signedEntropy_apply_le_of_energy` and `LGT.ProductVacuum.signedEntropy_sum_apply_le` (`Reduction/ProductVacuum/FermionOperatorEntropy.lean`), from the facts for sites with any number of states in `Reduction/OperatorEntropy.lean`. The entropy with the exchange sign is that of a region of the gauge theory: `LGT.YangMills.MatterSites.fermionEntropy_eq_signedEntropy`.
- (b) `LGT.LocalCutoff.exists_norm_exp_height_le` (`Reduction/SelectedHeights.lean`). The term `h_j` may raise a height by `M₀`; it does not raise `max(f_e - M₀, 0)`, and this height is used.
- (c) `LGT.LocalCutoff.norm_exp_height_relative_le` (`Reduction/LocalRelativeEvolution.lean`), from `LGT.LocalCutoff.norm_exp_height_propagator_le` for `H` and `LGT.LocalCutoff.norm_exp_height_propagator_add_le` for `H + h_j`.
- (d) `LGT.LocalCutoff.potentialEnergy_localIntertwiner_sub_le`.
- `V_r(t)` is local and near `V(t)`: `LGT.localIntertwiner_mem_region` and `LGT.norm_localIntertwiner_sub_le`. The bound is from Grönwall's inequality, so the velocity contains `‖h_j‖`; the filter decays fast enough for this.
- Every state of `W` is a combination of the `u_j` with bounded coefficients: `LGT.FluxTail.IsGappedGroundSpaceOn.exists_eq_sum_smul_filterVec` (`Reduction/VacuumCombination.lean`).

## Theorem B: low states in different sectors of an on-site symmetry

Let `U = ⊗_v U_v`, `U^m = 1`, commute with all terms, and let `W` be spanned by vectors `φ_χ`, **at most one in each sector** `U = χ`. If `δ < Δ`, then in each of these sectors `φ_χ` is the ground state with a gap of at least `Δ - δ`, since a vector of the sector orthogonal to `φ_χ` is orthogonal to `W`. So the area law in a sector and Lemma 2 with `c = 1` are enough. Here the gap is needed only in the sectors that occur in `W`, and the energies in the other sectors play no role.

- *Fermion parity.* **Proved in Lean** for every compact matrix group on lattices placed in the plane, with the parity of the number of all fermions (so `q ≤ 2`) and with (M) for each low state as a second hypothesis: `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_parities`, and for `SU(N)` `LGT.YangMills.exists_fermionEntropy_le_openSquare_of_parities`. The entropy of every normalized state in the span is at most `q C |∂A| + q log q`. The hypothesis on the energies is `LGT.FluxTail.IsGappedGroundSpaceOn`.
- *`ℤ_m`.* The same proof should work with an auxiliary `ℤ_m` gauge field in place of the `ℤ₂` field. The enlarged theory has the sector as its physical space, the flux of the auxiliary field is a local symmetry, and the entropy changes by at most `log m` for a link of the boundary. Not written out; the torus needs the folding of the present proof.

This covers even and odd superpositions of vacua that are exchanged by an on-site symmetry. **It does not cover massless staggered fermions**, where the broken symmetry contains a translation: a translation is not a product of operators of single sites, and there is no such auxiliary field.

## Where the uniqueness enters the present proof

If one does not change the Hamiltonian but runs the proof of `physical_gap.md` for `W`:

| Step | With `P` in place of `\|Ω⟩⟨Ω\|` |
|---|---|
| Tails of the heights | Holds, with (M) for `W`. For `ψ = g(f_e) φ` one only has `‖P ψ‖² ≤ …`; for the maximally mixed state on `W` the bound of `M(t)` in terms of `M(t/2)²` has a factor `q`, and the quantile `3/4` is replaced by `1 - 1/(4q)` |
| Cutoff of the Hamiltonian | Should hold, with trial vectors from `W` |
| Positive constraints | **Changes.** The filtered term `h̃` maps `W` to `W`, but `h̃\|_W = P h P` need not be a number. A constraint can annihilate all of `W` only if it is. So one gets constraints with `Σ k_i ≥ γ (1 - P)` for vacua that no local term distinguishes, and has to change the Hamiltonian as in Theorem A otherwise |
| Surprisal of a cut | **Fails as stated.** Two vacua may have different entropies of a region, of the order of its boundary, and then the surprisal in a superposition is concentrated at two values and not near its mean. The upper tail above a quantile survives, with factors `q`; the proof needs the window |
| Filters, initial bound | Not decided. A filter maps a vector of `W` to another vector of `W` up to an error, and the overlap with the first one, `≥ 1 - E/Δ` at present, has no lower bound |
| Scan | Not decided. The comparison of entropies is with *the* state near which the energy is small. In `W` this may be another vacuum |
| Amplification | **False as stated.** For the two ferromagnetic ground states of the Ising model the superposition `(\|↑…↑⟩ + \|↓…↓⟩)/√2` has `S(R) = log 2` for every region and mutual information `log 2` between any two regions that together are not everything. The hypothesis of the amplification holds and its conclusion `I ≤ C n^{-100}` does not. A bound `I ≤ C log q + C n^{-100}` is what one may hope for |
| Assembly | It sums `n_i^{-100}` over the pieces. With `C log q` for each piece one needs that the *number* of the pieces is at most `C \|∂A\|`. Not checked in the geometry |

## What is left open: vacua that are locally the same

The condition of Theorem A is almost a dichotomy. For an `A` as in Theorem A on a ball of radius `ℓ` take the smallest distance of the eigenvalues of `P A P`, and let `ε(ℓ)` be the largest value of this over all such `A`. By steps 1 and 2 **even a very small `ε(ℓ)` gives a penalty of full strength**, on the radius `ℓ + C (log 1/ε(ℓ))^{1/α}`. So either the vacua are separated completely on a moderate ball, or they are the same on balls of radius `ℓ` up to an error that is smaller than every power of `1/ℓ`. (If the eigenvalues of `P A P` fall into groups, `W` is divided into smaller spaces in the same way.) But `C` of Theorem A depends on the radius, so a separation on balls that grow with `L` gives no uniform bound.

For vacua that are the same on all balls of polylogarithmic radius the constraints with `P` exist, and the steps from the surprisal on have to be proved for `W`. We have neither a proof nor a counterexample. With matter in the fundamental representation of `SU(N)` one does not expect such vacua; without it, in a deconfined phase, one does.

## What is left for a proof in Lean for gauge theories

1. Lemmas 1 and 2, Theorem B for the fermion parity, Theorem A for spins, and Theorem A for gauge theories with canonical fermions on the torus, with (M) as a hypothesis, are **done**.
2. (M) for `W` on the torus, from the translations. It is not needed where the local energies of the low states are bounded for another reason.
3. The gap above `W` and the order parameter for a gauge theory. Both are hypotheses of the theorems.
