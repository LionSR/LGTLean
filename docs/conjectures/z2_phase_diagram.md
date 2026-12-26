# The two phases of the ℤ₂ gauge theory in two space dimensions

Status: sections 1 and 2 are **proved in Lean** (`LGT.Z2.exists_sharp_phases`, `LGT.Z2.exists_topologicalOrder_iff`). Section 3 (a gap of the confined phase) is a paper check of a literature proof, without a proof here. Section 4 (a second field) is a paper argument for `J ≥ J₀`, with two standard steps that are not written out.

`H = a Σ_e (1 - X_e) - b Σ_p W_p`, `a, b > 0`, `b = 2|β|`, with the Gauss law on the torus `(ℤ/L)²`. `E₀` is the lowest energy and `l` the critical value of `toric_code_critical_point.md`.

## 1. Statement

There is one number `l ∈ (0, ∞)` with the following properties.

| | `a < l\|β\|` | `a = l\|β\|` | `a > l\|β\|` |
|---|---|---|---|
| four levels exponentially close in `L`, uniform gap above them | yes | no | no |
| the three sectors with an electric flux around the torus | `≤ E₀ + C L e^{-cL}` | open | `≥ E₀ + σL`, large even `L` |
| one plaquette with reversed sign, lowest energy | `≥ E₀ + g` | `≤ E₀ + C L^{-1/2}` | `≤ E₀ + C L^{-1/2}` |
| two static charges | bounded energy | open | at least linear in the distance, on large tori |
| gap within the sector without flux | `≥ g` | open | open, section 3 |

The third row is the precise sense in which a gap closes at the critical point: every `m > 0` with `m² ⌊L/2⌋ > 64 b (2a + 1)` gives an energy of at most `E₀ + m`. A reversed plaquette is a static source of the dual spins. It exchanges the states that are even and odd under the flip of all dual spins, so the row is about the lowest odd energy of the dual Ising model, that is, about **one magnetic excitation**. In the gauge theory itself these excitations come in pairs. The row does not show that the gap above the four levels closes at `a = l|β|`; for that one would have to construct a state with two excitations far apart. The rate `L^{-1/2}` is an upper bound, not expected to be sharp.

The first row says that topological order holds **if and only if** `a < l|β|`. At `a = l|β|` the splitting and the gap cannot both have the form required for topological order; the theorem does not say which of them fails, and it does not determine the spectrum there.

## 2. The proof

*The odd level* (`Examples/IsingOddLevel.lean`, `LGT.Ising.exists_sharp_oddGap`).

1. If the finite criterion fails, the susceptibility of the ground state is at least a constant times `L` (`LGT.Ising.exists_le_susceptibility`).
2. Let `S` be the sum of all dual spins, `ψ` the ground state and `m` a lower bound of the odd energies above `E₀`. The double commutator gives `‖Sψ‖² ≤ 2bL²/m`, and the response to a uniform field is at most `4‖Sψ‖²/m`.
3. Hence `m² ⌊L/2⌋ ≤ 64 b (2a + 1)`. For `a > l|β|` the criterion fails. At `a = l|β|` the bound follows by continuity in `a` at fixed `L`.

*The flux sectors.*

1. If the criterion fails at `a`, then at a slightly larger `a` the dual spins in a box are correlated, uniformly in the size of the torus.
2. An infrared bound for the ground state, from reflection positivity, for even `L`: for `A = Σ_e f_e (s_x - s_y)_e = Σ_p μ_p s_p`, `⟨A²⟩² ≤ (8b/a) (Σ f²)(Σ μ²)` (`LGT.Ising.infrared_ground`).
3. The averages of the dual spins over a block and over the block of twice the size are close, and the errors can be summed over all scales. So all pairs of spins at equal times have a correlation of at least `c > 0`, at any distance on the torus (`LGT.Ising.exists_torus_order`).
4. With antiperiodic boundary conditions the signs along every closed line around the torus have the product `-1`. So each of the `L` parallel lines costs a fixed amount when `a` is increased, and `E_h - E₀ ≥ σL` (`LGT.Ising.exists_flux_tension`, `LGT.Ising.flux_tension_of_lt`).

*The critical point.* Suppose that there is topological order at `a = l|β|`. The gap `g` above the four levels is a gap of the even states of the dual Ising model.

1. *Four spins.* Let `G(y, J)` be the correlation of two dual spins at the distance `y` in space and `J` in time. By the inequality of Griffiths `G(y, J)²` is at most the correlation of `s_p s_q` at time zero with `s_{p+y} s_{q+y}` at the time `J`. These are even, so `G(y, J)² ≤ ⟨s_p s_q⟩ + e^{-gJ}` for **all** `p`, `q` (`LGT.Ising.HasEvenGap.groundTwo_le`).
2. *Two cases* where the criterion fails (`LGT.Ising.exists_side_or_long_time`). In a box with the sides `2r + 1` and `2J` the sum over the links that leave it is at least `1/2`. Either `G(y, J) ≥ 1/(8L²)` for some `y`, and by step 1 all pairs of spins are correlated. Or there is a `y` with a coordinate `±r` and `G(y, 0) ≥ e^{-2bJ}/(96 L² J (a + 1))`. With reflections and the inequality of Griffiths this gives the correlation at the distance `2r` along an axis, for every `r < L/2`, and for odd `L` at all distances (`LGT.Ising.pow_le_groundPair`).
3. The criterion is known to fail only for `a' > a`. Because of the gap the ground states at `a` and `a ± δ` differ by `O(L²δ/g)` in the square of the norm. So the correlation is at least `κ` also at `a - δ`, `δ ~ g κ²/L²`, and between `a - δ` and `a` the energy of the flux grows by at least a constant times `gκ⁴/L`.
4. With `J = εL`, `ε` small, `κ` is at least `e^{-ε'L}` with a small `ε'`. This contradicts a splitting `C L e^{-cL}` (`LGT.Ising.eventually_lt_seam_energy`).

With `J` of the order of `log L` the same argument gives an energy of the flux of at least a power of `1/L`, if the even states have a uniform gap; this form is not stated in Lean.

Not proved: the flux energy `σL` for odd `L` and `a > l|β|`.

## 3. Paper check: the gap in the confined phase

*Wanted.* For every `a > l|β|` there are `g > 0` and `L₀` such that for `L ≥ L₀` all energies in the sector without flux, except `E₀`, are at least `E₀ + g`. With section 1 this would give one ground state and a uniform gap. For `a` large compared with `|β|` this is a statement of strong coupling; the question is every `a > l|β|`.

*The source.* H. Duminil-Copin, S. Goswami, A. Raoufi, arXiv:1808.00439v2, `thm:main`: for the nearest-neighbour Ising model on `ℤ^d`, `d ≥ 3`, and every `β > β_c`, the truncated correlations of two spins in the state `⟨·⟩⁺` are at most `exp(-c‖x - y‖)`. It follows from the mixing of random clusters, `thm:mixing`.

*Its inputs, as read in the source.*

| Input | Where | Needed |
|---|---|---|
| random currents and random clusters together | proof of `thm:mixing1` | yes |
| percolation in slabs for every `p > p_c`, a theorem of Bodineau (2005) | crossing of boxes with any boundary condition | yes, "the key to our argument" |
| coarse graining after Pisztora (1996) | from `thm:mixing1` to `thm:mixing` | yes |
| one infinite-volume random cluster measure for `p ≠ p_c`, Bodineau (2006), Raoufi | choice of the scales | yes |
| continuity of the magnetisation at the critical point | the case `β = β_c` only | no |

*Two related results.* F. Severo, arXiv:2312.06831v2, gives a short proof of the percolation in slabs (`thm:main_Ising`), from the positivity of the surface tension for `β > β_c`; it is for `d ≥ 3`, with the remark that finite range is possible. The flux energy of section 2 is a statement of the same kind for the model here, but with periodic instead of wired boundary conditions. N. Crawford and D. Ioffe, arXiv:0812.4834v2, Theorem `Thm:Decay`, prove exponential decay of the truncated correlations of the transverse-field Ising model, uniformly in the temperature, with random currents in continuous time. Their theorem needs a longitudinal field `h > 0`, and its constants depend on `h`; it says nothing at `h = 0` in the ordered phase. It does show that the tools of the source exist in continuous time.

*What is missing between that theorem and the wanted one.*

1. The model here is anisotropic, with continuous imaginary time. The source treats the isotropic lattice and remarks that finite range is possible. Percolation in slabs would have to be proved for this model, with constants uniform in the time step.
2. A gap needs a bound on a trace at finite `L`, not the correlations of the infinite volume. On paper there is a version for the trace: with `N` and `nN` time steps, let `g = log Z_N - (1/n) log Z_{nN}` and integrate its derivative with respect to the field `b` from `b = 0`. At `b = 0` the model is a classical Ising model with two ground states and a gap. The derivative is a sum of differences of local expectations on two time circles. If it were at most `C L² e^{-cu}`, the trace over the full space would be at most `2 e^{-uE₀} (1 + small)` at `u ~ log L`. The two states are the even and the odd ground state, which are exponentially close; only the first is a state of the gauge theory.
3. The differences in step 2 need mixing in finite volume and uniformly for `b'` in `[0, b]`, that is, `thm:mixing1` on the torus. In the disordered phase the finite criterion provides this from a single box. In the ordered phase no such criterion is available: order at one scale gives order at all scales (section 2), but this does not give a rate for the truncated correlations.

*Conclusion.* The route is plausible on paper, and it is not proportionate in Lean: the percolation in slabs up to `p_c`, the coarse graining and the argument with currents would all have to be formalised. The proof of Severo makes the first part shorter. Two searches found no proof of a uniform gap for every `a > l|β|` in two dimensions, which is no evidence that there is none. The statement stays open here. What the library has for all `a > l|β|` is the energy of the flux sectors.

## 4. A second field: the charges move

`H_λ = a Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v - λ Σ_e Z_e` on all states of the links, `J > 0`. For `λ ≠ 0` the Gauss law is not conserved, and there is no dual Ising model without charges.

**Question.** Is there for every `a < l|β|` a `λ₀(a, b, J) > 0` such that for `|λ| ≤ λ₀` the four levels stay exponentially close and the gap above them stays uniform in `L`?

For small `a` *and* `λ` (compared with `b` and `J`) this is a theorem, arXiv:1001.0344. That theorem perturbs a sum of commuting projections. At a general `a < l|β|` the unperturbed Hamiltonian is not of this form, and the library gives its gap but no bound of the energy by the number of excitations.

### 4.1 Statement

**Claim (paper argument, not in Lean).** Let `a < l|β|`. There are `J₀(a, b)` and, for `J ≥ J₀`, `λ₀(a, b, J) > 0` such that for `|λ| ≤ λ₀` there are `C, c, g > 0` with: for all large `L` exactly four eigenvalues of `H_λ` lie below `E_0(λ) + g`, counted with multiplicity, and these four differ by at most `C e^{-cL}`.

The sign of `λ` plays no role: conjugation with the product of all `X_e` changes it and leaves the other terms. So let `λ ≥ 0`; then all weights below are positive. Step 6 is a convergent expansion of a known type whose constants have not been written out, and nobody has checked the whole argument independently. It should be read as a detailed plan until that is done.

### 4.2 The argument

**1. The classical model.** In the expansion in `λ` a term is a set `Γ` of closed lines in space-time, the paths of the charges, with the weight `λ` for each step in space, `e^{-2J}` for a unit of time on each line, and `Z^Γ`, the partition function of the dual Ising model with reversed signs on a surface that ends on `Γ`. On the torus one also sums over the eight holonomies `σ` in space and time: `Tr e^{-uH_λ} = ½ Σ_σ Z^σ(u)`.

**2. Mixing where the signs are trivial.** Let `V` be any finite domain in space-time with any fixed spins outside. For all external fields the truncated correlations are at most the correlations `G(x, y)` without a field: J. Ding, J. Song, R. Sun, arXiv:2107.09243v3, Corollary `C:corr`, from their inequality `T:inf`. It holds for all ferromagnetic couplings on a finite graph, so also for the anisotropic model. `G` decays exponentially by the finite criterion, uniformly in the time step. The neighbours of `V` in space act as fields of the strength `a`, and the spins on faces in time as infinite fields, which `T:inf` includes. Integrating the truncated correlations over two such fields gives, for boundary spins in two sets `X`, `Y`, a mixed difference of `log Z_V` of at most `C |X| |Y| e^{-m d(X, Y)}`, with an integral over the time in place of a sum over time steps. This is stronger than Corollary `C:mixing` in the form needed here, since it is uniform in the time step.

**3. The tube.** Divide space-time into blocks of side `ℓ`. The tube `T(Γ)` consists of all blocks that `Γ` meets and their neighbours. Outside `T(Γ)` the signs are locally trivial: a ball of a radius smaller than `ℓ/2` cannot contain a closed path in the complement of the tube with an odd number of reversed signs, because the lines stay one block away from the boundary of the tube. So **all spins in the tube are fixed**, and mixing is used only outside, for arbitrary spins in the tube. Nothing has to be known about mixing next to the lines.

**4. Mixing around the tube.** The complement of the tube can wind around a line, and then the signs cannot be removed globally. The block version of the uniqueness condition of Dobrushin and Shlosman needs step 2 only in balls of a fixed radius `r < ℓ/2`, intersected with the domain. This is the point where *all* finite domains are needed. It gives exponential mixing in the whole complement, with any holonomy, with constants that do not depend on `ℓ` once `ℓ > 2r`.

**5. The weight of a tube.** Let `γ` be the part of `Γ` in one connected component of the tube, and compare `Γ` with `Γ` without `γ`, for the same spins in all tubes. Inside the component the weights differ by a factor of at most `e^{C a ℓ³}` for each block. Outside only the holonomy around `γ` changes. Remove the blocks of the complement one after the other: `log Z_V` is a sum of local terms, and the term of a block `B` depends on the holonomy only through closed paths from `B` around the tube, so by step 4 it changes by at most `C e^{-c d(B, γ)}`. The sum over `B` is at most `C` times the number of blocks of the tube. So `γ` costs at most `C(ℓ)^{|T(γ)|}`. On the other side every block that `γ` meets contains a step in space, or a line that crosses it in time: the integral over `γ` gives a factor of at most `ε = C' (λ ℓ³ + ℓ² e^{-2Jℓ})` for each of these blocks. First `ℓ` is chosen by step 4, then `J₀` and `λ₀` such that `C(ℓ) ε^{1/27}` is as small as required.

**6. The expansion.** The local terms of step 5 depend on the tubes at a distance `d` by at most `C e^{-cd}`. So the partition function is that of a gas of tubes with small activities, exclusion, and interactions between several tubes that decay exponentially with the diameter and are bounded by the number of blocks. The expansion of the interactions and the criterion of Kotecký and Preiss give `log Z^σ(u)` as a convergent sum of local terms. Only terms that wind around space or time see `σ` or the size of the torus:

`Tr e^{-uH_λ} = 4 e^{-uE} (1 + δ(u))`, `|δ(u)| ≤ C L² (1 + u)(e^{-cu} + e^{-cL})`, for `K log L ≤ u ≤ U = e^{c'L}`, with one number `E`.

**7. The levels.** Let `x_i` be the eigenvalues minus `E` and `F(u) = Σ_i e^{-u x_i}`, so `F = 4 + o(1)` for `u₁ = K log L ≤ u ≤ U`. From `F(U) ≤ 5` follows `x_i ≥ -2/U`. If `1/U ≤ x_i ≤ 1/(2u₁)`, then the term of `x_i` falls by at least `0.2` between `u₁` and `U`, a contradiction to `F(u₁) - F(U) = o(1)`. The levels with `|x_i| ≤ 2/U` contribute `1 + o(1)` each at `u = √U`, the others nothing, so there are exactly four. The others contribute at most `L^{-1}` at `u₁` for large `K`, so `x_i ≥ (log L)/u₁ = 1/K`. ∎

### 4.3 What is used, and what is open

* *From the literature:* the inequality of Ding, Song and Sun (step 2). *From the library:* the finite criterion for every `a < l|β|`, and the inequality itself with the decay for all domains and all fields, uniformly in the time step: `LGT.Ising.influence_le`, `LGT.Ising.covariance_le` (`Net/InfluenceInequality.lean`), `LGT.Ising.exists_mixing` (`Examples/IsingMixing.lean`). The integration over the fields, which gives the mixed differences of `log Z_V`, is not in Lean.
* *Standard but not carried out:* the condition of Dobrushin and Shlosman in continuous time (step 4), and the convergence with interactions of several tubes (step 6). These are the places where an error would most likely be.
* *Why `J ≥ J₀`:* a charge at rest costs `e^{-2Jℓ}` in a block, without a factor `λ`, and this has to beat `C(ℓ)`, where `ℓ` is at least the correlation length of the dual spins. For small `J` the line of a charge at rest has to be treated as a particle. The argument then needs mixing for the spins next to a line, where the signs are frustrated and the inequality is not known. **Open.** `J₀` tends to infinity in this argument as `a → l|β|`, since `C(ℓ)` grows like `e^{Caℓ³}`.
* *In Lean* steps 4 to 6 would be a large project. Step 7 is short, and steps 1 and 3 resemble what is there.

Two searches found no theorem of this kind for all `a < l|β|`, which is no evidence that there is none. The theorems they found start from a frustration-free Hamiltonian with commuting or general terms (arXiv:1001.0344; arXiv:1109.1588, abstract only). That the two regions beyond the topological phase are connected (Fradkin and Shenker) is a separate statement about large fields and is not used.
