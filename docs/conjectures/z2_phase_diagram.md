# The two phases of the ℤ₂ gauge theory in two space dimensions

Status: sections 1 and 2 are **proved in Lean** (`LGT.Z2.exists_sharp_phases`, `LGT.Z2.exists_topologicalOrder_iff`). Section 3 (a gap of the confined phase) is a paper check of a literature proof, and section 4 (a second field) is a plan. No proof is given in these two sections.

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

*A plan with classical statistical mechanics.* Expand in `λ`. A term is a set of closed lines `γ` in space-time, the paths of the charges. Its weight is `|λ|` for each step in space, `e^{-2J}` for each unit of time on each line, and the ratio `Z^γ/Z ≤ 1` of partition functions of the dual Ising model, `Z^γ` with reversed signs on a surface that ends on `γ`. For `a < l|β|` this Ising model is above its critical temperature. Divide space-time into blocks of side `ℓ` and call a block bad if a line meets it.

* *Input.* Strong spatial mixing for the Ising model on `ℤ^d`, `d ≥ 2`, for every `β < β_c`, all finite domains and all external fields: J. Ding, J. Song, R. Sun, arXiv:2107.09243v3, Corollary `C:mixing`. It follows from their inequality `T:inf`: the influence of the boundary is largest without a field. The inequality holds for any ferromagnetic couplings on a finite graph, so it applies to the anisotropic model; the exponential decay without a field is here the finite criterion.
* Away from the bad blocks the reversed signs can be removed locally, by a flip of the dual spins on one side of the surface. So the mixing applies to every domain without bad blocks that does not wind around a line.
* With `ℓ` chosen by the mixing, one would then sum over the connected sets of bad blocks.

*Where the plan is incomplete.*

1. **Charges at rest.** A line that crosses a block without a step in space costs no factor `λ`, only `e^{-2Jℓ}`, against constants of the block that grow with `ℓ`. So a bad block is unlikely if `J ≥ J₀(a, b)` and `|λ| ≤ λ₀(a, b, J)`, but not for small `J`. For every `J > 0` one has to treat the line of a charge at rest as a particle and prove mixing in its presence. The mixing theorem does not cover this: along such a line the signs are frustrated, and the inequality is for ferromagnetic couplings.
2. Domains that wind around a line or around the torus have signs that cannot be removed. Their contribution should be exponentially small in the size of the hole, but this has to be proved.
3. Mixing gives a convergent expansion only through a theorem of the type of complete analyticity, for the model with continuous time and uniformly in the time step.
4. The gap needs the comparison of two time circles of section 4 of `toric_code_critical_point.md` for the expanded partition function, in place of the inequalities of Griffiths, which fail with signs. For `λ` of either sign the weights themselves are not all positive in every sector.

*Conclusion.* **Expected** for every `a < l|β|`. The mixing theorem supplies the main analytic input at every such `a`. For large `J` and small `λ` the remaining steps look like standard expansions, but we have not carried them out; for small `J` the first item is a real gap. Nothing in this section is claimed as proved. That the two regions beyond the topological phase are connected (Fradkin and Shenker) is a separate statement about large fields and is not used.
