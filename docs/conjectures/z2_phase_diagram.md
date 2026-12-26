# The two phases of the ℤ₂ gauge theory in two space dimensions

Status: sections 1 and 2 are **proved in Lean** (`LGT.Z2.exists_sharp_phases`, `LGT.Z2.exists_topologicalOrder_iff`, `LGT.Z2.exists_localIndistinguishability`). Section 3 (a gap of the confined phase) is a paper check of a literature proof, without a proof here. Section 4 (a second field): the theorem of 4.4 is **proved in Lean** for every `J > 0`, `LGT.Z2.exists_uniformTwoFieldOrder` (`Examples/Z2Square/TwoFieldOrder.lean`), with the main estimate by the proof in 4.5 (`LGT.Z2.exists_hasBoxDecay_of_criterion`). The first argument recorded there, for `J ≥ J₀`, is wrong at step 6 and is not used. Section 5 (the diagram in two fields) is **proved in Lean** as far as it goes, `LGT.Z2.exists_twoFieldPhases` and `LGT.Z2.exists_twoFieldOrder_rectangle`. No human expert has read the proofs.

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

*Local indistinguishability, `a < l|β|`* (`LGT.Z2.exists_localIndistinguishability`). Let `ψ_s` be the lowest states of the four sectors and `O` a product of at most `n` operators `X_e`, `W_p` in a ball of radius `L/8`. Then `⟨ψ_s, O ψ_{s'}⟩ = 0` for `s ≠ s'`, and the expectations in normalized `ψ_s` and `ψ_1` differ by at most `C_n e^{-cL}`.

1. `O` commutes with the 't Hooft loops, and the sectors are orthogonal.
2. In the dual model `ψ_s` is the ground state with antiperiodic boundary conditions. An average over the flips of some spins at the time zero takes out links in time there. In a box around the region the signs can be removed, so the models for `s` and `1` differ by a positive factor that depends on the spins outside the box only (`LGT.Ising.abs_signedMean_sub_le`).
3. For any such factor the expectation of a function of the spins in `A`, `|f| ≤ 1`, differs by at most `4 Σ_{a ∈ A} ⟨σ_a⟩`, where all spins outside the box are `+1` (`LGT.Ising.abs_weightedMean_sub_le`, from the four functions theorem). This decays by the finite criterion (`LGT.Ising.plusMean_box_le`).

No mixing for twisted signs (step 4 of section 4.2) is needed for this. The constant `C_n` grows exponentially with `n`, so this is a statement for regions of a fixed size, not yet for all operators of norm one on regions of a size proportional to `L`. That products of `X_e` and `W_p` span the gauge-invariant operators of a contractible region is not proved here.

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

**Theorem (in Lean, `LGT.Z2.exists_uniformTwoFieldOrder`, `Examples/Z2Square/TwoFieldOrder.lean`).** Let `0 < a < l|β|`, `b = 2|β|` and `J > 0`. There is `λ₀ > 0` and there are `C, c > 0`, `g > 0` and `L₀` such that for all real `|λ| ≤ λ₀` and all `L ≥ L₀` the Hamiltonian `H_λ` has on the space of all states four linearly independent eigenvectors with energies within `C e^{-cL}` of each other, and every eigenvector is in their span or has an energy that is higher by at least `g`.

The proof is that of 4.4 with the estimate in one box from 4.5. `λ₀` can be chosen for all `a ≤ a₀ < l|β|` at once, see section 5. *Limits:* no value of `λ₀`, which may tend to `0` for `a → l|β|` and for `J → 0`; for `λ ≠ 0` the theorem is about the levels and the gap; that the four states look alike locally is proved for `λ = 0` only, in the gauge theory. The converse, no topological order for `a ≥ l|β|`, is proved for the gauge theory (`J = λ = 0`, with the Gauss law).

The rest of 4.1, 4.2 and 4.3 is about an earlier argument, for large `J` only, which is wrong at one step. It is kept because it shows where such arguments fail.

**Claim of the earlier argument.** Let `a < l|β|`. There are `J₀(a, b)` and, for `J ≥ J₀`, `λ₀(a, b, J) > 0` such that for `|λ| ≤ λ₀` there are `C, c, g > 0` with: for all large `L` exactly four eigenvalues of `H_λ` lie below `E_0(λ) + g`, counted with multiplicity, and these four differ by at most `C e^{-cL}`.

The sign of `λ` plays no role: conjugation with the product of all `X_e` changes it and leaves the other terms. So let `λ ≥ 0`; then all weights below are positive, and this is used.

**Status.** The claim follows from the theorem above, but the argument in 4.2 does not prove it: step 6 (a) is wrong, and steps 6 (b), 6 (c), 7 (a) and (7.1) rest on it. Steps 2 to 5 and step 8 were checked independently and are correct up to details; step 8 is conditional on (7.1).

*The error.* Step 6 (a) says that a block `B` of the complement contributes at most `C(ℓ) e^{-θ d(B, T)}` to `|log Z_V^γ/Z_V|`. Step 5 (b), which is used for it, needs the same fixed spins after the flip that identifies the signs, and the complement also has the spins of the other tubes of `G` as fixed spins. If the surface of `γ` passes between two tubes of `G`, the flip changes the spins of one of them, and the block between them contributes a constant, however far `T` is.

*Counterexample to the step.* Let `γ` be a horizontal loop around a disc of `A` plaquettes, and let `G` consist of small tubes that cover a fixed part of the disc from above and from below, one block apart, with the spins `+1` above and `-1` below. At `a = 0` each covered column gives `sinh(bℓ)` without `γ` and `cosh(bℓ)` with it, so `Z_V^γ/Z_V` is `coth(bℓ)^{A'}` with `A'` proportional to `A`, up to a factor close to one. This is larger than every `C(ℓ)^{|T|} ε^{-|T|}`, since `|T|` grows like the length of `γ` only. So the supremum of the odds over all `G` cannot be summed over large loops. In step 7 (a) the same happens for two static lines at a large distance.

*What a repair has to do.* The bad `G` are improbable, and a condition that is uniform in `G` cannot use this. Another argument that avoids the tubes is in 4.4. A second possible way, not carried out, is an expansion of `Z_V` in connected clusters of blocks, in which clusters and tubes that touch or are linked with each other are joined.

*Smaller corrections to 4.2, from the same check.* They are not yet made in the text below.

* Step 1: the winding in space of `Γ` is even because the trace is periodic in time.
* (2.1) needs a bounded number of time intervals of `D` over each point of space.
* Step 5 (b): `d` has to stay below a fixed fraction of `M`. The sides of the blocks have to be allowed in `[ℓ, 2ℓ]`.
* Step 6 (a): a horizontal loop needs reversed links in time. Their weight at fixed spins is not bounded uniformly in the time step, so they have to be moved into the complement. The factor `(Cε)^k` should be `(Cε)^{k/2}`.
* Step 6 (c): the weight in (6.1) should be `Σ_{B ⊂ T} e^{θ' d(B, x_0)}`. The first application fails near the seam of `σ`; the seam has to be moved to a distance `M/2` from `q`.
* Step 7 (b): a gap alone is not enough with `2^{L²}` states. In Lean the sum over the states is bounded by `LGT.Ising.exists_twistedTrace_pow_le`, `LGT.Ising.exists_le_twistedTrace` and `LGT.Ising.twistedTrace_le`.

### 4.2 The argument, with a wrong step 6

*Conventions.* Time is discrete with the step `1/(m + 1)`, and all constants are independent of `m`, `L` and the inverse temperature `u`. Distances in time are measured in units of time. `C_1, C_2, …` depend on `a, b`; constants that also depend on the block size `ℓ` are written `C(ℓ)` and may change from line to line. A sum over sites on a face in space carries the coupling `~ a/(m + 1)` of the links through it, so it is an integral over the time. The *oscillation* `osc_x(g)` is the largest change of `g` if the spin at `x` is flipped.

**1. The classical model.** A configuration is a set `Γ` of closed lines, the paths of the charges, with the weight `λ` for each step in space (`λ/(m + 1)` per time step) and `e^{-2J}` for a unit of time on each line, and spins `s` on the plaquettes with the weight of the dual Ising model with reversed signs on a surface that ends on `Γ`. `Γ` is a boundary mod 2, since `Π_v A_v = 1`. The eight holonomies `σ` are the signs around the torus: `Tr e^{-uH_λ} = ½ Σ_σ Z^σ(u)`.

**2. Pairs of spins.** For every domain `D` with trivial signs, all fixed spins outside and all fields, the influence of the spin at `z` on that at `x` is at most `4 e^{-κ|x - z|}`. *In Lean:* `LGT.Ising.exists_mixing`. If `z` is a fixed spin outside `D`, coupled to `D` by a link of coupling `t`, the influence is at most `2t` times the correlation without fields of `x` with the inner end, summed over these links. Let `I_D(x, z)` be this bound. Then for all `x ∈ D`

`Σ_{z ∉ D} I_D(x, z) ≤ C_1`, and `Σ_{z ∉ D} I_D(x, z) ≤ C_1 r² e^{-κ dist(x, D^c)}` if `D` is contained in a ball of radius `r`. (2.1)

A flip of one fixed spin upwards moves the measure on `D` upwards in the sense of FKG. In a monotone coupling the probability that the spins at `x` differ is half the difference of the means. So for every function `g` of all spins the conditional mean `K_D g` given the spins outside `D` satisfies

`osc_z(K_D g) ≤ osc_z(g) + Σ_{x ∈ D} osc_x(g) I_D(x, z)` for `z ∉ D`, and `osc_x(K_D g) = 0` for `x ∈ D`. (2.2)

**3. The tube.** Divide space-time into blocks of side `ℓ`. The tube `T(Γ)` consists of all blocks that `Γ` meets and their neighbours; its connected components are the tubes `T_i`, and `γ_i` is the part of `Γ` in `T_i`. Outside `T(Γ)` the signs are trivial in every ball of radius `r < ℓ/2`: a closed path in the ball bounds a disc in the ball, and if a line of `Γ` met the disc, the path would be at a distance of at most `2r < ℓ` from this line, hence in the tube.

**4. Lemma (mixing in the complement).** There are `r`, `θ > 0`, `C_2` that depend on `a, b` only, such that for `ℓ > 2r`, for every domain `W` in which the signs are trivial in balls of radius `r`, and any spins outside, `|E_W^τ g - E_W^{τ'} g| ≤ Σ_{x ∈ W} osc_x(g) J(x, z)`, if `τ, τ'` differ at `z` only, with `Σ_z J(x, z) e^{θ|x - z|} ≤ C_2`.

*Proof.* Let `K_c` be the conditional mean for `D_c = W ∩ B_r(c)`. The measure `E_W` is invariant under `K_c`. Let `P_t` be the semigroup in which every `K_c` acts at the rate 1, `c` in a lattice of centres of spacing 1 (in space and time), and `ν` the number of centres in a ball of radius `r`, up to a bounded factor. For `x ∈ W` the rate at which `osc_x` is removed is `ν`. The oscillation at `x` creates by (2.2) and (2.1) oscillations outside `D_c` with the total rate `Σ_{c : x ∈ D_c} min(C_1, C_1 r² e^{-κ dist(x, ∂B_r(c))})`; spins outside `B_r(c)` count here, and spins of `W^c` inside the ball only receive. The centres with `dist(x, ∂B_r(c)) ≤ (3 log r)/κ` are a fraction `C log r/(κ r)` of all, the others give at most `C_1 r^{-1} ν`. The spins of `W^c` inside `B_r(c)` are fixed and never removed; what is created there is counted once and does not spread. So the total oscillation in `W` satisfies `dO/dt ≤ -(1 - C log r/r) ν O ≤ -(ν/2) O` for `r` large. With the weight `e^{θ|x - x_0|}`, `θ = 1/(8r)`, the creation grows by at most a factor `e^{2rθ} < 2`, and `dO_θ/dt ≤ -(ν/4) O_θ`. Hence `P_t g` tends to the constant `E_W g` in `W`, and the oscillation created at the fixed spin `z` is at most `∫_0^∞ Σ_c Σ_x osc_x(P_t g) I_{D_c}(x, z) dt`. For `osc(g)` concentrated at `x_0` this is `J(x_0, z)`, and the sum with the weights is at most `C_1 ν · 2 · 4/ν`. ∎

*(The fixed spins inside a ball are the point where all finite domains are needed in step 2. `dist` in (2.1) is the distance to the boundary of the ball only for the spins `z` outside the ball; for `z ∈ W^c ∩ B_r(c)` one uses the first bound in (2.1).)*

**5. Lemma (block by block).** Let `W` be a union of blocks as in step 4, with fixed spins outside. Order all blocks of the torus and let `W_B` be the part of `W` before `B`. Then `log Z_W = Σ_{B ⊂ W} log R_B`, `R_B = E_{W_B}[h_B]`, where `h_B` is the sum over the spins in `B` of the weight of `B` and of its links to `W_B` and to fixed spins. Here `W_B` has free boundary conditions towards `W ∖ W_B`.

(a) `e^{-C(ℓ)} ≤ h_B/ĥ ≤ e^{C(ℓ)}` for a constant `ĥ`, and `Σ_x osc_x(h_B) ≤ C(ℓ) ĥ`.

(b) Consider two such systems that agree, up to a flip of spins, in the ball of radius `d` around `B`: the same blocks, the same fixed spins, and signs with the same products on closed paths in the ball. Then `|log R_B - log R'_B| ≤ C(ℓ) e^{-θd}`.

*Proof of (b).* Let `D` be the part of `W_B` in blocks at a distance of at most `d - 2ℓ` from `B`. Both `R_B` and `R'_B` are averages of `E_D[h_B]` over spins next to `D`, after the flip that identifies the signs. By step 4 and (a), `E_D[h_B]` changes by at most `Σ_x osc_x(h_B) Σ_z J(x, z) ≤ C(ℓ) ĥ e^{-θ(d - 4ℓ)}` between any two choices of these spins. For small `d` use (a). ∎

**6. The gas of tubes.** A *label* `g = (T, γ, s_T)` is a tube with its lines and its spins. A configuration is a set `G` of labels with tubes that do not touch, and the spins in the complement are summed. Let `π^σ` be the probability distribution on the sets `G` given by the weights, and `o_g(G)` the odds of `g` if the other labels are `G`. We keep only labels with a diameter less than `M/4`, `M = min(L, u)`; the others are treated in step 7. Such a `T` lies in a ball without holonomy, so `γ` can be removed without a change of `σ`.

(a) *Odds.* `o_g(G) ≤ ô_g`, with `Σ_{g : T ∋ B} ô_g e^{|T|} ≤ ε'`, where `ε' → 0` for `ε = λ ℓ³ + ℓ² e^{-2Jℓ} → 0` at fixed `ℓ`; and `ô_g` contains at least a factor `λ²`, uniformly for bounded `λ`.

*Proof.* Without `g` the spins in `T` are summed, so `o_g(G) = P_G(s_T) · ρ(γ) · (w^γ/w^0)(s_T) · (Z_V^γ/Z_V)(s_T)`. Here `P_G` is the distribution of the spins in `T` for `G` without `g`, `ρ(γ)` the weight of the lines, `w` the weight in `T`, and `Z_V` the sum over the complement of all tubes, with the holonomy around `γ` in `Z_V^γ`. All links with changed signs can be chosen in `T` and on a surface in `V`. First, `w^γ/w^0 ≤ C(ℓ)^{|T|}`, since the reversed links are links in space with the total coupling `C a ℓ³` per block. Second, by step 5 (b) each block `B` of `V` contributes at most `C(ℓ) e^{-θ d(B, T)}` to `|log Z_V^γ/Z_V|`: a closed path in a ball that does not meet `T` is not linked with `γ`. The sum over `B` is at most `C(ℓ)|T|`. Third, `P_G(s_T) ≤ C(ℓ)^{|T|} P^{ref}(s_T)` for a fixed product measure `P^{ref}` over the blocks. Finally the integral of `ρ` over all `γ` with a given set of `k` blocks met by `γ` is at most `(C ε)^k`, since each of these blocks contains a step in space or is crossed in time, and `|T| ≤ 27 k`. A closed line of a diameter less than `u` has at least two steps in space. Choose `ε` small after `ℓ`, and sum over connected sets of blocks. ∎

(b) *Influence.* If `g'` does not touch `g`, then `|log o_g(G ∪ g') - log o_g(G)| ≤ C(ℓ) |T_g| e^{-θ d(g, g')/4}` for every `G`.

*Proof.* This is a mixed second difference of `log Z` in the presence of `g` and of `g'`. The weights inside the tubes cancel. In the sum of step 5 the term of a block `B` changes by at most `C(ℓ) e^{-θ d(B, g)}` if `g` is added, for `B ⊄ T_g`, and similarly for `g'`. So the mixed difference is at most `2 C(ℓ) e^{-θ max(d(B, g), d(B, g'))}`, also for the blocks of `T_g` or `T_{g'}`, which occur in two of the four terms only. Since `max ≥ (d + d')/2 ≥ d/4 + d(g, g')/4 - C ℓ`, the sum over `B` gives the claim. ∎

(c) *Comparison.* Let `c(g', g)` be the largest change of the probability `o_g/(1 + o_g)` if `g'` is added. By (a) and (b) it is at most `ô_g` if `g` and `g'` touch, and at most `ô_g C(ℓ)|T_g| e^{-θ d(g, g')/4}` otherwise. With the weights `u(g) = |T_g| e^{θ' d(g, x_0)}` and small `θ' < θ/8`,

`Σ_g c(g', g) u(g) ≤ C(ℓ) ε' u(g') ≤ ½ u(g')`. (6.1)

This is the condition of Dobrushin in the form for the expected number of disagreements. Let every label be updated at the rate 1 from its conditional distribution, for two processes with the distributions `π` and `π'` with the maximal coupling of each update. Then the mean of `Σ u(g)` over the labels in which they differ, `Δ(t)`, satisfies `dΔ/dt ≤ -½Δ + Σ_g u(g) δ_g`, where `δ_g` bounds the difference of the conditional probabilities of `g` in the two models. So `Δ ≤ 2 Σ_g u(g) δ_g` in the limit. ∎

*Two applications.* Let `N_q` be the number of steps in space in the block `q`.

* `π^σ` and `π^1`: by step 5 (b) `δ_g ≤ ô_g C(ℓ)|T_g| e^{-θM/4}`, since a closed path that sees `σ` has a length of at least `M`. So `|E^σ N_q - E^1 N_q| ≤ C(ℓ) λ² e^{-cM}`.
* Two circles in time of the lengths `u` and `u' > u`, `σ = 1`, identified in a window around `q` of the length `u/2`: `δ_g ≤ ô_g` outside the window or for `T_g` close to its ends, and `δ_g ≤ ô_g C(ℓ) |T_g| e^{-θ d}` inside, `d` the distance to the ends. With the decreasing weight `u(g) = |T_g| e^{-θ' d(g, q)}`, for which (6.1) holds as well, `|E_u N_q - E_{u'} N_q| ≤ C(ℓ) λ² e^{-cM}` if `u ≤ L`. The labels with a diameter between the two cutoffs are included: their `ô_g` is at most `ε'^{M/(4ℓ)}`.

(`E N_q` counts labels with the weight of their steps in `q`; the number of steps of a label in a block has all exponential moments with respect to `ô`, which is included in (a) by a factor `2^{#steps}`.)

**7. The trace.** Let `Z̃^σ(u, λ)` be the partition function with labels of a diameter less than `M/4` only.

(a) *Long labels.* `|Z^σ_{all} - Z̃^σ| ≤ C(ℓ) L² (1 + u) e^{-cM} max_{σ'} Z̃^{σ'}`. Proof: remove all long labels at once. The bound of step 6 (a) holds for the set of all of them, with a possible change of `σ`: their union is a boundary, and the signs on the surface can be removed outside the tubes up to a holonomy around the torus. The sum over sets of long labels is at most `exp(C L² u ε'^{M/(4ℓ)}) - 1`.

(b) *At `λ = 0`* there are no labels in `Z̃^σ`, since a line without a step in space winds around the time. So `Z̃^σ(u, 0)` is the partition function of the pure Ising model, `Z̃^σ(u, 0) = e^{-uE_0}(1 + δ)`, `|δ| ≤ C L² (1 + u) e^{-cM}`. For `σ` in space alone this is in Lean, `LGT.Ising.exists_low_spectrum`, with `u ≥ K log L`; for `σ` in time it holds since the lowest state is even.

(c) *The derivative.* `λ ∂_λ log Z̃^σ(u, λ) = Σ_q E^σ N_q`. By step 6 and translation invariance, for `K log L ≤ u ≤ L`, with a number `e(λ)` that may depend on `L`,

`|∂_λ log Z̃^σ(u, λ) - u e(λ)| ≤ C(ℓ) λ L² (1 + u) e^{-cu}`.

Integrate from `0` to `λ`. With (a), (b), for one number `E = E(λ, L)` and `K log L ≤ u ≤ L`

`Tr e^{-uH_λ} = 4 e^{-uE} (1 + δ(u))`, `|δ(u)| ≤ C(ℓ) L² (1 + u) e^{-cu}`. (7.1)

**8. The levels.** Let `x_i` be the eigenvalues minus `E`, `x_0` the lowest, and `F(u) = Σ_i e^{-u x_i} = 4(1 + δ(u))` for `K log L ≤ u ≤ L`. For `3u ≤ L`

`½ Σ_{ij} e^{-u(x_i + x_j)} (e^{-u x_i} - e^{-u x_j})² = F(u) F(3u) - F(2u)² ≤ C max(|δ(u)|, |δ(2u)|, |δ(3u)|)`. (8.1)

Also `F(2u) ≤ e^{-u x_0} F(u)`, so `e^{-u x_0} ≥ 1/2`. With `y_j(u) = e^{-u(x_j - x_0)} ∈ (0, 1]` the terms with `i = 0` give `y_j (1 - y_j)² ≤ C max |δ|`.

*The gap.* Take `u₁ = 2K log L`; then `|δ(u)| ≤ L^{-K'}` for `u ≥ u₁/2`, with `K' → ∞` for `K → ∞`. Each `y_j(u₁)` is at least `1 - C L^{-K'/2}` or at most `C L^{-K'}`. In the second case `x_j - x_0 ≥ (K' log L - C)/u₁ ≥ K'/(4K) =: g`. The sum of `y_j(u₁) = y_j(u₁/2)²` over the levels of the second kind is at most `max_j y_j(u₁/2) · Σ_j y_j(u₁/2) ≤ C L^{-K'/2}`. Since `Σ_j y_j(u₁)` is within `o(1)` of `4 e^{u₁ x_0}` and the levels of the first kind contribute `1 - o(1)` each, their number `n` satisfies `n = 4 e^{u₁ x_0} + o(1)`. The same at `2u₁` gives `n = 4 e^{2u₁ x_0} + o(1)`, so `e^{u₁x_0} → 1` and `n = 4`.

*The splitting.* For `u = L/3` and the four levels, `y_j(u)` is close to `1` at `u₁`, is continuous in `u`, and by (8.1) never takes a value near `1/2` for `u₁ ≤ u ≤ L/3`; so `y_j(L/3) ≥ 1/2`. So `(1 - y_j)² ≤ C L³ e^{-cL/3}` and `x_j - x_0 ≤ C e^{-c'L}`. ∎

### 4.3 What the earlier argument uses, and what fails

* *From the literature:* the inequality of Ding, Song and Sun, now in Lean for every finite graph: `LGT.Ising.influence_le`, `LGT.Ising.covariance_le` (`Net/InfluenceInequality.lean`). *From the library:* the finite criterion for every `a < l|β|`, the decay for all domains and all fields uniformly in the time step, `LGT.Ising.exists_mixing` (`Examples/IsingMixing.lean`), and the pure model in step 7 (b).
* *Not in Lean:* steps 3 to 8 of this argument. The library has the decay for infinitely many time steps, not for all small ones; for the limit of small time steps this is enough.
* *What fails:* step 6 (a) and what depends on it, see 4.1.
* *Why `J ≥ J₀`:* a charge at rest costs `e^{-2Jℓ}` in a block, without a factor `λ`, and this has to beat `C(ℓ)`, where `ℓ` is at least the correlation length of the dual spins. For small `J` the line of a charge at rest has to be treated as a particle. The argument then needs mixing for the spins next to a line, where the signs are frustrated and the inequality is not known. The argument of 4.4 does not need it. `J₀` tends to infinity in this argument as `a → l|β|`, since `C(ℓ)` grows like `e^{Caℓ³}`.

Two searches found no theorem of this kind for all `a < l|β|`, which is no evidence that there is none. The theorems they found start from a frustration-free Hamiltonian with commuting or general terms (arXiv:1001.0344; arXiv:1109.1588, abstract only). That the two regions beyond the topological phase are connected (Fradkin and Shenker) is a separate statement about large fields and is not used.

### 4.4 A second argument, without tubes, for every `J > 0`

**Status.** Paper proof; read by two independent readers, who found no false step. The second one checked Lemmas 4 to 11 by hand and simulated the exploration in the order used here (about 45000 runs in small boxes, without a failure). The points that they asked for are included below. **In Lean** are Lemmas 1 to 8, 9 (i), (B1), (B2) and 12, the last one as a reduction with the estimate of Lemmas 10 and 11 as a hypothesis. That estimate is proved in Lean by the argument of 4.5, and with it the theorem below: `LGT.Z2.exists_uniformTwoFieldOrder` (`Examples/Z2Square/TwoFieldOrder.lean`), for both signs of `λ` and with constants `C, c, g, L₀` that are the same for all `|λ| ≤ λ₀`.

**Theorem.** Let `0 < a < l|β|`, `b = 2|β|`, `J > 0`. There is `λ₀(a, b, J) > 0` such that for every `0 ≤ λ ≤ λ₀` there are `C, c, g > 0` and `L₀` with: for `L ≥ L₀` the Hamiltonian `H_λ` has on the space of all states four linearly independent eigenvectors with energies within `C e^{-cL}` of each other, and every eigenvector outside their span has an energy that is higher by at least `g`.

The gap `g` of the proof tends to `0` for `J → 0`: a pair of charges costs `4J`, and the constant `c` below is at most `2J`. `λ₀` tends to `0` for `J → 0` and for `a → l|β|`.

*The idea.* By Griffiths the mean of `Z_e` on a torus lies between the means in a box with free links and with fixed links on the boundary. In random clusters these two are compared by an exploration from the boundary. The charges and the dual spins see each other only through linking, and only loops of charges can be linked, which are rare for small `λ`.

#### The classical model

Let `Δ = 1/(m + 1)`. All constants `C, c, κ, …` below are independent of `m` (large, in the infinite set of `m` for which the finite criterion holds), of `L`, `R` and of `λ ∈ [0, λ₀]`. The complex has cells in space and time, with `m + 1` steps for a unit of time. A *block* is a closed unit cell of space times a unit of time, so a vertex or link in a common face belongs to several blocks; `d` is the maximum distance of blocks, and a set of blocks is connected if any two are joined by steps of distance `≤ 1`. Couplings, all `≥ 0`:

* plaquettes in space: `bΔ`; plaquettes in time: `K_t` with `e^{-2K_t} = tanh(aΔ)`;
* fields on links in space: `λΔ`; on links in time: `h_t` with `e^{-2h_t} = tanh(JΔ)`.

**Lemma 1 (Trotter).** `⟨Z_e⟩_{L,u,λ} = Tr(Z_e e^{-uH_λ})/Tr e^{-uH_λ}` is the limit `m → ∞` of the mean of `z_e` in this model on the torus with side `L` and `u(m + 1)` steps in time, `u ∈ ℕ`.

*Proof.* The product formula with the factors `e^{ΔbΣW}`, `e^{ΔλΣZ}`, `e^{ΔaΣX}`, `Π_v e^{ΔJA_v}`. The last one is `Π_v cosh(JΔ)(1 + tanh(JΔ) A_v)`, a sum over a sign `τ_v` for each vertex and step, and `A_v` is a gauge transformation, which gives the links in time. ∎

**The two boxes.** Let `Λ` be a closed box with side `R` in space and time around `e`, with `e` in the block `x₀` in the middle, so `d(x₀, ∂Λ) ≥ R/2 - 1`. The law `f` is the model on the links and plaquettes of `Λ` with the couplings above. The law `w` is the same, with all links in `∂Λ` fixed to `1`.

**Lemma 2 (sandwich).** If `Λ` embeds in the torus, `⟨z_e⟩^f ≤ ⟨z_e⟩_{torus} ≤ ⟨z_e⟩^w`.

*Proof.* Second inequality of Griffiths. The couplings outside `Λ` are lowered to zero for `f`; the fields on the links of `∂Λ` are raised to infinity for `w`, and then the links in `Λ` are independent of the rest. ∎

So for two tori that contain `Λ` the means differ by at most `⟨z_e⟩^w - ⟨z_e⟩^f`.

**Lemma 3 (the field on `e`).** Let `x^f ≤ x^w` be the means without the field on `e`. Then `⟨z_e⟩^w - ⟨z_e⟩^f ≤ x^w - x^f`. *Proof.* With `t = tanh(λΔ)` the mean is `(x + t)/(1 + tx)`, with a derivative in `[0, 1]` for `x ≥ 0`. ∎

From here on there is no field on `e`.

#### Random clusters

**Lemma 4 (representation).** For `# ∈ {f, w}` let `P_#` be the law on sets `P` of open plaquettes and `E` of open links of `Λ` with the weight

`Π_{open} p_i Π_{closed} (1 - p_i) · 2^{-rk(P, E)}`, `p_i = 1 - e^{-2K_i}`,

`rk` the rank over `ℤ₂` of the chains `∂p`, `p ∈ P`, and `ℓ ∈ E`. For `w` the links in `∂Λ` have `p = 1`. Then `x^# = P_#(e ∈ span(P, E))`.

*Proof.* `e^{K s} = e^{-K} + (e^K - e^{-K}) 1{s = 1}` for `s = ±1`. The number of `z` with `z_p = 1` on `P`, `z_ℓ = 1` on `E` is `2^{|links| - rk}`. For such `z` the mean of `z_e` is `1` if `e` is in the span and `0` if not. ∎

**Lemma 5 (one element).** Given all other elements, `i` is open with the probability `p_i` if it is in the span of the open ones, and `p_i/(2 - p_i)` if not. So this probability is at most `p_i` and increases in the others. Hence (Holley, FKG) the law is positively associated, also given the values of some elements, and the conditional laws increase in these values.

Let `ω` be the set of the dual bonds of the closed plaquettes. It is a graph on the cubes of `Λ` and one more vertex, the exterior `o`. `Z(·)` is the space of cycles mod 2, `k(ω)` the number of clusters.

**Lemma 6 (linking).** For `Γ ∈ Z(E)` choose a set `S` of plaquettes of `Λ` with `∂S = Γ`, and for `c ∈ Z(ω)` let `⟨Γ, c⟩ = |S ∩ c|` mod 2. This does not depend on `S`, and

`rk(P, E) = |P| + |E| - (k(ω) - 1) - dim{Γ ∈ Z(E) : ⟨Γ, ·⟩ = 0 on Z(ω)}`,

and `e ∈ span(P, E)` if and only if there is `Γ ∈ Z(E ∪ {e})` with `e ∈ Γ` and `⟨Γ, ·⟩ = 0` on `Z(ω)`.

*Proof.* Two choices of `S` differ by a sum of boundaries of cubes, which meets every cycle of the dual graph in an even number of bonds. `Γ = ∂S` is a sum of `∂p` with `p ∈ P` if and only if `S` can be changed by boundaries of cubes to avoid `ω`, that is, if `1_S` on `ω` is the difference of a function on the vertices, that is, if `1_S` vanishes on `Z(ω)`. So the kernel of `(P, E) → chains` has the dimension of the space in the formula plus that of `{S ⊂ P : ∂S = 0}`; such `S` are the functions on the vertices of the dual graph that are constant on the clusters of `ω`, mod constants. ∎

**Lemma 7 (factorization).** Let `E = E₁ ∪ E₂`, `ω = ω₁ ∪ ω₂`, where `E₁, E₂` have no common vertex, `ω₁, ω₂` no common cube or `o`, and `⟨Z(E₁), Z(ω₂)⟩ = ⟨Z(E₂), Z(ω₁)⟩ = 0`. Then the weight is `W₁(E₁, ω₁) W₂(E₂, ω₂)`.

*Proof.* `Z(E) = Z(E₁) ⊕ Z(E₂)`, `Z(ω) = Z(ω₁) ⊕ Z(ω₂)`, the pairing is block diagonal, so the dimension in Lemma 6 is a sum. `|vertices| - k(ω)` is the rank of the graph `ω`, which is additive too. ∎

**Lemma 8 (hulls).** The hull of a set of links is the smallest closed box that contains it, with the plaquettes in its boundary. (i) If `Γ` is a cycle in a box, there is `S` in this box with `∂S = Γ`. So `⟨Γ, c⟩ = 0` if `c` uses no plaquette of the hull. (ii) If a box `B ⊂ Λ` does not meet two opposite faces of `Λ`, `B ∩ ∂Λ` is empty or connected.

#### Two dominating laws

* **(B1)** *Independent links* `Ê`: every link `ℓ ≠ e` that is not in `∂Λ` for `w`, is open with the probability `p_ℓ` independently. By Lemma 5: given `ω`, the values of some links and any decreasing event for the other links, the law of the others is dominated by `Ê`. (Given all links but one, a decreasing event only lowers the probability that this one is open.)
* **(B2)** Let `φ̂` be the law of `ω` for `E = ∅`; it is the random cluster model of the dual Ising model, wired at `o`. Let `η ≤ η̂` be values of `ω` on a set `B` of bonds. Then for every `E` and every bond `i ∉ B`: `P_#(i ∈ ω | E, ω = η on B) ≤ φ̂(i | η̂ on B)`. *Proof.* `ω` decreases in `P`. By Lemma 5 the left side is largest for `E = ∅` and `η = η̂`. ∎ An average over `E`, with any condition on `E`, keeps the bound.

**Lemma 9 (decay).** Let `16λ₀ < J` and `m` large.

(i) Let `N_b` be the union of the clusters of `Ê` that meet the block `b` and contain a link in space, as a set of blocks. There is `κ₀ > 0`, the same for all `λ ≤ λ₀`, with `E e^{4κ₀|N_b|} ≤ C`, and `P(N_b ≠ ∅) ≤ C λ(1 + 1/J)`. For the set `V_b` of all blocks met by clusters that meet `b` also `C₉ := sup E e^{4κ₀|V_b|} < ∞`.

(ii) In the free model, for blocks `b, b'`: `φ̂^{free}(b ↔ b') ≤ C e^{-κ₁ d(b, b')}`; and `φ̂(b ↔ o) ≤ C e^{-κ₁ d(b, ∂Λ)}`, with `κ₁ > 0`.

*Proof.* (i) From a vertex the cluster contains a segment in time, with a length that is dominated by a sum of two geometric variables with the mean about `1/J` each, since `1 - p_ℓ = tanh(JΔ)`. From each of its vertices four links in space open with the probability `1 - e^{-2λΔ} ≤ 2λΔ`. So the numbers of segments are dominated by a branching process with the mean offspring at most `8λ(2/J + Δ) < 1`, with exponential moments of the offspring, and the lengths have exponential moments. The number of the segments that meet `b` and begin there has exponential moments too. The mean number of links in space in the clusters that meet `b` is at most `C λ(1 + 1/J)`. (ii) `φ̂(x ↔ y) = ⟨s_x s_y⟩` and `φ̂(x ↔ o)` is the mean of `s_x` with fixed spins `+1`; both decay exponentially by the finite criterion, uniformly in the time step. A block is one column of `m + 1` cubes. Each bond of the column is closed with a probability of at most `C Δ` given all others, so the column is connected with a probability of at least `c₀ > 0`, and by FKG `φ̂(x ↔ y) ≥ c₀² φ̂(b ↔ b')` for `x ∈ b`, `y ∈ b'`. ∎

#### The exploration

*Terms.* `e` counts as open. A cluster of links is *cyclic* if it contains a cycle; then it contains a link in space, since the links in time over a vertex of space form a segment in `Λ`. Between two questions the state of the exploration consists of

* a set `V` of vertices; exactly the links that meet `V` are revealed, in both laws, and a link that is open in `f` or in `w` and meets `V` has both ends in `V`;
* a set `B` of plaquettes that are revealed in both laws and in a third process `ω̂`, with `ω_f ∪ ω_w ⊂ ω̂` on `B`; `A` is the set of the open bonds of `ω̂` in `B`; every bond that has a common cube, or `o`, with a bond of `A` is in `B`;
* for each of the laws a decreasing event for the links that are not revealed.

*Construction.* The three processes are built one element after the other. The next element of a law is drawn from its conditional law given its own past; the elements of the laws are coupled by a common uniform variable. The next bond of `ω̂` is drawn from `φ̂` given the past of `ω̂`, and by (B2) `ω_f ∪ ω_w ⊂ ω̂` is kept. For the links, a fresh independent link of `Ê` is drawn with the same uniform variable, and by (B1) it is open if one of the laws has the link open. The answer to a question, for instance the set `T_b` below, is drawn from the conditional law of the one law that is asked; the other law and the fresh links are not used for it. So during a round the two laws may have revealed different links; (B1) and (B2) are statements about one law and its own past and are not affected. Which element comes next depends on the past only. So given the whole past, the rest of each law has its conditional law given its own past.

*Closing a set of vertices.* As long as a link meets the set and is not revealed in one of the laws, reveal it there. If the fresh link is open, add its other end. This adds to the set the fresh clusters of `Ê` that are attached to it.

*Start.* Close the set of all vertices of `∂Λ`; this is `V`. If a connected set of fresh open links outside `∂Λ`, attached to `∂Λ`, has a diameter `≥ R/4`, stop: *failure*. Reveal all bonds at `o`, all bonds in the hulls of these attached sets, and whenever a bond of `ω̂` is open, all bonds at its ends.

*Round `n ≥ 1`.* Let `A` be the present set, and call a cluster of links that are not revealed *bad* if it is cyclic and its hull contains a plaquette of `A`.

* (q0) For `f`, then for `w`: is the cluster of `e` bad? If yes, stop: *failure*.
* (q1) For `f`, then for `w`, and for the blocks `b` in a fixed order: reveal the union `T_b` of the bad clusters that meet `b`. If it is not empty, close the set of its vertices, for both laws, and add the result `Q_b` to `V`. If an end of `e` is added, stop: *failure*.
* (q2) For every `Q_b` of this round reveal all bonds in the hull of `b ∪ Q_b`, and whenever a bond of `ω̂` is open, all bonds at its ends.

If no bond was revealed as open in `ω̂` in (q2), the exploration ends.

To know `T_b` means: the links of `T_b` are open as given, those at its boundary are closed, and no bad cluster of the remaining links meets `b`. The last event is decreasing. So the state has the form above.

**Lemma 10 (equal laws).** Without failure, at the end, let `D` be the set of the elements that are not revealed. The conditional laws of `(E, ω)` on `D` given the past are the same for `f` and `w`, and `e ∈ span(P, E)` is an event on `D`, the same for both. Hence `x^w - x^f ≤ P(failure)`.

*Proof.* Let `# ∈ {f, w}` and let `E_K, ω_K` be the revealed open elements of `#`, `E_D, ω_D` the others.

*(1) No contact.* `E_K` has its vertices in `V`, `E_D` outside of `V`. `ω_K ⊂ A`, and all bonds that touch `A` are revealed.

*(2) `Z(E_K)` is unlinked with `Z(ω_D)`.* A cycle of `E_K` is a sum of cycles in the sets `Q_b` and of one cycle `Γ` in the first set `V`. The hulls of `Q_b` are revealed, so Lemma 8 (i) applies. `Γ` consists of links in `∂Λ` and of its parts `Γ_j` in the attached sets, each with a diameter less than `R/4`. The boundary of `Γ_j` is an even set of points in `hull ∩ ∂Λ`, which is connected by Lemma 8 (ii). So `Γ_j` can be closed by links in `hull ∩ ∂Λ` and bounds a surface in the hull, where all bonds are revealed. What remains is a cycle in `∂Λ`. It bounds a set of plaquettes in `∂Λ`, and their bonds are bonds at `o`, which are revealed.

*(3) `Z(E_D)` is unlinked with `Z(ω_K)`.* In the last round (q2) did not add a bond to `A`. So `A` is the set of the last questions, and no cyclic cluster of `E_D` has a hull with a plaquette of `A`; for the blocks `b` that were asked before other clusters were removed this remains true, since `A` did not change during (q1) and closing neither cuts nor joins the clusters that are left. Now use Lemma 8 (i) and `ω_K ⊂ A`.

*(4)* By Lemma 7 the law of `(E_D, ω_D)` given the past of `#` has the density `W₂(E_D, ω_D)`, restricted to the decreasing events of the past. An earlier event "no bad cluster meets `b`" refers to a smaller set `A`, so it follows from the last one. The last one is: no cyclic cluster of `E_D ∪ {e}` has a hull that contains a plaquette of `A`. `D`, `A`, `W₂` and this event are the same for `f` and `w`.

*(5)* By Lemma 6, `e` is in the span if there is `Γ = Γ_K + Γ_D` with `e ∈ Γ_D` and `⟨Γ, ·⟩ = 0`. By (2) and (3), also for the cluster of `e` by (q0), this holds if and only if `⟨Γ_K, Z(ω_K)⟩ = 0` and `⟨Γ_D, Z(ω_D)⟩ = 0`. One can take `Γ_K = 0`. So the event depends on `D` only. ∎

**Lemma 11 (failure is rare).** For `λ₀` small, `P(failure) ≤ C e^{-cR}`.

*The constants* are chosen in this order: a provisional `λ₀ < J/16`; `κ₀` and `C₉` from Lemma 9 (i); `κ ≤ κ₀` with `κ ≤ 4κ₀²/ln C₉`; `θ > 0` with `θ ≤ κ/2` and `θ ≤ κ₁/2`; then `λ₀` is made smaller. All other constants depend on these, not on `R`, `m` or the number of rounds.

*Proof.* Let `g(b) = e^{-θ d(b, x₀)}` and `g(S) = Σ_{b ∈ S} g(b)`. Then `Σ_b e^{-κ d(b, s)} g(b) ≤ C g(s)`, and the same with `κ₁`.

*(1) One question.* Let `S` be the set of the blocks with a new plaquette of `A` since the last round. A bad cluster has a hull that meets `S`, since it was not bad before: in the round before all blocks were asked in both laws; `A` does not change during (q1); and closing a set of vertices never cuts or joins the clusters that remain. Let `Y_b = |b ∪ Q_b|`. This is a connected set of blocks, so its hull `H_b` has a diameter of at most `Y_b` and at most `Y_b³` blocks, and `g(H_b) ≤ Y_b³ e^{θY_b} g(b) ≤ C g(b) e^{κ Y_b}`. If `T_b ≠ ∅`, then `Y_b ≥ d(b, S) - 1`. Given the past, `T_b ⊂ N_b(Ê)`: the function `N_b` increases in the links and (B1) holds for the rest. Closing attaches fresh clusters to the blocks of `T_b`. Explored one after the other, the numbers of their blocks are dominated by independent copies of `|V_{b'}|`, `b' ∈ b ∪ T_b`, so given `T_b` the mean of `e^{2κ|Q_b|}` is at most `ρ^{|b ∪ T_b|}` with `ρ = E e^{2κ|V_{b'}|}`. By Jensen `ρ ≤ C₉^{κ/(2κ₀)} ≤ e^{2κ₀}` by the choice of `κ`. With the inequality of Cauchy and Schwarz `E[e^{2κY_b} 1{T_b ≠ ∅}] ≤ C P(N_b ≠ ∅)^{1/2} ≤ ε`, with `ε = C (λ(1 + 1/J))^{1/2}`. So

`E[g(H_b) 1{T_b ≠ ∅}] ≤ C g(b) e^{-κ(d(b, S) - 1)} ε`, and summed over `b` and both laws, with `e^{-κ d(b, S)} ≤ Σ_{s ∈ S} e^{-κ d(b, s)}`: `E[g(H)] ≤ C₂ ε g(S)`, `H = ∪_b H_b`.

*(2) New bonds.* All bonds at `o` and at `A` are revealed. So given the past, the rest of `ω̂` is the random cluster model on the remaining bonds with free boundary, which is dominated by the free model on `Λ`. A block with a new bond of `A` is connected with `H` in it. By Lemma 9 (ii) `E[g(S')] ≤ C₁ g(H)` for the set `S'` of the next round.

*(3) All rounds.* If `S_n` is the set `S` of round `n`, then `E g(S_{n+1}) ≤ C₁C₂ε E g(S_n)`. Choose `λ₀` such that `C₁C₂ε ≤ ½`. Then `Σ_n E g(S_n) ≤ 2 E g(S₁)`. In the start a block `b` is in `S₁` if it is connected with `o`, or if it is connected in the remaining free model with the hull of a set that is attached to `∂Λ`. By Lemma 9 both have a probability of at most `C R² e^{-κ' d(b, ∂Λ)}`. So `E g(S₁) ≤ C R⁵ e^{-c' R}`, since `d(b, ∂Λ) + d(b, x₀) ≥ R/2 - 1`.

*(4) The failures.* In the start: at most `C R² · R e^{-κR/4}`. In (q0): the cluster of `e` is bad only if its hull meets the new set `S_n`, so it has a diameter of at least `d(x₀, S_n) - 1`; the event "the hull of the cluster of `e` meets `S_n`" increases in the links, so given the past it has a probability of at most `C Σ_{s ∈ S_n} e^{-κ₀ d(s, x₀)} ≤ C g(S_n)`. In (q1): if an end of `e` is added, `x₀ ∈ H`, so `g(H) ≥ 1`, and by (1) this has a probability of at most `C₂ ε g(S_n)`. The sum over all rounds is at most `C E g(S₁)`. ∎

#### The levels

**Proposition.** `|⟨Z_e⟩_{L,kL,λ} - ⟨Z_e⟩_{L,L,λ}| ≤ C e^{-cL}` for `0 ≤ λ ≤ λ₀`, `k = 1, 2, 3`, and all links `e`.

*Proof.* Take `R` with `L/2 ≤ R < L`. Lemmas 2, 3, 10 and 11 give the bound for the classical model and infinitely many `m`. Lemma 1 gives the limit. ∎

**Lemma 12 (from the means to the levels).** The proposition implies the theorem. **In Lean**, as `LGT.Z2.exists_twoFieldOrder_of_timeStability` (`Examples/Z2Square/SecondField.lean`). With Lemmas 1 and 2 it is `LGT.Z2.exists_twoFieldOrder_of_boxDecay` (`Examples/Z2Square/ClassicalModel.lean`): the only hypothesis left is `LGT.Z2.HasBoxDecay`, the bound `⟨z_e⟩^w - ⟨z_e⟩^f ≤ C e^{-cR}` in one box for infinitely many time steps, that is Lemmas 3, 10 and 11. It is proved in Lean by the argument of 4.5, `LGT.Z2.exists_hasBoxDecay_of_criterion`; Lemmas 10 and 11 themselves are not in Lean.

*Proof.* With `y_i = e^{-L(x_i - E)}`, for a suitable `E` and the eigenvalues `x_i` of `H_λ`, the sums of `y_i`, `y_i²`, `y_i³` are within `δ = C e^{-cL}` of `4`. For `λ = 0` this holds by the results for the dual Ising models, where all charges together contribute at most the fraction `(1 + e^{-2JL})^{L²} - 1` (`LGT.Z2.trace_chargedMatrix_le`). For `λ > 0` the slopes of `log Tr e^{-kLH_λ}` in `λ` are `kL Σ_e ⟨Z_e⟩_{L,kL,λ}`. Hence `Σ_i y_i(1 - y_i)² ≤ 4δ`, every `y_i` is close to `0` or `1`, and exactly four are close to `1`. ∎

#### List of the lemmas for Lean

| Lemma | Depends on | In Lean |
|---|---|---|
| 1 Trotter limit, with links in time and `Z_e` | – | **yes**: `LGT.Z2.tendsto_stepMean` (`Examples/Z2Square/ClassicalModel.lean`) |
| 2 sandwich | 4, 5 | **yes**: `LGT.SpinClusters.IsBox.coupledMean_mem_Icc` (`Net/BoxMeans.lean`), for a box in a torus `LGT.CubicCells.torus_mean_mem_Icc` (`Net/CubicCells.lean`) |
| 3 field on `e` | 2 | **yes**: `LGT.SpinClusters.coupledMean_field_sub_le` |
| 4 representation | – | **yes**, for any sets of spins: `LGT.SpinClusters.coupledMean_eq` |
| 5 one element, Holley, FKG | submodular rank | **yes**: `one_sub_mul_weight_insert`, `holley`, `sum_mul_le_of_values` (`Net/SpinClusters.lean`) |
| 6 linking | – | **yes**, for any complex with this kernel: `LGT.Linking.finrank_openSpan_add`, `single_mem_openSpan_iff` (`Net/ClusterLinking.lean`); the box has it: `LGT.CubicCells.ker_boxBoundary`, `range_boxBoundary` (`Net/BoxCells.lean`), in the form of `Net/DualClusters.lean` `isExact_box` (`Net/BoxExact.lean`) |
| 7 factorization | 6 | **yes**: `LGT.Linking.weight_mul_eq`, `indicatorTwo_mem_openSpan_iff` (`Net/LinkingWeights.lean`) |
| 8 hulls | – | **yes**: `LGT.CubicCells.exists_boxBoundary_eq`, `surface_connected`, and for clusters attached to `∂Λ` `attached_cycles_le_unlinked` (`Net/BoxCells.lean`) |
| B1, B2 | 5 | **yes**: `sum_mul_le_independent`, `sum_closed_mul_le` |
| 9 (i) independent links | – | **yes**, for the steps `1/m`: `LGT.CubicCells.exists_blocksMet_moment` (for `V_b`, which contains `N_b`), `sum_spaceLinks_nonempty_le` (`Net/BoxClusterMoments.lean`) |
| 9 (ii) decay | criterion, 5 | the decay of the correlations: yes; for clusters of blocks: no |
| 10 equal laws | 6, 7, 8, B1, B2 | no |
| 11 failure is rare | B1, B2, 9, 10 | no |
| 12 levels | `trace_chargedMatrix_le` | **yes** |

1 to 3, 4 to 5, 6 to 8 and 9 (i) are independent of each other. For 10 and 11 no coupled random variables are needed: the state above is a finite recursion, and the statement to prove by induction on the number of unrevealed elements is `|P_f(e ∈ span | past) - P_w(e ∈ span | past)| ≤ Ψ(state)`. The third process has no law of its own, since the sets `T_b` come from `f` or `w`. So `Ψ` has to be an explicit potential, a constant times `g(S)` for the blocks `S` that are new, and the inequality for one round has to be proved for every past. This form is a proposal and not worked out.

**What is used.** The finite criterion (`a < l|β|`), Griffiths, FKG for random clusters. Not used: the influence inequality, mixing for twisted signs, a large `J`, a bound of the perturbation by the energy.

**Tests.** (F1), (F2), that is Lemmas 6 and 7, on random configurations in a box of `3 × 2 × 2` cells: 3000 and 18808 samples, no failure; linked splittings do not factorize (1192 of 1192). The two readers simulated the exploration in boxes of up to `8³` cells, the second one in the order used here (about 45000 runs, 16000 nonempty `T_b`), without a failure; their controls, with a wrong rule, fail.

### 4.5 The estimate in one box from one scale

**Status.** **Proved in Lean** (`LGT.Z2.exists_hasRareBadShells`, `LGT.Z2.hasSmallOscillation`, `LGT.Z2.exists_hasBoxDecay_of_criterion`, and `LGT.Z2.exists_uniformTwoFieldOrder` in `Examples/Z2Square/TwoFieldOrder.lean`; no human expert has read the proofs). It replaces Lemmas 10 and 11 of 4.4 (the exploration), which remain as a second paper proof, and proves the estimate in one box (`LGT.Z2.HasBoxDecay`) and hence the theorem of 4.4 for every `a < l|β|` and every `J > 0`.

*Notation* of 4.4: the elements of a box are its plaquettes and links; `ω` is the set of the closed plaquettes as bonds between cubes; blocks have the side 1 in space and time; `e^{-2Δa}`, `tanh(Δb)`, `tanh(Δλ)`, `e^{-2ΔJ}` are the couplings `t_i`. `P ≤ P'` are the laws `f` and `w` on the box `Λ` with free links and with fixed links on `∂Λ`, and `q(i) = P'(i open) - P(i open) ≥ 0`. `d(i)` is the distance of `i` from `∂Λ`. For an element `i₀` let `K_0 ⊂ K_1 ⊂ … ⊂ K_n` be closed boxes around it, `K_j` with the distance `2^j s` from `i₀` to its boundary, up to rounding, `n` the largest number for which `K_n` does not meet `∂Λ`; `Q_j = K_{j+1} ∖ K_j`. The distance of `K_j` and `∂K_{j+1}` is `2^j s`.

*The order of the constants:* `κ₀`, `κ₁` from Lemma 9 and a provisional `λ₀`; from them `c₀`, `C₀` of Lemma 15; then `θ`; then `s`; then `λ₀` is made smaller, depending on `s`. All constants are uniform in `m` (large, in the infinite set where the finite criterion holds), in `Λ`, and in `0 ≤ λ ≤ λ₀`.

**Lemma 13 (oscillation).** Let `c_i = t_i(1 - t_i)`. Let all elements outside `K_0` be revealed, with values `η ⊆ η'`. Then `P(i₀ open | η') - P(i₀ open | η) ≤ c_{i₀} φ°(s)`, where `φ°(s)` is the largest change of the mean of `z_{S_{i₀}}`, without the coupling of `i₀`, between free and fixed links on `∂K_0`. Also `q(i) ≤ c_i` if `i` is not a link in `∂Λ`, and `Σ c_i` over the elements of a block is at most a constant.

*Proof.* `P(i open) = t_i/(1 + t_i) · (1 + ⟨z_{S_i}⟩)`. By monotonicity the mean for any outside values is between those with free and with fixed links on `∂K_0`. By Lemma 3, with its factor, the difference of the means is at most `(1 - t_i²) φ°(s)`. The product of the factors is `t_i(1 - t_i)`, which is at most `t_i = O(Δ)` for the couplings in space and `1 - t_i = O(Δ)` for those in time. A block has `O(1/Δ)` elements. ∎ *In Lean:* `LGT.CubicCells.openProb_sub_le` (`Net/CubicOscillation.lean`).

#### Good shells

Fix `j` and write `K = K_j`, `K' = K_{j+1}`, `Q = K' ∖ K`. Let `E_Q`, `ω_Q` be the open links and the closed plaquettes in `Q`. Clusters are formed with the elements of `Q` alone. A cluster `T` of links is *attached* if it has a vertex in `K`, and *outer* if it has a vertex in `∂K'`. A cluster of `ω_Q` is attached if it contains a cube that has a face in `∂K` and is not in `K`, and outer if it contains a cube outside of `K'`. The hull of `T` is the smallest closed box that contains `T`.

**The combined cluster** `𝒞` of `K` is the smallest set of clusters of links and of `ω_Q` with:

1. all attached clusters of both kinds are in `𝒞`;
2. a cluster of `ω_Q` with a bond in the hull of a cluster `T ∈ 𝒞` is in `𝒞`;
3. a cluster `T` of links that is cyclic or outer is in `𝒞` if its hull contains a plaquette of `K` or a bond of a cluster of `ω_Q` that is in `𝒞`.

**Good.** The configuration of `Q` is good if (G1) no cluster in `𝒞` is outer, and (G2) no outer cluster of links has a hull that meets two opposite faces of `K'`.

*Two cases that need care.* A loop of links in `Q` may surround `K` without touching it, and `ω` may leave `K` on one side of the loop and return on the other. No bond of `ω_Q` need be in the hull of the loop. This is why rule 3 counts the plaquettes of `K`. And a line of links may cross `K'` from one face to the opposite one, while `ω` runs around it. This is excluded by (G2).

**Lemma 14 (a good shell decouples).** Let the configuration of `Q` be good. Then the conditional law of the elements of `K`, given those of `Q` and all outside of `K'`, depends on the configuration of `Q` only. **In Lean**, for any two sub-boxes with `K` in the interior of `K'`: `LGT.CubicCells.mean_congr_of_isGood` (`Net/GoodShell.lean`). The proof in Lean does not use Lemma 7: the law in `K` depends on the outside only through the chains on the links of `K` that the open elements outside span (`LGT.SpinClusters.mean_outerValues_congr`, `Net/OuterChains.lean`), and these are the same for two configurations that agree on `Q` (`LGT.CubicCells.openSpan_inf_eq_of_isGood`).

*Proof.* Let `x` be any configuration of `K`. Let `E₁`, `ω₁` be the open links and closed plaquettes in `K` and in the clusters of `𝒞`, and `E₂`, `ω₂` all others, in `Q` and outside of `K'`. We show the hypotheses of Lemma 7. Then the weight is `W₁(E₁, ω₁) W₂(E₂, ω₂)`, where `x` enters in `W₁` and what is outside of `K'` in `W₂` only, and `𝒞` depends on the configuration of `Q` only. This proves the lemma.

*(a) No contact.* A link of `E₂` with a vertex in `K` would be in an attached cluster. A link outside of `K'` meets `K'` in `∂K'` only, and by (G1) no link of `E₁` has a vertex there. A bond of `ω` in `Q` that has a cube of `K` is a plaquette of `∂K`, hence in `K`; so a cluster of `ω_Q` touches a bond of `ω` in `K` only if it is attached. A plaquette outside of `K'` has no cube in `K'`, and by (G1) no cluster of `ω_Q` in `𝒞` has a cube outside of `K'`.

*(b) `Z(E₁)` and `Z(ω₂)` are unlinked.* Let `Γ ∈ Z(E₁)`. For each cluster `T ∈ 𝒞` the part `Γ ∩ T` has as boundary an even set of vertices, in `K ∩ T`. They are in the box `K ∩ hull(T)`. A box is connected by its links, so this set is the boundary of a set `π_T` of links in `K ∩ hull(T)`. The cycle `Γ ∩ T + π_T` is in `hull(T)` and bounds a surface there (Lemma 8 (i)). No bond of `ω₂` is in this hull: not in `Q` by rule 2, and not in `K`, whose bonds are in `ω₁`. The remaining cycle is in `K` and bounds a surface in `K`, where `ω₂` has no bond.

*(c) `Z(E₂)` and `Z(ω₁)` are unlinked.* Let `Γ ∈ Z(E₂)`. For a cluster `T` of links in `Q`, not in `𝒞`, that is not outer, `Γ ∩ T` is a cycle. If it is not empty, `T` is cyclic, and by rule 3 its hull contains no plaquette of `K` and no bond of `ω₁`. So it is unlinked with `Z(ω₁)`. If `T` is outer, the boundary of `Γ ∩ T` is an even set in `∂K' ∩ hull(T)`. This set is connected by (G2) and Lemma 8 (ii). So `Γ ∩ T` can be closed by links in `∂K' ∩ hull(T)`, and the cycle is unlinked with `Z(ω₁)`, again by rule 3. What remains is a cycle of links in `∂K'` and outside of `K'`. In the region `Λ` without the interior of `K'` every cycle bounds a surface, since `K'` does not meet `∂Λ`. The plaquettes of this surface are in `∂K'` or outside of `K'`; each has a cube outside of `K'`, so none is in `ω₁`. ∎

The event that `i₀ ∈ K_0` is open depends on the configuration of `K` only. So its conditional probability, given the outside of `K_j`, depends on the elements of a good `Q_j` only.

**Lemma 15 (bad shells are rare).** There are `C₀, c₀ > 0` such that for every configuration outside of `K_{j+1}`

`P(Q_j is not good | outside of K_{j+1}) ≤ ε_j := min(1, C₀ (2^j s)² e^{-c₀ 2^j s})`.

*Proof.* (1) *Domination.* If links or bonds of `ω` are added in `Q`, clusters and hulls get larger, clusters in `𝒞` stay parts of clusters in `𝒞`, and outer clusters stay outer. So "not good" is an increasing event in `(E, ω)`. Let the outside of `K'` have any values. Given the links, (B2) dominates the law of `ω` in `K'` by `φ̂` on `K'` with all plaquettes outside of `K'` closed, that is, wired at `o`. Then (B1) dominates the links by `Ê`. So the probability is at most that for `Ê` and `φ̂` independent of each other.

(2) *(G2).* An outer cluster whose hull meets opposite faces has a diameter of at least `2^j s`. By Lemma 9 (i) and a sum over the blocks at `∂K'` this has a probability of at most `C (2^j s)² e^{-c 2^j s}`.

(3) *(G1): chains.* Take the clusters of all closed plaquettes `ω` in `K'`, wired at `o`, in place of those of `ω_Q`: they are larger, since two clusters of `ω_Q` may be joined through `K`. If (G1) fails, there is a chain of blocks `b_0, b_1, …, b_r` with `b_0` at `∂K`, `b_r` at `∂K'`, such that consecutive blocks are joined in turn by a cluster of `ω`, or by a cluster of links whose hull meets both. (If the hull of a cluster outside of `K` contains a plaquette of `K`, it meets a block at `∂K`, since it is convex.) All clusters of links in the chain, except possibly the first and the last one, are cyclic, so they contain a link in space. In a shortest chain the clusters are distinct.

For `Ê`: the probability that there is a cluster with a link in space whose hull meets the blocks `b` and `b'` is at most `ε e^{-κ d(b, b')}`, `ε = C(λ(1 + 1/J))^{1/2}`: sum over a block `b''` of the cluster, whose diameter is at least `max(d(b'', b), d(b'', b')) - 1`, and use Lemma 9 (i) with the inequality of Cauchy and Schwarz. Without the condition on the link in space the factor `ε` is replaced by `C`. For `φ̂`: the probability that two blocks are joined is at most `C e^{-κ₁ d}`, and `C e^{-κ₁ d(b, ∂K')}` for the cluster of `o`, by Lemma 9 (ii). For several *distinct* clusters the probabilities multiply: reveal first the cluster of `o`, then all clusters that meet `b_0`, then all that meet the next block of the chain, and so on. Given the clusters that are found, the rest of `Ê` is independent, and the rest of `φ̂` is the random cluster model on fewer bonds, with free boundary since the cluster of `o` is known, which is dominated by the free model on `K'`. So the factors multiply also for clusters that start in a block and not in a vertex.

Let `c = ½ min(κ, κ₁)`. The kernels satisfy `Σ_{b'} e^{-2c d(b, b')} e^{c d(b, b')} ≤ C`. So the sum over all sequences from a given `b_0` with total length at least `2^j s` is at most `C e^{-c 2^j s} Σ_r (C ε)^{max(0, (r-3)/2)}`, and converges for small `ε = ε(λ₀)`, that is, for a provisional `λ₀` that does not depend on `s`. The sum over `b_0` gives the factor `C (2^j s)²`. ∎

*In Lean:* the domination is `LGT.SpinClusters.sum_mul_le_independent` and `sum_closed_mul_le`; two distinct clusters of `φ̂` are `LGT.Ising.prob_two_distinct_le`, chains of them follow from `LGT.Ising.sum_unforced_le`.

#### The iteration

**Lemma 16.** Let `c_i = t_i(1 - t_i)` as in Lemma 13, and `c_i = 1` for the links in `∂Λ`, so that `q(i) ≤ c_i` for all `i`. Let `φ°(s)` be the largest of the oscillations of Lemma 13 for all kinds of `i₀`, plaquettes and links in all directions. (i) For `d(i₀) ≥ D`

`q(i₀) ≤ c_{i₀} φ°(s) [Σ_{j < n} (Π_{i < j} ε_i) Σ_{i ∈ Q_j} q(i) + Π_{j < n} ε_j]`.

(ii) If `φ°(s) Σ_j (Π_{i<j} ε_i) W_j e^{θ r_j} ≤ ½`, where `W_j ≥ Σ_{i ∈ Q_j} c_i` and `r_j` is the largest distance of `Q_j` from `i₀`, and if `Π_{j<n} ε_j ≤ C e^{-θ d(i₀)}`, then `q(i) ≤ C' c_i e^{-θ d(i)}` for all `i` that are not links in `∂Λ`.

*In Lean:* `LGT.SpinClusters.mean_sub_mean_le_of_shells`, `openProb_sub_le_exp` (`Net/ShellIteration.lean`), with Lemmas 13, 14 and 15 as hypotheses.

*Why (i) holds.* `X(O) = P(i₀ open | O outside of K_0)` is increasing in `O`, with an oscillation of at most `c_{i₀} φ°(s)`. Take the configurations `O ⊆ O'` of `P`, `P'` in a monotone coupling that is revealed from outside inwards. If the two agree on a shell `Q_j` that is good, then by Lemma 14 the conditional laws of everything in `K_j`, given the outside of `K_j`, coincide, and from there on the two can be taken equal. (`X(O) = X(O')` itself need not hold for given `O ⊆ O'` that agree on `Q_j`, since `X` also depends on the elements of `K_j ∖ K_0`.) So if the two differ outside of `K_0` at the end, then for some `j ≤ n` all shells inside of `Q_j` are bad, and `j = n` or `O` and `O'` differ on `Q_j`. The probability that `i ∈ Q_j` differs is `q(i)`, and given everything outside of `K_j`, in particular that `i` differs, the shells inside of it are all bad with a probability of at most `Π_{i<j} ε_i`, by Lemma 15 for one after the other. The proof in Lean needs no coupling of the laws: it bounds the difference of the means of a function `F` for two laws with other values outside by the mean of an increment, one shell at a time (`mean_sub_mean_le_of_increment`), where Lemma 14 is used in the form "the mean of `F`, given the outside of `K_j`, depends on the elements of a good `Q_j` only". *Why (ii) holds:* the inequality is linear in `q`; for `d(i) < D` one uses `q(i) ≤ c_i`. ∎

*The sum in (ii).* `W_j ≤ C(2^j s)³` by Lemma 13 and `r_j ≤ C₂ 2^j s`. Let `s` be so large that `C₀ (2^i s)² ≤ e^{c₀ 2^i s/2}` for all `i ≥ 0`. Then `Π_{i<j} ε_i ≤ e^{-(c₀/2)(2^j - 1)s}`. With `θ ≤ c₀/(8C₂)` the sum is at most `C s³ e^{C₂θs}`, where `C` does not depend on `s`. Also `Π_{j<n} ε_j ≤ e^{-(c₀/2)(2^n - 1)s} ≤ C(s) e^{-θ d(i₀)}` for `θ` small, since `d(i₀) ≤ C 2^n s`.

#### One scale

**Lemma 17.** `φ°(s) ≤ C [λ s³ + s³ e^{-c J s} + e^{-κ₁ s}]`.

*Proof.* Let `B = K_0` with side about `2s`, and `i = i₀` in the middle, without a coupling. The mean of `z_{S_i}` is a quotient of two sums over sets `f` of elements with the weight `Π_{e ∈ f} t_e`: those with the boundary `S_i`, and those without boundary (`f` has the boundary `Σ_{e ∈ f} S_e` modulo two).

*Long chains cost their couplings.* The sets `f` with any given boundary that contain a set `L` have at most the weight `Π_{e ∈ L} t_e` of all sets without boundary: take `L` out of `f`, and use that the sets without boundary have the largest weight, `|⟨z_A⟩| ≤ 1`.

*Links with fixed links on `∂B`.* Let `i` be a plaquette and `f` a set with the boundary `S_i`. The links in `f` form a cycle. If one of them is not in `∂B`, then `f` contains a link in space that is not in `∂B`, or half of a line in time, from `∂B` to the height of `i₀`: a line in time that is not in `∂B` can only end at `∂B` or at a link in space. So all couplings of links not in `∂B` can be taken away, and the mean decreases by at most `Σ t_e` over the links in space, which is `O(λ s³)`, and `Σ (e^{-2ΔJ})^{s/Δ}` over the halves of lines, which is `O(s² e^{-2Js})`. *If `i` is a link* in the middle, add it to the cycle: the same argument shows that every `f` with the boundary `{i}` contains such a link or half line, and the mean itself is at most this error. For free links the mean decreases if the couplings of the links are taken away (Griffiths).

*The dual model.* Let `i` be a plaquette. What remains are the plaquettes alone for `f`, and the plaquettes with the links of `∂B` fixed for `w`. By the duality of Kramers and Wannier the mean of `z_{S_i}` is `(1 - M)/(1 + M)`, `M` the correlation of the spins of the two cubes `x`, `y` at `i` in the dual Ising model without the bond `i` (that `i` has no coupling means that the bond `i` is contracted in the dual random clusters, not deleted; this is the reason for the quotient): for `f` on the graph of the cubes of `B` and the exterior `o`, for `w` on the same graph without the bonds at `o`. So the difference is at most `2(M^f - M^w)`. If `x ↔ y` in the random clusters of the first model and `x` is not joined to `o`, explore the cluster of `o`: the rest is the second model on a subset, which has a smaller probability of `x ↔ y`. So `M^f - M^w ≤ φ̂(x ↔ o) ≤ C e^{-κ₁ s}` by the finite criterion. ∎

*In Lean:* `LGT.Z2.oscillation_le` (`Examples/Z2Square/OneScale.lean`), with the bound `3(2r+1)³ λ + (1 + e^{2J})(2r+1)² e^{-2Jr} + 8 e^{-cr}` for the radius `r` in space and in time, for every `m` with the finite criterion, all `r ≥ 1`, all `λ ≥ 0`; in the form of the hypothesis of the last step `LGT.Z2.hasSmallOscillation` (`Examples/Z2Square/ShellInputs.lean`). The parts are `Net/LinkRemoval.lean` (long chains), `Net/InnerLinks.lean` (half lines), `Net/MeanDuality.lean` (the dual correlation), `Net/OneScale.lean` and `Examples/BoxDualDecay.lean` (the decay from the exterior).

**Theorem (the estimate in one box).** Under the assumptions of 4.4 there are `λ₀, C, c > 0` with `⟨z_e⟩^w - ⟨z_e⟩^f ≤ C e^{-cR}` for the links `e` in space in the middle of `Λ`, with the side `2R`, for `0 ≤ λ ≤ λ₀` and infinitely many `m`.

*Proof.* Choose `θ ≤ min(κ₁, cJ)/(4C₂)` in addition to the condition above, then `s` such that `C s³ e^{C₂θs} · C[s³ e^{-cJs} + e^{-κ₁s}] ≤ ¼`, then `λ₀` such that `C s³ e^{C₂θs} · C λ₀ s³ ≤ ¼`. By Lemma 16 `q(e) ≤ C' c_e e^{-θ d(e)}`. For `λ > 0` divide by `t_e/(1 + t_e)`: `⟨z_e⟩^w - ⟨z_e⟩^f = q(e)(1 + t_e)/t_e ≤ 2C' e^{-θ d(e)}`. For `λ = 0` take the limit `λ → 0` at fixed `m` and `Λ`, since `C'` does not depend on `λ` and the means are continuous in the couplings. ∎

#### List for Lean

| Lemma | Depends on | In Lean |
|---|---|---|
| 13 oscillation | 2, 3 | **yes**, `openProb_sub_le` |
| 14 good shells decouple | 8 | **yes**: `LGT.CubicCells.mean_congr_of_isGood`, `openProb_congr_of_isGood`, with the combined cluster `Reached` and `IsGood`; "not good" is increasing: `IsGood.mono` (`Net/GoodShell.lean`) |
| 15 bad shells are rare | B1, B2, 9 | **yes**: `LGT.Z2.exists_hasRareBadShells` (`Examples/Z2Square/RareShells.lean`), from `LGT.CubicCells.exists_notGood_le` (`Net/BadShellBound.lean`), `mean_notGood_le` (`Net/BadShellLaw.lean`), `isBadShell_of_notMem_goodShells` (`Net/ShellChains.lean`), `LGT.Clusters.sum_isBad_le` (`Net/BadShell.lean`), and `hasDualDecay` |
| 16 iteration | 13, 14, 15 as hypotheses | **yes**, `openProb_sub_le_exp`; for the cells of a box, with the good shells of Lemma 14 and the order of the constants: `LGT.CubicCells.openProb_sub_le_exp_depth` (`Net/ShellScales.lean`), with 13 and 15 as hypotheses |
| 9 (ii) decay of the dual model, for two cubes and for a cube and the outside of a sub-box | the finite criterion | **yes**: `LGT.Z2.cubes_mean_le`, `LGT.Z2.exterior_mean_le` (`Examples/Z2Square/DualDecay.lean`), `LGT.Z2.hasDualDecay` (`Examples/Z2Square/ShellInputs.lean`) |
| 17 one scale | the finite criterion | **yes**, `LGT.Z2.oscillation_le` (`Examples/Z2Square/OneScale.lean`) |
| estimate in one box | 13 to 17 | **yes**: `LGT.Z2.exists_hasBoxDecay_of_criterion` (`Examples/Z2Square/TwoFieldOrder.lean`, assembling `LGT.Z2.exists_hasBoxDecay` and `LGT.Z2.exists_twoFieldOrder_of_shells` from `Examples/Z2Square/BoxDecay.lean`) |
| the theorem of 4.4 | all of the above | **yes**: `LGT.Z2.exists_uniformTwoFieldOrder` (`Examples/Z2Square/TwoFieldOrder.lean`) and on rectangles around both axes `LGT.Z2.exists_twoFieldOrder_rectangle`, `LGT.Z2.exists_twoFieldPhases` (`Examples/Z2Square/TwoFieldPhases.lean`) |

### 4.6 Local operators between the four states

**Status.** **Proved in Lean**: `LGT.Z2.exists_stableLocalOrder` (`Examples/Z2Square/StableLocalOrder.lean`), without a hypothesis besides `κ < l b/2`, `J > 0`.

**Statement.** Let `κ < l b/2`, `J > 0`. There is `h₀ > 0` such that for all `|h| ≤ h₀` and all large `L` there are four orthonormal eigenvectors `ψ_i` with energies within `C e^{-cL}` and a gap `g > 0` above them, and for every operator `O` on the links of a square of side `r` there is a number `z` with `|⟨ψ_i, O ψ_j⟩ - z δ_{ij}| ≤ ‖O‖ C_r e^{-c_r L}`. The constants do not depend on `h`, `L`, `O` and the place of the square, and the `ψ_i` do not depend on `r` and `O`. Here the operators on the links of a square are the algebra that is generated by `Z_e` and `X_e` (`LGT.Z2.squareAlgebra`); each of them is a combination of at most `4^{2r²}` products `Π_{e ∈ G} Z_e Π_{e ∈ F} X_e` with coefficients of at most `‖O‖` (`LGT.Z2.exists_eq_squareOperator`). So it is enough to consider these products. *Limits:* `C_r`, `c_r` depend on `r`, so this is not a statement for regions with a size proportional to `L`.

*Proof.* (1) *Two times.* Let `E = e^{-LH}`. The sum of `e^{-L(E_i + E_j)} |⟨ψ_i, O ψ_j⟩ - z δ_{ij}|²` over all levels is `Tr(O E Oᵀ E) - 2z Tr(O E²) + z² Tr E²`. With `z = Tr(O E²)/Tr E²` it is `Tr E²` times the variance of `O` at two times. The four low levels have weights of order one, so a small variance is enough; the dimension does not occur (`Matrix.IsHermitian.sq_element_le`, `Net/LevelBlocks.lean`).

(2) *Operators as functions of cells.* In the classical model with the time step `Δ`, `Z_e` is the spin of a link. `X_e` between two time slices reverses the sign of the coupling `t` of the plaquette above `e`, which is the factor `(1 - ts)/(1 + ts)`, `s` the product of its spins. Given the spins, a cell with the coupling `t` is open with the probability `2t/(1 + t)` if `s = 1`, and closed if `s = -1`, independently of the others. So `s` is the conditional mean of the function that is `1/t` if the cell is open and `-1` if not, and `(1 - ts)/(1 + ts)` that of the function that is `(1 + t)/(1 - t)` if it is closed and `-1` if not (`LGT.SpinClusters.mean_insertion`, `Net/ClusterInsertion.lean`). These values are of the order `1/Δ`, but the mean absolute value of a product of `k` such functions is at most `3^k`, for all conditional laws given other cells (`mean_abs_insertion_le`): a cell is open with the probability at most `2t`, and closed with the probability at most `1 - t`, given the others. For `Δ → 0` the means converge to the traces in (1) (`LGT.Z2.tendsto_trace_word`, `LGT.Z2.variance_le`, `Examples/Z2Square/InsertedTrace.lean`).

(3) *Covariance.* Let `φ`, `φ'` be the functions for `O` at the time `0` and for `Oᵀ` at the time `L`. Then `E[φφ'] = E[φ' E[φ | cells outside a box around the square]]`, and by the shells of 4.5 the inner mean depends on the outside only up to `3^k C e^{-cL}`. Smallness of the oscillation at one scale is not needed again, only Lemmas 14 to 16. *In Lean:* `LGT.Z2.exists_cell_covariance_le` (`Examples/Z2Square/CellCorrelation.lean`), `LGT.Z2.exists_hasCellCovariance`.

(4) *All fields.* The variance is continuous in `h` for fixed `L`, which gives `h = 0`, and the product of all `X_e` changes the sign of `h`. ∎

## 5. The other parts of the diagram in two fields

`H(κ, b, J, h) = κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v - h Σ_e Z_e` on all states of the links of the `L × L` torus, as in section 4. All statements of this section are **proved in Lean**.

**Strong fields.** If `√(κ² + h²) > 96 e (|b| + |J|)`, there is one ground state on every torus, and all other energies are higher by at least `√(κ² + h²)` (`LGT.Z2.hasUniqueGap_of_lt`, `Examples/Z2Square/TrivialPhase.lean`). *Proof.* The rotation of every link that maps `-κ X - h Z` to `√(κ² + h²) diag(-1, 1)` keeps the products `W_p` and `A_v` products over four links, so the system is weakly coupled. ∎ The arcs of large radius join the confinement region (`κ` large) to the Higgs region (`h` large). Four almost degenerate levels are excluded there (`LGT.Z2.HasUniqueGap.not_hasTwoFieldOrder`).

**Duality.** Hadamard matrices at all links and the map to the dual lattice give a unitary operator `D` with `H(h, J, b, κ) D = D (H(κ, b, J, h) + (h - κ)|E|)` (`LGT.Z2.twoFieldHamiltonian_dualEquiv`, `Examples/Z2Square/TwoFieldDuality.lean`). The symmetry of the diagram is known (arXiv:0804.3175, lines 262–269, for the classical model). So a theorem near the axis `h = 0` gives one near the axis `κ = 0`, and there is topological order on `κ = 0`, `0 ≤ h < l J/2`, `b > 0`.

**A rectangle around each axis** (`LGT.Z2.exists_twoFieldOrder_rectangle`, `Examples/Z2Square/TwoFieldPhases.lean`). For `b, J > 0` and every `κ₀ < l b/2` there is `h₀ > 0` with topological order for all `|κ| ≤ κ₀`, `|h| ≤ h₀`. *Proof.* This is the theorem of 4.4 with `λ₀` independent of `κ ≤ κ₀`. The finite criterion at `κ₀` holds for all smaller `κ` with the same box and the same time steps, since the correlations of the dual spins grow with `κ`. The constants of Lemmas 9, 15 and 17 depend on `κ` only through this box, and those of Lemma 16 only through an upper bound of `κ`. The product of all `X_e` changes the sign of `h`, and by the duality the sign of `κ` can be changed too. ∎ By the duality the same holds around the axis `κ = 0`, with `l J/2`.

**Together** (`LGT.Z2.exists_twoFieldPhases`): for `b, J > 0` the interior of the set of the points `(κ, h)` with topological order contains the segments `h = 0`, `|κ| < l b/2` and `κ = 0`, `|h| < l J/2`; the set is disjoint from the strong fields, it is symmetric under both reflections, and every connected set of parameters that joins the two meets its boundary.

**The gauge theory with dynamical charges.** On a finite graph let `σ_v` be a qubit at every vertex and `H_H = κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v σ^x_v - h Σ_e σ^z Z_e σ^z`, with the Gauss law `σ^x_v A_v = 1`: a Kogut–Susskind Hamiltonian with Higgs matter (`LGT.Z2.higgsCouplings`, `Examples/Z2Square/HiggsModel.lean`). The unitary gauge `(U φ)(m, g) = φ(m · g)` maps all states of the links onto the gauge-invariant states, preserves the norm up to a constant, and carries `H(κ, b, J, h)` to `H_H` (`LGT.Z2.range_unitaryGauge`, `LGT.Z2.sum_norm_sq_unitaryGauge`, `LGT.Z2.hamiltonian_unitaryGauge`, for every finite graph). So on the torus (`LGT.Z2.exists_higgsPhases`, `Examples/Z2Square/HiggsPhases.lean`): the deconfined phase of the pure gauge theory survives dynamical charges, `|h| ≤ h₀`, for all `|κ| ≤ κ₀ < l b/2`; and the confinement region (`κ` large) and the Higgs region (`h` large) are joined by arcs with one gauge-invariant ground state and a uniform gap. This is a finite-volume Hamiltonian form of the diagram of Fradkin and Shenker (Phys. Rev. D 19, 3682, abstract).

**The uniform gap breaks on every path** (`Examples/Z2Square/GapClosing.lean`). Let `S` be a connected set of parameters with a point of topological order and a point `q` in the strong fields. For every `0 < δ ≤ |q|` and all large `L` there is a point of `S` at which the two lowest energies, with multiplicity, have exactly the distance `δ` (`LGT.Z2.exists_firstGap_eq`; for the gauge theory `LGT.Z2.exists_higgs_firstGap_eq`). If `S` is compact, there is a point `r ∈ S` such that for no constants `C, c > 0, g > 0, L₀` all points of a neighbourhood of `r` in `S` have, for every `L ≥ L₀`, either the four levels or one ground state with these constants (`LGT.Z2.exists_not_uniform`). *Proof.* The two lowest energies are continuous in `(κ, h)` for fixed `L`; their distance is at most `2C e^{-cL}` at one end and at least `|q|` at the other. For the second statement use a finite cover of `S` and a small `δ`. ∎

**Not proved:** that the gap closes at a point of `S` in the limit `L → ∞`, or that an energy is singular there (the point with the distance `δ` may depend on `L`); a value of `h₀`; anything about the points between the neighbourhood of the axes and the strong fields, where Monte Carlo data for the classical model show a first-order transition on a part of the self-dual line (arXiv:0804.3175, Fig. 1); local operators that distinguish the phases for `h ≠ 0`.
