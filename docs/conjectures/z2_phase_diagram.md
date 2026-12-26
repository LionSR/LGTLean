# The two phases of the ℤ₂ gauge theory in two space dimensions

Status: sections 1 and 2 are **proved in Lean** (`LGT.Z2.exists_sharp_phases`, `LGT.Z2.exists_topologicalOrder_iff`, `LGT.Z2.exists_localIndistinguishability`). Section 3 (a gap of the confined phase) is a paper check of a literature proof, without a proof here. Section 4 (a second field) is **open**: an argument for `J ≥ J₀` is recorded there, and it is wrong at step 6. A second argument, for every `J > 0`, is in 4.4; it is not yet checked independently.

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

**Claim (open).** Let `a < l|β|`. There are `J₀(a, b)` and, for `J ≥ J₀`, `λ₀(a, b, J) > 0` such that for `|λ| ≤ λ₀` there are `C, c, g > 0` with: for all large `L` exactly four eigenvalues of `H_λ` lie below `E_0(λ) + g`, counted with multiplicity, and these four differ by at most `C e^{-cL}`.

The sign of `λ` plays no role: conjugation with the product of all `X_e` changes it and leaves the other terms. So let `λ ≥ 0`; then all weights below are positive, and this is used.

**Status: open.** The argument in 4.2 does not prove the claim: step 6 (a) is wrong, and steps 6 (b), 6 (c), 7 (a) and (7.1) rest on it. Steps 2 to 5 and step 8 were checked independently and are correct up to details; step 8 is conditional on (7.1). No counterexample to the claim is known.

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

### 4.3 What is used, and what is open

* *From the literature:* the inequality of Ding, Song and Sun, now in Lean for every finite graph: `LGT.Ising.influence_le`, `LGT.Ising.covariance_le` (`Net/InfluenceInequality.lean`). *From the library:* the finite criterion for every `a < l|β|`, the decay for all domains and all fields uniformly in the time step, `LGT.Ising.exists_mixing` (`Examples/IsingMixing.lean`), and the pure model in step 7 (b).
* *Not in Lean:* steps 3 to 8. The library has the decay for infinitely many time steps, not for all small ones; for the limit of small time steps this is enough.
* *What fails:* step 6 (a) and what depends on it, see 4.1.
* *Why `J ≥ J₀`:* a charge at rest costs `e^{-2Jℓ}` in a block, without a factor `λ`, and this has to beat `C(ℓ)`, where `ℓ` is at least the correlation length of the dual spins. For small `J` the line of a charge at rest has to be treated as a particle. The argument then needs mixing for the spins next to a line, where the signs are frustrated and the inequality is not known. **Open.** `J₀` tends to infinity in this argument as `a → l|β|`, since `C(ℓ)` grows like `e^{Caℓ³}`.

Two searches found no theorem of this kind for all `a < l|β|`, which is no evidence that there is none. The theorems they found start from a frustration-free Hamiltonian with commuting or general terms (arXiv:1001.0344; arXiv:1109.1588, abstract only). That the two regions beyond the topological phase are connected (Fradkin and Shenker) is a separate statement about large fields and is not used.

### 4.4 A second argument, without tubes, for every `J > 0`

**Status.** Paper argument, not in Lean, and so far checked only by its author. The claim of 4.1 stays open until it has been checked independently. It would give the claim with `J₀ = 0`: for every `a < l|β|`, `b > 0` and `J > 0` there is a `λ₀(a, b, J) > 0`. The two linear-algebra facts (F1) and (F2) were tested on random configurations in a box of `3 × 2 × 2` cells (3000 samples for (F1), 18808 for (F2), no failure).

*The idea.* `log Tr e^{-uH_λ}` is recovered from its derivative in `λ`, the mean of `Z_e`. By Griffiths this mean lies between the means in a box with free and with fixed links. So no sum over charges on the torus, no signs `σ` and no fixed spins in tubes are needed; what is needed is that the two means in the box are exponentially close.

**1. The classical model.** With the time step `Δ = 1/(m + 1)` the trace is, up to a factor, the partition function of links `z = ±1` in space and `τ = ±1` in time, with nonnegative couplings: plaquettes in space with `bΔ`; plaquettes in time with `K_t`, `e^{-2K_t} = tanh(aΔ)`; a field `λΔ` on links in space; a field `h_t` on links in time, `e^{-2h_t} = tanh(JΔ)`. The last one is `e^{JΔA_v} ∝ 1 + tanh(JΔ) A_v`. The inequalities of Griffiths hold. All constants below are uniform in `m`, `L`, `u` and in `λ ∈ [0, λ₀]`. Unit blocks are cubes of side 1 in space and time.

**2. The sandwich.** Let `Λ` be a box of side `R < M/2`, `M = min(L, u)`, around the link `e` in space. Let `⟨z_e⟩^f` be the mean if all couplings outside `Λ` are zero, and `⟨z_e⟩^w` the mean if all links outside `Λ` are fixed to `1`. By the second inequality of Griffiths `⟨z_e⟩^f ≤ ⟨z_e⟩_{L,u} ≤ ⟨z_e⟩^w`. Both bounds depend on `R` and `λ` only.

**Proposition.** Let `a < l|β|`, `J > 0`. For `λ₀` small there are `C, c > 0` with `0 ≤ ⟨z_e⟩^w - ⟨z_e⟩^f ≤ C e^{-cR}` for `0 ≤ λ ≤ λ₀`.

**3. Random clusters.** Write each factor as `e^{K z_p} ∝ (1 - p) + p 1{z_p = 1}`, `p = 1 - e^{-2K}`. This gives a set `P` of open plaquettes and a set `E` of open links with the weight `Π p Π (1 - p) · 2^{-rk(P, E)}`, where `rk` is the rank over `ℤ₂` of the boundaries `∂p`, `p ∈ P`, together with the links in `E`. The rank is submodular, so the weight satisfies the lattice condition of FKG. A link or plaquette is open, given all others, with the probability `p` if it is in the span of the others and `p/(2 - p)` if not. Let `ω` be the set of dual bonds of the closed plaquettes, a graph on the cubes; the exterior of the box is one more vertex in the free case. Then:

* (B1) Given everything else, a link is open with a probability of at most `p`. So `E` is dominated by the set `Ê` of independent links: a line in time is cut at the rate about `J`, and links in space open at the rate `2λ`. For `16λ < J` the clusters of `Ê` have exponential tails in the diameter.
* (B2) Given any `E`, `ω` is dominated by its law `φ̂` for `E = ∅` with the exterior wired. This is the random cluster model of the dual Ising model without charges, `P(x ↔ y) = ⟨s_x s_y⟩` and `P(x ↔ ∂Λ)` the mean with fixed spins `+1`. Both decay exponentially for `a < l|β|`. By FKG and a lower bound for the probability that a unit block is connected inside, the same holds for connections between unit blocks, uniformly in the time step.
* (F1) `rk(P, E) = |P| + |E| - (k(ω) - 1) - dim{Γ ∈ Z(E) : ⟨Γ, c⟩ = 0 for all c ∈ Z(ω)}`. Here `Z` is the space of cycles mod 2, `k` the number of clusters, and `⟨Γ, c⟩` the linking number mod 2: the number of common elements of `c` and a surface `S` with `∂S = Γ`. *Proof:* `Γ ∈ Z(E)` is a boundary of open plaquettes if and only if `S`, as a function on `ω`, is a difference of a function of the cubes, that is, vanishes on `Z(ω)`; and the relations among the `∂p`, `p ∈ P`, are the functions of the cubes that are constant on clusters, mod constants.
* (F2) Let `E = E₁ ∪ E₂` and `ω = ω₁ ∪ ω₂`, such that `E₁, E₂` have no common vertex, `ω₁, ω₂` have no common cube, and `Z(E₁)` is unlinked with `Z(ω₂)` and `Z(E₂)` with `Z(ω₁)`. Then the weight is the product of a function of `(E₁, ω₁)` and one of `(E₂, ω₂)`. *Proof:* the spaces of cycles are direct sums, and the pairing is block diagonal.

So the two sets see each other only through linking. The *hull* of a set of links is the smallest box that contains it. A cycle in a set `C` of links bounds a surface in `hull(C)`, so it is unlinked with every `c` that uses no plaquette in `hull(C)`. A cluster of `E` is called *cyclic* if it contains a cycle. A segment in time is not cyclic, and a cyclic cluster has at least two links in space.

**4. The exploration.** Set the field on `e` to zero; it is restored at the end. For the links the element `e` counts as open. Consider independent copies of the two laws `f` and `w`, coupled as follows. Build a set `K` of revealed elements.

* (a) Start with the cluster of the exterior in `ω`, by (b), and with all clusters of `E` that touch the boundary of `Λ`, by (c), and the bonds of `ω` in their hulls. If one of these clusters of links has a diameter `≥ R/4`, stop; the probability is at most `C R³ e^{-c_1R/4}` by (B1).
* (b) *Steps in `ω`.* When a dual bond is revealed, it is revealed in both laws, together with a third process with the law `φ̂` that contains both. This is possible one bond after the other by (B2). Whenever a bond is revealed, the whole cluster of its ends in the third process is revealed.
* (c) *Steps in `E` along clusters.* The same with independent links that contain both, by (B1).
* (d) *Questions.* Let `A` be the set of the plaquettes of the open bonds that are revealed in the third process of (b). It is the same set for both laws and contains the open bonds of both, whose revealed parts are called `ω_K`. Whenever `A` has grown, ask first in `f` and then in `w`: is there a cyclic cluster of unrevealed links with a hull that contains a plaquette of `A`? If so, reveal it, continue with (c) from all its vertices for both laws, and then reveal in (b) all bonds of `ω` in the hull of the cluster obtained. If not, this is recorded. An earlier answer "no" is, on the links that are still unrevealed, implied by the last one, since `A` only grows and revealed clusters are complete. So at the end only the last answer counts.

Let `K` be the final set and `D` the set of the elements that are not revealed. Between two steps the law of the rest is conditioned on the answers "no" in (d). These are decreasing events for `E`, so (B1) still holds for the rest: given all other elements, the condition can only close a link. (B2) still holds as well, since it holds for each `E`.

*At the end the laws of the rest agree.* No open element of `K` touches one of `D`. The cyclic clusters in `K` have hulls that are revealed in `ω`, so their cycles are unlinked with those of `ω` in `D`. By the answers "no" the cycles of `E` in `D` are unlinked with those of `ω` in `K`. In the law `w` there are also cycles through the exterior. The clusters attached to the boundary have a diameter less than `R/4`, so no hull meets two opposite faces, and the parts in `Λ` of the cycle can be closed in the hulls along the boundary of `Λ`. What remains lies on the boundary and outside, where all bonds of `ω` are revealed. By (F2) the conditional law of `(E, ω)` in `D` is proportional to its own weight, restricted to the event that the last answer is "no". This event refers to `A` and to the links in `D` only, so it is the same for both laws. Hence this is the same law for `f` and for `w`, and the two are taken equal.

*The mean of `z_e`.* It is the probability that `e` is in the span of `(P, E)`: there is a cycle through `e` in `E ∪ {e}` that is unlinked with `Z(ω)`. If the cluster of `e` is not revealed, this depends on `D` only. So `⟨z_e⟩^w - ⟨z_e⟩^f ≤ P(K contains the cluster of e) + C R³ e^{-c_1R/4}`.

**5. The size of `K`.** Fix a unit block `x₀` near `e` and give each unit block `b` in `K` the weight `e^{-θ d(b, x₀)}`, with `θ` small compared with the rates in (B1), (B2).

* A step (b) from a set of blocks multiplies the expected weight by at most `C_1`: the clusters are dominated by those of `φ̂` in the domain that is left, with free boundary, and these have exponential tails.
* A question (d) for a new block of `A` finds a cluster of diameter `≥ d` that does not contain `e` with a probability of at most `ε e^{-c_1 d}`, summed over the clusters found, by comparison with independent links; `ε → 0` for `λ → 0`, since at least two links in space are needed. With (c) and the hull the expected weight is multiplied by at most `ε C_2`. The earlier blocks need no new question.
* So the weight after `n` rounds is at most `(C_1 C_2 ε)^n` times the first one. The first one is at most `C R³ e^{-θR/2}` by the decay from the boundary in (B1) and (B2).

For `C_1 C_2 ε ≤ ½` the expected weight of `K` is at most `C R³ e^{-θR/2}`. The cluster of `e` is found by the question for a block `b` or by a step (c) from `b`. Given what is revealed at that time, (B1) holds for the rest, so this has a probability of at most `C e^{-c_1 d(b, x₀)}`. Hence the cluster of `e` is found with a probability of at most `Σ_b E[1{b ∈ K before e is found}] C e^{-c_1 d(b, x₀)}`, which is at most `C` times the expected weight of `K` if `θ ≤ c_1`.

*The field on `e`.* With `t = tanh(λΔ)` the mean with the field is `(x + t)/(1 + t x)`, where `x` is the mean without it. The derivative in `x` is at most `1`, and the function increases in `x`. This proves the proposition. ∎

**6. The trace.** By 2 and the proposition there is a function `z(λ)`, independent of `L` and `u`, with `|⟨Z_e⟩_{L,u,λ} - z(λ)| ≤ C e^{-cM}`. Since `∂_λ log Tr e^{-uH_λ} = u Σ_e ⟨Z_e⟩_{L,u,λ}`,

`Tr e^{-uH_λ} = Tr e^{-uH_0} · exp(2L² u ∫_0^λ z + δ')`, `|δ'| ≤ C λ L² u e^{-cM}`.

At `λ = 0` the charges do not move. A set `Q` of charges contributes at most `e^{-2J|Q|u}` times the trace without charges, since the ratio of the traces is the mean of a product of links, which is at most `1`. So all charges together contribute at most the fraction `(1 + e^{-2Ju})^{L²} - 1`. The trace without charges is `4 e^{-uE_0}(1 + δ)`, `|δ| ≤ C L²(1 + u) e^{-cM}`, by the results for the pure theory. With `E = E_0 - 2L² ∫_0^λ z` this is (7.1) for `K log L ≤ u ≤ L`, and step 8 of 4.2 gives the four levels and the gap. ∎

**In Lean: steps 6 and 8, as a reduction.** `LGT.Z2.exists_twoFieldOrder_of_timeStability` (`Examples/Z2Square/SecondField.lean`): for `a < l|β|`, `J > 0`, `λ ≥ 0`, if

`|⟨Z_e⟩_{L,kL,s} - ⟨Z_e⟩_{L,L,s}| ≤ C e^{-cL}` for `k = 1, 2, 3`, all links `e` and `0 ≤ s ≤ λ` (`LGT.Z2.HasTimeStability`),

then `H_λ` has on the space of all states four independent eigenvectors with energies within `C e^{-cL}`, and all eigenvectors outside their span are higher by at least `g > 0`, uniformly in `L`. **The hypothesis is not proved in Lean.** It follows on paper from the proposition and step 2. The proof in Lean is shorter than step 8 of 4.2: with `y_i = e^{-L(x_i - E)}` the sums of `y_i`, `y_i²`, `y_i³` are within `δ` of `4`, so `Σ_i y_i (1 - y_i)² ≤ 4δ`, and every `y_i` is close to `0` or to `1` (`LGT.TraceSpectrum.exists_card_eq_of_powerSums`). Only the times `L`, `2L`, `3L` are used, and no function `z(λ)`. The trace at `λ = 0` with all charges is bounded by `LGT.Z2.trace_chargedMatrix_le`. Steps 1 to 5 are not in Lean.

**What is used.** The finite criterion (`a < l|β|`), the inequalities of Griffiths, FKG for random clusters, (F1) and (F2). Not used: the influence inequality, mixing for twisted signs, and a large `J`.

**Where to look for an error.**

* Step 4: the conditional law after the answers "no", in particular that (B1) and (B2) hold for the rest in both laws at the same time, and that the order of the revealed elements depends only on what is revealed.
* Step 4: cycles through the exterior in the law `w`.
* Step 5: the sum over the clusters found by the questions in both laws, and the uniformity in the time step in (B2).
* `λ₀` depends on `J`, with `λ₀ → 0` for `J → 0`, and on the decay rate in (B2), with `λ₀ → 0` for `a → l|β|`.
