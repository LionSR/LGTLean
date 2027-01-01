# The toric code in two fields and the ℤ₂ gauge theory with dynamical charges

**Status.** Every theorem, lemma and proposition with a number or a letter below is **proved in Lean**, without `sorry` and with the standard axioms only. The names are in the table of section 12, and for section 9 in the text. **No human expert has read the proofs.** This note is an exposition for such a reader, in the order of the proof. A sketch here is a guide to the Lean proof and not a replacement for it.

## 1. The theorems

On the links `e` of the torus `(ℤ/L)²` are qubits. `W_p` is the product of the four `Z_e` of a plaquette, `A_v` the product of the four `X_e` at a vertex. On **all** states, a space of the dimension `2^{2L²}`, let

`H(κ, h) = κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v - h Σ_e Z_e`, `b, J > 0`. (1.1)

**The case `h = 0`.** Then the `A_v` are conserved, and on the states with `A_v = 1` for all `v` this is the pure ℤ₂ gauge theory with the electric coupling `κ` and the magnetic coupling `b`. This gauge theory has *topological order* if there are `C`, `c > 0`, `g > 0`, `L₀` such that for all `L ≥ L₀` it has four linearly independent eigenvectors, one in each sector of the two 't Hooft loops, with energies in `[E₀, E₀ + C L e^{-cL}]`, `E₀` the lowest energy, and every eigenvector with an energy below `E₀ + g` is in their span. There is a number `l ∈ (0, ∞)` such that the gauge theory has topological order if and only if `κ < l b/2`. This is an earlier theorem of the library; what is used of it here is in 2.3. (In Lean the couplings are `a = κ` and `β = -b/2 < 0`, so `κ < l b/2` reads `a < l |β|`.)

**Order.** `H(κ, h)` *has order* if there are `C`, `c > 0`, `g > 0`, `L₀` such that for all `L ≥ L₀` there are four linearly independent eigenvectors with energies within `C e^{-cL}` of a number `E₀`, and every eigenvector outside of their span has an energy of at least `E₀ + g`.

**Theorem A.** Let `0 < κ < l b/2`, `J > 0`. There is `h₀ > 0` such that `H(κ, h)` has order for all real `|h| ≤ h₀`, with the same `C, c, g, L₀`.

Four levels and a gap alone do not make topological order: a broken symmetry can have them too. Then a local order parameter tells the four states apart. The next theorem excludes this.

**Theorem A′ (local indistinguishability).** In the situation of Theorem A let `h₀` be small enough. For `|h| ≤ h₀` and large `L` there are four *orthonormal* eigenvectors `ψ_i` as in the definition of order, and for every operator `O` on the links of a square of side `r` there is a number `z` with `|⟨ψ_i, O ψ_j⟩ - z δ_{ij}| ≤ ‖O‖ C_r e^{-c_r L}`. The constants do not depend on `h`, `L`, `O` and the place of the square. This is a part of Theorem E in section 9, where it is proved, in rectangles around both axes of the diagram as in Theorem B (i); Theorem F there is the statement for the gauge theory with charges. Theorems E′ and F′ give exponential estimates even when the square occupies a fixed fraction of the torus. Theorem G′ gives a lower bound linear in `L` for the circuit range required to obtain a fixed positive overlap.

**Theorem B.** (i) For every `κ' < l b/2` there is `h₀ > 0` with order for all `|κ| ≤ κ'`, `|h| ≤ h₀`; for every `h' < l J/2` there is `κ₀ > 0` with order for all `|h| ≤ h'`, `|κ| ≤ κ₀`. (ii) If `√(κ² + h²) > 96 e (b + J)`, there is for every `L` one ground state, and all other energies are higher by at least `√(κ² + h²)`; so there is no order. (iii) Every connected set of parameters that contains a point with order and a point as in (ii) contains a point of the boundary of the region with order.

**Theorem C (the gauge theory with charges).** Put a further qubit `σ_v` on every vertex, with the Gauss law `σ^x_v A_v = 1`, and

`H_H(κ, h) = κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v σ^x_v - h Σ_{e = (v,w)} σ^z_v Z_e σ^z_w`.

On the gauge-invariant states Theorem B holds for `H_H`: the four levels and the gap of the deconfined phase of the pure gauge theory survive dynamical charges, and the confinement region (`κ` large) and the Higgs region (`h` large) are joined by arcs with one ground state and a uniform gap. *Order* in this theorem means the levels and the gap only; the local indistinguishability of the four states of `H_H` is Theorem F in section 9.

**Theorem D (no uniform gap on the way).** Let `𝒞` be a connected set of parameters with a point with order and a point `(κ₁, h₁)` as in (ii). For every `0 < δ ≤ √(κ₁² + h₁²)` and all large `L` there is a point of `𝒞` at which the two lowest energies, with multiplicity, differ by exactly `δ`. If `𝒞` is compact, it contains a point such that no neighbourhood of it in `𝒞` has, with constants `C, c, g, L₀` in common, at each of its points and for each `L ≥ L₀` either the four levels or one ground state with a gap `g`. The same holds for `H_H`.

**What is hard.** For `h ≠ 0` the charges move, no `A_v` and no 't Hooft loop is conserved, and there is no dual Ising model. For small `κ` *and* `h` the theorem is contained in the stability of topological order, arXiv:1001.0344, which perturbs a sum of commuting projections. For `κ` up to the critical point the unperturbed Hamiltonian is not of this form, and the library has its gap but no bound of the perturbation by the energy. The proof below uses neither.

**Plan.** Section 3 reduces Theorem A to one estimate for a classical model in a box in space and time: the mean of one link variable in the middle notices the values in the surface exponentially little. Sections 4 to 7 prove it with random clusters. Theorem A′ uses the same clusters (section 9).

## 2. Notation and inputs

**2.1 The classical model.** Let `Δ = 1/(m + 1)`. The time is a third direction with `m + 1` steps for a unit of time. There is a spin `z_ℓ = ±1` on every link `ℓ` of the lattice in space and time. An *element* `i` is a plaquette or a link of this lattice (the Lean files and section 9 also say *cell*). `S_i` is the set of the four links of a plaquette, or the link itself, and `z_F = Π_{ℓ ∈ F} z_ℓ`. Every element has a coupling `t_i ∈ [0, 1]`, and the weight is `Π_i (1 + t_i z_{S_i})`:

| element | `t_i` | from |
|---|---|---|
| plaquette in space | `tanh(bΔ)` | `W_p` |
| plaquette with a side in time | `e^{-2κΔ}` | `X_e` |
| link in space | `tanh(hΔ)` | `Z_e` |
| link in time | `e^{-2JΔ}` | `A_v` |

**2.2 Boxes.** A *box* is the set of the vertices `(x₁, x₂, x₃)` with `lo_j ≤ x_j ≤ hi_j`, `j = 1, 2, 3`, together with all links and plaquettes with all their vertices in it. Its *surface* consists of the links and plaquettes in its six faces. A *sub-box* of a box is a box inside of it. For `K ⊂ K'` the elements of `K' ∖ K` are those of `K'` that are not in `K`. A *block* has the side one in space and `m + 1` steps, one unit of time, in the third direction. All distances are in blocks: a step in time has the length `Δ`. The *depth* `d(i)` of an element of a box is the distance of its corner from the surface. *Uniform* means: with constants that do not depend on the size of the box, on `m ∈ 𝓜` (see 2.3), and on `h` in the interval that is given.

**2.3 The dual Ising model and the finite criterion.** The *dual Ising model* has a spin `±1` on every cube of the lattice in space and time. A plaquette is the bond between its two cubes, with the coupling `(1 - t)/(1 + t)`, `t` the coupling of the plaquette in 2.1. This is `tanh(κΔ)` for a bond in space and `e^{-2bΔ}` for one in time. For `Δ → 0` it is the quantum Ising model on the plaquettes `p` of the torus, with one spin operator for each,

`H_s = κ Σ_{e = ⟨pp'⟩} (1 - s_e σ^z_p σ^z_{p'}) - b Σ_p σ^x_p`, (2.1)

where `s_e = 1` for periodic boundary conditions; the four choices of periodic or antiperiodic boundary conditions in the two directions belong to the four sectors of the 't Hooft loops.

*The finite criterion for `κ`: there are integers `M`, `M'` and an infinite set `𝓜` of numbers `m` such that for every `m ∈ 𝓜` a set of cubes in a box with the sides `M + 1` in space and `M' + 1` in time contains a cube `x₀` for which the sum over the bonds that leave the set, of the coupling of the bond times the correlation of `x₀` with the inner end in the Ising model on the set, is at most `1/2`.*

**It holds for `κ < l b/2`, and it is the only input from the pure gauge theory in the whole proof.** If it holds for `κ`, it holds for all smaller values `≥ 0` with the same `M, M', 𝓜`, since these correlations and the couplings in space increase with `κ`.

*Consequence (2.2).* From the criterion follow, with constants `C`, `c > 0`: the topological order of the gauge theory; and for each of the four models (2.1), all large `L` and all large integers `u`

`Tr e^{-u H_s} ≤ exp(-u E + C L² e^{-cu})`, `E` *the lowest energy of the periodic model*. (2.2)

## 3. From the levels to one mean

Let `⟨Z_e⟩_{u,h} = Tr(Z_e e^{-uH(κ,h)}) / Tr e^{-uH(κ,h)}`. Conjugation with `Π_e X_e` changes the sign of `h`, so let `h ≥ 0`.

**Lemma 1 (levels from a mean).** *Assume the finite criterion, and that there are `C, c > 0` with*

`|⟨Z_e⟩_{kL,h} - ⟨Z_e⟩_{L,h}| ≤ C e^{-cL}` *for all large `L`, all links `e`, `k = 1, 2, 3`, `0 ≤ h ≤ h₀`.* (3.1)

*Then Theorem A holds on `[0, h₀]`.*

*Proof.* (a) *At `h = 0` there is `E'` with `Tr e^{-kL(H - E')} = 4 + O(L³ e^{-cL})` for `k = 1, 2, 3`.* The four levels of the gauge theory give the lower bound. For the upper bound, the space is the sum of the joint eigenspaces of the `A_v`. A vertex with `A_v = -1` costs `2J` and does not lower the energy otherwise, so up to the constant that normalizes the energy `Tr e^{-uH}` is at most `(1 + e^{-2Ju})^{L²} Σ_s Tr e^{-uH_s}`, and (2.2) bounds the four traces.

(b) *The same for `h ≤ h₀`, with another `E'`.* We have `∂_h log Tr e^{-kLH} = kL Σ_e ⟨Z_e⟩_{kL,h}`. So by (3.1) the change of `log Tr e^{-kLH}` between `0` and `h` is `k` times that of `log Tr e^{-LH}`, up to `O(h L³ e^{-cL})`. A linear function of `k` only shifts `E'`.

(c) *From the traces to the levels.* Let `y_i = e^{-L(x_i - E')}` for the eigenvalues `x_i`. The sums of `y_i`, `y_i²`, `y_i³` are within `δ ≤ 1/100` of `4`. Hence `Σ_i y_i (1 - y_i)² ≤ 4δ`, every `y_i` is close to `0` or `1`, and exactly four are close to `1`: `(1 - y_i)² ≤ 8δ` for these and `y_i ≤ 16δ` for all others. With `δ ≤ e^{-c'L}` the first gives the splitting and the second a gap of the order `c'`. ∎

No bound of `Σ_e Z_e` by the energy is used, and the number of the states does not enter.

**Lemma 2 (one box).** *Let `B_R` be the box that reaches `R` blocks from its middle in each direction of space and time, and `e` a link in space in its middle. Let `⟨z_e⟩^{free}` be the mean in the classical model on `B_R`, and `⟨z_e⟩^{fix}` that with `z_ℓ = 1` for all links `ℓ` in the surface. If*

`⟨z_e⟩^{fix} - ⟨z_e⟩^{free} ≤ C e^{-cR}` *for all large `R`, all `0 ≤ h ≤ h₀` and infinitely many `m`,* (3.2)

*then (3.1) holds.*

*Proof.* (a) *The classical model.* By the product formula `⟨Z_e⟩_{u,h}` for an integer `u` is the limit `m → ∞` of a trace of products of `u(m + 1)` steps. In the basis of the `Z_e` a step has the factor `e^{Δh Z_e}`, proportional to `1 + tanh(hΔ) z_e`, and the same with `b` and `W_p`. Further `e^{ΔκX_e}` is proportional to `1 + tanh(κΔ) X_e`: the spin of `e` changes with the relative weight `tanh(κΔ)`. Since `(1 - t)/(1 + t) = tanh(κΔ)` for `t = e^{-2κΔ}`, this is the coupling `t` of the plaquette above `e`. Last, `e^{ΔJA_v}` is proportional to `1 + tanh(JΔ) A_v`: *for each vertex and each step one sums over a variable `ζ = ±1`, where `ζ = -1` has the relative weight `tanh(JΔ)` and changes the four spins at `v`*. The variable `ζ` is the spin of the link in time at `v`; it is a gauge transformation, so the factor for `X_e` contains the product of the two spins `z` of `e` and the two `ζ` at its ends, the four links of the plaquette. As before `(1 - t)/(1 + t) = tanh(JΔ)` for `t = e^{-2JΔ}`, the coupling of a link in time.

(b) *The comparison.* By Griffiths' second inequality the means of products of spins increase with all couplings. So the mean of `z_e` on every torus that contains `B_R` is between the two means on `B_R`: lower the couplings outside to zero, or raise the couplings of all links outside of `B_R` and in its surface to one. Take `2R + 1 ≤ L ≤ 2R + 2` and compare the tori with the times `L` and `kL`. ∎

The rest of the proof of Theorem A is about (3.2).

## 4. Random clusters

Declare every element `i` *open* or *closed*. For a set `O` of elements let `span O` be the span over `ℤ₂` of the sets `S_i`, `i ∈ O`, and `rk O` its dimension. Give the set `O` of the open elements the weight `Π_{i ∈ O} p_i Π_{i ∉ O} (1 - p_i) 2^{-rk O}`, with `p_i = 2t_i/(1 + t_i)`. In a box let `P` be this law for free links, and `P'` that for fixed links in the surface (`p = 1` for these).

**Lemma 3.**

1. `⟨z_F⟩ = P(F ∈ span of the open elements)` for every set `F` of links, and `P(i open) = t_i/(1 + t_i) · (1 + ⟨z_{S_i}⟩)`.
2. Given all others, `i` is open with the probability `p_i` if `S_i` is in the span of the open ones, and `p_i/(2 - p_i)` if not. The law is positively associated, `P ≤ P'`, and the conditional law, given the values of some elements, increases with these values.
3. *(Domination.)* Let the values of some elements be given. (a) The open links are dominated by independent links that are open with the probabilities `p_ℓ`. (b) Let in addition any condition on the links be given. Then the closed plaquettes are dominated by the closed plaquettes of the law with **all links closed** and the same given values of the plaquettes.
4. The closed plaquettes of the law without links are the open bonds of the random cluster model of the dual Ising model.

*Proof.* 1: write `1 + t z = (1 - t) + 2t · 1{z = 1}`, expand, and count the spins with `z_{S_i} = 1` for all `i ∈ O`; there are `2^{-rk O}` times all. 2 and 3: the rank is submodular, so the weight satisfies the condition of Holley's inequality, also with a decreasing condition on the smaller law. For 3(b): closing links lowers the law. 4: duality of Kramers and Wannier. ∎

For `q(i) = P'(i open) - P(i open) ≥ 0` and a link `e` that is not in the surface, `⟨z_e⟩^{fix} - ⟨z_e⟩^{free} = q(e) (1 + t_e)/t_e` by 1. **So for (3.2) it suffices to show `q(e) ≤ C t_e e^{-cR}`**, with the factor `t_e = O(Δ)`. This is for `h > 0`; the case `h = 0` follows by the limit `h → 0`, since the constants do not depend on `h`.

**Lemma 4 (decay of the dual model).** *Let `m ∈ 𝓜` and `α = log 2/(M + M' + 2)`. In every sub-box of every box, the correlation of two cubes in the dual Ising model with free boundary is at most `4 e^{-α d}`, `d` their distance; and that of a cube with the exterior, whose spins are fixed, is at most `2 e^{-α d}`, `d` its distance from the exterior.*

*Proof.* The inequality of Simon and Lieb, iterated with the set of the finite criterion. ∎

## 5. Good shells

The open links and the closed plaquettes interact through **linking** only. Let `𝖫` be the set of the open links and `𝖣` the set of the closed plaquettes, the latter seen as bonds between cubes, where all of the exterior of the big box is one more cube. A set of links without boundary (a *cycle*) is in the span of the open plaquettes if and only if a set of plaquettes with this boundary contains an even number of plaquettes of every closed path of cubes that uses only plaquettes of `𝖣`: *the cycle is linked evenly with `𝖣`.*

Let `K ⊂ K'` be sub-boxes, `K` in the interior of `K'`, and `Q = K' ∖ K` the *shell*. The *hull* of a cluster of links is the smallest box that contains it. The **combined cluster** of `K` is the smallest collection of clusters in `Q`, of links in `𝖫` and of plaquettes in `𝖣`, with

1. the clusters of `𝖫` with a vertex in `K`, and the clusters of `𝖣` with a cube at a plaquette of `K`, are in it;
2. a cluster of `𝖣` with a plaquette in the hull of a cluster of `𝖫` in the collection is in it;
3. a cluster of `𝖫` that contains a cycle, or a vertex in the surface of `K'`, is in it, if its hull contains a plaquette of `K` or a plaquette of a cluster of `𝖣` in the collection.

`Q` is **good** if no cluster of the collection comes to the surface of `K'`, and no cluster of links joins two opposite faces of `K'`.

Two cases show why the rules are needed. A loop of links in `Q` may surround `K` without touching it, while closed plaquettes leave `K` on one side of the loop and return on the other; so rule 3 counts plaquettes of `K`. And a line of links may cross `K'` between opposite faces while closed plaquettes run around it; this is the second condition.

**Lemma 5 (a good shell decouples).** *Let two configurations outside of `K` agree on `Q`, and let `Q` be good. Then the conditional laws in `K` are the same.*

*Proof.* (a) *What `K` knows about the outside.* Let `U` be the space of the sets `Γ` of links of `K` that are in the span of the open elements outside of `K`. For a set `O` of elements of `K` the rank of `O` together with the open elements outside is `dim(span O + U)` plus a number that does not depend on `O`. So the conditional law in `K` depends on the outside through `U` only.

(b) *`U` in terms of linking.* `Γ ∈ U` means: there are a set `γ` of open links outside of `K` and a set of open plaquettes outside of `K` with the boundary `Γ + γ` (sums mod 2). **The plaquettes of `K` itself may not be used; for this purpose they count as closed.** So

`Γ ∈ U` *if and only if there is a set `γ` of open links outside of `K` such that `Γ + γ` is a cycle that is linked evenly with* `𝖣 ∪ {`*all plaquettes of* `K}`. (5.1)

This is why rule 1 starts with all plaquettes of `K`, and why they are in rule 3.

(c) *`U` is determined by the combined cluster.* Let `Γ ∈ U` with `γ` as in (5.1), and split `γ` into its parts in the single clusters of links. A part `T` in a cluster of the collection has its ends in `K ∩ hull(T)`. This is a box, so `T` can be closed by links in it; the cycle bounds a surface in the hull of `T`, where by rule 2 all closed plaquettes belong to the collection. So whether it is linked evenly can be read off from the collection. A part `T` outside of the collection has no vertex in `K` by rule 1. If it is a cycle, its hull contains by rule 3 no plaquette of `K` and of the closed clusters of the collection, so it is not linked with them, and it can be left out. If it has ends in the surface of `K'` (its continuation is outside of `K'`), its hull meets this surface in a connected set, since the cluster does not join opposite faces; so it can be closed there and then left out in the same way. What remains of `γ` and of `𝖣` is in the collection, which is a function of the configuration in `Q` and does not touch the surface of `K'`.

The facts on boxes that are used: a cycle in a box bounds a surface in the box; and the part of a box in the surface of a larger one is connected if it does not meet two opposite faces. ∎

"Not good" is an increasing event in `𝖫` and in `𝖣`.

## 6. Bad shells are rare

**Lemma 6.** *There are `h̄ > 0`, `C₀`, `c₀ > 0` such that for `0 < h ≤ h̄`, `m ∈ 𝓜`, boxes `K ⊂ K'` that reach `k` and `2k` blocks to each side of a vertex, inside of any larger box or of a torus, and all values of the elements outside of `K'`, the conditional probability that the shell is not good is at most `C₀ k³ e^{-c₀ k}`.*

*Proof.* **(1) A product law.** By Lemma 3.3(a) the open links of the shell are dominated by independent ones, and by 3.3(b), *whatever the links are*, the closed plaquettes by those of the law without links. Since "not good" is increasing in both, its probability is at most that for independent links and, *independent of them*, the closed plaquettes of the dual model in `K'`.

*Why the exterior of `K'` is one vertex.* The bound has to hold for all values outside of `K'`, and by monotonicity the worst case for the closed plaquettes is that all plaquettes outside of `K'` are closed. Closed plaquettes are open bonds of the dual model, so then all cubes outside of `K'` are in one cluster. Call it `o`; a closed plaquette in the surface of `K'` joins a cube of `K'` with `o`.

**(2) A shell that is not good is bad.** Let `ρ` be the integer part of `k/8`, and `k ≥ 16` (for smaller `k` choose `C₀` large). If the shell is not good, one of these occurs:

* (a) a cluster of links has a diameter of at least `ρ`;
* (b) the cluster of `o` comes to a depth of at least `ρ` in `K'`;
* (c) a cluster of closed plaquettes joins two blocks at a distance of at least `ρ`;
* (d) there is a chain of blocks from the surface of `K` to a distance of at least `ρ`, in which consecutive blocks are joined in turn by a cluster of closed plaquettes and by the hull of a cluster of links **that contains a link in space**.

This follows from the rules of the combined cluster: it can reach the surface of `K'` only by steps of its two kinds. In (d) only the clusters of links that contain a cycle are used, apart from the ends, and a cycle contains a link in space. This is where the small `h` enters.

**(3) Single steps.** Two blocks are joined by closed plaquettes with a probability of at most `C e^{-α d}`, by Lemma 4 and since the `m + 1` cubes of a block are joined with a probability bounded from below, uniformly in `m`. A given link in space, open with the probability `O(hΔ)`, has a cluster that reaches a distance `d` with a probability of at most `C h Δ e^{-α' d}`, with `α' > 0` that depends on `J` only: a line in time ends at the rate `J`, and a link in space starts at the rate `O(h)`. Summed over the `O(1/Δ)` links in space of a block this is `η e^{-α' d}` with `η = O(h)`.

**(4) Chains.** The clusters of a shortest chain are distinct. For events in distinct clusters the probabilities multiply: reveal the clusters one after the other; what remains is a law of the same kind on fewer elements. This replaces the inequality of van den Berg and Kesten, which is not available for the dual model. So the probability of (d) from a given block is at most `Σ_{j ≥ 0} (C η)^j e^{-cρ} ≤ 2 e^{-cρ}`, if `h̄` is small. For (a), (b), (c) use (3) once; a cluster without a link in space is a segment in time, and a segment of the length `ρ` is open with a probability `O(e^{-Jρ})`, for a given block at its end. The sum over the blocks gives `k³`. ∎

`h̄`, `C₀`, `c₀` depend on `J`, `b`, and on `κ` only through `M` and `M'`.

## 7. One scale, and the induction

**Lemma 7 (one scale).** *For a box that reaches `s` blocks to each side of its middle and an element `i` in the middle, consider the mean of `z_{S_i}` in the model in which the coupling `t_i` is replaced by zero. Let `ω(s)` be the largest difference, over the elements `i` in the middle, of this mean for fixed and for free links in the surface. For `m ∈ 𝓜` and all `h ≥ 0`*

`ω(s) ≤ 3(2s + 1)³ h + (1 + e^{2J})(2s + 1)² e^{-2Js} + 8 e^{-α s}`.

*Proof.* (a) *Taking the links away.* A mean is a quotient of sums over sets `f` of elements, with `Σ_{j ∈ f} S_j = S_i` in the numerator and `= 0` in the denominator, of the products of the `t_j`. The sets `f` that contain a given set `F` have together at most `Π_{j ∈ F} t_j` times the denominator. With fixed links in the surface, a set `f` that uses a link inside of the box uses a link in space, or half of a line in time from the surface to the height of the middle. So all links inside can be closed at the price of the first two terms. For free links they can be closed without a price, since this lowers the mean and only the lower bound is needed.

(b) If `i` is a link, its mean for fixed links in the surface is at most this price, and the free mean is `≥ 0`.

(c) If `i` is a plaquette, only plaquettes are left, and by duality the mean is `(1 - μ)/(1 + μ)`. Here `μ` is the correlation of the two cubes at `i` in the dual Ising model without the bond `i`. The boundary conditions correspond as follows. *Fixed links:* a plaquette in the surface has the value `1` and drops out; the dual model has no bonds to the exterior `o`. *Free links:* the plaquettes in the surface keep their couplings, so the dual model has the bonds between the surface and `o`; the plaquettes further outside have the coupling `t = 0`, that is the dual coupling `1`, a bond that is contracted, and this makes one vertex `o` of the exterior. So one compares the same Ising model without the vertex `o` (fixed) and with it (free). The two values of `μ` differ by at most the correlation of a cube at `i` with `o`, and Lemma 4 applies. ∎

**The boxes.** Around an element `i` with the depth `d(i) > s` let `K_j` be the box that reaches `2^j s` blocks to each side, `Q_j = K_{j+1} ∖ K_j`, `j < n`, with `n` the largest number for which `K_n` is inside of the box. Let `w_i = t_i(1 - t_i)`. This is `O(Δ)`, and its sum over a block is `O(1)`. Let `ε_j = min(1, C₀ (2^j s)³ e^{-c₀ 2^j s})`, the bound of Lemma 6 for `Q_j`.

**Lemma 8 (induction).** *For all elements that are not links in the surface `q(i) ≤ w_i`, and if `d(i) > s`,*

`q(i) ≤ w_i ω(s) [ Σ_{j<n} (Π_{l<j} ε_l) Σ_{i' ∈ Q_j} q(i') + Π_{l<n} ε_l ]`. (7.1)

*Proof.* (a) *The innermost box.* Let all elements outside of `K_0` be given, and let `μ₀ ∈ [0, 1]` be the conditional mean of `z_{S_i}` without the coupling of `i`. Then

`P(i open | outside of K_0) = t_i (1 + μ₀)/(1 + t_i μ₀)`,

and the derivative in `μ₀` is `t_i(1 - t_i)/(1 + t_i μ₀)² ≤ w_i`. The given values outside are couplings zero or one, so by Griffiths' inequality `μ₀` is between the means for free and for fixed links in the surface of `K_0`, *for all values outside*. Hence it changes by at most `ω(s)`, and the probability by at most `w_i ω(s)`. With `μ₀ ∈ [0, 1]` alone one gets `q(i) ≤ w_i`.

(b) *Idea of the induction.* Reveal configurations `O ⊆ O'` of the laws `P` and `P'` from outside inwards. If `O` and `O'` agree on a good shell `Q_j`, the laws in `K_j` agree by Lemma 5. So if they differ just outside of `K_0`, there is a `j < n` such that all shells inside of `Q_j` are not good and `O`, `O'` differ at some `i' ∈ Q_j`, or all shells are not good. Given the elements of `Q_j` and further outside, the shells inside of it are not good with a probability of at most `Π_{l<j} ε_l`, by Lemma 6 for one shell after the other, and `i'` differs with the probability `q(i')`.

(c) *In the Lean proof* no pair of configurations is constructed. It is an induction on `n`, from inside outwards, with this fact: if `P ≤ P'` and a function `G` satisfies `G(O') - G(O) ≤ B(O')` for all `O ⊆ O'`, then the mean of `G` in `P'` is at most its mean in `P` plus the mean of `B` in `P'`. ∎

**Proposition 9.** *There are `h₀, C, c > 0` with `q(i) ≤ C w_i e^{-c d(i)}` for all elements `i` that are not links in the surface, for every box, `m ∈ 𝓜` and `0 < h ≤ h₀`.*

*Proof.* (7.1) is a system of linear inequalities for `q`. Assume `q(i') ≤ N w_{i'} e^{-θ d(i')}` for all `i'`; this holds with some `N`, since `q(i') ≤ w_{i'}`. An element of `Q_j` has a depth of at least `d(i) - 2^{j+1}s - 1`, and `Q_j` has `O((2^j s)³)` blocks, so the sum in (7.1) is at most

`N e^{-θ d(i)} Σ_j (Π_{l<j} ε_l) · C(2^j s)³ e^{Cθ 2^j s}`.

For `s ≥ s₀(C₀, c₀)` we have `Π_{l<j} ε_l ≤ e^{-(c₀/2)(2^j - 1)s}`. So for `θ` small **compared with `c₀`** the sum over `j` converges and is at most `C s³ e^{Cθs}`, and since `d(i)` is at most of the order `2^n s`, the last product in (7.1) is at most `e^{C s} e^{-θ d(i)}`. If

`ω(s) · C s³ e^{Cθs} ≤ 1/2`, (7.2)

each application of (7.1) replaces `N` by at most `N/2` plus a constant, for the elements with `d(i) > s`; for the others `q(i) ≤ w_i ≤ e^{θ s} w_i e^{-θ d(i)}`. So the inequality holds with a fixed `N` that depends on `s` and `θ`. ∎

**The order of the constants.** Given `κ < l b/2`, `b`, `J`:

1. `M`, `M'`, `𝓜` from the finite criterion, and with them `α` of Lemma 4;
2. `h̄`, `C₀`, `c₀` of Lemma 6;
3. `θ`, small compared with `c₀`, `J` and `α`;
4. `s`, so large that the second and the third term of `ω(s)` together satisfy (7.2) with `1/4`;
5. `h₀ ≤ h̄`, so small that the first term `3(2s + 1)³ h₀` satisfies (7.2) with `1/4`.

Nothing that is chosen later is used earlier; in particular Lemma 6 is used with `h̄`, which does not depend on `s`.

With `i = e` and `w_e ≤ t_e` Proposition 9 gives (3.2). **This proves Theorem A.**

## 8. The rest of the diagram

**The rectangle, Theorem B (i).** The constants of Proposition 9 depend on `κ` only through `M`, `M'`, `𝓜` and an upper bound of `κ`. By 2.3 they serve for all `0 ≤ κ ≤ κ'`, and so does `h₀`. The constants `C, c, g, L₀` in the definition of order may depend on `κ`.

*The other axis.* The Hadamard matrix at every link exchanges `X_e` and `Z_e`. Followed by the map from the links to the links of the dual lattice, which exchanges plaquettes and vertices, it is a unitary operator `D` that maps `H` with the parameters `(κ, b, J, h)` to `H` with `(h, J, b, κ)`, up to a constant, for every `L ≥ 1`. The sign of `κ` is changed by `Π_e Z_e`, as that of `h` by `Π_e X_e`.

**Strong fields, Theorem B (ii).** This uses a general theorem of the library. *Let qubits on a finite set of sites have the Hamiltonian `-κ Σ_e X_e - h Σ_e Z_e - b Σ_p Π_{e ∈ p} Z_e - J Σ_v Π_{e ∈ v} X_e`, each product over at most four sites, each site in at most `n` products. If `24 e n (|b| + |J|) < √(κ² + h²)`, there is one ground state, and all other energies are higher by at least `√(κ² + h²)`.* A rotation of every qubit maps `-κX - hZ` to `√(κ² + h²) diag(-1, 1)` and the products to products of one-site operators over the same sites; then a convergent expansion for weakly coupled systems applies. Here a link is in two plaquettes and at two vertices, so `n = 4` and `24 e n = 96 e`. Four levels with exponentially small distances contradict one ground state with a uniform gap.

**Charges, Theorem C.** On a finite graph let `(Φ ψ)(m, g) = ψ(m · g)`, `m · g` the gauge transformation of the links `g` by the matter configuration `m`. `Φ` is injective, its range is the space of the gauge-invariant states, `‖Φ ψ‖² = 2^{|V|} ‖ψ‖²`, and `H_H Φ = Φ H`. So `H_H` on the gauge-invariant states is unitarily equivalent to `H` on all states of the links. In Lean `H_H` is an instance of the general Kogut–Susskind Hamiltonian with matter.

**The gap on the way, Theorem D.** For fixed `L` the two lowest energies are continuous in `(κ, h)`. Their distance is at most `2C e^{-cL}` at a point with order and at least `√(κ₁² + h₁²)` at `(κ₁, h₁)`, so it takes every value between them on a connected set. For the second statement cover the compact set `𝒞` by finitely many neighbourhoods with uniform constants and take `δ` below all their `g` and `L` large. ∎

## 9. Local indistinguishability around both axes

An independent [spectral flow construction](../new-results/macroscopic_order.md)
gives one low band with bounds on sparse erasure, coherent recovery and
preparation fidelity. It also works for finite abelian doubles. For the
square estimate alone, Theorem E′ below gives a stronger rate.

Four levels that are close can also come from a broken symmetry. What tells the two apart are the matrix elements of local operators between the four states. Let `𝒜_r` be the algebra that is generated by `Z_e` and `X_e` for the links `e` in a square of side `r`, that is, all operators on these links. The links of a square of side `r` are the `2r²` links that start at its `r²` vertices.

**Theorem E.** Let `0 ≤ κ₀ < l b/2`, `J > 0`. There is `h₀ > 0` such that for all real `|κ| ≤ κ₀`, `|h| ≤ h₀` and all large `L` there are four *orthonormal* eigenvectors `ψ_i` as in the definition of order, and for every `r`, every square of side `r` and every `O ∈ 𝒜_r` there is a number `z` with

`|⟨ψ_i, O ψ_j⟩ - z δ_{ij}| ≤ ‖O‖ C_r e^{-c_r L}` for all `i, j`, if `L ≥ L_r`. (9.1)

`C_r, c_r > 0, L_r` depend on `r`, but not on `L`, `O` and the place of the square; the `ψ_i` do not depend on `r` and `O`. *(`LGT.Z2.exists_twoFieldLocalOrder_rectangle`, `Examples/Z2Square/LocalOrderPhases.lean`; for one `κ > 0` with constants common to all `|h| ≤ h₀`: `LGT.Z2.exists_stableLocalOrder`, `Examples/Z2Square/StableLocalOrder.lean`.)*

Call a point `(κ, h)` *locally ordered* if it has four levels, a gap and (9.1). **Corollary.** The interior of the set of these points contains both segments of Theorem B (i), `h = 0`, `|κ| < l b/2` and `κ = 0`, `|h| < l J/2`. The set is contained in the region with order, so it has no point in the strong fields, and it has the symmetries of that region. *(`LGT.Z2.exists_twoFieldLocalPhases`.)*

For steps 1 to 5 let `κ > 0`, `h > 0`.

*Step 1: products are enough.* The products `O = Π_{e ∈ G} Z_e Π_{e ∈ F} X_e` with `G`, `F` in the square span `𝒜_r`, since they are closed under multiplication up to signs. They are orthogonal for the trace, so the coefficients of an operator are at most its norm, and there are at most `4^{2r²}` of them (`LGT.Z2.exists_eq_squareOperator`, `Examples/Z2Square/SquareAlgebra.lean`). So let `O` be such a product, a real matrix.

*Step 2: from traces at two times to the four states.* Let `T = e^{-LH}`, `E_i` the energies and `O_{ij}` the matrix elements in the basis of the real eigenvectors. For every number `z`

`Σ_{ij} e^{-L(E_i + E_j)} (O_{ij} - z δ_{ij})² = Tr(O T Oᵀ T) - 2z Tr(O T²) + z² Tr T²`.

For `z = Tr(O T²)/Tr T²` the right side is `Tr T²` times the *variance* `V = Tr(O T Oᵀ T)/Tr T² - z²`. All terms on the left are nonnegative. By Lemma 1 the four low levels have weights of order one relative to `Tr T²`, so `(O_{ij} - z δ_{ij})² ≤ 20 V` for them. The dimension of the space does not enter (`Matrix.IsHermitian.sq_element_le`, `Net/LevelBlocks.lean`). It remains to show `V ≤ C e^{-cL}`.

*Step 3: operators as functions of cells.* In the classical model of section 2, on the torus with the time `2L`, `Z_e` at a given time is the spin of a link. `X_e` between two time slices reverses the sign of the coupling `t = e^{-2κΔ}` of the plaquette `p` above `e`, so it is the factor `(1 - t s)/(1 + t s)`, `s = z_{S_p}`. This factor is `(1 - t)/(1 + t) = O(Δ)` for `s = 1` and of the order `1/Δ` for `s = -1`. Now use the random clusters: *given the spins*, an element `i` with `s_i = z_{S_i} = 1` is open with the probability `p_i = 2t_i/(1 + t_i)`, and one with `s_i = -1` is closed, independently for all `i`. Hence

- `s_i` is the conditional mean of `f_i = 1/t_i` if `i` is open, `-1` if `i` is closed;
- `(1 - t_i s_i)/(1 + t_i s_i)` is that of `g_i = (1 + t_i)/(1 - t_i)` if `i` is closed, `-1` if `i` is open.

So the mean with `O` inserted is the mean of a function `φ` of the states of at most `|G| + |F|` cells, a product of factors `f_i` for `e ∈ G` and `g_i` for `e ∈ F` (`LGT.SpinClusters.mean_insertion`, `Net/ClusterInsertion.lean`).

*Why the bound does not blow up for `Δ → 0`.* The values `1/t_i` and `(1 + t_i)/(1 - t_i)` are of the order `1/Δ`, but they are taken with probabilities of the order `Δ`: whatever the states of all other elements are, `i` is open with a probability of at most `p_i ≤ 2t_i` and closed with a probability of at most `1 - t_i`. So the conditional mean of `|f_i|` and of `|g_i|` is at most `3`, and

`E[|φ| | any other elements] ≤ 3^{|G| + |F|}` (9.2)

uniformly in `Δ` (`LGT.SpinClusters.mean_abs_insertion_le`).

*Step 4: the limit.* Let `φ` be the function for `O` at the time `0` and `φ'` that for `Oᵀ` at the time `L`. For `m → ∞` the means of `φ φ'`, `φ`, `φ'` converge to `Tr(O T Oᵀ T)/Tr T²`, `z` and `z`. So `V` is at most every bound for the covariance `E[φφ'] - E[φ] E[φ']` that holds for infinitely many `m` (`LGT.Z2.variance_le`, `Examples/Z2Square/InsertedTrace.lean`; the factors `Z_e` and `X_e` of one operator are one step apart, which does not matter in the limit).

*Step 5: the covariance.* Let `B` be a box in the torus around the square at the time `0`, with sides of about `L`, that does not contain the cells of `φ'`. Then `E[φ φ'] = E[φ' E[φ | elements outside of B]]`. Let `K` be a ball of a fixed radius that contains the cells of `φ`. Put shells around `K` inside of `B`, as in section 7. If the elements outside of `B` are changed, the conditional mean of `φ` changes only if the change reaches `K`: a good shell on which nothing changes decouples `K` from everything outside, also from the rest of the torus (section 5), bad shells are rare for all values outside (section 6), and a cell `i` in a shell at the depth `d` notices the surface of `B` with a probability of at most `C w_i e^{-θd}` (section 7). By (9.2) the change is at most `3^{|G|+|F|} C e^{-cL}`. So the covariance is at most `3^{2(|G|+|F|)} C e^{-cL}` (`LGT.Z2.exists_cell_covariance_le`, `Examples/Z2Square/CellCorrelation.lean`; `Net/InnerBox.lean`, `Net/InnerShells.lean`).

*Step 6: all fields.* The bound for the variance is the same for all `κ ∈ (0, κ₀]` and `h ∈ (0, h₀]`. For fixed `L` the variance is continuous in `κ` and `h`, which gives `κ = 0` and `h = 0`, where `t = 1` for some cells and step 3 does not apply. The unitary operator `Π_e X_e` changes the sign of `h` and maps `Z_e` to `-Z_e` and `X_e` to `X_e`. The unitary operator `D` of section 8 exchanges the fields and the couplings. It maps `X_e` to `Z_{e*}` and `Z_e` to `X_{e*}`, `e*` the link of the dual lattice that crosses `e`, so an operator on a square of side `r` to one with the same norm on a square of side `r + 1` (`LGT.Z2.dualEquiv_linkX`, `LGT.Z2.dualEquiv_linkZ`, `LGT.Z2.HasTwoFieldLocalOrder.dual`). With both operators the sign of `κ` changes, too, and the corollary follows for the other axis. ∎

**Theorem F (dynamical charges).** Theorem E and its corollary hold for the gauge theory with charges on its gauge-invariant states, for *all* operators on the matter and the links of a square of side `r`, generated by `σ^x_v`, `σ^z_v`, `X_e`, `Z_e`, gauge invariant or not. *(`LGT.Z2.exists_higgsLocalPhases`, `Examples/Z2Square/HiggsLocalOrder.lean`.)*

*Proof.* Let `U` be the map from the unitary gauge of section 8, `(U φ)(m, g) = φ(m · g)`, and `(P Ψ)(g) = 2^{-|V|} Σ_m Ψ(m, m · g)`. Then `P U = 1` and `⟨U φ, Ψ⟩ = 2^{|V|} ⟨φ, P Ψ⟩`. So `O` between gauge-invariant states has the matrix elements of `O' = P O U` between states of the links, up to the normalization, and `‖O'‖ ≤ ‖O‖` by the inequality of Cauchy and Schwarz. `O'` is local: let `O` be a product of the generators, `(O Ψ)(m, g) = α(m) σ(g) Ψ(m q, g f)` with `α` a character of the configurations of the matter, `σ` a product of the signs of some links, and flips `q`, `f`. The action `m · g` is `g` times the coboundary `m · 1`, so

`(O' φ)(g) = (2^{-|V|} Σ_m α(m) σ(m · 1)) σ(g) φ(g f (q · 1))`.

The factor in front is a number, `1` for a gauge-invariant product and `0` otherwise. `q · 1` flips the links at the vertices where `q = -1`, which are in a square of side `r + 1`. Now apply Theorem E to `O'`. (`LGT.Z2.restrictOperator_mem`, `LGT.Z2.hasNormLE_restrictOperator`, `LGT.Z2.higgsInner_unitaryGauge`; that the number is `0` or `1` is not needed and not stated in Lean.) ∎

*The order of the constants.* First `κ₀`. `h₀` is that of the induction of section 7, for one scale `s`; it does not depend on `r`. Only then `r` is given, and with it the radius of `K`, `C_r`, `c_r` and `L_r`. No new smallness of `h` is needed for large `r`, since the first shells around `K` need not have a small influence, only the last ones.

**Theorem E′ (macroscopic squares).** Fix `0 < κ₀ < l b/2`. On a rectangle as in Theorem E, one can take the same four orthonormal eigenstates for every positive integer `k`. There exist `c_k > 0` and `L_k` such that for every `L ≥ L_k`, every square of side `r ≤ (1 - 1/k)L` and every operator on its links, there is a number `z` with

`|⟨ψ_i, O ψ_j⟩ - z δ_{ij}| ≤ 4 ‖O‖ exp(-c_k L)`.

The rectangle and the gap are independent of `k`. The dual rectangle has the same property after exchanging the two fields and the two couplings. This is the approximate scalar compression in TQO-1 of arXiv:1001.0344, §2.2. The condition on ground spaces of subsystems in TQO-2 is a separate question.

*Proof.* There is a difficulty with repeating step 1 on this scale. The number of products in the square can already be exponential in the area. We use the thermal estimate for a single link to obtain a uniform spectral gap on every radial segment of the rectangle. The estimates on the first three moments of the rescaled Gibbs operator propagate along these segments with polynomial losses in `L`. At the origin, the cycle and cocycle conditions give exact scalar compression on any square with a margin of at least one lattice spacing.

Write `D(X)` for half the largest difference of expectations of a Hermitian contraction supported in `X` between two unit vectors in the band. With an intermediate square `Y` such that a margin proportional to `L` remains on either side, local spectral transport along the segment gives `D(Y) ≤ 1/2`. Only a fixed accuracy is required.

At the endpoint let `P` be the projection onto the band. For a Hermitian contraction `A` on `X`, a Gaussian average of its real-time translates, localized to `Y`, gives a Hermitian `F` satisfying `‖(F - P A) P‖ ≤ η` with exponentially small `η`. Here both the narrow width of the band and the gap to the other levels are used. If the extreme eigenvalues of `P A P` on the band differ by `2d > 0`, their eigenvectors are approximate eigenvectors of `F`. Measuring which side of the midpoint `F` falls on gives `D(Y) ≥ 1 - η²/d²`. Thus `d ≤ √2 η`. Polarization and an adjustment of the exponential rate give the claim. ∎

**Theorem F′ (dynamical charges).** The estimate of Theorem E′ holds on the physical states of the Higgs model, with the same range of fractions, for every operator on the matter and links of the square. Indeed the restriction in Theorem F costs one lattice spacing. For `L ≥ 2k` a square with the stated margin still has margin `L/(2k)` after restriction. ∎

**Theorem G (no preparation by circuits of bounded depth).** Let `(κ, h)` be locally ordered, for instance in the rectangle of Theorem E, and let `W` be the span of the four states. For all `s` and `D` there is `L_{s,D}` such that for `L ≥ L_{s,D}` every unit vector `χ ∈ W`, every product state `Ω` of the links and every circuit `U` of `D` layers of commuting unitary gates on squares of side `s` satisfy

`‖χ - U Ω‖ ≥ 1/(2L)`. (9.3)

*(`LGT.Z2.exists_lowStates_not_circuit`, `Examples/Z2Square/LongRangeEntanglement.lean`.)* In particular no low state is prepared exactly, or with an error smaller than `1/(2L)`, from a product state at a depth that does not depend on `L`: the low states are long-range entangled in this sense, up to the critical point and for small `h`.

*Proof.* `Ω` is made of the state `Ω₀` with `Z_e = 1` on all links by one layer of gates on single links. So let `Ω = Ω₀`, at the price of one more layer. `U A U*` is on a square of side `r + 2R`, `R = Ds + 1`, if `A` is on one of side `r`, since in each layer the gates that do not meet the square drop out. Let `T_e = U (1 - Z_e)/2 U*`, a projection on a square of side `1 + 2R`, and `δ = ‖χ - UΩ₀‖²`. Since `T_e U Ω₀ = 0`, `⟨χ, T_e χ⟩ ≤ δ`. Let `η ∈ W` be a unit vector orthogonal to `χ`. By (9.1) `⟨η, T_e η⟩ ≤ δ + 32ε` with `ε = C e^{-cL}`. On the other hand `Σ_e T_e ≥ 1 - U|Ω₀⟩⟨Ω₀|U*`, and `|⟨UΩ₀, η⟩|² = |⟨UΩ₀ - χ, η⟩|² ≤ δ`. There are `2L²` links, so `1 - δ ≤ 2L² (δ + 32ε)`, which is false for `δ < 1/(4L²)` and large `L`. ∎

**Theorem G′ (linear circuit range).** In the rectangles of Theorem E′, for each `δ > 0` there are `K > 0` and `N` such that for all `L ≥ N` and `K D s ≤ L`,

`|⟨U Ω, χ⟩|² ≤ δ`

for every unit vector `χ` in the band, every product state `Ω` and every circuit `U` of depth `D` and gate side `s` as in Theorem G. In particular the overlap tends uniformly to zero if `Ds = o(L)`. This statement concerns circuits on the links without auxiliary qubits.

*Proof.* Absorb the input rotation into `U`, giving range `R = Ds + 1`. Use the light cone argument of S. Bravyi, M. B. Hastings and F. Verstraete, arXiv:quant-ph/0603121, lines 285–318. Replace the single-link test in Theorem G by the projection onto configurations with at least one down link in a square of side `r`. Conjugate this projection by `U`. Its expectation in `χ` is at most `1 - |⟨U Ω₀, χ⟩|²`. In a unit vector of the band orthogonal to `U Ω₀`, the expectation is at most `32 ε` larger if the matrix entries on squares of side `r + 2R` have error at most `ε`. But after pulling the latter vector back, it has no amplitude at the all-up configuration. Every other configuration has a down link in at least `r²` of the `L²` translated squares. Averaging gives

`|⟨U Ω₀, χ⟩|² ≤ 1 - (r/L)² + 32 ε`.

For `k ≥ 2` and `4k R ≤ L`, take `r = L - ⌊L/k⌋ - 1 - 2R`. Theorem E′ applies to the enlarged square and the upper bound is at most `4/k + 128 exp(-c_k L)`. First choose `k` large, then `L` large, and take `K = 8k`. ∎

**Theorem G″ (auxiliary qubits).** Attach a finite register of arbitrary dimension to each link. Start with a pure product over the enlarged links, allowing entanglement within each link. Run the commuting layers of Theorem G on these enlarged links. Denote the state on the original links after tracing out all the registers by `ρ`. In both rectangles of Theorem E′, for all sufficiently large `L` and every unit vector `χ` of the band,

`⟨χ, ρ χ⟩ ≤ 4 exp(-L/(80 (4Ds + a(L))))`,

where `a(L) = depthOffset (g/4) M L` grows at most quadratically in `1 + log(1+L)`. The gap `g` and the bound `M` on `2(|κ| + |b| + |J| + |h|)` in the projection convention are uniform over the two rectangles. For every `δ > 0` the probability is strictly less than `δ` once `Ds ≤ L/(16 (1 + |80 log(4/δ)|))` and `L` is sufficiently large, independently of the registers.

*Proof.* A gate square has diameter at most `2s` in the link geometry. In each layer the gates missing the original support commute past the other gates and cancel. Thus the joint output has factorizing correlations at distances greater than `4Ds`.

Transport the band back to zero fields, acting as the identity on the registers. The propagation estimate is unchanged. Choose parallel logical loops whose expectations in the resulting joint state are small. Such a family exists by the anticommutation of crossing loops. For an arbitrary unit register vector `a` these loops preserve the transported band tensored with `a`, a space of dimension four. Apply the dyadic overlap estimate on this space. This bounds the squared overlap with `χ ⊗ a` by the displayed expression. Taking the supremum over all `a`, including those entangled across the lattice, gives precisely `⟨χ, ρ χ⟩`. ∎

**Theorem H (one gapped state on the infinite plane).** Let `0 < κ < l b/2`, `J > 0`. There is `h₀ > 0` such that for every real `|h| ≤ h₀` there is a state `ω` of the C*-algebra of the quasi-local operators on the links of `ℤ²` such that

* for every product `O` of operators `Z_e`, `X_e` in a square of side `r`, all large `L`, and every place of the square on the torus, `|⟨ψ_i, O ψ_j⟩ - δ_{ij} ω(O)| ≤ C_r e^{-c_r L}`, `ψ_i` the four states; `ω(O)` does not depend on the place;
* the correlations decay: for products `A`, `B` of `Z_e` and `X_e` in squares of side `r` at `z, z' ∈ ℤ²`, `|ω(AB) - ω(A) ω(B)| ≤ D_r e^{-d_r |z - z'|}`;
* `ω` is invariant under the dynamics of the infinite plane, and in its Hilbert space the generator of the dynamics is self-adjoint, extends `O Ω ↦ [H, O] Ω` for local `O`, has `0` as a simple eigenvalue and no spectrum in `(0, g)`, with the `g` of Theorem A.

*(`LGT.Z2.exists_planeState`, `Examples/Z2Square/PlaneState.lean`.)* On the torus there are four levels, on the plane they have one limit. For a broken symmetry the low levels have several limit states.

*Proof.* The local expectations converge: in the classical model the mean on each of two tori is close to the mean in one box with free links that fits into both (`LGT.Z2.exists_limitExpectation`). The rest does not use the model (`ManyBody.ConvergesLocally.exists_gapped_limitState`, `Net/GappedLimitState.lean`): cut the torus open and place it on the plane with the seam far away; the dynamics of a local operator converges (Lieb and Robinson). For a local `O` with `ω(O) = 0` the components of `O ψ_i` along the four states tend to zero, so the bound `⟨Oψ_i, (H - E_i) Oψ_i⟩ ≥ g ‖Oψ_i‖²` up to small terms passes to the limit. ∎

*Limits.* `ω` is not shown to be the only ground state of the plane, and it is expected that it is not: a state with one charge, or one vortex, at a finite place and its partner at infinity cannot be reached by a local operator. For `h = 0` such a state with one charge, disjoint from `ω`, is constructed in `LGT.Z2.exists_isolatedCharge` (`Examples/Z2Square/IsolatedCharge.lean`, `isolated_charges.md`); that it is a ground state is shown there only for operators that do not change the charges. That the vectors `O Ω`, `O` local, are a core of the Hamiltonian is not proved. By duality the same is expected near the axis `κ = 0`; it is not written out.

## 10. What is used, and what is not proved

**From the literature.** No statement of the literature is assumed; everything used is proved in the library. The methods are standard:

* the inequalities of Griffiths: R. B. Griffiths, J. Math. Phys. 8, 478 (1967); in the general form used here D. G. Kelly, S. Sherman, J. Math. Phys. 9, 466 (1968);
* Holley's inequality: R. Holley, Commun. Math. Phys. 36, 227 (1974);
* the inequality of Simon and Lieb: B. Simon, Commun. Math. Phys. 77, 111 (1980); E. H. Lieb, Commun. Math. Phys. 77, 127 (1980);
* the joint law of spins and clusters, as in Lemma 3.1: R. G. Edwards, A. D. Sokal, Phys. Rev. D 38, 2009 (1988).

For these the bibliographic data and abstracts were checked, not the full texts. The input 2.3, the finite criterion up to the critical point, is a result of the library for the dual quantum Ising model; the corresponding sharpness theorem is in arXiv:0901.0328. The duality of the diagram (arXiv:0804.3175, lines 262–269, for the classical model) and the absence of a phase boundary between the confinement and Higgs regions (E. Fradkin, S. H. Shenker, Phys. Rev. D 19, 3682 (1979), abstract) were known.

**Not proved.**

* A value of `l`, `h₀` or `κ₀`. `h₀` may tend to zero as `κ' → l b/2` or `J → 0`.
* That the gap closes at a fixed point for `L → ∞`, or that an energy is singular, at the boundary of the region with order. In Theorem D the point may depend on `L`.
* Anything about the parameters between the neighbourhood of the axes and the strong fields, in particular the self-dual line `κ = h` for `b = J`, where Monte Carlo data for the classical model show a first-order transition on a part of the line (arXiv:0804.3175, Fig. 1).
* That there is no order for `κ ≥ l b/2` and small `h ≠ 0`. For `h = 0` this is a theorem in the gauge theory.
* A rate that stays positive as the relative margin tends to zero, or an order parameter that distinguishes the regions for `h ≠ 0`.
* Three space dimensions, fermions, static charges in addition to the dynamical ones. Other finite abelian groups are in `abelian_groups_topological_order.md`; groups that are not abelian are open.

## 11. Points that need the most care

1. The definitions: order, and the Hamiltonian. A second description of the Hamiltonian, as an explicit sum of products of Pauli matrices, is proved to be the same (`LGT.Z2.linkEquiv_twoFieldHamiltonian`).
2. Section 5: (5.1) and the rules of the combined cluster. This is the only point where the geometry of three dimensions enters.
3. Section 6, step (1): the links and closed plaquettes are dominated by an *independent* pair, although they are not independent.
4. Section 7: the order of the constants.

## 12. Where to find it in Lean

Files are relative to `LGTLean/`. Names without the prefix `LGT` are in the namespace LGT.Z2.

| Here | Lean | File |
|---|---|---|
| (1.1), order | `twoFieldHamiltonian`, `HasFourLevels`, `HasTwoFieldOrder` | `Examples/Z2Square/SecondField.lean` |
| topological order for `h = 0`, `l` | `HasTopologicalOrder`, `exists_topologicalOrder_iff` | `Examples/Z2Square/` |
| Theorem A | `exists_uniformTwoFieldOrder` | `Examples/Z2Square/TwoFieldOrder.lean` |
| Theorem A′ (E for one `κ > 0`) | `exists_stableLocalOrder` | `Examples/Z2Square/StableLocalOrder.lean` |
| Theorem E in the rectangle, corollary | `HasTwoFieldLocalOrder`, `exists_twoFieldLocalOrder_rectangle`, `exists_twoFieldLocalPhases` | `Examples/Z2Square/LocalOrderPhases.lean` |
| Theorem E′ | `exists_macroscopicLocalOrder_axes`, `LGT.eventually_exponential_erasure` | `Examples/Z2Square/MacroscopicOrder.lean`, `Examples/Z2Square/TorusErasure.lean` |
| Theorem F′ | `exists_higgsMacroscopicLocalOrder` | `Examples/Z2Square/HiggsMacroscopicOrder.lean` |
| [Flow, readout and circuit depth](../new-results/macroscopic_order.md) | `exists_uniformMacroscopicOrder`, `exists_higgsMacroscopicOrder`, `exists_linearDepth` | `Examples/Z2Square/{CodeSquares,MacroscopicHiggs,LinearDepth}.lean` |
| Theorem G′ | `square_fidelity_bound`, `exists_linear_circuit_bound` | `Examples/Z2Square/LongRangeEntanglement.lean`, `Examples/Z2Square/CircuitFidelity.lean` |
| Theorem F | `exists_higgsLocalPhases` | `Examples/Z2Square/HiggsLocalOrder.lean` |
| Theorem G | `exists_lowStates_not_circuit`; light cone: `IsCircuit.spreads` | `Examples/Z2Square/LongRangeEntanglement.lean` |
| Theorem G″ | `HasToricCode.fidelity_aux`, `exists_linearDepth_aux` | `Examples/Z2Square/AuxiliaryFidelity.lean` |
| Theorem H | `exists_planeState`; `ManyBody.ConvergesLocally.exists_gapped_limitState` | `Examples/Z2Square/PlaneState.lean`, `Net/GappedLimitState.lean` |
| Theorem B | `exists_twoFieldOrder_rectangle`, `exists_twoFieldPhases` | `Examples/Z2Square/TwoFieldPhases.lean` |
| Theorem C | `exists_higgsPhases` | `Examples/Z2Square/HiggsPhases.lean` |
| Theorem D | `exists_firstGap_eq`, `exists_not_uniform`, `exists_higgs_firstGap_eq` | `Examples/Z2Square/GapClosing.lean` |
| 2.3, criterion | `LGT.GroupElement.HasFiniteCriterion`, `LGT.GroupElement.hasFiniteCriterion_of_lt`; monotone in `κ`: `isGoodStep_mono` | |
| 2.3, order from the criterion; (2.2) | `hasTopologicalOrder_of_criterion`; `exists_twistedTrace_le` | `Examples/Z2Square/SecondField.lean` for (2.2) |
| Section 3, sign of `h` | `hasFourLevels_neg` | |
| Lemma 1 | `exists_hasFourLevels_of_timeStability`; (a) `trace_chargedMatrix_le`, `exists_trace_estimate`; (b) `LGT.TraceSpectrum.exists_levels_of_mean`; (c) `LGT.TraceSpectrum.exists_card_eq_of_powerSums` | `Net/TraceLevels.lean` for (b), (c) |
| Lemma 2; (3.2) | `hasTimeStability_of_boxDecay`; `HasBoxDecay`; (a) `tendsto_stepMean`; (b) `LGT.SpinClusters.IsBox.coupledMean_mem_Icc` | `Examples/Z2Square/ClassicalModel.lean`, `Net/BoxMeans.lean` |
| Lemma 3.1 | `LGT.SpinClusters.coupledMean_eq`, `LGT.SpinClusters.openProb_eq` | `Net/SpinClusters.lean`, `Net/CubicOscillation.lean` |
| Lemma 3.2 | `LGT.SpinClusters.one_sub_mul_weight_insert`; `LGT.SpinClusters.holley`; `LGT.SpinClusters.sum_mul_le_of_values` | `Net/SpinClusters.lean` |
| Lemma 3.3 | (a) `LGT.SpinClusters.sum_mul_le_independent`; (b) `LGT.SpinClusters.sum_closed_mul_le`; both: `LGT.SpinClusters.mean_le_product` | `Net/SpinClusters.lean`, `Net/ProductDomination.lean` |
| Lemma 3.4 | `LGT.SpinClusters.weight_eq_dual`, `LGT.SpinClusters.prob_joined_eq_mean` | `Net/DualClusters.lean` |
| Lemma 4 | `cubes_mean_le`, `exterior_mean_le` | `Examples/Z2Square/DualDecay.lean` |
| Section 5, linking | `LGT.Linking.unlinked_eq_map`, `LGT.Linking.single_mem_openSpan_iff` | `Net/ClusterLinking.lean` |
| combined cluster, good | `LGT.CubicCells.Reached`, `LGT.CubicCells.IsGood`; increasing: `LGT.CubicCells.IsGood.mono` | `Net/GoodShell.lean` |
| Lemma 5 | `LGT.CubicCells.mean_congr_of_isGood`; (a) `LGT.SpinClusters.mean_outerValues_congr`; (b) `LGT.CubicCells.outerChains_eq`; (c) `LGT.CubicCells.openSpan_inf_eq_of_isGood` | `Net/GoodShell.lean`, `Net/OuterChains.lean`, `Net/OrientedShell.lean`; boxes: `Net/BoxCells.lean` |
| Lemma 6 | `exists_hasRareBadShells`, `exists_rareBadShellsWith`; `LGT.CubicCells.exists_notGood_le` | `Examples/Z2Square/RareShells.lean`, `Net/BadShellBound.lean` |
| Lemma 6, (1) | `LGT.CubicCells.mean_notGood_le` | `Net/BadShellLaw.lean` |
| Lemma 6, (2) | `LGT.Clusters.IsBad`, `LGT.CubicCells.isGood_of_not_isBad` | `Net/BadShell.lean`, `Net/ShellChains.lean` |
| Lemma 6, (3) | `LGT.CubicCells.sum_plaq_step_le`, `LGT.CubicCells.sum_link_reach_le` | `Net/PlaquetteSteps.lean`, `Net/BoxLinkSteps.lean` |
| Lemma 6, (4) | `LGT.Clusters.sum_successive_le`, `LGT.Clusters.sum_exists_isChain_le_exp`, `LGT.CubicCells.sum_isLong_le` | `Net/DisjointClusters.lean`, `Net/ClusterChains.lean`, `Net/ChainDecay.lean`, `Net/LongClusters.lean` |
| Lemma 7 | `oscillation_le`; (a) `LGT.Ising.sum_chains_containing_le`; (b) `LGT.CubicCells.oscillation_link_le`; (c) `LGT.CubicCells.oscillation_plaq_le`, `LGT.SpinClusters.coupledMean_sub_le_dual` | `Examples/Z2Square/OneScale.lean`; `Net/LinkRemoval.lean`, `Net/InnerLinks.lean`, `Net/OneScale.lean`, `Net/MeanDuality.lean` |
| Lemma 8 | (a) `LGT.CubicCells.openProb_sub_le`; (7.1) `LGT.SpinClusters.mean_sub_mean_le_of_shells`; (c) `LGT.SpinClusters.mean_sub_mean_le_of_increment` | `Net/CubicOscillation.lean`, `Net/ShellIteration.lean` |
| Proposition 9; (3.2) from it | `exists_cellDecayWith_of_criterion`, `LGT.CubicCells.openProb_sub_le_exp_depth`; `exists_hasBoxDecay_of_criterion` | `Net/ShellScales.lean` |
| Section 8, rectangle, duality | `exists_hasBoxDecay_of_criterion_uniform`; `twoFieldHamiltonian_dualEquiv` | |
| Section 8, strong fields | `LGT.QubitField.exists_gap`, `hasUniqueGap_of_lt`, `HasUniqueGap.not_hasTwoFieldOrder` | `Reduction/QubitFieldGap.lean`, `Examples/Z2Square/TrivialPhase.lean` |
| Section 8, charges | `range_unitaryGauge`, `sum_norm_sq_unitaryGauge`, `hamiltonian_unitaryGauge` | `Examples/Z2Square/HiggsModel.lean` |
| Section 9, steps 1, 2 | `exists_eq_squareOperator`; `Matrix.IsHermitian.sq_element_le` | `Examples/Z2Square/SquareAlgebra.lean`; `Net/LevelBlocks.lean` |
| Section 9, steps 3, 4 | `LGT.SpinClusters.mean_insertion`, `LGT.SpinClusters.mean_abs_insertion_le`; `variance_le` | `Net/ClusterInsertion.lean`; `Examples/Z2Square/InsertedTrace.lean` |
| Section 9, step 5 | `exists_cell_covariance_le`, `exists_hasCellCovariance` | `Examples/Z2Square/CellCorrelation.lean`, `Examples/Z2Square/StableLocalOrder.lean` |
| Section 9, step 6; proof of Theorem F | `HasTwoFieldLocalOrder.dual`; `HasTwoFieldLocalOrder.higgs`, `restrictOperator_mem`, `hasNormLE_restrictOperator` | `Examples/Z2Square/LocalOrderPhases.lean`; `Examples/Z2Square/HiggsLocalOrder.lean` |
