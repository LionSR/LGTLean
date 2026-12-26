# A first-order quantum phase transition for gauge groups of large order: an assessment

**Status.** December 2026. **Section 2 is proved in Lean**, for every finite group. Section 3, the jump at finite `q`, is a sketch on paper, and nothing of it is in Lean. No independent reader has checked section 3.

**Verdict.** The target is within reach, in this form: *for large `q` the ground-state energy per area is not differentiable at one value of `a/b`, and its slope jumps by nearly its largest possible value.* That both phases with their gaps and degeneracies are stable **up to** the transition is a separate and much larger problem, see section 4.

## 1. The model

`G` is a finite group with `q` elements, on the torus `(ℤ/L)²`:

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p)`, `a, b > 0`,

`P_e` the projection on zero flux (the uniform state of the link), `Q_p` the projection on trivial holonomy. Two trial states: trivial holonomy everywhere has the energy `2a(1 - 1/q)` per plaquette, with `q²` such states on the torus for `G` abelian; zero flux everywhere has `b(1 - 1/q)`, one state. They cross at `a = b/2`. For abelian `G` the model is dual to the quantum Potts model with `q` colours on the sites of the dual lattice, `a Σ_{⟨ij⟩} (1 - δ_{s_i s_j}) + b Σ_i (1 - |u⟩⟨u|_i)`, `u` the uniform state, restricted to the symmetric sector and summed over twisted boundary conditions. The ordered phase of the Potts model is the confined one.

## 2. The easy part: the limit of large `q`

**Proposition (Lean: `LGT.GroupElement.exists_groundEnergy_large_group`, `Examples/LargeGroupCrossover.lean`).** For every finite group, `L ≥ 2` and `a, b ≥ 0`, the lowest energy `E₀` of the gauge-invariant states satisfies

`min(2a, b) - √(2ab/q) ≤ E₀/L² ≤ min(2a, b)`,

and the lower bound holds for every eigenvector, gauge invariant or not.

*Proof.* The upper bound is that of the trial states. For the lower one write `H = Σ_p [2a + b - (b Q_p + (a/2) Σ_{e ∈ p} P_e)]`, since each link is in two plaquettes. Let `S = ½ Σ_{e ∈ p} P_e`; the four `P_e` commute, so `0 ≤ S ≤ 2`. Since `Q_p P_e Q_p = Q_p/q`, we have `Q_p S Q_p = (2/q) Q_p`. For positive operators `‖A + B‖ ≤ max(‖A‖, ‖B‖) + ‖A^{1/2} B^{1/2}‖`; with `A = bQ_p`, `B = aS` the last term is `√(ab) ‖Q_p S^{1/2}‖ = √(2ab/q)`. ∎

(Checked numerically for one plaquette and `ℤ_q`, `q = 2, …, 5`: the bound holds, with equality for `b = 2a`. The norm inequality is due to F. Kittaneh, as quoted by D. Popovici and Z. Sebestyén, J. Operator Theory 56 (2006).)

**Corollary (Lean: `LGT.GroupElement.excited_of_lt`, `LGT.GroupElement.excited_of_gt`).** In every gauge-invariant ground state, for every `L ≥ 2`, let `x = Σ_e ⟨1 - P_e⟩/L²` and `y = Σ_p ⟨1 - Q_p⟩/L²`.

* For `2a < b`: `x ≥ 2 - 2b/(√q (b - 2a))` and `y ≤ 2a/(√q (b - 2a))`.
* For `2a > b`: `x ≤ 2b/(√q (2a - b))` and `y ≥ 1 - 2a/(√q (2a - b))`.

*Proof.* `a x + b y ≤ min(2a, b)` in the ground state, and by the lower bound of the form `a' x + b' y ≥ min(2a', b') - √(2a'b'/q)` for **all** couplings. Take `a' = b/2, b' = b` for `x` and `a' = a, b' = 2a` for `y`. ∎

Where the energy is differentiable, `x` is its slope in `a` per plaquette (Hellmann–Feynman; not in Lean, where the statement is on `x` itself). So for a given accuracy `ε` the slope goes from above `2 - ε` to below `ε` in a window of the width `O(b/(ε√q))` about `a = b/2`. **This is a crossover that becomes sharp for `q → ∞`, for abelian and nonabelian groups. It is not a transition at finite `q`**: the slope could still be continuous.

## 3. A jump at finite `q`

**Does the counting survive the limit of small time steps?** Not as it is in the library, and yes with one change. `LGT.Potts.hasFewMixedCubes` gives a small probability to every cube with equal and unequal links. With a time step `Δ` a cube of the height `Δ` that stays mixed costs only `e^{-O(Δ)}`. The remedy is to look at the spins only at the times `nτ`, with a fixed `τ = K log q / a`. The law of the spins at these times, with the weight `Π_n ⟨s(nτ)| e^{-τH} |s((n+1)τ)⟩`, is a law on the torus `(ℤ/L)³` with finitely many values, `Δ` does not appear, and it is reflection positive in space (the coupling of two paths is of positive type) and in time (`e^{-τH}` has a square root). A cube is *mixed* in the sense of the library, `LGT.Potts.IsMixedCube`, if it has equal and unequal links, where a link in time is equal if `s_i(nτ) = s_i((n+1)τ)`.

**The counting.** Expand `e^{-uH}` in Poisson points: bridges with the rate `a` on the links and cuts with the rate `b/q` on the sites, with the weight `q^{#clusters}`. Cuts divide the time line of a site into segments. A segment without a bridge is a cluster by itself; call it `D`, and all others `O`. The number of clusters minus the number of cuts is the number of `O`-clusters minus the number of `O`-segments, and each `O`-cluster has at least two segments. So

*weight* `≤ q^{-n_O/2}`, `n_O` *the number of* `O`-*segments*: every end of an `O`-segment costs `q^{-1/4}`.

(Lines without any cut are apart; they matter only for the times below `O(log q/b)`.) What remains of the integrals over cuts in `D` and bridges in `O` is `exp(b|D| + a · overlap(O, O)) ≤ exp(max(2a, b) · volume - (a/2) · interface)`, the interface being that between `O` and `D` in space. By the chessboard estimate a mixed cube costs what a mixed cube **everywhere** costs, per cube. At a time with an equal and an unequal link at one site there is an interface, or two equal spins in `D` by chance (`1/q`), or two neighbouring `O`-segments with different colours, which has the same price as an interface. An interface ends after a time `t`, at the price `q^{-1/4} e^{-ct}`, or lasts to the next time `nτ`, at the price `e^{-cτ} = q^{-cK}`. A cube with ordered links in space at one time and disordered ones at the next has an end of an `O`-segment at each site. So a mixed cube has a probability of at most `C q^{-c}`, uniformly in `L`, for all `a/b` in a compact set.

**From there to a jump.** The rest is in the library for a law with this property (`LGT.Potts.HasFewMixedCubes`, `LGT.Potts.ordered_disordered_le`): in the box with `L` steps `τ` in time, up to a small probability nearly all links are ordered or nearly all are disordered. The slope of the free energy in `a` is the mean of the disordered links, up to small errors, and it is monotone. So it goes from nearly `2` to nearly `0` in a window of the width `O(1/L³)`. With the inverse temperature `u = Lτ` the free energy per area and time differs from `E₀/L²` by at most `O(log q/(τL))`, so its limit `L → ∞` is `e(a) = lim E₀/L²`, a concave function. Its slope is therefore at least `2 - ε` on one side of one point `a_c` and at most `ε` on the other side, `|a_c - b/2| = O(b q^{-1/2}/(1 - ε))` by section 2.

**Statement to aim at.** *For every `ε > 0` there is `q₀` such that for abelian `G` with `q ≥ q₀` elements there is `a_c`, `|a_c/b - 1/2| ≤ C q^{-1/2}`, with `e'(a) ≥ 2 - ε` for `a < a_c` and `e'(a) ≤ ε` for `a > a_c`.* This is a first-order quantum phase transition in the sense of the energy, in infinite volume and at zero temperature. By duality (the library has it for the thermal traces) it holds on the gauge-invariant states.

**Which version first?** Finite `L` with `u → ∞` first is the wrong order: at fixed `L` the ground state is unique as an eigenvector of the Potts model for all `a`, the crossing is avoided, and the law on a long cylinder has domain walls. The cube with `u ∝ L` avoids this and still gives the ground-state energy per area.

**What has to be built.** (1) The Proposition: done. (2) Reflection positivity of the law at the times `nτ`; the present `LGT.IsReflectedLaw` is for product kernels, so the marginal of a model with a small time step has to be taken. (3) The counting above for a small time step, uniformly in it: the main work, and the only place where an error could be hidden, in particular the combination of the entropy of the interfaces with the small powers of `q`. (4) The limit `L → ∞` and concavity. I expect (3) to be comparable with `Net/PottsCounting.lean` several times over.

## 4. What this does not give

* The `q²` levels with exponentially small distances for all `a < a_c`, one gapped ground state for all `a > a_c`, and both at `a_c`. Away from the transition by a fixed amount an expansion should do; up to it one needs the theory of Pirogov and Sinai, with metastable free energies, in continuous time. The theorem of C. Borgs, R. Kotecký and D. Ueltschi (Commun. Math. Phys. 181 (1996), abstract read) is of this type, for small quantum perturbations of a classical Hamiltonian. `P_e` and `Q_p` do not commute, but `‖P_e Q_p‖ = q^{-1/2}`, so the two families are nearly orthogonal, and a version of that theory should apply. I did not find it stated for this model.
* The rate at which `a_c(L)` converges, `q₀` of a realistic size, nonabelian groups (section 3 uses the dual spins).

## 5. Literature

Searches in December 2026; abstracts and the passages named here were read, not the whole papers.

* Classical Potts models with many colours have a first-order transition: R. Kotecký, S. B. Shlosman, Commun. Math. Phys. 83, 493 (1982) (abstract: also Potts gauge models), by reflection positivity; later by Pirogov–Sinai theory.
* *One* space dimension: the quantum random-cluster model of the quantum Potts chain has a discontinuous transition for every `q > 4`, H. Duminil-Copin, J.-H. Li, I. Manolescu, arXiv:1711.02338, theorem `thm:quantum`. Related are the chains with the interaction `-P^{(0)}`, M. Aizenman, B. Nachtergaele, arXiv:cond-mat/9310009, and the dimerization for large `n` by a contour expansion in continuous time, J. E. Björnberg, P. Mühlbacher, B. Nachtergaele, D. Ueltschi, arXiv:2101.11464 (abstract). The last method is the closest to section 4.
* *Two* space dimensions: the searches found no theorem on a first-order transition of the ground state for the quantum Potts model or for a gauge theory with a finite group of large order. This is no evidence that there is none; the method of section 3 is a standard one, and an expert might regard the result as expected.
