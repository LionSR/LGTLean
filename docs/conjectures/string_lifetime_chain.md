# The string on a chain: metastable, although not the lowest state

Status: **the lifetime is proved in Lean**, for `SU(N)`, `N ≥ 2`, `D = 1`, without a cutoff: `LGT.YangMills.exists_isLongLivedString_specialUnitary`
(`LGTLean/Examples/StringLifetime.lean`), with the general form `LGT.YangMills.MatterSites.exists_isLongLivedString` for compact groups with matrices of determinant one and
static charges in any irreducible representation that is not trivial. **Lemma 3, that the string is not the lowest state for a large distance, is proved in Lean as well**, for a staggered filling: `LGT.YangMills.exists_metastable_string`
(`LGTLean/Examples/MetastableString.lean`). The remark on the mean electric energy is a paper argument.

In Lean:

- Lemma 1 with the supports of section 2: `LGT.YangMills.MatterSites.isReference_string` (with Lemma 2, `exists_const_string`);
- the state `Φ`, its closeness to the bare string and the remaining local terms: `LGT.YangMills.MatterSites.exists_dressed_string`;
- the time evolution: the observables are even **and gauge invariant** (`LGT.YangMills.MatterSites.gaugeNet`). The projection on the sector of the static charges is not a local operator, and only
  operators that commute with the gauge transformations commute with it. The mean number of quarks at a vertex and the probability of a representation on a link are of this kind.

- the energy: `⟨Φ, H Φ⟩ ≥ E₀ + r (a C_F (1 - K θ/(a C_F)) - 4 N θ)` for every lower bound `E₀` of the energies of all states
  (`LGT.YangMills.MatterSites.IsLongLivedString.le_energyForm`). It follows from a bound for every finite lattice, with plaquettes
  (`LGT.YangMills.MatterSites.le_energyForm_links`): the links of the string are moved to the state without flux one after the other. This replaces the
  part of Lemma 3 that needs the operators `V_X`;
- the state with two screened charges: `LGT.YangMills.MatterSites.exists_screened_family` (`LGTLean/Examples/ScreenedCharges.lean`), for every finite lattice, with plaquettes. Its energy is at most
  `E₀ + |m_x'| + |m_y'| + a C_F (|p₁| + |p₂|) + 4 N τ + δ`, with the hole at `x'`, the fermion at `y'`, paths `p₁`, `p₂` from the static charges to them, the sum `τ` of the hopping amplitudes
  at `x'` and `y'`, and any `δ > 0`. Here `E₀` is a lower bound of the energies of all states whose idle factors are in their idle states. The trial state is not the one of the proof in section 3: creation operators act on a state with an energy near the least one.

## 1. Setting

An open chain with the vertices `1, …, L`, links `e = (v, v+1)`, no plaquettes, no cutoff of the representations.
`H = a Σ_e C(λ_e) + M Σ_v δ_v + Σ_e T_e`. Here `λ_e` is the representation on the link `e`, `C` the quadratic Casimir, `C_F = C(N)` its smallest value
that is not zero, `δ_v` the number of quarks (deviation from the staggered filling), and `T_e` the hopping, with `|t_e| ≤ θ`. Static charges `N` at `x` and `N̄` at
`x + r`, with idle colour factors that no operator acts on. Let `μ = M/(a C_F)`. All operators below are even, gauge invariant and local.
The *reference* has `δ_v = 0` at all vertices, `N` on the links of the segment `S` between `x` and `x + r`, and no flux elsewhere. Up to the idle colours at the
static charges it is one state `Ω`.

## 2. Small changes cost energy

**Lemma 1.** Take a gauge-invariant state with sharp `λ_e`, `δ_v`, and let `R` be the set of the links of `S` with `λ_e ≠ N`. Let `Δ` be the change of the energy in units of `a C_F`
from the reference, and let the *excess* be the sum of the absolute changes of all energies, where the energy of a link of `S` is counted separately for `λ_e = N` and for
`λ_e ≠ N`. Then `excess = Δ + 2 |R|`. If `R` is not empty, then `Σ_v δ_v ≥ 2` and `Δ ≥ 2 μ - |R|`. So `excess ≤ 2 Δ` for `3 |R| ≤ 2 μ`.

*Proof.* A link in `R` loses the energy 1 of `N` and gains `C(λ_e)/C_F ≥ 0`. All other changes are not negative. This is the first statement. Let `e ∈ R`. If all vertices to
the left of `e` had `δ_v = 0`, they would carry colour singlets, and the flux on `e` would be the one that comes from the left end of the chain and from `x`, that is `N`. So there is a quark to
the left of `e`, and in the same way one to the right. Hence `Σ δ_v ≥ 2`, and `Δ ≥ 2 μ - |R|`. For `3 |R| ≤ 2 μ` this gives `Δ ≥ 2 |R|`. ∎

The separate count for `λ_e = N` is necessary: `N̄` has the same Casimir, and with it alone the reference could not be told from a string with the opposite flux on some links.

**The supports.** The general theorem uses Lemma 1 for a change inside a set `X`, with *any* state outside `X`, not only the reference. So `X` has to be a connected set of links
with all their ends, and **if `X` contains a vertex with a static charge, it has to contain both links at this vertex**. Otherwise the statement is false: let the link
to the left of `x` be outside `X` and carry the adjoint representation. Then the first link of the string can change from `N` to another representation in `N ⊗ adj` without any quark. This raises the electric energy
of this link by less than the excess requires, for example for `N = 3` and the representation `6̄`, where the excess is `7/2` and `Δ = 3/2`. With both links in `X` the representation just outside `X` is fixed by the reference at
the ends of `X`, and the proof of Lemma 1 applies inside `X`. The terms of the Hamiltonian at `x` and at `x + r` get the larger supports; this changes the constants only.

**Lemma 2 (one state).** Let `A` act on a set `X` as above, and let `P_X` project on the reference
values in `X`. On the gauge-invariant states with the given static charges `P_X A P_X = c P_X`.

*Proof.* The links of the string in `X` form one interval. At every vertex between two of them the matter is a singlet, so the two links form a singlet there. What is left are the colour
indices at the two ends of the interval, that is the irreducible space `N ⊗ N̄` of the rotations at the two end vertices. The matrix elements of `A` do not depend on the state outside `X`, so
they can be computed with no flux there. Then the rotations at the end vertices act on `X` only, and `A` commutes with them. So `P_X A P_X` is a scalar by Schur's lemma. ∎

Lemma 1 for the sets `X` with fewer than `n = ⌊2 μ/3⌋` links and Lemma 2 are the conditions of the general theorem. They hold for every `r`: only the size of `X` enters.

## 3. The string is not the lowest state

**Lemma 3 (resonance).** There are constants `x₀, C`, which depend on `N` only, such that for `θ ≤ x₀ a`, `r ≥ 3` and

`r (a C_F - C θ) > 2 M + 2 a C_F + C θ`

there is a gauge-invariant state with the same static charges and a mean energy below the one of the dressed string `Φ` of section 4.

*Proof.* Let `U` be the unitary of the general theorem and `Φ = U* Ω`. Let `B` be the state without flux in the bulk of the segment where each static charge is screened by one quark: at its own vertex, or, if the
staggered filling there does not allow the conjugate charge, at the next vertex of the segment, with flux on the link between them. So the bare energy of `B` is at most
`2 M + 2 a C_F`, and the bare energy of `Ω` is `r a C_F`. Take `Φ' = U* B`. The sum of the bare energies and the dressed interaction is
`U H U* = H₀ + Σ_X V_X`, with bounds that decay with the size of `X` and have the size `C θ` for each link, in relation to the energy in `X`. The states `B` and `Ω` agree outside
`S`, so only the sets that meet `S` contribute to the difference, and their sum is at most `C θ (r + 1)`. ∎

The interaction changes the energy of the string by an amount of the order of at most `r θ`. The lemma compares two states. It does not say what the ground state is.

## 4. The theorem

The form in Lean is explicit in the time: in place of 2 and 3 the bounds are `K (|X| + 1)² θ t (1 + θ t) e^{-2 M/(3 a C_F)} ‖A‖` and
`K (θ/(a C_F) + θ t (1 + θ t) e^{-2 M/(3 a C_F)})` for all `t ≥ 0`, and `A` is gauge invariant and even. Its only conditions are `θ ≤ x₀ a C_F` and `M ≥ a C_F/4`.

There are `x₀, y₀, c, C > 0`, which depend on `N` only, such that for `θ ≤ x₀ a`, `M ≥ y₀ a`, all `L`, all `r` and all positions of the string there is a unit vector `Φ`, gauge invariant
with the given static charges, with

1. `|⟨Φ, A Φ⟩ - ⟨Ω, A Ω⟩| ≤ C (θ/a) |X| ‖A‖` for every bounded `A` on `X`;
2. `|⟨Φ, A(t) Φ⟩ - ⟨Φ, A Φ⟩| ≤ C_X ‖A‖ e^{-c M/(a C_F)}` for `|t| ≤ a^{-1} e^{c M/(a C_F)}`;
3. so up to this time, at every vertex the mean number of quarks is at most `C (θ/a + e^{-c M/(a C_F)})`, and at every link the probability of a representation other than that of the
   reference has the same bound.

*Proof.* The remaining terms of the general theorem have the size `e^{-(κ₀/8) n}` with `n = ⌊2 μ/3⌋`. In a state that is an eigenvector up to such local terms a local observable
changes slowly. The volume of the light cone grows linearly in the time, so the exponent `c` is smaller than the one of the terms. ∎

**The start is `Φ`, not the bare string.** `Φ` is an eigenvector up to local terms that are exponentially small in `M/(a C_F)`. A quench, that is a start in the bare string `Ω`, is not covered: `Ω` differs
from `Φ` by the order `θ/a` at every site, and nothing is said about the later motion of these differences.

Together with Lemma 3: for `r` larger than about `2 M/(a C_F)` the string is **not the lowest state, and still lives for a time `e^{c M/(a C_F)}`**. To break it, a change on at least `2 μ/3` links at once is necessary.

**No counterexample was found.** The exponent is a lower bound. The quantity `2 μ/3` comes from `excess ≤ 2 Δ`; energetically a cut without a barrier needs `2 μ` links.

**The mean electric energy** is an unbounded observable, and 2 does not contain it. Expected: the mean of `a C(λ_e)` stays within `O(θ)` as well. Only `T_e` changes `λ_e`, and by steps with
`|C(λ') - C(λ)| ≤ c (1 + C(λ))^{1/2}`. So the mean `m₂(t)` of `(1 + C(λ_e))²` satisfies `m₂(t)^{1/4} ≤ m₂(0)^{1/4} + c θ |t|`. With 2 for the projections on `C(λ_e) ≤ K` and `K = e^{c' μ}` the
large representations contribute at most `m₂(t)/K`. **To be checked:** that `m₂(0)` is bounded in `Φ` uniformly in `L` and `r`. The general theorem gives bounds that are linear in the energy, not quadratic.

## 5. What is missing for Lean

- The mean electric energy, see section 4.
