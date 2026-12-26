# The string of flux is metastable in every space dimension

Status: **in Lean on the torus**, `LGT.YangMills.exists_metastable_string_specialUnitary` (`LGTLean/Examples/StringLifetimeTorus.lean`), for `SU(N)`, `N ≥ 2`, every `D ≥ 1`, a string along an axis with `0 < r < L/2`, without a cutoff.
On a box the argument is on paper only. The case `D = 1` on an open chain is in `string_lifetime_chain.md`. That proof needs that the energy `Δ` of a change in a small set controls the sum of all
local changes, `excess ≤ 2 Δ`. For `D ≥ 2` this is false: a segment of the string of length `m` that is moved sideways by one has `Δ = 2 a C_F` and an excess that grows with `m`.

## 1. Setting and claim

`SU(N)`, `N ≥ 2`, on the torus `(ℤ/L)^D` or on a box, `D ≥ 1`, no cutoff of the representations,

`H = H₀ + Σ_e T_e + β Σ_p (tr U_p + h.c.)`, `H₀ = a Σ_e C(λ_e) + M Σ_v δ_v`,

`δ_v ≥ 0` the deviation of the number of quarks at `v` from the staggered filling, `T_e` the hopping, `‖T_e‖ ≤ const · θ`. Static charges `N` at `x` and `N̄` at `y = x + r e₁`, on the torus with
`r < L/2`. Let `S` be the set of the `r` links of the straight segment from `x` to `y`. The *reference* `Ω` has `δ_v = 0` everywhere, `N` on `S` and no flux elsewhere. `C_F` is the least nonzero value of
the Casimir operator, and `N` takes this value.

**Theorem.** There are `x₀, c > 0` and `v, K ≥ 0`, dependent on `N` and `D` only, such that for `|t_e|, |β_p| ≤ θ`, `0 < θ ≤ x₀ a C_F` and `M ≥ 0` there is a unit vector `Φ` in the sector of the static charges, for all colour vectors of the charges that are not zero, with the following properties. Let
`X = e^{-c min(M/(a C_F), a C_F/θ)}`.

* The mean of a gauge-invariant even operator `B` on a set `Y` of links and vertices differs by at most `K θ/(a C_F) |Y| ‖B‖` from its mean in `Ω`, and up to the time `s` it changes by at most `K (|Y| + 1)² θ s (1 + v θ s)^D X ‖B‖`.
* At the time `s` the mean number of quarks at a vertex, and the probability that a link has another representation than in the straight string, are at most `K (θ/(a C_F) + θ s (1 + v θ s)^D X)`.

The constants do not depend on `r` and `L`. The mass enters only through `X`. If `M` is not large compared with `a C_F`, the bound is of no use for times longer than `1/θ`.

**Only along an axis.** Between points that do not lie on one axis there are many shortest paths of the same energy, and a plaquette term moves the string from one to the next without a cost in `H₀`. The statement is false there for this `Ω`.

## 2. Lemma 1: small changes cost energy

**Lemma 1.** Let `X` be a set of links and vertices with `a C_F (|X ∩ S| + 1) ≤ M`, and let `g = a C_F`. Let `ξ`, `ξ'` be configurations of labels (`λ`, `δ`) of gauge-invariant states with the given static charges that agree outside `X`, and let
`ξ` have the labels of the reference inside `X`. **Outside `X` they are arbitrary.** Then in `ξ'` the links of `S ∩ X` carry nontrivial representations of the Casimir number `C_F` and the other links in `X` are trivial, as are the deviations `δ`, or `H₀(ξ') - H₀(ξ) ≥ g`.

*Proof.* Outside `X` nothing changes. If `δ_v ≥ 1` for some `v ∈ X`, the mass term grows by at least `M`, and the electric energy decreases by at most `a C_F |X ∩ S|`.

Let `δ = 0` in `X`. The empty and the full vertex are singlets of `SU(N)`, so the matter at each vertex has the same charge under the centre `ℤ_N` in `ξ` and `ξ'`. Let `k_e ∈ ℤ_N` be the charge of `λ_e` under the centre. The Gauss law at `v`,
for the elements of the centre, says that the divergence of `k` at `v` is the charge of the matter and of the static source there. So `j = k(ξ') - k(ξ)` has no divergence, and it vanishes outside `X`.

Suppose that `ξ'` has `m ≤ |X ∩ S|` nontrivial links in `X`; otherwise the energy in `X` is at least `a C_F (|X ∩ S| + 1)`. We show `m = |X ∩ S|`, and that the nontrivial links are those of `X ∩ S`. The total `w ∈ ℤ_N` of `j` through the links in the direction `e₁`
between the planes `x₁ = i` and `x₁ = i + 1` does not depend on `i`.

*Case `w = 0`.* In a slice whose link of `S` is in `X`, the charges `k(ξ')` of the links in `X` add up to one, so at least one of these links is not trivial. There are `|X ∩ S|` such slices, so each has exactly one nontrivial link, and there is no other in `X`. Suppose that the nontrivial link `e'` of a slice is not
the link `e` of `S`. Then `j` is not zero on `e'` and is zero on all links that are not in the direction `e₁`. No divergence at the ends of `e'` then requires the same value of `j` on the next link of the line of `e'`, and so on around the torus. In a slice outside the segment between `x` and `y` this is a nontrivial link of `ξ'` in `X`, which was excluded.

*Case `w ≠ 0`* (torus). Every slice has a link in `X` on which `j ≠ 0`. In the `L - r` slices without a link of `S` it is a nontrivial link of `ξ'`. So `m ≥ L - r > r ≥ |X ∩ S|`, a contradiction.

So the energy in `X` is at least that of `X ∩ S`, with equality only if all these links have the Casimir number `C_F`. If one of them has a representation other than `N`, this is excluded by Schur's lemma, see Lemma 2. ∎

Neither the distance from `C_F` to the next Casimir number nor the uniqueness of `N` among the representations with this number is used.

Remarks on the points that could go wrong.

* *Flux outside `X` that merges with the string* (`N ⊗ adj`), and *vertices with static charges*: only the difference `j` enters, and only the centre. The example of the chain (`N → 6̄` next to a link with adjoint flux) has `ΔH₀ > 0`, and only its *excess* was too large. No condition on the links at `x` and `y` is needed.
* *Flux that winds:* `r < L/2` is enough, there is no condition `|X| < L`.
* Only one element of the centre is used, that acts in `N` as a number different from one. In Lean this is `LGT.YangMills.MatterSites.isConservedFlow_charge` and `LGT.IsStraightString.card_lt`.
* On a box `w = 0`, and a line that ends on the boundary has a divergence there. This case is not in Lean.

## 3. Lemma 2: the reference inside `X` has to be a state, not a set of labels

For the chain the projection `P_X` on the reference *labels* in `X` was used, with `P_X A P_X = c P_X` on the gauge-invariant states. **For `D ≥ 2` this is false.** Let `v` be a vertex between two links of `S` that are both in `X`, and let a link at `v` outside `X` carry the adjoint representation. Then the two links of the string can be coupled at `v` to the adjoint
representation instead of a singlet, and a gauge-invariant operator on `X` can have different values on the two couplings. It does not help to ask that `X` contains all links at such vertices: the recursion forms unions of sets that meet, and in a union there can be a new vertex between two links of the string whose other links are missing.

**The repair.** Let `Π_X` be the projection on the reference labels in `X` **and on the singlet of the two colours at every vertex between two links of `S ∩ X`**. It is local, even and gauge invariant, `Π_X Ω = Ω`, and `Π_Z Π_X = Π_Z` for `X ⊆ Z`.

**Lemma 2.** Let `A` be a gauge-invariant even operator on `X`. Then (i) `Π_X A Π_X = c Π_X` with a number `c`; (ii) every vector in the range of `(1 - Π_X) A Π_X` on the sector has labels in `X` that differ from those of the reference, so by Lemma 1 its energy is higher by at least `g` if `X` is small.

*Proof.* A gauge transformation at `v` is the product of an operator on `X` and one outside `X`. `A` commutes with both, so it commutes with the rotations `R_v` of the links and of the matter *in `X`* at `v`. The range of `Π_X` in the states on `X` is the tensor product over the intervals of `S ∩ X` of the colours
at their two ends, `N` and `N̄`. The end vertices of different intervals are different, since a vertex between two links of `S ∩ X` is not an end. So this space is irreducible under the rotations at all ends, and Schur's lemma gives (i). A static charge does not matter, since no operator acts on it: `x` and `y` are always ends.
(ii) `A` preserves the total colour under `R_v`, which is zero at the vertices between two links of the string. A vector in the range with the reference labels has therefore singlets at these vertices and lies in the range of `Π_X`. ∎

`S ∩ X` need not be an interval for `D ≥ 2`, also if `X` is connected. The proof does not use it.

## 4. The recursion

Let `H₀ = Σ_b h_b` be a sum of commuting energies of single sites, unbounded, and `V = Σ_X V_X`, `Σ_{X ∋ z} e^{κ₀ |X|} ‖V_X‖ ≤ J`. For a small `X` let `V_X^{od} = (1 - Π_X) V_X Π_X + h.c.` and
`A_X = F(h_X) (1 - Π_X) V_X Π_X - h.c.`, with `h_X = Σ_{b ∈ X} h_b`, `E_X` its value in the reference, and `F(E) = 1/(E - E_X)` for `E ≥ E_X + g`, zero otherwise. Then `‖A_X‖ ≤ 2 ‖V_X‖/g`, and `[H₀, A_X] = V_X^{od}` on the sector, exactly. `H₀` enters only here. The unitary operators are exponentials of bounded operators, and
`e^{A} H₀ e^{-A} - H₀` is bounded.

In Lean (`Reduction/{UnboundedSplitting,GappedReference,GappedReferenceState}.lean`): `LGT.IsGappedReference` with the conditions of Lemmas 1 and 2, and `LGT.IsGappedReference.exists_state`: for `J ≤ κ₀ g / 2400` there is a unitary `U` such that `Φ = U* Ω` satisfies `H Φ = E Φ + D Φ`, `‖[D, B]‖ ≤ 54 J e^{-κ₀ min(n₀, g/J)/4800} |Z| ‖B‖` for `B` on `Z`, and `‖U B U* - B‖ ≤ 16 (J/g) |Z| ‖B‖`. The Lean statement asks only for `|e_Z - E_Z| ≥ g`, a change of the energy of either sign, and lets the small sets be restricted to a family closed under unions of sets that meet; both are used in [`frozen_mesons.md`](frozen_mesons.md).

What is left of `V_X` is a multiple of the identity on the range of `Π_X`, and is bounded by `3 ‖V_X‖`. It does not become smaller. The terms `V_X^{od}` of the next step are bounded by `C (J/(g δ))` times the present ones if the decay rate is lowered by `δ`. With `δ` a large multiple of `J/g` they are halved, and `κ₀/(2δ)`, a number of order `g/J`, of such steps are possible. The terms on
sets that are not small have the bound `J e^{-κ₀ |X|/2}`. So `U H U* Ω = E Ω + (Σ_X G_X) Ω`, `Σ_{X ∋ z} e^{κ |X|} ‖G_X‖ ≤ C J e^{-c min(n₀, g/J)}`, `n₀` the size of the largest small sets, of order `M/(a C_F)`. The dynamics of local observables in `Φ = U* Ω` is that of the chain, with balls of volume `(1 + v J t)^D`.

**Relation to the library.**

* `LGT.PatternGap.exists_referenceState` cannot be used with other energies: its condition `change` bounds the excess of the energies `ω_b h_b` that form `H₀` itself, and `vacCut` projects on labels.
* `ManyBody.LocalSplitting` (`LGTLean/Net/LocalSchriefferWolff/Iteration.lean`) has the recursion and all its bounds for linear maps `𝒟_X`, `𝒮_X` that may depend on the set `X`. The relation `[𝒟_X(V), H₀] = 0` is not needed for them (`ManyBody.LocalBlockSplitting`). The maps are here `𝒟_X(V) = V - V^{od}`, `𝒮_X(V) = ± A_X` for small `X`, and
  `𝒟_X(V) = V`, `𝒮_X(V) = 0` for the others. The file has `H₀` as an element of the algebra; the conjugation of an *unbounded* `H₀` is `LGT.isEquivalent_rotation`.
* `LGT.PatternGap.norm_inner_localDynamics_sub_le` gives the dynamics.

## 5. In Lean, and open

| Step | File |
|---|---|
| The recursion with an unbounded `H₀`, the state and its dynamics | `Reduction/{UnboundedSplitting,GappedReference,GappedReferenceState,GappedReferenceDynamics}.lean` |
| The flow of the charge and the count of the slices | `Gauge/Lattices/StraightString.lean`, `Models/YangMills/TorusString.lean` |
| The projection on labels and singlets, Schur's lemma at the ends | `Models/YangMills/{PartialRotation,PartialRotationSchur,ColourConfig,ReferenceSpace,StringSpace,StringProjection}.lean` |
| The conditions of the recursion for the string, any compact group and lattice | `Models/YangMills/StringGappedReference.lean` (`LGT.YangMills.MatterSites.isGappedReference_string`) |
| The bare string with its static charges | `Models/YangMills/StringState.lean` |
| The theorem on the torus and `SU(N)` | `Examples/StringLifetimeTorus.lean` |
| A state of less energy | `Examples/MetastableStringTorus.lean` |

Open: a box with `D ≥ 2` in Lean, a quench from the bare string, the mean electric energy, an upper bound of the lifetime, and the time scale for charges that are not on one axis.

**The long string is not the lowest state.** `LGT.YangMills.exists_metastable_string_torus` (`Examples/MetastableStringTorus.lean`): for even `L` and a staggered filling, `θ ≤ x₀ a C_F` and `θ ≤ x₀ M`, there is a unit vector `Ψ` in the sector of the metastable string `Φ` with
`⟨Ψ, H Ψ⟩ ≤ ⟨Φ, H Φ⟩ - (r (a C_F - K₁ θ) - 2 M - 2 a C_F - K₁ θ)`. The upper bound is `LGT.YangMills.MatterSites.exists_screened_family`, the lower bound `LGT.YangMills.IsMetastableString.le_energyForm`.
