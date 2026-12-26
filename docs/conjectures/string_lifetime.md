# The lifetime of a string between two static charges

Status: paper check before a formalization. Of this note two things are in Lean: the general theorem on a reference state that need not have the least energy
(`LGT.PatternGap.exists_referenceState`, `LGTLean/Reduction/ReferenceRecursion.lean`), with the repair of section 2(a), and item 3 of section 4 for a finite gauge group
(`LGT.FiniteGroupFermion.exists_dressing_quarkNumber`). Nothing on `SU(N)` is. The aim as first stated, a time `exp(c M/(a C_F))` for
every `D`, is supported in `D = 1` only. In `D ≥ 2` the condition on the energies fails, and the aim should be changed (section 4).

## 1. Setting

`SU(N)`, `N ≥ 2`, `H = a Σ_e E_e² + M Σ_v δ_v +` hopping `+` plaquettes, `|t_e| ≤ θ`, `|β_p| ≤ K θ`, `θ ≤ x₀ a`, `M ≥ y a C_F`. Static charges
`N` at `x` and `N̄` at `x + r e_1`. Reference: `δ_v = 0` everywhere, the representation `N` on the segment, no flux elsewhere. Units below:
`a C_F = 1`, `μ = M/(a C_F)`. The *excess* is the sum of the absolute changes of all energies, `Δ` the change of the energy.
The general theorem (`LGT.PatternGap.exists_falseVacuum`) asks for `excess ≤ 2 Δ` for the configurations that a creator on a small set reaches.

## 2. The three questions

**(a) Colour: one state among the gauge-invariant ones, not one configuration.** At every vertex of the segment the invariant tensor is
unique, so on the gauge-invariant space the reference is one state. But it is not a function of one configuration: every link of the segment
has `N²` colour states. A gauge-invariant operator on a set `X` that contains two links at `v` can distinguish their singlet from their adjoint. So
`P_X A P_X = c P_X` holds on the gauge-invariant states only, and not on the whole space. The field `IsVacuumSpace.const` is false as it stands.
Repair: replace the projection `P_X` on the label by its product with the singlet projections at the vertices of the segment between two links
of `X`. These commute with the operators on `X` if all links at such a vertex are in `X`, or if the other links there carry no flux; the class of
the supports has to be chosen accordingly. This is a change of the general files, not only of the model. For an abelian group with one
state for each flux there is no such problem.

**(b) The energies.** Let `R` be the set of the links of the segment whose flux is removed. All other changes cost energy, since `C_F` is
the smallest non-zero Casimir. So `excess = Δ + 2 |R|` exactly, and `excess ≤ 2Δ` is `2 |R| ≤ Δ`.

- *With quarks.* The total charge modulo `N` is zero, so a vertex with a charge different from zero modulo `N` is not alone: `Σ δ_v ≥ 2`. Then
  `Δ ≥ 2μ - |R|`, and `2 |R| ≤ Δ` holds for `3 |R| ≤ 2μ`. This contains breaking at several places, and a quark at `x` or at `y`: a static charge
  without flux at its site needs a quark there, and the piece that is removed has a second end.
- *Without quarks*, `D = 1`, open chain. The flux cannot change its class modulo `N`, `R` is empty, and `excess = Δ`.
- *Without quarks*, `D ≥ 2`. **The condition fails.** A staple moves `ℓ` links of the segment sideways: `ℓ` links are removed and `ℓ + 2` are added.
  `Δ = 2` for every `ℓ`, and the excess is `2ℓ + 2`. The cost is at the two corners, not at every changed link. The quotient is `ℓ + 1`.

**(c)** In `D = 1` a creator on at most `2μ/3` links of the segment never reaches a configuration of lower or equal energy. In `D ≥ 2` this
holds for the bare energies as well, `Δ ≥ min(2, 2μ - |R|)`, but not after the first corrections in `θ`, see section 3.

## 3. Why this is not only a defect of the method

The straight string and the one that is moved sideways have the same bare energy for each link. The corrections of second order decide,
and they depend on the couplings near the string. Take no hopping, and `β_p = 0` for the plaquettes that contain a link of the line
of the segment, `β_p = Kθ` for the others. A plaquette `β (W + W*)` without flux lowers the energy by `β²/(2 a C_F)` for `N ≥ 3`. If one of its links carries
the representation `N`, it lowers it by

`(β²/a) [ N^{-2}/(2C_F) + (1 - N^{-2})/(N + 2C_F) + ((N+1)/2N)/(C_S + 2C_F) + ((N-1)/2N)/(C_A + 2C_F) ]`,

`C_S = (N-1)(N+2)/N`, `C_A = (N+1)(N-2)/N`. For `N = 3` this is `0.393 β²/a` against `0.375 β²/a`; it is larger for all `N` from 2 to 8 that were computed
(for `N = 2`, where `W = W*`, with the corresponding formula). So plaquettes attract the string, and moving `ℓ` links away from the line
gains an energy of the order of `ℓ β²/a` at a fixed cost of about `4 a C_F`. For `ℓ` of the order of `(a/θ)²` the moved string has the lower
energy, for every mass, also for `M = ∞`. For such couplings a lifetime of the straight string that grows with `M` alone, at fixed `θ/a`, is not to be expected.
This is an argument with energies in second order, not a proof that the string moves.

With uniform couplings the string positions are equivalent in the bulk (translation by one site, charge conjugation, and a reflection along
the axis preserve the mass and map the string to its neighbour). The straight string is then expected to be stable in the sector without
quarks. But this is a problem with many equivalent patterns, whose number grows with the volume, and not one with a
single reference configuration.

## 4. Statements that can be expected

1. **`D = 1`, any couplings with `|t_e| ≤ θ`, open chain:** lifetime `exp(c M/(a C_F))`, uniform in `r` and `L`, in the form of the first aim. Needs
   the repair of (a).
2. **`D ≥ 2`, any couplings:** lifetime `exp(c min(M/(a C_F), a/θ))`. Take as small the sets with at most `ℓ₀` links of the segment, `ℓ₀` a small multiple
   of the minimum. Then `excess ≤ (ℓ₀ + 1) Δ`, and the terms of relative size `θ/a` are still paid if `ℓ₀ θ/a` is small. The general
   theorem has to be proved with a constant `k` in place of 2 and with a smallness condition that is linear in `1/k`; that the condition is linear has not been checked in
   the grading step. Section 3 allows at most `(a/θ)²` in the second entry.
3. **The string may move but does not break.** For a time `exp(c M/a)` and in every `D` the density of quarks stays small, with any
   couplings, if the start has no quarks. This is conservation of a dressed number of quarks. **Proved for a finite gauge group**, on the
   torus and uniformly in the volume: `LGT.FiniteGroupFermion.exists_dressing_quarkNumber` in `Models/FiniteGroupFermion/QuarkNumber.lean`. The state that is
   prepared is `Y* ψ`, with `ψ` any state without quarks and `Y` a unitary that differs from the identity by the order `J/M` in the local observables; it is not the bare
   state `ψ`. The local strength `J` contains the bound of the electric energy of a link, so the exponent `M/J` depends on the cutoff if the finite
   group, or a truncation, stands for a compact group. The untruncated compact group is **open**: the electric energy is unbounded, and a hopping term at
   a link with a large representation changes the energy by an amount that is comparable with `M`, so the theorems for bounded local terms do not apply.

**Contrast with the ground state.** For the same static charges the least energy should be at most `E₀ + 2M + const`, uniformly in `r`: apply to the ground state
without static charges, near `x` and near `y`, the gauge-invariant operators that screen each static charge with one quark, and bound the commutator with `H`.
The norm of the resulting state must be bounded from below, which at strong coupling follows from the density of the ground state. A string
of `r` links has an energy of at least about `r a C_F (1 - ε)`. Not written out.

## 5. Literature

A short search, no claim of completeness and none of priority. Real-time string breaking is studied by numerical and approximate methods, for
example arXiv:1505.04441 (non-abelian, `D = 1`). No rigorous lower bound of a breaking time in a lattice gauge theory was found.
