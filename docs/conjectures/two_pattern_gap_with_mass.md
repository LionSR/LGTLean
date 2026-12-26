# The gap above two patterns with a small mass

Status: the general theorem is proved in Lean (`LGT.PatternGap.exists_vacuum_transform`, `LGT.PatternGap.exists_vacuum_isGappedGroundSpaceOn`, `LGTLean/Reduction/VacuumPairGap.lean` and `VacuumPairStates.lean`): one ground state with a gap of the order of `min(J, μ|𝔼|)`, or two low states in a small volume, for a vacuum and a false vacuum that a symmetry of the terms exchanges up to the mass. The conditions on the energies are asked only for a class of sets of sites, for the lattice model the connected sets that contain a vertex: a set of links carries no mass, and on a set of two distant parts one may show the vacuum and the other the false vacuum at a very small energy. (A first version in Lean asked them for every finite set, which the model does not satisfy.) Quarks with a small staggered mass satisfy its hypotheses: `LGT.YangMills.exists_lowStates_torus_mass` (`LGTLean/Examples/MassiveVacuumTorus.lean`), for `SU(N)`, `N ≥ 3`, on the torus `(ℤ/L)^D` with even `L ≥ L₀`, `θ ≤ x₀ a` and `0 < m ≤ x₀ θ`, `x₀` and `L₀` independent of the mass: one ground state with a gap of at least `(1 - ε) min(2D N j, m N L^D)`, or the vacuum and the false vacuum below everything else, and for every such mass at least one of the two. In that ground state every vertex has nearly the density of the pattern, so that the staggered density jumps at `m = 0`: `LGT.YangMills.exists_firstOrderTransition_torus` (`LGTLean/Examples/StaggeredTransition.lean`). The area law for `D = 2`, uniform in the mass and the volume: `LGT.YangMills.IsQuarkLinkBasis.exists_areaLaw_mass_squareTorus` (`LGTLean/Examples/MassiveQuarkAreaLaw.lean`). Larger masses, `x₁ θ ≤ m ≤ m₁`, are covered by the light-quark theorem. Its Hamiltonian labels the states of a vertex with a negative mass by the holes; the two forms are unitarily equivalent by a permutation of the configurations (`LGT.YangMills.IsLinkBasis.exists_isGappedGroundStateOn_of_hole`, `LGTLean/Examples/StaggeredHoles.lean`). The three ranges together, zero included: `LGT.YangMills.exists_areaLaw_staggered_squareTorus` (`LGTLean/Examples/StaggeredAreaLaw.lean`), for couplings with an even period and with a constant that depends on `m₁`. The general theorem extends Theorem A of `two_pattern_gap.md` (Lean: `LGT.PatternGap.exists_gap`). Constants depend on the dimension, `N` and `κ₀` only and are not computed.

## 1. Statement

`H = H₀ + μ M + Σ_X V_X`, `μ ≥ 0`, with `H₀ = Σ_b h_b`, `h_b ∈ {0} ∪ [J, ∞)`. The common zeros of the `h_b` with `I_b ⊂ X`
are two patterns `A_X`, `B_X`. `M = Σ_s m_s`, `0 ≤ m_s ≤ N`, `m_s = 0` on `A`, and `m_s ≥ 1` on `B`. (With the staggered mass one takes
`m_s = |n_s - n_s(A)|`.) The terms are small, `‖V‖_{κ₀} ≤ a` relative to the energy, and for `|X| < n₀`

`P_X V_X P_X = c_X P_X - d_X P^B_X`, `Σ_{X ∋ s} e^{κ₀|X|} |d_X| ≤ a μ`.  (1)

So the terms may distinguish the patterns, but in proportion to `μ`. Section 3 says how (1) is kept.

**Claim.** For `a ≤ a₀` there are a unitary `U` and a number `E`, with `η = C J |𝔼| e^{-κ₀ n₀/2}`, such that

`U H U* ≥ E + (1 - C a)(H₀ + μ M) - η`, and `‖(U H U* - E) 1_A‖ ≤ η`.

- If `μ|𝔼| ≥ cJ`: one ground state, no `η`, and a gap of at least `(1 - C a) min(Δ₀, μ M(B))`. It does not close as `μ → 0` at fixed `μ|𝔼| ≥ cJ`.
- If `μ|𝔼| < cJ`: two low states, and `E_B - E_A = (1 + O(a)) μ M(B) + O(η)`; all others at `(1 - C a) Δ₀ - η`.
No upper bound of `μ/J` is used in this abstract form; see section 4.

## 2. The point that needs care, and its solution

**The naive scheme fails.** From pattern `A` the denominators are `E(λ) + μ M(λ) ≥ E(λ)`. From pattern `B` they are
`E(λ) - μ (M(B) - M(λ))`: a droplet of `A` in `B` with radius `R ~ J/μ` costs nothing, and the denominator vanishes.
This is real: `B` is a false vacuum and need not be close to an eigenvector in a large volume. So `B` must not be block-diagonalized at all scales.

**Solution: the low patterns depend on the scale.** Let `Ê_X = E_X + μ M_X`. Call `X` small if `2 N μ |X| ≤ J`, and large otherwise.

- `X` small: both patterns are low. The denominators from `B` are at least `E(λ) - Nμ|X| ≥ E(λ)/2`.
- `X` large: only `A_X` is low. On `B_X` one has `Ê_X ≥ μ|X| > J/(2N)`, so `B_X` is an excited state like the others, and
  operators that do not vanish on it are still bounded relative to `Ê_X`. Creators from `B_X` are not removed.

**The linear equation without loss** (2.3 of the old note). Diagonal part of the interaction: `V^d_Y`, which vanishes on the low patterns of `Y`,
and, for small `Y`, `D_Y = -d_Y P^B_Y`. Creators on `Z = X ∪ Y`:

1. `Z` large, initial state `A`. Outside `X` the state is `A`, with no energy. `V^d_Y` after `O_X` costs `[V^d_Y] Ê_Y(λ)`, and `Σ_Y` of this is at most
   `C a Ê(λ)`. `D_Y` after `O_X` is not zero only if all of `Y` shows `B` in `λ`, so `Σ_Y |d_Y| ≤ a μ M(λ)`. Both are paid by the denominator `Ê(λ)`.
2. `Z` small. Then `X` and `Y` are small, and `V^d_Y` vanishes on both patterns. From `A` as in 1. From `B`: `V^d_Y` as before, with
   `Ê_Y(λ) ≤ E_Y(λ) + Nμ|Y|` and `Nμ|Y| ≤ J/2 ≤ E_Y(λ)/2`. `D_Y` meets `X` with total weight at most `a μ |X| ≤ a J`: paid by `E(λ) ≥ J`.
   **Here `|X|` is harmless because `X` is small.**

So the contraction has the constant `C a`, at the same `κ`. The quadratic step 2.5 does not change: products and commutators use only the bound
relative to `max(Ê, J)`, not the patterns. What is new in `P_Z T_Z P_Z`: for small `Z` as in (1); for large `Z` it is the number `⟨A|T|A⟩`, and the column
of `B_Z` goes to `V^d_Z`, with a factor at most `2N`.

**The remainder.** (1) can fail only for `|X| ≥ n₀`, and only if `X` is small (for large `X` there is one low pattern, and `P_X T P_X` is a number). So there is
no `η` at all if `2Nμ n₀ > J`.

## 3. Why the differences `d_X` stay proportional to `μ`

`C` exchanges the patterns and `C M C = M(B) - M` if `m_s + C m_s C` is constant (true for `|n_s - n_s(A)|` and `n_s → N - n_s`). For small `X` the construction is symmetric
under `μ → -μ` together with `C`: if `T` belongs to `μ`, then `C T C` belongs to `-μ`. Let `δT = T - C T C`. The diagonal elements of `T_X` on `A_X` and `B_X`
differ by the element of `δT_X` on `A_X`, so `|d_X|` is at most the size of `δT_X`.
Assume at the start `‖δV‖ ≤ a μ/J`. Then

- `δ[S, V] = [δS, V] + [CSC, δV]`: products as before;
- `δO` solves the same linear equation with the source `δK`, `[δV^d, CSC]` and `2 μ [M_X, C O_X C]`. The last is at most `C μ |X| o_X`: **one factor `|X|`, so one loss
  `δ_n` of `κ` per step**. That is allowed, since it is multiplied by the quadratically small `u_n`: `δV` grows by `(C/δ_n^4) (μ/J) u_n` in step `n`, and the sum is `C a μ/J`.

This is needed for small sets only, where the denominators are at least `J/2` for both signs of `μ`.

## 4. The range of the mass

In the abstract statement `μ/J` is arbitrary. (If `2Nμ > J` every set is large, and there is one pattern from the start.) In the gauge theory the flux steps need
`μ ≤ c E₁`, since a hop changes `μ M` by `O(μ)` against the energy `E₁` of the flux. They produce a second order `t²/(E₁ ± O(μ))`, so
`d ~ J μ/E₁ = x² μ` up to constants, much smaller than the `a μ` allowed in (1).
So the expected range is `0 < |m| ≤ c E₁`, not only `|m| ≤ c' J`: it overlaps with a theorem for `|m| ≥ c J` for every fixed `c`, if `x ≤ x₀(c)`, and **no window remains**.
This depends on the flux steps with a mass, which are not written.

## 5. Where to attack it

1. Case 2 with initial `B`: that all sets which can contribute to a small `Z` are small. (Yes: `X, Y ⊂ Z`.)
2. That a large set never needs the denominator from `B`.
3. Section 3 for the splitting into parts: `P_X` and the inverse energies are not even under `C`; the inverse energies differ by `O(μ|X|/J)`, which is the source written there.
4. The local energies in the low states: for `μ|𝔼| < cJ` as in the massless case; otherwise only in the one ground state.

## 6. What Lean needs

Take as energies the `h_b` and in addition `μ m_s` on the one-site sets. The column norms, the families, the commutators and the series are stated for general energies; whether some of them
use the gap `{0} ∪ [J, ∞)` has to be checked. The cut `P_X`, the creators, the linear equation, one step and the recursion have to be generalized to low patterns that depend on `X`, and section 3 is new.
For `μ|𝔼| ≥ cJ` the restriction `2Nμ|X| ≤ J` matters in the proof only.

## 7. Second reading

No error found. Two things to write out:

- In case 2 with the initial state `B` both products contribute: `-D_Y O_X P_B` and `O_X D_Y P_B = -d_Y O_X P_B`. The second has the same weight,
  `Σ_{Y ∩ X ≠ ∅} |d_Y| ≤ a μ |X| ≤ a J/(2N)`, and belongs into the linear equation.
- For large `X` the constant `c_X` is `⟨A|T_X|A⟩`, and no bound of `d_X` is needed there.

On the range of the mass: the theorem for light quarks in Lean (`LGT.YangMills.exists_fermionEntropy_le_torus_lightQuarks`) needs `|m| ≥ c t₀/g`, because of the plaquettes, and not only
`|m| ≥ c J`. This is still small against `E₁`, so the flux steps with a mass in the denominators would reach it.

## 8. The false vacuum: what is proved and what is open

**Proved in Lean.** For `N ≥ 3`, every `D ≥ 1`, even `L`, `θ ≤ x₀ a`, `0 < m ≤ x₀ θ`, `m N ≤ j` and `4 m N L^D > j` there is a
gauge-invariant unit vector `Φ` whose staggered density is at most `-(1 - ε)` at every vertex, whose electric energy is small on
every link, and in which the mean of every even local operator `A` on a set `Y` obeys
`|⟨A(t)⟩ - ⟨A⟩| ≤ C (|Y| + 1)² j t (1 + v t)^D e^{-5 j/(4 m N)} ‖A‖`, with `x₀` and `C` independent of `L`, `m`, `θ`, `a`
(`LGT.YangMills.exists_falseVacuum_lifetime_torus`, `LGTLean/Examples/FalseVacuumLifetime.lean`). The proof stops the removal
of the creators from `B` at the sets with `4 m N |X| ≤ j`; the terms of the larger sets carry the factor `e^{-5 |X|}`. The
rate 5 is a choice of the constants. This is a lower bound of the lifetime. It says nothing about the decay itself, and
nothing about uniqueness: `Φ` is one state, not a definition of the false vacuum.

**The exponent.** (See section 9 for a proof on paper of a better one.) A region of `n` vertices with the filling `A` inside `B` gains the mass energy `m N n` and costs the energy of its
walls. The proof uses only that this is at least the energy of one wall, so a region counts as small if
`n` is at most of the order of `j/(m N)`, and the exponent is `j/(m N)` in every dimension. On the lattice the number of walls is
at least of the order of `n^{1-1/D}` when the region fills less than half of the torus. With this bound the regions up to
`n ~ (j/(m N))^D` still cost energy, which suggests a lifetime `exp(c (j/(m N))^D)`. That is not proved in Lean: the
hypotheses of `LGT.PatternGap.exists_falseVacuum` ask for the energy of one wall on every connected set, the denominators would
have to be bounded by the walls of the set itself, and the terms on a set would have to lose no more than a constant
factor for each of its vertices.

For `D ≥ 2` the analogous exponent is known in other models. Yin, Surace and Lucas (arXiv:2408.05261, Section "False vacuum decay",
theorem with the label `thm:Ising_t_d`) treat the Ising model in `d` dimensions with a perturbation of finite range
and local norm `ε'` and obtain a lifetime of at least `exp((Δ'/ε')^d)` up to constants; their appendix has commuting projector
Hamiltonians of finite range on qudits. Their theorem does not apply here: the
link spaces are infinite-dimensional and the electric energy is unbounded, and in their exponent `ε'` is the norm of the whole
perturbation, whereas here it is the mass alone that must be small compared with `j` for the time to be long. The general theory
of slow heating (arXiv:1509.05386) is, by its abstract, a theory of quantum
spin systems.

## 9. The exponent `(j/m)^D`: a proof on paper, and what of it is in Lean

Status: the inequality of step 1 is proved in Lean (`LGT.sum_le_mul_sum_abs_sub`, `LGTLean/Gauge/Lattices/TorusIsoperimetry.lean`;
`LGT.sum_abs_sub_le_mul_sum_wallEnergy`, `LGTLean/Reduction/WallIsoperimetry.lean`). Steps 2 to 4 are an argument on paper, not yet
read by a second person. The theorem in Lean still has the exponent `5 j/(4 m N)`.

**Where the present proof uses that a set is small.** In `LGT.PatternGap.IsVacuumPair`: (a) `change_small`, the excess of a configuration
inside `X` is at most twice the change of the energy from `B`; (b) `cap_small`, the energy inside `X` is at most the excess plus `J`; (c)
`mass_small`, `μ |X| ≤ J`, which pays for the differences `d_Y` of the constants on the two patterns. There is no restriction from the
number of the steps: the rate that is lost is summable.

**1. Walls against mass.** Let the filling differ from `B` at no more than `ℓ^D / 2` vertices of the torus, `ℓ ≤ L`. Then
`Σ_v |m_v - q_v| ≤ 2 ℓ N Σ_e w_e`, with the energy `w_e` of a wall in units of `J = N j`. So the mass `m Σ_v |m_v - q_v|` that is gained is at
most `(2 ℓ m / j)` times the energy of the walls: at most a quarter of it for `ℓ ≤ j/(8 m)`. Call `X` small if it has at most
`ℓ^D / 2` vertices for this `ℓ`, or if it is small in the old sense.

**2. (a) is needed only for configurations that a creator reaches, and holds for them.** For an arbitrary configuration on `X` it fails: a
set of two large balls joined by a path can show `A` on one ball and `B` on the other with a single wall inside `X`. But let `x` occur in
`O y` with an operator `O` of the space of `X` and with `y` equal to `B` inside `X`. `O` is local, so one may take `y` equal to `B` outside `X`
as well. `O` does not change the energies that are not inside `X`. So these are zero in `x`, all walls of `x` lie inside `X`, and step 1 applies to
the complete boundary of the changed region.

**3. (c) is needed only at the vertices that change.** `d_Y (P^B_Y - 1)` vanishes on a configuration that equals `B` on `Y`. The size of a
creator is a sum over the labels of the final energies, not an operator norm. So the terms with `d_Y` cost for each label at
most `μ ρ` times the number of the changed vertices, `ρ` the size of the interaction, and by step 1 at most a constant times `ρ` times the excess
of this label. In an operator norm this step would lose a factor `|X|^{1/2}`.

**4. (b) with a factor `|X|`.** The energy inside `X` is at most the excess plus `μ |X|`, and the excess of a configuration that is not low is at
least `J`. So (b) holds with `|X| J` in place of `J` if `μ ≤ J`. The factors `|X|` are paid by the exponential weight, with a loss of the
rate that is a part of the loss of each step.

**Conclusion, on paper.** The remainder consists of terms on sets with more than `ℓ^D / 2` vertices, `ℓ` of the order of `min(j/(8 m), L)`, and has a factor
`e^{-c ℓ^D}`: a lifetime of `exp(c (j/m)^D)` for `L ≥ j/(8 m)`, `c` dependent on `D` and `N`. This is a lower bound.
