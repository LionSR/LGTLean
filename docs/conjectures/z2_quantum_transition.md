# The quantum phase transition of the ℤ₂ gauge theory in two space dimensions

Status: **proved in Lean** (`LGTLean/Examples/IsingGaugeLinear.lean`, `LGT.GroupElement.exists_sharp_zeroTemperature_transition`). There is one number `l ∈ (0, ∞)` such that for `a < l |β|` the energy `E(x,y) - E₀` is bounded, for all tori and all positions of the charges, and for `a > l |β|` it is at least `σ |x-y|`, `σ > 0`, for all charges at a distance of at most `r` and all `L ≥ L₀(r)`.

The proof in Lean is that of sections 2 to 4, and section 5.2 in place of the theorem of J. E. Björnberg and G. R. Grimmett, arXiv:0901.0328v2, Theorem `ed_thm`, on the quantum Ising model. The parts:

* the duality of section 2, for any lattice (`IsingGaugeDuality.lean`, `IsingGaugeDualEnergies.lean`), and in the plane (`IsingGaugePlane.lean`);
* section 3 under a finite criterion for the dual spins, `HasFiniteCriterion` (`IsingGaugeBounded.lean`), which holds for `a ≤ |β|/64` (`IsingGaugeWeakElectric.lean`);
* section 5.2: the dual spins are ordered at every coupling above one at which the criterion fails (`SpaceTimeExcess.lean`, `SpaceTimeOrder.lean`, `Net/{LadderExcess,BoundaryCost,IsingRandomCluster}.lean`);
* section 4 (`Net/{SignedIsing,SeamEnergy}.lean`, `IsingGaugeLinear.lean`).

**Open**: a linear lower bound for all `a > l |β|` that is uniform in `L`; it is known for large `a/|β|` (`LGT.GroupElement.exists_zeroTemperature_threshold`). The behaviour at `a = l |β|`. More than two space dimensions (section 6).

## 1. Setting and claim

`H = a Σ_e (1 - X_e) - b Σ_p Z_p`, `a, b > 0`, on the links of the torus `(ℤ/L)²`, with the Gauss law. In the notation of `Examples/IsingGaugeMagnetic.lean`, `X_e = Θ_e` and `b = 2|β|`. `E₀` is the lowest energy without charges, and `E(x,y)` that with static charges at `x` and `y = x + r e₁`, `r ≤ L/2`.

**Claim.** There is one critical value `λ_c ∈ (0, ∞)` of `a/b`, that of the quantum Ising model `-a Σ s_p s_p' - b Σ X_p` on the square lattice, such that

* for `a/b < λ_c`: `E(x,y) - E₀ ≤ C`, with `C` independent of `r` and `L`;
* for `a/b > λ_c`: `E(x,y) - E₀ ≥ σ r - C`, `σ > 0`, for every `r` and `L ≥ L₀(r)`.

**What is known.** For the classical gauge theory in three dimensions the corresponding theorem is Theorem `thm:LGM_sharp` of arXiv:2509.02850v3: area law for `β < β_c`, by Lebowitz and Pfister, Phys. Rev. Lett. 46, 1031 (1981) (not read; quoted there as Theorem `thm:ST`), and perimeter law for `β > β_c`, by random clusters. Step 3 is the proof given there, in continuous time. For `a/b > λ_c` step 4 is another argument, which needs no boundary conditions. No statement
on the Hamiltonian theory was found in two searches; this is not evidence that there is none.

## 2. Duality on the torus

In the basis of the electric field a state is a set `F` of links with `∂F = {x, y}`. Fix a straight path `γ` from `x` to `y`, and cycles `h` for the four classes of `H₁` of the torus. Each `F` is `γ + h + ∂s` for one `h` and a set `s` of plaquettes, unique up to the complement. With `s_p = ±1`, `X_e = J_e s_p s_p'`, `J_e = -1` on `γ + h` and `+1` elsewhere, and `Z_p` flips `s_p`. So
the space is the sum over `h` of the parts of the Ising spaces that are even under the flip of all spins, and

`Z_xy = ½ Σ_h Σ_τ Z^{γ+h,τ}`, `Z = ½ Σ_h Σ_τ Z^{h,τ}`, `τ = ±`,

where `Z^{J,τ}` is the partition function in space and continuous time with the signs `J` and with the spins periodic or antiperiodic in time. All of them are nonnegative and at most `Z^{0,+}` (step 3). Hence `½ Z^{0,+} ≤ Z ≤ 4 Z^{0,+}` and `½ Z^{γ,+} ≤ Z_xy`. The constants disappear in `E = -lim T log Z`.

## 3. Bounded energy where the dual correlations decay

Let time have `N` steps of length `ε = 1/(NT)`. The bonds in space are open with a probability of at most `C ε`, uniformly in the rest of the configuration.

* **Ratio.** `Z^{J,+}/Z^{0,+}` is the probability, in the random clusters with two colours, that there are spins that satisfy `s s' = J` on all open bonds, that is, that no circuit of open bonds crosses the seam an odd number of times. In the library this is the ratio of `|⋂ K_e|` for cosets of the groups of `Net/IsingRandomCluster.lean`.
* **Local events.** If there is such a circuit, there is a simple one, and it uses a bond `β` of the seam `γ × time`, at a distance `n` from `{x, y}`. In the cylinder of the plaquettes at a distance less than `n` in space, at **all** times, `J` is trivial: it is the coboundary of the function `-1` on the upper half. So the circuit leaves the cylinder. Therefore `β` is open, and one of its ends is joined to an end of an open bond in space that leaves the cylinder.
* **FKG.** The complements of these events decrease with the open bonds, so the probability of all of them together is at least the product.
* **Sum.** Assume `⟨s_p(0) s_q(t)⟩ ≤ C e^{-c(|p - q| + |t|)}`, uniformly in `ε` and `L`. An event for `β` has a probability of at most `C ε Σ_{q, k} ε C e^{-c(n + ε k)} ≤ C' ε e^{-c' n}`. The factor `ε` for the open bond through which the path leaves is needed, since there are of the order of `1/ε` times. The product over the `r N` bonds is at least `exp(-C'' (1/T) Σ_n e^{-c' n})`, so `E(x,y) - E₀ ≤ C''`.

## 4. Linear confinement where the dual correlations do not decay

**Lemma.** Let `w ∝ exp Σ_b K_b s_b`, `K_b ≥ 0`, `s_b = s_u s_v`, and `w_J` the same with `K_b J_b`, `J_b = ±1`. For a bond `b = uv` and a site `z`

`⟨s_u s_v⟩ - J_b ⟨s_u s_v⟩_J ≥ |⟨s_z s_u⟩ J_b ⟨s_z s_v⟩_J - ⟨s_z s_v⟩ ⟨s_z s_u⟩_J|`.

*Proof.* All terms are even, so set `s_z = 1` in both copies. By a flip of the signs at `v` in the second copy let `J_b = 1`. The claim is `⟨(s_u ± s'_u)(s_v ∓ s'_v)⟩ ≥ 0` for the product of the two measures. Put `s' = s t`. For fixed `t` the weight of `s` has the couplings `K_b (1 + J_b t_b) ≥ 0`, and the function is `s_u s_v (1 ± t_u)(1 ∓ t_v)`. This is the first inequality of Griffiths. ∎

**Circuits.** Let `z = k_0, k_1, …, k_n = z` be a circuit around `x` and not around `y`, so that the product of `J` along it is `-1`. Let `f_i = ⟨s_z s_{k_i}⟩ ≥ m` and let `g_i` be `⟨s_z s_{k_i}⟩_J` times the product of `J` up to `k_i`. Then `g_0 = 1`, `g_n = -1`, `f_0 = f_n = 1`, and the lemma for the bond `i` gives at least `f_i f_{i+1} |g_{i+1}/f_{i+1} - g_i/f_i|`. The sum over the circuit is at least `2 m²`.
Both inequalities were checked by exact enumeration on the open `4 × 4` lattice with a seam from the central plaquette, for 25 choices of random couplings and all bonds and sites `z`; this checks the statement and is not part of the proof.

**Derivative.** Let `G(a) = -lim T log (Z^{J,τ}/Z^{0,+})`, for each `J = γ + h`. `G' = Σ_b (⟨s_b⟩ - J_b ⟨s_b⟩_J)` over the bonds in space at one time. All terms are nonnegative, and the squares around `x` and around `y` with a radius less than `r/2` are of the order of `r` disjoint circuits. So `G' ≥ 2 m(a)² (r - 1)` and `G(a) ≥ (r - 1) ∫_{a_0}^a 2 m(a')² da'`, if the correlations at distances up to `2 r` at one time are at least `m(a') > 0` for `a_0 < a' < a`.

This argument uses only space circuits at fixed times. It has the same form for the classical theory.

## 5. Sharpness of the quantum Ising model at zero temperature

### 5.1 The known theorem

Sections 3 and 4 give the claim if for `a/b < λ_c` the correlations decay exponentially in space and time, and for `a/b > λ_c` they are bounded below by `m > 0` at each fixed distance for large `L`. In the infinite volume and in the ground state this is Theorem `ed_thm` of arXiv:0901.0328v2, for the model on `ℤ^d × ℝ`, `d ≥ 1`, with spins `+1` at infinity: `⟨σ_{(u,s)} σ_{(v,t)}⟩`
decays exponentially as `|u - v| + |s - t| → ∞` below the critical value, and is at least `M² > 0` above it. The proof there uses a random-parity representation in continuous time.

**From the infinite volume to the tori.** Below the critical value: by the inequality of Simon and Lieb the decay follows on every torus from a condition on one finite set, as in `LGT.Ising.decays_of_exitSum_lt`, and this condition follows from the decay in the infinite volume. Above it: the correlations on a torus are at least those in a box with free boundary, by the inequality of Griffiths, and these
converge to those of the infinite volume with free boundary. For all but countably many values of `a` the correlations of neighbours for the two boundary conditions agree, and with them the others (compare `Net/IsingWiredFree.lean`); that is enough for the integral in section 4. These two points are standard, but they were not written out in continuous time.

### 5.2 A direct proof for the discretized time

This avoids the transfer from the infinite volume, and it is the proof in Lean.

1. In random clusters a link has the weight `α_e = 2 t_e/(1 - t_e)`, `e^{2aε} - 1` in space and about `1/(bε)` in time. If all `α_e` are multiplied by `s`, then `a/b` is multiplied by about `s²`, for every `ε`. The derivative of the probability `θ` that a point is joined to the boundary satisfies `s θ' ≥ Σ_e α_e/(2 + α_e) P(e is closed and would join them)`, and `α_e/(2 + α_e) = t_e` is the factor in the inequality of Simon and Lieb. So the argument of Duminil-Copin and Tassion (`LGT.Ising.le_joinedWith`) gives the alternative with constants that do not depend on `ε`: either the finite criterion holds with the bound `1/2` for infinitely many `ε`, which is enough for section 3, or `θ` is bounded below at every larger `a/b`.
2. From `θ` to the correlations on the torus without a boundary. The boundary consists of the hyperplanes through the origin. Its free energy is at most `L² log 2 + 2 b L T` for the time `T`, since a line in time costs only the logarithm of `2/(1 + t)` for every step (`LGT.Ising.spinSum_top_le`). So at some coupling between two given ones its effect on the correlations of neighbours, summed over the torus with the factor `ε` in space, is of this order (`LGT.Ising.exists_sum_weighted_excess_le`).
3. A step in time spreads this effect with a factor close to one (`LGT.Ising.excess_le`). A step in space has the factor `1/t_e`, of the order of `1/ε`, which is of no use. Instead, all links between two columns in a time interval of order one are removed together. Without them the weight has the factor `Π (1 - t β_e)`, and the effect of the boundary is not negative in this model either. In the expansion of the product the terms with an odd number of links have the right sign, and those with an even number are products of links in time (`LGT.Ising.excess_ladder_le`).
4. The mean over the torus gives `⟨σ_u σ_{u+δ}⟩ ≥ θ² - C(δ) (1/L + 1/T)`.

## 6. More space dimensions

For `D ≥ 3` the coupling of the plaquettes outside a plane can be set to zero, which raises `E(x,y) - E₀`. So the energy is bounded for small `a/b` if it is in the plane, and charges in general position are joined by at most `D` segments along the axes. The critical value of the plane is not that of the full theory, and the claim of section 1 is not obtained.
