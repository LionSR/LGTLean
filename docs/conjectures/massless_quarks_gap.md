# Massless staggered quarks at strong coupling: two vacua and a gap

**Status, 2026-12-26.** The claim of section 1 is proved in Lean for `L ≥ L₀(N, D, K, ε)`: `LGT.YangMills.exists_hasTwoVacua_torus` (`LGTLean/Examples/MasslessVacuaTorus.lean`), with the gap `(1 - ε) 2 D J`, where `J` is the energy of section 1, and the splitting `6 (D + 1) V e^{-V/2} J/N`. One orthonormal basis of the two low states shows the staggered density at all vertices up to `ε`, and along a sequence of sizes its two vectors converge to two different states of the infinite lattice (`LGT.YangMills.exists_limits_massless_torus`). On all states, not only the gauge-invariant ones, the energy of the walls gives `2 D J/N` only.
Its parts are the abstract theorem on the gap above several local patterns (`LGT.PatternGap.exists_isGappedGroundSpaceOn`, [two_pattern_gap.md](two_pattern_gap.md)), the two local steps that remove the flux (`LGT.YangMills.MatterSites.IsQuarkModel.exists_wall_form_of_le`) and the way back (`LGT.YangMills.IsLinkBasis.exists_vacua_of_isQuarkModel`). Masses that are small against the hopping but not against `J` are in section 4.7.
The proof uses no walls as variables, no spin networks and no signs, and treats all `N ≥ 3` at once. The route of 4.4 and 4.5 is a second one that is not in Lean. The rest of this note is a paper analysis, unrefereed.
The effective model of sections 2 and 3 is computed and checked numerically.

## 1. Model and claim

`SU(N)`, one staggered flavour with `N` colours, on a torus of dimension `D` with even sides, no cutoff:

`H = (g²/2) Σ_e E_e² + t Σ_e η_e (ψ†_x U_e ψ_y + h.c.) - b Σ_p (tr U_p + h.c.)`, `b = 1/(2 g²)` in the usual normalization.

`E₁ = (g²/2) C_F = g² (N² - 1)/(4 N)` is the energy of a link with one unit of flux, `V` the number of vertices, `x = (t + b)/E₁`.

**Claim.** Let `N ≥ 3`, `D ≥ 1`, and `b ≤ K t`. There is `x₀(N, D, K) > 0` such that for `0 < x ≤ x₀`, on the gauge-invariant states: there are exactly two eigenvalues, `E₀ ≤ E₀'`, with `E₀' - E₀ ≤ C V e^{-c V}`, `V` the number of vertices, and all others are at least
`2 D J (1 - ε(x))` above `E₀`, where

`J = N t²/E₁ = 4 N² t²/((N² - 1) g²)`

and `ε(x) → 0`. The particle-hole symmetry and the shift by one vertex exchange the two vacua. In the usual units `t = 1/2` and `b = 1/(2 g²)`, so the condition is that `g` is large.

**Verdict.** The claim should be true, and I found no step that fails. Three points of the heuristic change:

- `N ≥ 3` is needed as stated: for `N = 2` two hops along the same link move a pair, the second order is a Heisenberg antiferromagnet with a continuous symmetry, and there is no gap to be expected.
- For `N = 3` the baryon hop is of relative order `t/g²` with a definite constant, `K/J = 2 t/E₁ = 3 t/g²`. This is small at strong coupling, but it is the leading correction. In one dimension, where the baryons are equivalent to spins, the antiferromagnet with `J` and `K` alone loses its anisotropy at `K = J`, `t/g² = 1/3`; there the claim fails for this model.
- `D ≥ 2` is not needed for the gap at zero temperature.

## 2. The low space and the second order

**No flux.** If no link carries flux, Gauss' law makes the matter at every vertex a colour singlet. `Λ^k(ℂ^N)` contains one for `k = 0, N` only, so the space is `{0, 1}^V`, `n_x = 1` for the full vertex. On it `H_E = 0`: the degeneracy is `2^V`, and not two.

**One link.** By a gauge transformation at one end `U_e = 1`. With `k` quarks at `x` and `N - k` at `y` the link is in `Λ^k`, and the hop is the raising operator of the `SU(2)` that mixes the two vertices, in the representation of spin `N/2`. So the link Hamiltonian is **exactly** the
`(N+1) × (N+1)` matrix with

- the diagonal `E_k = (g²/2) k (N - k)(N + 1)/(2 N)`,
- the elements `± t ((k + 1)(N - k))^{1/2}` between `k` and `k + 1`.

If both vertices are empty or both full, the hop vanishes.

**Second order.** The hop on `e` leaves flux on `e` that only a hop on `e` can remove: for `N ≥ 3` it has to be the opposite one, for `N = 2` both. The squared element for `k = 0` is `N`. Hence for `N ≥ 3` the second order in `t` is exactly

`-J Σ_e [n_x ≠ n_y]`, `J = N t²/E₁`,

an Ising antiferromagnet without a field and without an off-diagonal term. The plaquettes give a constant.

## 3. The next orders

**Baryon hop.** `N` hops along one link give `(0, 1) ↔ (1, 0)` with the amplitude

`K = t^N N!/Π_{k=1}^{N-1} E_k`, up to a sign, and `K/J = O(x^{N-2})`.

It acts only on a link with `n_x ≠ n_y`. For `N = 3`: `J = 9 t²/(2 g²)`, `K = 27 t³/(2 g⁴)`, `K/J = 3 t/g²`. There is no other term of the third order that depends on `n`.

**The rest.** Every process that depends on `n` needs at least two hops, and one that moves a baryon at least `N`. So all other terms on the low space are `J` times a power of `x`, or a constant.

**No field.** The particle-hole transformation `C`: `ψ_x → (-1)^x ψ†_x`, `U → Ū` commutes with `H` for zero mass on every bipartite lattice and maps `n` to `1 - n`. It is a product over vertices and links. Hence every effective local term is a function of the products of neighbouring spins, of the *walls* `w_e = [n_x = n_y]`.
`C` exchanges the two vacua, and so does the shift.

**Numerical check** for `N = 3`, `E₁ = 4/3`, by exact diagonalization on trees, where the gauge field can be removed and `E_e²` is the Casimir operator of the colour on one side of the link.

- One link: the four lowest eigenvalues agree with the matrix above in all printed digits, at `t = 0.1, 0.3`.
- Star with four leaves. The energies divided by `J`:

| `t` | `K/J` | centre full | next | centre and one leaf full | next | next |
|---|---|---|---|---|---|---|
| Ising | `0` | `-4` | `-1` | `-3` | `-3` | `-2` |
| `0.05` | `0.075` | `-3.996` | `-1.004` | `-3.019` | `-2.998` | `-2.003` |
| `0.1` | `0.15` | `-3.977` | `-1.014` | `-3.063` | `-2.989` | `-2.010` |
| `0.2` | `0.3` | `-3.853` | `-1.054` | `-3.121` | `-2.934` | `-2.026` |

  The spectra for `q` and `15 - q` quarks agree, as `C` requires.
- Path of six vertices, nine quarks: the two lowest levels at `-5.016 J`, `-5.013 J` for `t = 0.05`, the next at `-4.078 J`; one wall costs `J`.

There is no check with a plaquette.

## 4. The proof in outline

**4.1 What must be avoided.** Two scales, `J ≪ E₁` with `J/E₁ ~ x²`. The hop has the norm `~ t`, and `t/J ~ 1/x`, so it is not a weak perturbation of `H_E + Ising`. And an error of size `ε J` *per vertex* would be fatal; it has to be *per wall*, plus errors of size `ε E₁` per link with flux.

**4.2 Dressing.** Let `P_e` be the projection onto no flux on `e`. `T_e` changes the energy of the link `e` only, and from `P_e` it leads to the energy `E₁` exactly. So with

`G_e = (1/E₁)(T_e P_e - P_e T_e)`: `[H_E, G_e] = T_e P_e + P_e T_e`, `‖G_e‖ ≤ C t/E₁`,

and the same for a plaquette with the energy `4 E₁`. `G` is bounded and local and its commutator with the unbounded `H_E` is bounded and exact, so **no unbounded error occurs**. What is left of `T_e` at first order is `(1 - P_e) T_e (1 - P_e)`, which acts between states with flux on `e`.
To keep a finite range, conjugate with `e^{G}` for one class of disjoint terms after the other. The commutators of the classes change the second order only by `[H_E, ·]`, which has no part from the low space to itself. The result is
`H' = H_E + J Σ_e w_e + Σ_i A_i + const`, with terms of finite range and, for "low" = no flux on the support of the term and "high" otherwise,

| from → to | size | needed |
|---|---|---|
| low → low | `(x^{N-2} + x²) J`, zero without a wall in the support | `≪ J` |
| low → high, high → low | `(t + b)²/E₁ ~ J` | `≪ (J E₁)^{1/2}` |
| high → high | `t + b = x E₁` | `≪ E₁` |

**4.3 Per wall, not per vertex.** The low → low part of a term is a local operator that commutes with `C`. If its support has no wall, the state there is one of the two vacuum patterns, and the diagonal element `c_i` is the same for both by `C`. Subtract `c_i` times the identity. What remains vanishes on low states without a wall, except for the creation of walls from them, which is
an off-diagonal term as in every weak perturbation. So the subtraction is exact and local, and it uses only the symmetry. **This is the answer to the danger named in the question.**

**4.4 Walls as variables.** Take as basis the spin networks: a representation on every link, an invariant vector at every vertex. For odd `N` the number `k ≠ N/2` of quarks says at each vertex whether it is nearer to empty or full, so a spin `s_x = ±1` is defined at *every* vertex, also with flux, and `C` flips all spins. For even `N` add a spin to the vertices with
`k = N/2`, an isometry on one vertex that commutes with `C`. In the variables `w_e = [s_x, s_y` against the vacuum pattern`]`, together with the labels relative to the spin, a local operator that commutes with `C` is again local. The compatibility of the labels and the closure of the walls are constraints that the terms conserve; extend the terms by zero to all labels, as for the torus
in [torus_degeneracy.md](torus_degeneracy.md). **The two vacua are now one product vacuum**, and all other states have a wall, of energy `J`, or flux, of energy `E₁`. The lowest closed wall surrounds one vertex and costs `2 D J`.

The states even and odd under `C` give the same operator, up to a sign for the terms that flip the spin of one chosen vertex. That vertex can be moved, since `s_x s_y` is a product of walls. The ground energies are analytic in the couplings of the terms, and they agree if all terms at some vertex are switched off, whichever it is. By the Schwarz lemma, once for each of about `V/(k d)` vertices,
the two ground energies differ by `C V e^{-c V}` (`LGT.ProductVacuum.IsTwoScale.norm_energy_sub_le`): all spins must be flipped to go from one vacuum to the other. A local operator that commutes with `C` does not distinguish them.

**4.5 The expansion.** The theorem in the library (`LGT.ProductVacuum.IsWeakPerturbationOn`) has one scale: all terms small against the *least* energy of a site. This is not enough. The version with two scales is `LGT.ProductVacuum.IsTwoScale.exists_isDressedVacuum` (`Reduction/ProductVacuum/RelativeGap.lean`, for finitely many states of a site). Give every link with flux the weight `ω = x^a`, `a > 0` small. In the weighted norm the terms of 4.2 are

`low → low: ≪ J`; `low → high: J ω^{1} ≪ J`; `high → low: J ω^{-m} ≪ E₁`; `high → high: x E₁ ω^{-m} ≪ E₁`,

`m` the number of links of a term. So every term is small against the energy that the *initial* state has on its support, and the creation from the vacuum is small against the energy of the result. These are the two estimates that the proof of the one-scale theorem uses.

*Fermions.* For even `N` empty and full vertices are both even, the sign of an exchange depends on the vertices with `0 < k < N` only, which carry flux, and it is `C`-invariant, so the exchange factor of the library should do. For odd `N` a full vertex is odd, and the sign between two distant excitations depends on the interior of a wall, where nothing is excited. Then the creation operators cannot be
multiplications in the variables `w`. They have to be even fermion operators that contain `C` restricted to the interior of a wall, which commutes with the terms inside by the symmetry. I checked the commutation relations for such operators, not the estimates. **This is the least secure step, and it concerns `SU(3)`.**
A form that fits the library: let `C_X` be the product over `x ∈ X` of the particle-hole operators of the vertices, `X(w)` the set of the flipped vertices, read off the walls `w` along a tree from one vertex; it is linear in `w` and defined also for walls that are not closed. Then `C_X C_Y = c(X, Y) C_{X△Y}`, and `σ(w, w') = c(X(w), X(w'))` is an exchange factor
(`LGT.ProductVacuum.ExchangeFactor`). An even operator on `S` that commutes with `C` commutes with `C_X` if no wall of `X` meets `S`, and the configurations of even total fermion parity are central, which is all that the theorem needs. The combination with coloured vertices is not worked out.

**4.6 A mass of either sign.** Add `m Σ_x (-1)^x ψ†_x ψ_x`, `0 < |m| ≤ J`. It favours one vacuum. Relative to that, the term is a sum of energies `|m| k ≥ 0` of the vertices, so in the joint variables spins and walls it is a further diagonal energy `|m| N` for a flipped vertex. The dressing adds terms of size `|m| x²` to flipped vertices, small against `|m| N`, and terms from low to high of size `|m| x`,
which the weight `ω` makes small against `J` if `|m| ≤ J`. All other states have a wall, or the whole lattice is flipped. So there is **one** ground state with the gap

`(1 - ε(x)) min(2 D J, |m| N V)`.

For fixed `m ≠ 0` this is bounded below uniformly in the volume, and it is at least `J` as soon as `V ≥ J/(N |m|)` up to a constant.

**4.7 A mass that is not small against `J`: proved.** With `|m| ≥ c J` nothing of 4.1–4.5 is needed. On *all* states, without Gauss' law, the vacuum of the staggered mass without flux is a product state; an excited vertex costs `|m|`, a link with flux `E₁`, and a hop from a link without flux always leaves flux. So the theorem with two scales applies directly to the undressed
Hamiltonian, for every `N ≥ 2`, and gives the gap `(3/4) |m|` if `t² ≪ |m| E₁` and `b t⁴ ≪ |m|⁴ E₁` (`LGT.YangMills.exists_fermionEntropy_le_torus_lightQuarks`, `Examples/LightQuarks.lean`, with constants). Without plaquettes this is `|m| ≥ c J`. With `b = 1/(2 g²)` and `t` fixed it is `|m| ≥ c/g`, while `J` is of the order `1/g²`: the condition with `b` comes from the weight and not from the
physics, and one dressing with respect to the plaquettes should remove it. The case `0 < |m| ≪ J` needs the theorem with two patterns.

## 5. Consequences for the area law

- *Small mass, `D = 2`.* With 4.6 the hypothesis of `LGT.YangMills.exists_fermionEntropy_le_torus_specialUnitary` holds, with one `Δ` for all even `L`, for every fixed `m ≠ 0`, `|m| ≤ J`.
- *Zero mass, without Theorem A of [degenerate_vacua.md](degenerate_vacua.md).* The constant of that theorem depends on a bound of the masses, not on a lower bound. Take `m_L = ± J/L²`, which tends to zero. The gap stays of the order `J`, so the area law holds with **one constant**. The limits of these ground states as `L → ∞` are ground states of the massless theory with opposite staggered density, and the entropy of
  a rectangle is lower semicontinuous. This gives the area law for the two massless vacua in infinite volume. For the ground states of the finite massless torus itself Theorem A is needed, which for gauge theories is a paper argument.
- *Order parameter.* `⟨(-1)^x (ψ†_x ψ_x - N/2)⟩ = ± (N/2 - 2 D N t²/E₁² + …)`. So the difference in the two vacua is nearly `N`, as Theorem A asks.

## 6. What is known

- The one-flavour effective model and the breaking of the discrete chiral symmetry, the shift by one link, are known from strong-coupling perturbation theory: arXiv:hep-lat/0310062v2 (Grignani, Marmottini, Sodano), section II, in three dimensions for every `N_c`, says that the two ground states are "corresponding to those of the spin `N_C/2` antiferromagnetic Ising model" and "are not mixed to any finite order of perturbation theory".
  In `1 + 1` dimensions: arXiv:hep-lat/9912038v1 (Berruto, Grignani, Sodano). Neither has bounds uniform in the volume.
- Salmhofer and Seiler, Commun. Math. Phys. 139 (1991) 395 (abstract read, erratum 146, 637): in the *Euclidean* theory in the strong coupling limit with staggered fermions, long-range order for the groups `U(N)`, `N = 2, 3, 4`, in at least four dimensions. There the chiral symmetry is continuous, so no gap can follow. `SU(N)`, the Hamiltonian and `b > 0` are not in the abstract.
- arXiv:2209.06031v7 (Goto, Koma), abstract: long-range order for staggered fermions in the Hamiltonian formalism with a strong four-fermion interaction, a discrete chiral symmetry, at zero temperature in at least two dimensions, by reflection positivity. No gauge field.
- Datta, Fernández, Fröhlich, Rey-Bellet, Helv. Phys. Acta 69 (1996) 752: low-energy degeneracy lifted by the perturbation. Theorem 5.2 is a quantum Pirogov–Sinai theory for **two levels of excitations**, with conditions of the type of the table in 4.2, and even fermionic interactions are allowed. It gives a stable phase diagram at low temperature, so it is the source to follow for two phases with long-range order in `D ≥ 2`, also for odd `N`.
  I did not find in it a statement on a gap uniform in the volume for the general theorem, and its setting has to be extended to links with infinitely many states and to Gauss' law. The remark that finite-dimensional sites make its two norms equivalent suggests that the infinite case needs care.
- arXiv:2010.15337v3 (Nachtergaele, Sims, Young): stability of the gap with a broken discrete symmetry, translations included, for frustration-free spin systems with finite-dimensional sites. Unbounded energies are explicitly not pursued there, and fermions are left to another paper. It would need the dressing first, and then has one scale.

So the effective model is known, and existing theorems come close to the two phases. A gap for the gauge theory uniform in the volume I did not find; the search was short.

## 7. What a Lean proof would need

1. The dressing of 4.2 for a product basis with infinitely many states of a link. Self-contained; the exact commutator helps.
2. The theorem on product vacua with two scales. **Done** for finitely many states of a site: `LGT.ProductVacuum.IsTwoScale.exists_isDressedVacuum`, and for terms small compared with the energy on their support `LGT.ProductVacuum.IsRelativelyWeak.exists_isDressedVacuum`. The bound for the configurations of a charge is `(1 - 4 e η d)` times their least energy, so `2 D J (1 - ε)` for closed walls.
3. The spin-network basis with the spins of 4.4, or another way to impose Gauss' law. **The largest part.** In the present strong-coupling theorems the vacuum is unique on all states; here the states that violate Gauss' law are not gapped, so the constraint must be used.
4. For odd `N`, the creation operators of 4.5.

A first step of moderate size that keeps the point: 1 and 2, and the claim for the *effective* model, the antiferromagnet `J Σ w_e + Σ_i A_i` with `C`-invariant terms, bosonic baryons (`N` even), where the walls and the two sectors are those of `Models/PureGauge/TopologicalSectors.lean` with `G = ℤ₂`.
