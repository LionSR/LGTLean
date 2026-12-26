# The vacuum of the `SU(2)` chain with massless fermions is unique

Status: **proved in Lean** for the group `SU(2)`, one flavour of massless fermions, an open chain with an even number of sites, no cutoff of the electric field. `LGT.SU2OpenChain.exists_unique_vacuum` (`LGTLean/Examples/SU2ChainVacuum.lean`). With a staggered mass it is open, section 4.

## 1. What is proved

`H = Σ_e κ_e E_e² + Σ_e (ε_e ψ†_e U_e ψ_{e+1} + h.c.)` on the open chain with `L + 1` sites, `L` odd, `κ_e` any real numbers and `ε_e ≠ 0` any complex numbers. There are `E`, `Δ > 0` and a gauge-invariant state `Φ` with `H Φ = E Φ` and `L + 1` fermions, that is half filling, such that every gauge-invariant eigenvector of `H` is a multiple of `Φ` or has an eigenvalue of at least `E + Δ`.

`su2_chain_ground_state.md` has a unique ground state in every sector of the number of fermions. New is the comparison of the sectors: **every other number of fermions costs energy**, for all couplings.

**Limits.** The fermions are massless, with one flavour, in one dimension with open ends. `Δ` depends on `L` and on the couplings and is not bounded, so this is no mass gap.

## 2. The proof

1. *The pseudospin.* `B_v = c†_{v0} c†_{v1}` adds a pair without spin and commutes with all charges, so with the electric energy after the elimination of the gauge field. With suitable numbers `s_v` of modulus one, `(-1)^v` for real amplitudes, `P = Σ_v s_v B_v` commutes with the hops (`LGT.SpinHalfChain.pairSum_mul_hopping`). With `N` sites, `P† P = P P† + N - K` on the states with `K` fermions. This is the pseudospin of the Hubbard model; that it exists in the gauge theory is in `Gauge/PseudoSpin.lean` for every lattice.
2. *A singlet.* The product `D` of the states with one pair on each of the links `(0,1)`, `(2,3)`, … satisfies `P† D = 0` (`LGT.SpinHalfChain.pairRemoval_dimers`). In the basis of paths it has nonnegative coefficients, up to the phases of the paths (`LGT.SpinHalfChain.pos_dimers`).
3. *The ground state `Φ` at half filling is a singlet.* `P P† Φ` has the same energy and `N` fermions, so it is `λ Φ`. The theorem of Perron and Frobenius gives `⟨D, Φ⟩ ≠ 0`, and `λ ⟨D, Φ⟩ = ⟨P† D, P† Φ⟩ = 0`. So `P† Φ = 0`, and `P Φ = 0` by the commutator.
4. *The other sectors.* From an eigenvector with `K < N` fermions a power of `P` makes one with `N` fermions, which is not zero by the commutator, and with the same eigenvalue. It is orthogonal to `Φ`, since `P† Φ = 0`. So its eigenvalue is at least `E + Δ`. For `K > N` take `P†`.
5. The number `K` is even in all states without total charge, and `N` is even.

## 3. An odd number of sites

Then no gauge-invariant state has half filling, and `P` maps the ground state with `N - 1` fermions to one with `N + 1` and the same energy. So there are at least two ground states. This is a remark on paper.

## 4. With a staggered mass: open

A mass term `M Σ_v (-1)^v n_v` does not commute with `P`, and step 4 fails.

* *Numerical test.* For 2, 4 and 6 sites the lowest energy of every sector was computed in the basis of paths, for random `κ_e > 0` and `ε_e`, and masses of three kinds: `M ≥ 0` constant, `M = 0`, and `m_v` with alternating signs and random sizes. In all samples (400, 400 and 60 for each kind) half filling had the strictly lowest energy. This is a test and no proof.
* For couplings that are symmetric under the reflection of the chain a proof by reflection positivity is expected. It is not written out.

## 5. Earlier work

The method is that of Lieb and Mattis for the order of the energy levels of spin chains: a ground state without zeros, compared with a singlet. The pseudospin is known from the Hubbard model. No search was made for the statement on the gauge theory, and no priority is claimed.
