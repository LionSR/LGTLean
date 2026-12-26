# The `ℤ₄` gauge theory is two copies of the `ℤ₂` gauge theory

Lean files: `LGTLean/Gauge/Lattices/RectangleHeights.lean`, `LGTLean/Examples/Z4Square.lean`.

**Source.** arXiv:2503.20566v3 (Wu, Liu), `main_v2.tex`, lines 246–247: "for the 3D classical gauge theories, the `ℤ₄` theory is proven to be equivalent to the `ℤ₂ × ℤ₂` theory. While no proof is available in the quantum case, we *conjecture*
the equivalence here." The Hamiltonian, lines 150–160 without matter: `H_N = -h Σ_p (U_p + U_p†) + g Σ_e (2 - 2 cos(2πE_e/N))` with the Gauss law without charges, on square lattices with open boundaries.

| Statement (open rectangle, any size, all `h`, `g`) | Status |
|---|---|
| A unitary of the gauge-invariant spaces transforms `H₄` into `½ H₂ ⊗ 1 + 1 ⊗ ½ H₂` | Lean, `LGT.Z4Square.unitary_physicalHamiltonian` |
| The eigenvalues of `H₄` are the means of two eigenvalues of `H₂` | Lean, `hasEigenvalue_four_iff` |
| The lowest eigenvalues of `H₄` and `H₂` are equal | Lean, `isLeast_eigenvalue_iff` |
| The same on a torus | false in the full gauge-invariant space: exact diagonalization, `2 × 2` plaquettes |

So the critical couplings of the two theories, which the source finds to agree within errors (`0.330(5)` and `0.3285`), are equal as far as they are determined by the energies of the ground states on open lattices.

**Proof.** (1) On a rectangle the fluxes without divergence are the height functions on the plaquettes, for values in any abelian group (`LGT.Rectangle.heightEquiv`): the flux on a link is the difference of the heights on its two sides, with height zero outside. This turns `H_N` into the clock model with a
transverse field, and is Wegner's duality in the flux basis. (2) A height modulo four is a pair of signs, `0, 1, 2, 3 ↦ (+,+), (+,-), (-,-), (-,+)`. Then `2 cos(π(x-x')/2) = aa' + bb'`, and one step up or down changes exactly one sign. (3) Each family of signs is a height function modulo two. The unitary permutes basis states.

**Credit and novelty.** The conjecture and the route were found in another session of this project, which also checked the result by exact diagonalization; the computation was repeated here (`numerics/z4_two_copies_of_z2.py`). Step 2 is classical: arXiv:1108.2276v1, `duality_BKT.tex`, lines 2042–2063, has it for the
operators of the clock model in the same form. The classical gauge theories are treated in H. Grosse, C. B. Lang and H. Nicolai, Phys. Lett. B 98 (1981) 69, known to us only through its citations. arXiv:2405.14830v2, `main.tex`, line 487, already states for the Hamiltonian theory that it "decomposes into two decoupled
`ℤ₂` theories for every value of the coupling", with a reference to that paper and without a proof. So the statement was expected; a written proof for the Hamiltonian was not found in a short search.
