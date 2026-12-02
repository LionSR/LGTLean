# LGTLean

A Lean 4 formalization of lattice gauge theory in the Hamiltonian formulation:
Kogut–Susskind models on finite lattices, their Gauss laws and gauge-invariant
subspaces, the exact reductions that eliminate the gauge field or the matter
field, and the gauge-invariant tensor network states built on them. It follows
the line of work of Zohar, Burrello, Bañuls, Cirac and coauthors.

LGTLean is built on [TNLean](https://github.com/LionSR/TNLean) (matrix product
states and projected entangled pair states) and, through it, on
[QICLean](https://github.com/LionSR/QICLean) (many-body systems, Hamiltonians,
channels) and Mathlib.

## Scope

- **In scope.** Finite lattices. Gauge groups that are finite, or compact with
  link spaces taken in the flux or representation basis: `U(1)` with flux
  labels in `ℤ`, `SU(2)` with labels `(j, m, n)`. Operators act on finitely
  supported wave functions, so the untruncated Hamiltonian, the Gauss law and
  the reductions are statements of algebra. Truncations are treated afterwards,
  as compressions of the untruncated model.
- **Out of scope.** The Euclidean (path-integral) formulation, the continuum
  limit, and the analytic theory of the untruncated Hamiltonian (essential
  self-adjointness, spectra on `L²` of the gauge group). Statements about gaps
  and propagation are made for finite-dimensional models only.

## Layout

| Directory | Content | Imports |
|-----------|---------|---------|
| `LGTLean/Core/` | Nets of local algebras and interactions on them; link algebras, Gauss operators, the Kogut–Susskind interaction, gauge invariance | Mathlib, QICLean |
| `LGTLean/Reduction/` | Elimination of the gauge field, elimination of the matter field, dualities, truncations | `Core` |
| `LGTLean/Models/` | One directory for each model | `Core`, `Reduction` |
| `LGTLean/States/` | Gauge-invariant matrix product states and projected entangled pair states, the gauging map | all of the above, TNLean |

`Core` and `Reduction` do not import TNLean. The net of local algebras in
`Core/LocalNet.lean` is stated over an arbitrary ambient algebra and is meant
to move to QICLean once its interface is settled.

Only `Core/LocalNet.lean` and `Core/MatrixNet.lean` exist so far.

## Plan

| Stage | Content | Main sources |
|-------|---------|--------------|
| 0 | Link algebras, Gauss operators, gauge invariance of the Kogut–Susskind interaction, for a general gauge group and a general graph | Zohar–Burrello, arXiv:1409.3085 |
| 1 | One space dimension: pure gauge theory on a ring; `ℤ₂` with matter on an open chain | arXiv:1409.3085 |
| 2 | The lattice Schwinger model with flux labels in `ℤ`; elimination of the gauge field on an open chain; `ℤ_N` and flux truncations | Bañuls–Cichy–Cirac–Jansen, arXiv:1305.3765 |
| 3 | Elimination of matter fields | Zohar–Cirac, arXiv:1805.05347, arXiv:1905.00652 |
| 4 | Matrix product states with a local symmetry | Kull–Molnár–Zohar–Cirac, arXiv:1708.00362 |
| 5 | Two space dimensions with gauge group `ℤ₂`: the toric-code limit, strong coupling, duality with the transverse-field Ising model | arXiv:1409.3085 |
| 6 | A nonabelian finite group (`D₃`) and the quantum-double limit | arXiv:1409.3085; Bender–Zohar–Farace–Cirac, arXiv:1804.02082 |
| 7 | `SU(2)` in one space dimension in the representation basis | Bañuls–Cichy–Cirac–Jansen–Kühn, arXiv:1707.06434 |
| 8 | Gauging of states and gauge-invariant projected entangled pair states | Haegeman et al., arXiv:1407.1025; Blanik et al., arXiv:2410.18947 |

## Building

Never build Mathlib from source: fetch the prebuilt cache first.

```bash
lake exe cache get
test -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean
lake build
```

The toolchain in `lean-toolchain` is copied from TNLean at the revision pinned
in `lakefile.toml`; the two move together.

## License

Apache 2.0, see `LICENSE`.
