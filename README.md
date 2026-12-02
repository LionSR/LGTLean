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

| Layer | Directory | Content | May import |
|-------|-----------|---------|------------|
| **Net** | `LGTLean/Net/` | Nets of local algebras (`ManyBody.LocalNet`), interactions on them, commuting site algebras (`ManyBody.SiteAlgebras`), the net of matrix algebras | Mathlib, QICLean |
| **Gauge** | `LGTLean/Gauge/` | Lattices, link and matter structures, the gauge group and its action, Wilson lines, the Kogut–Susskind interaction, gauge invariance | Net |
| **Rep** | `LGTLean/Rep/` | Representations of the observable algebra, the gauge-invariant subspace, sectors, intertwiners | Gauge |
| **Realization** | `LGTLean/Realization/` | Concrete link and matter algebras: finite groups, the flux basis of an abelian group, the representation basis of `SU(2)`, spins and hard-core bosons | Rep |
| **Reduction** | `LGTLean/Reduction/` | Elimination of the gauge field and of the matter field, dualities, truncations | Realization |
| **Models** | `LGTLean/Models/` | One directory for each model | Reduction |
| **States** | `LGTLean/States/` | Gauge-invariant matrix product states and projected entangled pair states, the gauging map | all of the above, TNLean |

Only `Net` and `States` may import QICLean and TNLean modules directly;
nothing below `States` imports TNLean. `Net` mentions no gauge theory and is
meant to move to QICLean once its interface is settled.

The architecture, the conventions, the staged plan with its sources and the
current status are in [`docs/plan.md`](docs/plan.md). Reading notes on the
sources are in `docs/sources/`.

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
