# LGTLean

A Lean 4 library for lattice gauge theory in the Hamiltonian formulation, built on Mathlib. It
contains Kogut–Susskind models with finite and compact gauge groups, their Gauss laws and
gauge-invariant subspaces, the exact transformations that eliminate the gauge field or the matter
field, spectral gaps and confinement at strong coupling, phase transitions, error bounds for quantum
simulation, and gauge-invariant tensor network states.

The central objects are general. A lattice is a directed graph, a plaquette is a
closed path in it, the gauge group is any group, and links and matter are algebras with an action of
it. The
Hamiltonian

    H = Σ_e E_e + Σ_v M_v + Σ_p β_p tr W(p) + Σ_h t_h ψ†_x W(h) ψ_y

commutes with every gauge transformation (`LGT.GaugeSystem.KogutSusskind.commute_gauge_hamiltonian`),
and the models are instances.

## Where to find what

**Results by subject.** Each page states the theorems with their hypotheses, and names the
declaration and the source.

| Page | Subject |
|---|---|
| [Gauge systems](docs/results/gauge-systems.md) | links in the group-element, flux and representation bases; the Gauss law; elimination of the gauge field and of matter; dualities |
| [Yang–Mills theory](docs/results/yang-mills.md) | the untruncated Hamiltonian on `L²`; gap, static potential and glueballs at strong coupling, uniformly in the volume |
| [Compact QED](docs/results/compact-qed.md) | static charges, integer heights, the two-dimensional Wilson measure |
| [Dynamical quarks](docs/results/quarks.md) | vacua, baryon density, string breaking and metastability |
| [Phase transitions](docs/results/phases.md) | deconfinement at positive temperature; the `ℤ₂` theory and finite groups at zero temperature; Ising and Potts models |
| [Topological order](docs/results/topological-order.md) | the toric code in one and two fields, finite-group doubles, static charges, winding excitations |
| [Area laws and clustering](docs/results/entanglement.md) | entropy bounds from a gap, thermal states, approximation by tensor networks |
| [Tensor network states](docs/results/tensor-network-states.md) | matrix product and projected entangled pair states with a local symmetry; fermionic Gaussian states |
| [Dynamics and simulation](docs/results/dynamics.md) | effective Hamiltonians, product formulas, truncation of the link spaces, protection of the Gauss law |
| [Vertex models and scars](docs/results/vertex-and-scars.md) | the trivalent `SU(3)` vertex; quantum link models |

**Other documents.**

* [Settled claims](docs/results/settled-claims.md): conjectures of the literature proved or refuted
  here. The register with exact quotations and open questions is
  [docs/conjectures](docs/conjectures/README.md).
* [docs/examples.md](docs/examples.md): examples of the source papers and the declarations that
  formalize them.
* [docs/paper-gaps](docs/paper-gaps/README.md): differences between a source and its formalization,
  such as corrected misprints and scope restrictions.
* [docs/mass_gap.md](docs/mass_gap.md): the gap theorems, what they assume, and what is open.
* [docs/notes](docs/notes/README.md): longer accounts of single results.
* [docs/plan.md](docs/plan.md): architecture, conventions (section 2.4) and open tasks.
* [comparator](comparator/README.md): the main theorems of nine results, stated in terms of Mathlib
  alone.

**What is not claimed.** The gap theorems hold at a fixed lattice spacing, and most of them at strong
coupling. The mass gap of the four-dimensional continuum theory is open.

## Source tree

A declaration lives in the lowest directory whose objects suffice to state it, and imports point
downwards in this table. `scripts/check_import_layers.py` checks the second rule.

| Directory | Content |
|---|---|
| `LGTLean/TauCeti/` | Clebsch–Gordan coefficients of `SU(2)`, copied from the library Tau Ceti |
| `LGTLean/Net/` | mathematics without gauge theory: local algebras and their interactions, spectral perturbation theory, product formulas, statistical mechanics |
| `LGTLean/Gauge/` | lattices, links and matter, the gauge group and its action, Wilson lines, the Kogut–Susskind Hamiltonian |
| `LGTLean/Rep/` | representations of the observable algebra, the gauge-invariant subspace, static charge sectors |
| `LGTLean/Realization/` | concrete links and matter: finite groups, `U(1)` fluxes, `SU(2)` spins, compact groups, fermions |
| `LGTLean/Reduction/` | elimination of the gauge field or the matter field, dualities, truncations, perturbation of product vacua |
| `LGTLean/Models/` | one directory for each model |
| `LGTLean/States/` | matrix product states and projected entangled pair states with gauge symmetry; the first layer that imports TNLean |
| `LGTLean/Examples/` | concrete instances, theorems that combine several models, counterexamples |

Good files to start with: `Gauge/Lattice.lean`, `Gauge/Link.lean`, `Gauge/System.lean`,
`Gauge/KogutSusskind.lean`, `Rep/Basic.lean`, and for a first model
`Models/Schwinger/GaugeElimination.lean`.

## Building

The toolchain is in `lean-toolchain`. Mathlib is downloaded and never compiled:

```bash
lake exe cache get
lake build                        # the library; several hours on four cores
lake build LGTLean.Gauge.System   # one file and what it imports
```

LGTLean requires [TNLean](https://github.com/LionSR/TNLean) (tensor networks) and through it
[QICLean](https://github.com/LionSR/QICLean) (many-body systems, channels). Lake compiles the files of
both that are imported.

## Contributing

Anyone can add a proof, with or without AI. [mission.yaml](mission.yaml) lists what to read and what
to prove next, [CLAUDE.md](CLAUDE.md) the rules for code and docstrings, and [AGENTS.md](AGENTS.md)
instructions for agents. A new result goes into the page of its subject in `docs/results/`.

## License

Apache 2.0, see [LICENSE](LICENSE).
