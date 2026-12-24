# Notice for the `Papers/` directory

The formalization cites its sources by arXiv identifier, version, equation
label and line range of the LaTeX source. The sources themselves are **not
redistributed** with this repository: the arXiv non-exclusive distribution
license grants no downstream redistribution right, and no author permission
has been obtained. Every entry below is link only. `Papers/*/` is ignored by
git.

To obtain local copies at the pinned versions, so that line ranges in
docstrings refer to a fixed file, run

```bash
python3 scripts/fetch_papers.py
```

Copyright in these works remains with their authors and, where applicable,
their publishers. The top-level `LICENSE` does not apply to them.

## Sources

| Exact source | Title | Authors | Main source file | arXiv license |
|---|---|---|---|---|
| [arXiv:1409.3085v2](https://arxiv.org/abs/1409.3085v2) | A Formulation of Lattice Gauge Theories for Quantum Simulations | E. Zohar, M. Burrello | `LGT.tex` | [non-exclusive-distrib 1.0](https://arxiv.org/licenses/nonexclusive-distrib/1.0/) |
| [arXiv:1503.02312v2](https://arxiv.org/abs/1503.02312v2) | Quantum Simulations of Lattice Gauge Theories using Ultracold Atoms in Optical Lattices | E. Zohar, J. I. Cirac, B. Reznik | `progrep.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1305.3765v2](https://arxiv.org/abs/1305.3765v2) | The mass spectrum of the Schwinger model with Matrix Product States | M. C. Bañuls, K. Cichy, J. I. Cirac, K. Jansen | `MPSSchwinger.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1505.04441v3](https://arxiv.org/abs/1505.04441v3) | Non-Abelian string breaking phenomena with Matrix Product States | S. Kühn, E. Zohar, J. I. Cirac, M. C. Bañuls | `SU2.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1707.06434v2](https://arxiv.org/abs/1707.06434v2) | Efficient Basis Formulation for (1+1)-Dimensional SU(2) Lattice Gauge Theory: Spectral calculations with matrix product states | M. C. Bañuls, K. Cichy, J. I. Cirac, K. Jansen, S. Kühn | `SU2_nolinks.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1805.05347v2](https://arxiv.org/abs/1805.05347v2) | Eliminating fermionic matter fields in lattice gauge theories | E. Zohar, J. I. Cirac | `Fermions.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1905.00652v2](https://arxiv.org/abs/1905.00652v2) | Removing Staggered Fermionic Matter in U(N) and SU(N) Lattice Gauge Theories | E. Zohar, J. I. Cirac | `Fermions.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1708.00362v2](https://arxiv.org/abs/1708.00362v2) | Classification of Matrix Product States with a Local (Gauge) Symmetry | I. Kull, A. Molnár, E. Zohar, J. I. Cirac | `MPS_w_Gauge_symm_updated_Arxiv.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1511.08426v2](https://arxiv.org/abs/1511.08426v2) | Building Projected Entangled Pair States with a Local Gauge Symmetry | E. Zohar, M. Burrello | `GIPEPS.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2410.18947v2](https://arxiv.org/abs/2410.18947v2) | Internal structure of gauge-invariant Projected Entangled Pair States | D. Blanik, J. Garre-Rubio, A. Molnár, E. Zohar | `main.tex` | [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) |
| [arXiv:1407.1025v2](https://arxiv.org/abs/1407.1025v2) | Gauging quantum states: from global to local symmetries in many-body systems | J. Haegeman, K. Van Acoleyen, N. Schuch, J. I. Cirac, F. Verstraete | `gauge_manualbib.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2209.07355v2](https://arxiv.org/abs/2209.07355v2) | Gauging quantum states with non-anomalous matrix product operator symmetries | J. Garre-Rubio, I. Kull | `GaugingMPOsymmetries.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1607.08121v2](https://arxiv.org/abs/1607.08121v2) | Digital lattice gauge theories | E. Zohar, A. Farace, B. Reznik, J. I. Cirac | `DigSimLong_Final.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1804.02082v1](https://arxiv.org/abs/1804.02082v1) | Digital quantum simulation of lattice gauge theories in three spatial dimensions | J. Bender, E. Zohar, A. Farace, J. I. Cirac | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1303.5040v3](https://arxiv.org/abs/1303.5040v3) | Quantum simulations of gauge theories with ultracold atoms: local gauge invariance from angular momentum conservation | E. Zohar, J. I. Cirac, B. Reznik | `Gauge.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1507.08837v2](https://arxiv.org/abs/1507.08837v2) | Fermionic Projected Entangled Pair States and Local U(1) Gauge Theories | E. Zohar, M. Burrello, T. B. Wahl, J. I. Cirac | `U1PEPS.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1607.08115v1](https://arxiv.org/abs/1607.08115v1) | Projected Entangled Pair States with non-Abelian gauge symmetries: an SU(2) study | E. Zohar, T. B. Wahl, M. Burrello, J. I. Cirac | `SU2PEPS.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1710.11013v2](https://arxiv.org/abs/1710.11013v2) | Combining Tensor Networks with Monte Carlo Methods for Lattice Gauge Theories | E. Zohar, J. I. Cirac | `MC.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1805.05190v2](https://arxiv.org/abs/1805.05190v2) | Variational study of U(1) and SU(2) lattice gauge theories with Gaussian states in 1+1 dimensions | P. Sala, T. Shi, S. Kühn, M. C. Bañuls, E. Demler, J. I. Cirac | `LGTSU2_U1_prd.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2206.08909v2](https://arxiv.org/abs/2206.08909v2) | Quantum Simulation of Z2 Lattice Gauge theory with minimal resources | R. Irmejs, M. C. Bañuls, J. I. Cirac | `main.tex` | CC BY 4.0 |
| [arXiv:1105.0675v1](https://arxiv.org/abs/1105.0675v1) | Schrieffer-Wolff transformation for quantum many-body systems | S. Bravyi, D. DiVincenzo, D. Loss | `longSWpaper_v5.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1205.5440v1](https://arxiv.org/abs/1205.5440v1) | Generalized Schrieffer-Wolff Formalism for Dissipative Systems | E. M. Kessler | `Lindblad_SW.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1509.05386v3](https://arxiv.org/abs/1509.05386v3) | A Rigorous Theory of Many-Body Prethermalization for Periodically Driven and Closed Quantum Systems | D. Abanin, W. De Roeck, W. W. Ho, F. Huveneers | `slowheating_nonperturbative_submitted.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1607.05277v2](https://arxiv.org/abs/1607.05277v2) | Pre-thermal phases of matter protected by time-translation symmetry | D. V. Else, B. Bauer, C. Nayak | `prethermal.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1910.03584v3](https://arxiv.org/abs/1910.03584v3) | Long-lived interacting phases of matter protected by multiple time-translation symmetries in quasiperiodically-driven systems | D. V. Else, W. W. Ho, P. T. Dumitrescu | `qp_smooth_driving.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1912.08854v3](https://arxiv.org/abs/1912.08854v3) | A Theory of Trotter Error | A. M. Childs, Y. Su, M. C. Tran, N. Wiebe, S. Zhu | `TrotterErrorTheory.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2005.12688v1](https://arxiv.org/abs/2005.12688v1) | Suppressing Coherent Gauge Drift in Quantum Simulations | H. Lamm, S. Lawrence, Y. Yamauchi | `suppression.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2006.16248v2](https://arxiv.org/abs/2006.16248v2) | Faster Digital Quantum Simulation by Symmetry Protection | M. C. Tran, Y. Su, D. Carney, J. M. Taylor | `main-arxiv.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2007.00668v2](https://arxiv.org/abs/2007.00668v2) | Gauge-Symmetry Protection Using Single-Body Terms | J. C. Halimeh, H. Lang, J. Mildenberger, Z. Jiang, P. Hauke | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2110.06942v2](https://arxiv.org/abs/2110.06942v2) | Provably accurate simulation of gauge theories and bosonic systems | Y. Tong, V. V. Albert, J. R. McClean, J. Preskill, Y. Su | `main_quantum.tex` | CC BY 4.0 |
| [arXiv:2204.13709v1](https://arxiv.org/abs/2204.13709v1) | Stabilizing Gauge Theories in Quantum Simulators: A Brief Review | J. C. Halimeh, P. Hauke | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:gr-qc/9411007v1](https://arxiv.org/abs/gr-qc/9411007v1) | Spin Network States in Gauge Theory | J. C. Baez | `main.tex` | assumed 1991–2003 |

arXiv:2410.18947, arXiv:2206.08909 and arXiv:2110.06942 are published under CC BY 4.0 and could be vendored with
attribution; they are kept link only so that the directory has one rule.
