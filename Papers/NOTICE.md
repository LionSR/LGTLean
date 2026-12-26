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
| [arXiv:2004.07248v2](https://arxiv.org/abs/2004.07248v2) | Staircase Prethermalization and Constrained Dynamics in Lattice Gauge Theories | J. C. Halimeh, P. Hauke | `prethermalization.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2004.07254v2](https://arxiv.org/abs/2004.07254v2) | Origin of staircase prethermalization in lattice gauge theories | J. C. Halimeh, P. Hauke | `prethPRB.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2005.12688v1](https://arxiv.org/abs/2005.12688v1) | Suppressing Coherent Gauge Drift in Quantum Simulations | H. Lamm, S. Lawrence, Y. Yamauchi | `suppression.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2006.16248v2](https://arxiv.org/abs/2006.16248v2) | Faster Digital Quantum Simulation by Symmetry Protection | M. C. Tran, Y. Su, D. Carney, J. M. Taylor | `main-arxiv.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2007.00668v2](https://arxiv.org/abs/2007.00668v2) | Gauge-Symmetry Protection Using Single-Body Terms | J. C. Halimeh, H. Lang, J. Mildenberger, Z. Jiang, P. Hauke | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2104.07040v1](https://arxiv.org/abs/2104.07040v1) | Reliability of lattice gauge theories in the thermodynamic limit | M. Van Damme, H. Lang, P. Hauke, J. C. Halimeh | `dynamics.tex` | CC BY 4.0 |
| [arXiv:2110.06942v2](https://arxiv.org/abs/2110.06942v2) | Provably accurate simulation of gauge theories and bosonic systems | Y. Tong, V. V. Albert, J. R. McClean, J. Preskill, Y. Su | `main_quantum.tex` | CC BY 4.0 |
| [arXiv:2111.02427v2](https://arxiv.org/abs/2111.02427v2) | Stabilizing Disorder-Free Localization | J. C. Halimeh, H. Zhao, P. Hauke, J. Knolle | `arXiv_version.tex` | CC BY 4.0 |
| [arXiv:2204.13709v1](https://arxiv.org/abs/2204.13709v1) | Stabilizing Gauge Theories in Quantum Simulators: A Brief Review | J. C. Halimeh, P. Hauke | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2001.00024v1](https://arxiv.org/abs/2001.00024v1) | Reliability of lattice gauge theories | J. C. Halimeh, P. Hauke | `arXivVersion.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2009.07848v1](https://arxiv.org/abs/2009.07848v1) | Fate of Lattice Gauge Theories Under Decoherence | J. C. Halimeh, V. Kasper, P. Hauke | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2010.00009v1](https://arxiv.org/abs/2010.00009v1) | Diffusive-to-ballistic crossover of symmetry violation in open many-body systems | J. C. Halimeh, P. Hauke | `out.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2108.02203v2](https://arxiv.org/abs/2108.02203v2) | Stabilizing lattice gauge theories through simplified local pseudogenerators | J. C. Halimeh, L. Homeier, C. Schweizer, M. Aidelsburger, P. Hauke, F. Grusdt | `manuscript.tex` | CC BY 4.0 |
| [arXiv:2110.08041v1](https://arxiv.org/abs/2110.08041v1) | Suppressing nonperturbative gauge errors in the thermodynamic limit using local pseudogenerators | M. Van Damme, J. Mildenberger, F. Grusdt, P. Hauke, J. C. Halimeh | `LPGthermodynamic.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2203.01338v3](https://arxiv.org/abs/2203.01338v3) | Disorder-free localization with Stark gauge protection | H. Lang, P. Hauke, J. Knolle, F. Grusdt, J. C. Halimeh | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2403.14656v1](https://arxiv.org/abs/2403.14656v1) | Stabilizing Quantum Simulators Of Gauge Theories Against 1/f Noise | B. Kumar | `journalmain.tex` | CC BY 4.0 |
| [arXiv:2404.16454v2](https://arxiv.org/abs/2404.16454v2) | Stabilizing quantum simulations of lattice gauge theories by dissipation | T. Schmale, H. Weimer | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2405.18504v3](https://arxiv.org/abs/2405.18504v3) | Symmetry-protection Zeno phase transition in monitored lattice gauge theories | M. M. Wauters, E. Ballini, A. Biella, P. Hauke | `main.tex` | CC BY 4.0 |
| [arXiv:2409.04395v2](https://arxiv.org/abs/2409.04395v2) | Suppressing Gauge Drift in Quantum Simulations with Gauge Transformations | C. Ball | `main.tex` | CC BY 4.0 |
| [arXiv:1910.06341v2](https://arxiv.org/abs/1910.06341v2) | Statistical localization: from strong fragmentation to strong edge modes | T. Rakovszky, P. Sala, R. Verresen, M. Knap, F. Pollmann | `sliom_0220.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2108.10324v2](https://arxiv.org/abs/2108.10324v2) | Hilbert Space Fragmentation and Commutant Algebras | S. Moudgalya, O. I. Motrunich | `draft_fragmentation.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1805.07168v1](https://arxiv.org/abs/1805.07168v1) | The pair-flip model: a very entangled translationally invariant spin chain | L. Caha, D. Nagaj | `PFmodelpaper.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2304.04792v2](https://arxiv.org/abs/2304.04792v2) | Topologically stable ergodicity breaking from emergent higher-form symmetries in generalized quantum loop models | C. Stahl, R. Nandkishore, O. Hart | `condensed.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2308.00738v2](https://arxiv.org/abs/2308.00738v2) | Exact Mazur bounds in the pair-flip model and beyond | O. Hart | `main_240403.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2404.07825v2](https://arxiv.org/abs/2404.07825v2) | Hilbert space fragmentation from lattice geometry | P. H. Harkema, M. Iversen, A. E. B. Nielsen | `manuscript.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2406.19386v3](https://arxiv.org/abs/2406.19386v3) | Robust Hilbert space fragmentation in group-valued loop models | A. Khudorozhkov, C. Stahl, O. Hart, R. Nandkishore | `groop_loops.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2611.19470v1](https://arxiv.org/abs/2611.19470v1) | A Universal Algebraic Construction of Hilbert-Space Fragmentation | P. Padmanabhan, V. Korepin | `HSF-SUSY-arXiv-v1-APS.tex` | CC BY-NC-ND 4.0 |
| [arXiv:2004.00096v3](https://arxiv.org/abs/2004.00096v3) | Kinetically constrained freezing transition in a dipole-conserving system | A. Morningstar, V. Khemani, D. A. Huse | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2210.02469v1](https://arxiv.org/abs/2210.02469v1) | Exact solution for the filling-induced thermalization transition in a 1D fracton system | C. Pozderac, S. Speck, X. Feng, D. A. Huse, B. Skinner | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2210.15607v2](https://arxiv.org/abs/2210.15607v2) | Hilbert space fragmentation and slow dynamics in particle-conserving quantum East models | P. Brighi, M. Ljubotina, M. Serbyn | `far-East-Scipost.tex` | CC BY-NC-SA 4.0 |
| [arXiv:2307.01993v1](https://arxiv.org/abs/2307.01993v1) | Freezing transition in particle-conserving East model | C. Wang, Z.-C. Yang | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2409.15943v2](https://arxiv.org/abs/2409.15943v2) | Aspects of Hilbert space fragmentation in the quantum East model: fragmentation, subspace-restricted quantum scars, and effects of density-density interactions | M. Ganguli, S. Aditya, D. Sen | `Eastmodelv3.tex` | CC BY 4.0 |
| [arXiv:2501.13930v1](https://arxiv.org/abs/2501.13930v1) | Exponentially slow thermalization in 1D fragmented dynamics | C. Wang, S. Balasubramanian, Y. Han, E. Lake, X. Chen, Z.-C. Yang | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2503.09452v2](https://arxiv.org/abs/2503.09452v2) | Diagnostics of Hilbert space fragmentation, freezing transition, and its effects in the family of quantum East models involving varying range of constraints | S. Aditya | `main_v3.tex` | CC BY 4.0 |
| [arXiv:2604.15820v1](https://arxiv.org/abs/2604.15820v1) | Hilbert Space Fragmentation and Gauge Symmetry | T. Budde, M. Kristć Marinković, J. C. Pinto Barros | `main.tex` | CC BY 4.0 |
| [arXiv:2505.18143v1](https://arxiv.org/abs/2505.18143v1) | Statistical Localization in a Rydberg Simulator of U(1) Lattice Gauge Theory | P. R. Datla, L. Zhao, W. W. Ho, N. Klco, H. Loh | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2510.12800v3](https://arxiv.org/abs/2510.12800v3) | Prethermal gauge structure and surface growth in ℤ₂ lattice gauge theories | L. Homeier, A. Pizzi, H. Zhao, J. C. Halimeh, F. Grusdt, A. M. Rey | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2106.09032v1](https://arxiv.org/abs/2106.09032v1) | Gauge protection in non-Abelian lattice gauge theories | J. C. Halimeh, H. Lang, P. Hauke | `main.tex` | CC BY 4.0 |
| [arXiv:2211.01380v2](https://arxiv.org/abs/2211.01380v2) | Large-Scale 2+1D U(1) Gauge Theory with Dynamical Matter in a Cold-Atom Quantum Simulator | J. Osborne, I. P. McCulloch, B. Yang, P. Hauke, J. C. Halimeh | `arXiv_version.tex` | non-exclusive-distrib 1.0 |
| [arXiv:gr-qc/9411007v1](https://arxiv.org/abs/gr-qc/9411007v1) | Spin Network States in Gauge Theory | J. C. Baez | `main.tex` | assumed 1991–2003 |
| [arXiv:1001.3807v3](https://arxiv.org/abs/1001.3807v3) | PEPS as ground states: degeneracy and topology | Norbert Schuch, Ignacio Cirac, David Perez-Garcia | `paper_v3.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1204.6574v2](https://arxiv.org/abs/1204.6574v2) | Simulating Compact Quantum Electrodynamics with ultracold atoms: Probing confinement and nonperturbative effects | Erez Zohar, J. Ignacio Cirac, Benni Reznik | `U1.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1208.4299v2](https://arxiv.org/abs/1208.4299v2) | Simulating 2+1d Lattice QED with dynamical matter using ultracold atoms | Erez Zohar, J. Ignacio Cirac, Benni Reznik | `FSG.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1211.2241v2](https://arxiv.org/abs/1211.2241v2) | A cold-atom quantum simulator for SU(2) Yang-Mills lattice gauge theory | Erez Zohar, J. Ignacio Cirac, Benni Reznik | `YM1d.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1310.4118v1](https://arxiv.org/abs/1310.4118v1) | Matrix Product States for Lattice Field Theories | Mari Carmen Bañuls, Krzysztof Cichy, J. Ignacio Cirac, Karl Jansen, Hana Saito | `lat13-mps.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1407.4995v2](https://arxiv.org/abs/1407.4995v2) | Quantum simulation of the Schwinger model: A study of feasibility | Stefan Kühn, J. Ignacio Cirac, Mari-Carmen Bañuls | `Qsim_QED_source.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1412.0596v1](https://arxiv.org/abs/1412.0596v1) | The temperature dependence of the chiral condensate in the Schwinger model with Matrix Product States | Hana Saito, Mari Carmen Bañuls, Krzysztof Cichy, J. Ignacio Cirac, Karl Jansen | `201406LatticePoS_saitouh.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1412.5604v3](https://arxiv.org/abs/1412.5604v3) | Matrix product operators for symmetry-protected topological phases: Gauging and edge theories | Dominic J. Williamson, Nick Bultinck, Michael Mariën, Mehmet B. Sahinoglu, Jutho Haegeman, Frank Verstraete | `SPT.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1505.00279v1](https://arxiv.org/abs/1505.00279v1) | Thermal evolution of the Schwinger model with Matrix Product Operators | M. C. Bañuls, K. Cichy, J. I. Cirac, K. Jansen, H. Saito | `letter_bbl.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1511.00794v2](https://arxiv.org/abs/1511.00794v2) | Thermal evolution of the one-flavour Schwinger model using Matrix Product States | H. Saito, M. C. Bañuls, K. Cichy, J. I. Cirac, K. Jansen | `201510LatticePoS_saitouh_arXiv.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1606.00608v4](https://arxiv.org/abs/1606.00608v4) | Matrix Product Density Operators: Renormalization Fixed Points and Boundary Theories | J.I. Cirac, D. Perez-Garcia, N. Schuch, F. Verstraete | `RFP_definitivo/MPDO-15-11-16-David.tex`, `MPDO-22-12-17-2.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1607.03656v2](https://arxiv.org/abs/1607.03656v2) | Digital quantum simulation of $\mathbb{Z}_2$ lattice gauge theories with dynamical fermionic matter | Erez Zohar, Alessandro Farace, Benni Reznik, J. Ignacio Cirac | `Z2Sim.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1611.00705v2](https://arxiv.org/abs/1611.00705v2) | Density Induced Phase Transitions in the Schwinger Model: A Study with Matrix Product States | Mari Carmen Bañuls, Krzysztof Cichy, J. Ignacio Cirac, Karl Jansen, Stefan Kühn | `Schwinger_multi_flavor_shortened.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1611.01458v1](https://arxiv.org/abs/1611.01458v1) | The multi-flavor Schwinger model with chemical potential - Overcoming the sign problem with Matrix Product States | Mari Carmen Bañuls, Krzysztof Cichy, J. Ignacio Cirac, Karl Jansen, Stefan Kühn, Hana Saito | `PoS_Lattice2016_Kuehn.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1611.04791v1](https://arxiv.org/abs/1611.04791v1) | Towards overcoming the Monte Carlo sign problem with tensor networks | Mari Carmen Bañuls, Krzysztof Cichy, J. Ignacio Cirac, Karl Jansen, Stefan Kühn, Hana Saito | `CICHY_Krzysztof_CONF12-arxiv.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1702.05492v3](https://arxiv.org/abs/1702.05492v3) | Quantum Simulation of the Abelian-Higgs Lattice Gauge Theory with Ultracold Atoms | Daniel González-Cuadra, Erez Zohar, J. Ignacio Cirac | `NJP.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1706.07329v2](https://arxiv.org/abs/1706.07329v2) | A generalization of the injectivity condition for Projected Entangled Pair States | Andras Molnar, Yimin Ge, Norbert Schuch, J. Ignacio Cirac | `cornerproblem.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1804.04964v1](https://arxiv.org/abs/1804.04964v1) | Normal projected entangled pair states generating the same state | Andras Molnar, José Garre-Rubio, David Pérez-García, Norbert Schuch, J. Ignacio Cirac | `paper_normal.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1810.12838v2](https://arxiv.org/abs/1810.12838v2) | Tensor Networks and their use for Lattice Gauge Theories | Mari Carmen Bañuls, Krzysztof Cichy, J. Ignacio Cirac, Karl Jansen, Stefan Kühn | `TNS_and_LGT.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1811.04899v1](https://arxiv.org/abs/1811.04899v1) | Gaussian states for the variational study of (1+1)-dimensional lattice gauge models | P. Sala, T. Shi, S. Kühn, M. C. Bañuls, E. Demler, J. I. Cirac | `PoS_Lattice2018_Kuehn.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1911.00003v1](https://arxiv.org/abs/1911.00003v1) | Simulating Lattice Gauge Theories within Quantum Technologies | M.C. Bañuls, R. Blatt, J. Catani, A. Celi, J.I. Cirac, M. Dalmonte, L. Fallani, K. Jansen, M. Lewenstein, S. Montangero, C.A. Muschik, B. Reznik, E. Rico, L. Tagliacozzo, K. Van Acoleyen, F. Verstraete, U.-J. Wiese, M. Wingate, J. Zakrzewski, P. Zoller | `20191031review.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2006.10038v2](https://arxiv.org/abs/2006.10038v2) | Real-time dynamics in 2+1d compact QED using complex periodic Gaussian states | Julian Bender, Patrick Emonts, Erez Zohar, J. Ignacio Cirac | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2007.11630v1](https://arxiv.org/abs/2007.11630v1) | Simulating 2+1d $\mathbb{Z}_3$ lattice gauge theory with iPEPS | Daniel Robaina, Mari Carmen Bañuls, J. Ignacio Cirac | `Energy.tex`, `appendix.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2008.00882v2](https://arxiv.org/abs/2008.00882v2) | Variational Monte Carlo simulation with tensor networks of a pure $\mathbb{Z}_3$ gauge theory in (2+1)d | Patrick Emonts, Mari Carmen Bañuls, J. Ignacio Cirac, Erez Zohar | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2011.12127v2](https://arxiv.org/abs/2011.12127v2) | Matrix Product States and Projected Entangled Pair States: Concepts, Symmetries, and Theorems | Ignacio Cirac, David Perez-Garcia, Norbert Schuch, Frank Verstraete | `TN-Review-main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2104.08170v1](https://arxiv.org/abs/2104.08170v1) | Density of States of the lattice Schwinger model | Irene Papaefstathiou, Daniel Robaina, J. Ignacio Cirac, Mari Carmen Bañuls | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2304.05916v1](https://arxiv.org/abs/2304.05916v1) | A variational Monte Carlo algorithm for lattice gauge theories with continuous gauge groups: a study of (2+1)-dimensional compact QED with dynamical fermions at finite density | Julian Bender, Patrick Emonts, J. Ignacio Cirac | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2502.20257v2](https://arxiv.org/abs/2502.20257v2) | Symmetry defects and gauging for quantum states with matrix product unitary symmetries | Adrián Franco-Rubio, Arkadiusz Bochniak, J. Ignacio Cirac | `main.tex` | CC BY 4.0 |
| [arXiv:2610.35286v1](https://arxiv.org/abs/2610.35286v1) | Log-Sobolev inequality for 2D $\mathrm{SU}(N)$ lattice gauge theory at all couplings | Jack Piazza, Hao Shen | `main.tex` | CC0 1.0 |
| [arXiv:2611.39042v1](https://arxiv.org/abs/2611.39042v1) | Anisotropic lattice Yang-Mills: mass gap at semi-strong couplings | Hao Shen | `3d-one-beta.tex` | CC0 1.0 |
| [arXiv:2202.03451v3](https://arxiv.org/abs/2202.03451v3) | Scars from protected zero modes and beyond in $U(1)$ quantum link and quantum dimer models | S. Biswas, D. Banerjee, A. Sen | `QScarsv5.tex` | CC BY 4.0 |
| [arXiv:2311.06773v1](https://arxiv.org/abs/2311.06773v1) | Sublattice scars and beyond in two-dimensional $U(1)$ quantum link lattice gauge theories | I. Sau, P. Stornati, D. Banerjee, A. Sen | `main.tex` | CC BY 4.0 |
| [arXiv:2603.03062v1](https://arxiv.org/abs/2603.03062v1) | Exact stabilizer scars in two-dimensional $U(1)$ lattice gauge theory | S. Gupta, P. Sierant, L. Santos, P. Stornati | `main.tex` | CC BY 4.0 |
| [arXiv:2508.03802v1](https://arxiv.org/abs/2508.03802v1) | Geometric fragmentation and anomalous thermalization in cubic dimer model | J. Steinegger, D. Banerjee, E. Huffman, L. Rammelmüller | `arXiv.tex` | CC BY 4.0 |
| [arXiv:1310.2603v2](https://arxiv.org/abs/1310.2603v2) | On the asymptotics of dimers on tori | R. W. Kenyon, N. Sun, D. B. Wilson | `torus.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1601.06354v1](https://arxiv.org/abs/1601.06354v1) | Domino Tilings of the Torus | F. Impellizieri | `Diss_Fillipo.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1912.04300v3](https://arxiv.org/abs/1912.04300v3) | Hilbert-Space Fragmentation from Strict Confinement | Z.-C. Yang, F. Liu, A. V. Gorshkov, T. Iadecola | `manuscript_v3.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2305.07012v3](https://arxiv.org/abs/2305.07012v3) | Flux fractionalization transition in anisotropic $S=1$ antiferromagnets and dimer-loop models | Kedar Damle, Souvik Kundu | `fluxfrac_resubX.tex` | arXiv non-exclusive |
| [arXiv:2602.10205v1](https://arxiv.org/abs/2602.10205v1) | A web of exact mappings from RK models to spin chains | G. Singh, I. Sodemann | `RK_models.tex` | CC BY 4.0 |
| [arXiv:2204.01740v1](https://arxiv.org/abs/2204.01740v1) | Height-conserving quantum dimer models | Z. Yan, Z. Y. Meng, D. A. Huse, A. Chan | `2022_04_04_dimer_paper1_arxiv_v1.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2607.09580v1](https://arxiv.org/abs/2607.09580v1) | Thermalization in a Height-Conserving Quantum Dimer Model | J. Feng, J. Ren, Z. Yan | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2011.10055v1](https://arxiv.org/abs/2011.10055v1) | Emergent Fracton Dynamics in a Non-Planar Dimer Model | J. Feldmeier, F. Pollmann, M. Knap | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1404.6509v2](https://arxiv.org/abs/1404.6509v2) | Flip invariance for domino tilings of three-dimensional regions with two floors | P. H. Milet, N. C. Saldanha | `tilings3D_twofloors_artigo.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1912.12102v2](https://arxiv.org/abs/1912.12102v2) | Domino tilings of cylinders: the domino group and connected components under flips | N. C. Saldanha | `regulardisk.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2209.03109v3](https://arxiv.org/abs/2209.03109v3) | 3D domino tilings: irregular disks and connected components under flips | R. de Marreiros | `irregdisks.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2211.10935v1](https://arxiv.org/abs/2211.10935v1) | Components of domino tilings under flips in quadriculated cylinder and torus | Q. Liu, J. Wang, C. Li, H. Zhang | `dominotiling10.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1702.00798v3](https://arxiv.org/abs/1702.00798v3) | On the connectivity of spaces of three-dimensional tilings | J. Freire, C. Klivans, P. H. Milet, N. C. Saldanha | `twist-torus.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2208.13800v3](https://arxiv.org/abs/2208.13800v3) | Strong Hilbert space fragmentation via emergent quantum drums in two dimensions | A. Chattopadhyay, B. Mukherjee, K. Sengupta, A. Sen | `2dmodel_v4.tex` | CC BY 4.0 |
| [arXiv:2612.27851v1](https://arxiv.org/abs/2612.27851v1) | Quantum chaos in two-dimensional constrained systems with subsystem symmetries | A. Panda, A. Chattopadhyay, A. Sen, K. Sengupta | `Main_SciPost_LaTeX.tex` | CC BY 4.0 |
| [arXiv:2405.08273v2](https://arxiv.org/abs/2405.08273v2) | From the Quantum Breakdown Model to the Lattice Gauge Theory | Y.-M. Hu, B. Lian | `revised_manuscript.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2604.12907v1](https://arxiv.org/abs/2604.12907v1) | Hilbert Space Fragmentation from Generalized Symmetries | T. Budde, M. Kristć Marinković, J. C. Pinto Barros | `main.tex` | CC BY 4.0 |

arXiv:2410.18947, arXiv:2206.08909 and arXiv:2110.06942 are published under CC BY 4.0 and could be vendored with
attribution; they are kept link only so that the directory has one rule.
