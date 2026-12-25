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
| [arXiv:1909.12657v3](https://arxiv.org/abs/1909.12657v3) | Confinement and lack of thermalization after quenches in the bosonic Schwinger model | T. Chanda, J. Zakrzewski, M. Lewenstein, L. Tagliacozzo | `supple_bsm_jz.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1910.03584v3](https://arxiv.org/abs/1910.03584v3) | Long-lived interacting phases of matter protected by multiple time-translation symmetries in quasiperiodically-driven systems | D. V. Else, W. W. Ho, P. T. Dumitrescu | `qp_smooth_driving.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1912.08854v3](https://arxiv.org/abs/1912.08854v3) | A Theory of Trotter Error | A. M. Childs, Y. Su, M. C. Tran, N. Wiebe, S. Zhu | `TrotterErrorTheory.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2005.12688v1](https://arxiv.org/abs/2005.12688v1) | Suppressing Coherent Gauge Drift in Quantum Simulations | H. Lamm, S. Lawrence, Y. Yamauchi | `suppression.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2006.16248v2](https://arxiv.org/abs/2006.16248v2) | Faster Digital Quantum Simulation by Symmetry Protection | M. C. Tran, Y. Su, D. Carney, J. M. Taylor | `main-arxiv.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2007.00668v2](https://arxiv.org/abs/2007.00668v2) | Gauge-Symmetry Protection Using Single-Body Terms | J. C. Halimeh, H. Lang, J. Mildenberger, Z. Jiang, P. Hauke | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2104.07040v1](https://arxiv.org/abs/2104.07040v1) | Reliability of lattice gauge theories in the thermodynamic limit | M. Van Damme, H. Lang, P. Hauke, J. C. Halimeh | `dynamics.tex` | CC BY 4.0 |
| [arXiv:2110.06942v2](https://arxiv.org/abs/2110.06942v2) | Provably accurate simulation of gauge theories and bosonic systems | Y. Tong, V. V. Albert, J. R. McClean, J. Preskill, Y. Su | `main_quantum.tex` | CC BY 4.0 |
| [arXiv:2111.02427v2](https://arxiv.org/abs/2111.02427v2) | Stabilizing Disorder-Free Localization | J. C. Halimeh, H. Zhao, P. Hauke, J. Knolle | `arXiv_version.tex` | CC BY 4.0 |
| [arXiv:2204.13709v1](https://arxiv.org/abs/2204.13709v1) | Stabilizing Gauge Theories in Quantum Simulators: A Brief Review | J. C. Halimeh, P. Hauke | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:gr-qc/9411007v1](https://arxiv.org/abs/gr-qc/9411007v1) | Spin Network States in Gauge Theory | J. C. Baez | `main.tex` | assumed 1991–2003 |
| [arXiv:1001.3807v3](https://arxiv.org/abs/1001.3807v3) | PEPS as ground states: degeneracy and topology | Norbert Schuch, Ignacio Cirac, David Perez-Garcia | `paper_v3.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1011.6072v2](https://arxiv.org/abs/1011.6072v2) | Essential self-adjointness of magnetic Schrödinger operators on locally finite graphs | Ognjen Milatovic | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1211.0407v2](https://arxiv.org/abs/1211.0407v2) | Self-adjoint extensions of discrete magnetic Schrödinger operators | Ognjen Milatovic, Françoise Truc | `main.tex` | non-exclusive-distrib 1.0 |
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
| [arXiv:2006.16229v5](https://arxiv.org/abs/2006.16229v5) | A probabilistic mechanism for quark confinement | Sourav Chatterjee | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2007.11630v1](https://arxiv.org/abs/2007.11630v1) | Simulating 2+1d $\mathbb{Z}_3$ lattice gauge theory with iPEPS | Daniel Robaina, Mari Carmen Bañuls, J. Ignacio Cirac | `Energy.tex`, `appendix.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2008.00882v2](https://arxiv.org/abs/2008.00882v2) | Variational Monte Carlo simulation with tensor networks of a pure $\mathbb{Z}_3$ gauge theory in (2+1)d | Patrick Emonts, Mari Carmen Bañuls, J. Ignacio Cirac, Erez Zohar | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2011.12127v2](https://arxiv.org/abs/2011.12127v2) | Matrix Product States and Projected Entangled Pair States: Concepts, Symmetries, and Theorems | Ignacio Cirac, David Perez-Garcia, Norbert Schuch, Frank Verstraete | `TN-Review-main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2104.08170v1](https://arxiv.org/abs/2104.08170v1) | Density of States of the lattice Schwinger model | Irene Papaefstathiou, Daniel Robaina, J. Ignacio Cirac, Mari Carmen Bañuls | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2304.05916v1](https://arxiv.org/abs/2304.05916v1) | A variational Monte Carlo algorithm for lattice gauge theories with continuous gauge groups: a study of (2+1)-dimensional compact QED with dynamical fermions at finite density | Julian Bender, Patrick Emonts, J. Ignacio Cirac | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2502.20257v2](https://arxiv.org/abs/2502.20257v2) | Symmetry defects and gauging for quantum states with matrix product unitary symmetries | Adrián Franco-Rubio, Arkadiusz Bochniak, J. Ignacio Cirac | `main.tex` | CC BY 4.0 |
| [arXiv:2506.00755v4](https://arxiv.org/abs/2506.00755v4) | The Kogut-Susskind Hamiltonian from the orbifold lattice at finite lattice spacing | G. Bergner, M. Hanada, E. Mendicelli | `arXiv_v4.tex` | [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) |
| [arXiv:2603.29091v3](https://arxiv.org/abs/2603.29091v3) | Ether of Orbifolds | H. Lamm | `main_revised.tex` | CC BY 4.0 |
| [arXiv:2610.35286v1](https://arxiv.org/abs/2610.35286v1) | Log-Sobolev inequality for 2D $\mathrm{SU}(N)$ lattice gauge theory at all couplings | Jack Piazza, Hao Shen | `main.tex` | CC0 1.0 |
| [arXiv:2611.39042v1](https://arxiv.org/abs/2611.39042v1) | Anisotropic lattice Yang-Mills: mass gap at semi-strong couplings | Hao Shen | `3d-one-beta.tex` | CC0 1.0 |
| [arXiv:2203.16012v2](https://arxiv.org/abs/2203.16012v2) | Entanglement area law for 1D gauge theories and bosonic systems | N. Abrahamsen, Y. Tong, N. Bao, Y. Su, N. Wiebe | `TEXT_main.tex` | CC BY 4.0 |
| [arXiv:1206.6900v2](https://arxiv.org/abs/1206.6900v2) | Stability of the Area Law for the Entropy of Entanglement | S. Michalakis | `adiabatic_area_law.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2612.04479v1](https://arxiv.org/abs/2612.04479v1) | 3+1D SU(2) Yang–Mills lattice gauge theory with tree tensor networks — gauge observables, entanglement, and magic | R. G. Jha, J. I. Taher, B. N. Bakalov, A. F. Kemper | `v1.tex` | CC BY 4.0 |
| [arXiv:1810.02428v2](https://arxiv.org/abs/1810.02428v2) | Quasi-Locality Bounds for Quantum Lattice Systems. Part I. Lieb-Robinson Bounds, Quasi-Local Maps, and Spectral Flow Automorphisms | B. Nachtergaele, R. Sims, A. Young | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2207.07760v3](https://arxiv.org/abs/2207.07760v3) | Thermal Area Law for Lattice Bosons | M. Lemm, O. Siebert | `BoseHubbard.tex` | CC BY 4.0 |
| [arXiv:2103.02492v3](https://arxiv.org/abs/2103.02492v3) | An area law for 2D frustration-free spin systems | A. Anshu, I. Arad, D. Gosset | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2610.15199v2](https://arxiv.org/abs/2610.15199v2) | The Rényi area law conjecture is false below α = 1 in high dimensions | T. Kuwahara | `main.tex` | CC BY 4.0 |
| [arXiv:quant-ph/0505092v3](https://arxiv.org/abs/quant-ph/0505092v3) | An entanglement-area law for general bosonic harmonic lattice systems | M. Cramer, J. Eisert, M. B. Plenio, J. Dreissig | `AreaTheorem_v180605_1900.tex` | assumed 1991–2003 |
| [arXiv:quant-ph/0509167v3](https://arxiv.org/abs/quant-ph/0509167v3) | Correlations, spectral gap, and entanglement in harmonic quantum systems on generic lattices | M. Cramer, J. Eisert | `GapToNJP2.tex` | assumed 1991–2003 |
| [arXiv:2202.03451v3](https://arxiv.org/abs/2202.03451v3) | Scars from protected zero modes and beyond in $U(1)$ quantum link and quantum dimer models | Saptarshi Biswas, Debasish Banerjee, Arnab Sen | `QScarsv5.tex` | CC BY 4.0 |
| [arXiv:2311.06773v1](https://arxiv.org/abs/2311.06773v1) | Sublattice scars and beyond in two-dimensional $U(1)$ quantum link lattice gauge theories | Indrajit Sau, Paolo Stornati, Debasish Banerjee, Arnab Sen | `main.tex` | CC BY 4.0 |
| [arXiv:2603.03062v1](https://arxiv.org/abs/2603.03062v1) | Exact stabilizer scars in two-dimensional $U(1)$ lattice gauge theory | Sabhyata Gupta, Piotr Sierant, Luis Santos, Paolo Stornati | `main.tex` | CC BY 4.0 |
| [arXiv:1512.06319v2](https://arxiv.org/abs/1512.06319v2) | Dynamics for QCD on an infinite lattice | Hendrik Grundling, Gerd Rudolph | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1803.01950v1](https://arxiv.org/abs/1803.01950v1) | Yang-Mills for probabilists | Sourav Chatterjee | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2008.00773v1](https://arxiv.org/abs/2008.00773v1) | The large N limit of SU(N) integrals in lattice models | O. Borisenko, V. Chelnokov, S. Voloshyn | `paper.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2012.02591v1](https://arxiv.org/abs/2012.02591v1) | Lattice gauge theory and a random-medium Ising model | Mikhail Skopenkov | `percolation.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2102.13633v2](https://arxiv.org/abs/2102.13633v2) | Area-law entangled eigenstates from nullspaces of local Hamiltonians | Volker Karle, Maksym Serbyn, Alexios A. Michailidis | `main.tex` | CC BY 4.0 |
| [arXiv:2106.14897v3](https://arxiv.org/abs/2106.14897v3) | Minimal model for Hilbert space fragmentation with local constraints | Bhaskar Mukherjee, Debasish Banerjee, K. Sengupta, Arnab Sen | `fragmentation_prb_v2.tex` | CC BY 4.0 |
| [arXiv:2107.01628v3](https://arxiv.org/abs/2107.01628v3) | Thermalization in Kitaev's quantum double models via Tensor Network techniques | Angelo Lucia, David Pérez-García, Antonio Pérez-Hernández | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2207.08339v3](https://arxiv.org/abs/2207.08339v3) | Topological Phases in the Plaquette Random-Cluster Model and Potts Lattice Gauge Theory | Paul Duncan, Benjamin Schweinhart | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2212.04924v2](https://arxiv.org/abs/2212.04924v2) | Quantum advantage and stability to errors in analogue quantum simulators | Rahul Trivedi, Adrian Franco Rubio, J. Ignacio Cirac | `nature_comm_v1.tex` | CC BY 4.0 |
| [arXiv:2304.02527v2](https://arxiv.org/abs/2304.02527v2) | Quantum and classical spin network algorithms for $q$-deformed Kogut-Susskind gauge theories | Torsten V. Zache, Daniel González-Cuadra, Peter Zoller | `main_v2.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2506.10945v1](https://arxiv.org/abs/2506.10945v1) | Non-Abelian dynamics on a cube: improving quantum compilation through qudit-based simulations | Jacky Jiang, Natalie Klco, Olivia Di Matteo | `main.tex` | CC BY 4.0 |
| [arXiv:2509.04688v2](https://arxiv.org/abs/2509.04688v2) | Dynamical approach to area law for lattice Yang-Mills | Sky Cao, Ron Nissim, Scott Sheffield | `main.tex` | CC BY-NC-ND 4.0 |
| [arXiv:2601.14206v1](https://arxiv.org/abs/2601.14206v1) | Locality forces equal energy spacing of quantum many-body scar towers | Nicholas O'Dea, Lei Gioia, Sanjay Moudgalya, Olexei I. Motrunich | `equalspacing.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2601.16262v1](https://arxiv.org/abs/2601.16262v1) | Vacuum structure of gapped QCD$_2$ theories from the infinite Hamiltonian lattice | Ross Dempsey, Anna-Maria E. Glück, Silviu S. Pufu, Benjamin T. Søgaard | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2602.00436v2](https://arxiv.org/abs/2602.00436v2) | A short proof of confinement in three-dimensional lattice gauge theories with a central $\mathrm{U}(1)$ | Sourav Chatterjee | `Gross90th-v8.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2602.22121v1](https://arxiv.org/abs/2602.22121v1) | Trade-offs in Gauss's law error correction for lattice gauge theory quantum simulations | Balint Pato, Natalie Klco | `main.tex` | CC BY 4.0 |
| [arXiv:2607.14861v1](https://arxiv.org/abs/2607.14861v1) | Binary Gauss Stabilizers for Abelian Lattice Gauge Theories | Matteo Turco, Luca Spagnoli, Alessandro Roggero | `Error-correction-Gauss-law.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2609.13106v2](https://arxiv.org/abs/2609.13106v2) | Spectral geometry of nonlocal stabilizer entropy | Piotr Sierant | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2609.28634v2](https://arxiv.org/abs/2609.28634v2) | Non-stabilizerness and entanglement in $(2+1)$-dimensional SU(2) lattice gauge theory using tensor networks | Raghav G. Jha, Jaber I. Taher, Muhammad Asaduzzaman, Goksu C. Toga, Bojko N. Bakalov, Alexander F. Kemper | `main.tex` | CC BY 4.0 |
| [arXiv:2609.31189v3](https://arxiv.org/abs/2609.31189v3) | Differential Recursions, Projective Discriminants, and Algebraic Generating Functions | S. Voloshyn | `differential_recursions_restructured_draft.tex` | CC BY 4.0 |
| [arXiv:2611.11670v2](https://arxiv.org/abs/2611.11670v2) | Projective symmetries and differential recursions for the large-$N$ Gross--Witten--Wadia and one-dimensional QCD matrix models | S. Voloshyn | `gww_qcd_comparative_note-4.tex` | CC BY 4.0 |
| [arXiv:2611.14188v3](https://arxiv.org/abs/2611.14188v3) | Low-energy spectral-window truncation for compact U(1) lattice gauge theory | Yi Liang, Chen Qian | `main.tex` | CC BY 4.0 |
| [arXiv:2611.26720v1](https://arxiv.org/abs/2611.26720v1) | Improved Digitization Bounds for U(1) Lattice Gauge Theory via Semiclassical Analysis | Di Fang, Yu Tong | `main_arXiv.tex` | CC BY 4.0 |
| [arXiv:2611.38488v1](https://arxiv.org/abs/2611.38488v1) | Area law for three-dimensional U(1) lattice gauge theory with the Wilson action at every coupling | Tejasvi Singh Tomar | `main.tex` | CC BY 4.0 |
| [arXiv:2612.00849v1](https://arxiv.org/abs/2612.00849v1) | Glueball bound state and mass gap at weak coupling in SU(2) lattice gauge theory on $\mathbb R^2 \times T^2$ with 't Hooft flux | Tatsuhiro Misumi | `draft_MassGap_v1.tex` | CC BY 4.0 |
| [arXiv:1410.8174v1](https://arxiv.org/abs/1410.8174v1) | On the dynamics of lattice systems with unbounded on-site terms in the Hamiltonian | B. Nachtergaele, R. Sims | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2206.14736v3](https://arxiv.org/abs/2206.14736v3) | Effective light cone and digital quantum simulation of interacting bosons | T. Kuwahara, T. V. Vu, K. Saito | `boson_main_rev3.tex` | CC BY 4.0 |
| [arXiv:2611.41799v1](https://arxiv.org/abs/2611.41799v1) | On the Lattice φ⁴ Model: Lieb–Robinson Bounds and Digital Quantum Simulation | M. Lemm, O. Siebert | `phi4_main_onsite_bcd.tex` | CC BY 4.0 |
| [arXiv:2212.14039v4](https://arxiv.org/abs/2212.14039v4) | Hybrid quantum gap estimation algorithm using a filtered time series | Woo-Ram Lee, Ryan Scott, V. W. Scarola | `main.tex` | CC BY 4.0 |
| [arXiv:2305.07649v2](https://arxiv.org/abs/2305.07649v2) | Probing spectral features of quantum many-body systems with quantum simulators | Jinzhao Sun, Lucia Vilchez-Estevez, Vlatko Vedral, Andrew T. Boothroyd, M. S. Kim | `arxiv_after_NC.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2406.20009v4](https://arxiv.org/abs/2406.20009v4) | Lanczos, the transfer matrix, and the signal-to-noise problem | Michael L. Wagman | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2512.21282v1](https://arxiv.org/abs/2512.21282v1) | Quantum computation of mass gap in an asymptotically free theory | Paulo F. Bedaque, Edison M. Murairi, Gautam Rupak, Valery S. Simonyan | `FuzzyTheory.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2606.03836v5](https://arxiv.org/abs/2606.03836v5) | The bulk spectral gap is certifiable from above but uncomputable from below | Xiangling Xu, Matthias Schötz, Jie Wang, Victor Magron, Igor Klep, Omar Fawzi, Marc-Olivier Renou | `manuscript_undecidable.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1409.5946v3](https://arxiv.org/abs/1409.5946v3) | Entanglement area law from specific heat capacity | F. G. S. L. Brandão, M. Cramer | `short_area_law_arxiv_v2.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1904.03507v4](https://arxiv.org/abs/1904.03507v4) | Low-Rank Approximability and Entropy Area Laws for Ground States of Unbounded Hamiltonians | M. Ali | `ms.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2401.15184v4](https://arxiv.org/abs/2401.15184v4) | Entanglement Entropy of (2+1)-Dimensional SU(2) Lattice Gauge Theory on Plaquette Chains | L. Ebner, A. Schäfer, C. Seidl, B. Müller, X. Yao | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2411.02157v2](https://arxiv.org/abs/2411.02157v2) | Entanglement area law in interacting bosons from the Bose-Hubbard model to φ⁴ theory and beyond | D. Kim, T. Kuwahara | `Boson_area_law_merge.tex` | CC BY 4.0 |
| [arXiv:2510.22788v1](https://arxiv.org/abs/2510.22788v1) | U(N) lattice Yang-Mills in the 't Hooft regime | R. Nissim | `main.tex` | CC BY-NC-ND 4.0 |
| [arXiv:2101.05139v2](https://arxiv.org/abs/2101.05139v2) | Delocalisation and absolute-value-FKG in the solid-on-solid model | P. Lammers, S. Ott | `ms.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1411.2995v2](https://arxiv.org/abs/1411.2995v2) | Area laws and efficient descriptions of quantum many-body states | Y. Ge, J. Eisert | `AreaLaws2.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1702.08838v1](https://arxiv.org/abs/1702.08838v1) | Finite-representation approximation of lattice gauge theories at the continuum limit with tensor networks | B. Buyens, S. Montangero, J. Haegeman, F. Verstraete, K. Van Acoleyen | `paperSMEB.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1903.10048v2](https://arxiv.org/abs/1903.10048v2) | Approximating local properties by tensor network states with constant bond dimension | Y. Huang | `jrnl.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2611.17936v1](https://arxiv.org/abs/2611.17936v1) | Efficient representations by PEPS: critical free-fermion and chiral topological states | I. Cirac, R. Trivedi | `main.tex` | CC BY 4.0 |
| [arXiv:1304.5931v3](https://arxiv.org/abs/1304.5931v3) | Entanglement rates and area laws | K. Van Acoleyen, M. Mariën, F. Verstraete | `paper.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1405.4811v2](https://arxiv.org/abs/1405.4811v2) | Tensor Networks for Lattice Gauge Theories with continuous groups | L. Tagliacozzo, A. Celi, M. Lewenstein | `gauge_magnets_prx.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1406.2973v1](https://arxiv.org/abs/1406.2973v1) | Approximating Gibbs states of local Hamiltonians efficiently with PEPS | A. Molnár, N. Schuch, F. Verstraete, J. I. Cirac | `Intro_v4.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1411.0680v1](https://arxiv.org/abs/1411.0680v1) | Entanglement Rates and the Stability of the Area Law for the Entanglement Entropy | M. Mariën, K. M. R. Audenaert, K. Van Acoleyen, F. Verstraete | `AreaArxiv.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1503.01766v4](https://arxiv.org/abs/1503.01766v4) | Strong Coupling Expansion of the Entanglement Entropy of Yang-Mills Gauge Theories | J.-W. Chen, S.-H. Dai, J.-Y. Pang | `EE_strong_coupling_expansion_20.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1312.1183v1](https://arxiv.org/abs/1312.1183v1) | Remarks on entanglement entropy for gauge fields | H. Casini, M. Huerta, J. A. Rosabal | `gemarina.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1510.07455v2](https://arxiv.org/abs/1510.07455v2) | Aspects of Entanglement Entropy for Gauge Theories | R. M. Soni, S. P. Trivedi | `reviseddraft.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1511.04369v2](https://arxiv.org/abs/1511.04369v2) | The entanglement of distillation for gauge theories | K. Van Acoleyen, N. Bultinck, J. Haegeman, M. Marien, V. B. Scholz, F. Verstraete | `paperdistillable.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2407.19181v2](https://arxiv.org/abs/2407.19181v2) | Loop-string-hadron approach to SU(3) lattice Yang-Mills theory: I. Hilbert space of a trivalent vertex | Saurabh V. Kadam, Aahiri Naskar, Indrakshi Raychowdhury, Jesse R. Stryker | `part-1_arxiv-v2.tex` | CC BY 4.0 |
| [arXiv:2512.11796v2](https://arxiv.org/abs/2512.11796v2) | Loop-string-hadron approach to SU(3) lattice Yang-Mills theory, II: Operator representation for the trivalent vertex | Saurabh V. Kadam, Aahiri Naskar, Indrakshi Raychowdhury, Jesse R. Stryker | `part-2.tex` | CC BY 4.0 |
| [arXiv:1411.5815v1](https://arxiv.org/abs/1411.5815v1) | Duality in generalized Ising models | F. J. Wegner | `Ising_arXiv.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2509.02850v3](https://arxiv.org/abs/2509.02850v3) | Geometric analysis of Ising models, Part III | M. Aizenman | `Aiz_Ising_GA_III_F.tex` | CC BY 4.0 |
| [arXiv:2110.03521v1](https://arxiv.org/abs/2110.03521v1) | The missing label of $\mathfrak{su}_3$ and its symmetry | Nicolas Crampé, Loïc Poulain d'Andecy, Luc Vinet | `MissingLabel-v2-04102021.tex` | non-exclusive-distrib 1.0 |
| [arXiv:1108.1699v2](https://arxiv.org/abs/1108.1699v2) | Rényi entanglement entropies in quantum dimer models: from criticality to topological order | Jean-Marie Stéphan, Grégoire Misguich, Vincent Pasquier | `ee_t.tex` | arXiv non-exclusive |
| [arXiv:2505.18143v1](https://arxiv.org/abs/2505.18143v1) | Statistical Localization in a Rydberg Simulator of $U(1)$ Lattice Gauge Theory | Prithvi Raj Datla, Luheng Zhao, Wen Wei Ho, Natalie Klco, Huanqian Loh | `main.tex` | arXiv non-exclusive |
| [arXiv:2601.15377v4](https://arxiv.org/abs/2601.15377v4) | Exactly Solvable Topological Phase Transition in a Quantum Dimer Model | Laura Shou, Jeet Shah, Matthew Lerner-Brecher, Amol Aggarwal, Alexei Borodin, Victor Galitski | `supplement.tex` | arXiv non-exclusive |
| [arXiv:2302.00689v2](https://arxiv.org/abs/2302.00689v2) | Universal lower bound on topological entanglement entropy | I. H. Kim, M. Levin, T.-C. Lin, D. Ranard, B. Shi | `PRL_arxiv_v2.tex` | CC BY-SA 4.0 |
| [arXiv:2311.16235v2](https://arxiv.org/abs/2311.16235v2) | Entanglement Properties of Gauge Theories from Higher-Form Symmetries | W.-T. Xu, T. Rakovszky, M. Knap, F. Pollmann | `main2.tex` | CC BY 4.0 |
| [arXiv:2408.04592v2](https://arxiv.org/abs/2408.04592v2) | Physical proof of the topological entanglement entropy inequality | M. Levin | `tee_ineq_proof_v3.tex` | non-exclusive-distrib 1.0 |

arXiv:2410.18947, arXiv:2206.08909 and arXiv:2110.06942 are published under CC BY 4.0 and could be vendored with
attribution; they are kept link only so that the directory has one rule.
