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
| [arXiv:math-ph/9909007v2](https://arxiv.org/abs/math-ph/9909007v2) | Realizing holonomic constraints in classical and quantum mechanics | R. Froese, I. Herbst | `quantum.tex` | assumed 1991–2003 |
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
| [arXiv:2107.01166v2](https://arxiv.org/abs/2107.01166v2) | Lattice Renormalization of Quantum Simulations | Marcela Carena, Henry Lamm, Ying-Ying Li, Wanqiang Liu | `main.tex` | CC BY 4.0 |
| [arXiv:2104.00025v2](https://arxiv.org/abs/2104.00025v2) | Towards the continuum limit of a (1+1)d quantum link Schwinger model | Torsten V. Zache, Maarten Van Damme, Jad C. Halimeh, Philipp Hauke, Debasish Banerjee | `main.tex` | CC BY 4.0 |
| [arXiv:2304.02322v2](https://arxiv.org/abs/2304.02322v2) | Canonical Momenta in Digitized SU(2) Lattice Gauge Theory: Definition and Free Theory | T. Jakobs, M. Garofalo, T. Hartung, K. Jansen, J. Ostmeyer, D. Rolfes, S. Romiti, C. Urbach | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2304.05916v1](https://arxiv.org/abs/2304.05916v1) | A variational Monte Carlo algorithm for lattice gauge theories with continuous gauge groups: a study of (2+1)-dimensional compact QED with dynamical fermions at finite density | Julian Bender, Patrick Emonts, J. Ignacio Cirac | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2311.15926v1](https://arxiv.org/abs/2311.15926v1) | Testing the $\mathrm{SU}(2)$ lattice Hamiltonian built from $S_3$ partitionings | Marco Garofalo, Tobias Hartung, Timo Jakobs, Karl Jansen, Johann Ostmeyer, Dominik Rolfes, Simone Romiti, Carsten Urbach | `results_schwinger.tex` | CC BY 4.0 |
| [arXiv:2502.20257v2](https://arxiv.org/abs/2502.20257v2) | Symmetry defects and gauging for quantum states with matrix product unitary symmetries | Adrián Franco-Rubio, Arkadiusz Bochniak, J. Ignacio Cirac | `main.tex` | CC BY 4.0 |
| [arXiv:2503.03397v1](https://arxiv.org/abs/2503.03397v1) | Dynamics in Hamiltonian Lattice Gauge Theory: Approaching the Continuum Limit with Partitionings of SU(2) | T. Jakobs, M. Garofalo, T. Hartung, K. Jansen, J. Ostmeyer, S. Romiti, C. Urbach | `results.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2503.11480v2](https://arxiv.org/abs/2503.11480v2) | Matching Lagrangian and Hamiltonian Simulations in (2+1)-dimensional U(1) Gauge Theory | C. F. Groß, S. Romiti, L. Funcke, K. Jansen, A. Kan, S. Kühn, C. Urbach | `main.tex` | CC BY 4.0 |
| [arXiv:2506.00755v4](https://arxiv.org/abs/2506.00755v4) | The Kogut-Susskind Hamiltonian from the orbifold lattice at finite lattice spacing | G. Bergner, M. Hanada, E. Mendicelli | `arXiv_v4.tex` | [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) |
| [arXiv:2506.16559v1](https://arxiv.org/abs/2506.16559v1) | Obtaining continuum physics from dynamical simulations of Hamiltonian lattice gauge theories | Christopher F. Kane, Siddharth Hariprakash, Christian W. Bauer | `main_arxiv_v1.tex` | CC BY 4.0 |
| [arXiv:2602.23213v3](https://arxiv.org/abs/2602.23213v3) | Scaling and Lüscher Term in a non-Abelian (2+1)d SU(2) Quantum Link Model | Paul Ludwig, Timo Jakobs, Carsten Urbach | `main.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2112.02090v1](https://arxiv.org/abs/2112.02090v1) | Qubit Regularization and Qubit Embedding Algebras | Hanqing Liu, Shailesh Chandrasekharan | `body.tex` | CC BY-NC-ND 4.0 |
| [arXiv:2110.00968v2](https://arxiv.org/abs/2110.00968v2) | Coarse grained intermolecular interactions on quantum processors | Lewis W. Anderson, Martin Kiffner, Panagiotis Kl. Barkoutsos, Ivano Tavernelli, Jason Crain, Dieter Jaksch | `main.tex` | CC BY 4.0 |
| [arXiv:2602.22515v1](https://arxiv.org/abs/2602.22515v1) | Confined and Deconfined Phases of Qubit Regularized Lattice Gauge Theories | Shailesh Chandrasekharan | `paper.tex` | CC BY 4.0 |
| [arXiv:2505.02553v3](https://arxiv.org/abs/2505.02553v3) | Exponential improvement in quantum simulations of bosons | Masanori Hanada, Shunji Matsuura, Emanuele Mendicelli, Enrico Rinaldi | `arxiv_v3.tex` | CC BY 4.0 |
| [arXiv:hep-lat/0001011v5](https://arxiv.org/abs/hep-lat/0001011v5) | Determinant of a new fermionic action on a lattice - (I) | A. Takami, T. Hashimoto, M. Horibe, A. Hayashi | `fdnm_qed_all.tex` | assumed 1991-2003 |
| [arXiv:1410.0235v1](https://arxiv.org/abs/1410.0235v1) | Loop formulation of supersymmetric Yang-Mills quantum mechanics | Kyle Steinhauer, Urs Wenger | `lfoSYMQM.tex` | arXiv nonexclusive |
| [arXiv:hep-lat/0701004v2](https://arxiv.org/abs/hep-lat/0701004v2) | Chiral Lattice Gauge Theories and The Strong Coupling Dynamics of a Yukawa-Higgs Model with Ginsparg-Wilson Fermions | Joel Giedt, Erich Poppitz | `chilatt3.tex` | assumed 1991-2003 |
| [arXiv:1211.6947v3](https://arxiv.org/abs/1211.6947v3) | On the decoupling of mirror fermions | Chen Chen, Joel Giedt, Erich Poppitz | `gw345_rev2.tex` | arXiv nonexclusive |
| [arXiv:2111.01001v1](https://arxiv.org/abs/2111.01001v1) | Symmetric Mass Generation in Lattice Gauge Theory | Nouman Butt, Simon Catterall, Goksu Can Toga | `su2.tex` | CC BY 4.0 |
| [arXiv:1810.00853v1](https://arxiv.org/abs/1810.00853v1) | Simulations of SU(2) lattice gauge theory with dynamical reduced staggered fermions | Simon Catterall, Nouman Butt | `SU2.tex` | arXiv nonexclusive |
| [arXiv:1112.1855v2](https://arxiv.org/abs/1112.1855v2) | Non-abelian gauged NJL models on the lattice | Simon Catterall, Richard Galvez, Jay Hubisz, Dhagash Mehta, Aarti Veernala | `4fermiPRD.tex` | arXiv nonexclusive |
| [arXiv:1112.3588v1](https://arxiv.org/abs/1112.3588v1) | On the sign problem in 2D lattice super Yang--Mills | Simon Catterall, Richard Galvez, Anosh Joseph, Dhagash Mehta | `signv1.tex` | arXiv nonexclusive |
| [arXiv:1501.06706v1](https://arxiv.org/abs/1501.06706v1) | Lattice simulations of G_2-QCD at finite density | Bjoern H. Wellegehausen, Lorenz von Smekal | `paper.tex` | arXiv nonexclusive |
| [arXiv:hep-lat/9604002v1](https://arxiv.org/abs/hep-lat/9604002v1) | Lattice Regularization of the Chiral Schwinger Model | Christof Gattringer | `9604002.tex` | assumed 1991-2003 |
| [arXiv:1710.11101v4](https://arxiv.org/abs/1710.11101v4) | Why is the mission impossible? Decoupling the mirror Ginsparg-Wilson fermions in the lattice models for two-dimensional abelian chiral gauge theories | Yoshio Kikukawa | `mirrorGWF2-replace3.tex` | arXiv nonexclusive |
| [arXiv:hep-lat/0012014v1](https://arxiv.org/abs/hep-lat/0012014v1) | Low-Energy Effective Theories of Quantum Link and Quantum Spin Models | B. Schlittgen, U.-J. Wiese | `principal.tex` | assumed 1991-2003 |
| [arXiv:2603.29091v3](https://arxiv.org/abs/2603.29091v3) | Ether of Orbifolds | H. Lamm | `main_revised.tex` | CC BY 4.0 |
| [arXiv:2610.35286v1](https://arxiv.org/abs/2610.35286v1) | Log-Sobolev inequality for 2D $\mathrm{SU}(N)$ lattice gauge theory at all couplings | Jack Piazza, Hao Shen | `main.tex` | CC0 1.0 |
| [arXiv:2611.11534v1](https://arxiv.org/abs/2611.11534v1) | SU(2) Yang-Mills: Spectral Bounds, Vacuum Concentration, and Criteria for the Continuum Limit | Aleksandar Mihajlovic | `chapters/ham_01_temporal.tex` | non-exclusive-distrib 1.0 |
| [arXiv:2611.39042v1](https://arxiv.org/abs/2611.39042v1) | Anisotropic lattice Yang-Mills: mass gap at semi-strong couplings | Hao Shen | `3d-one-beta.tex` | CC0 1.0 |

arXiv:2410.18947, arXiv:2206.08909 and arXiv:2110.06942 are published under CC BY 4.0 and could be vendored with
attribution; they are kept link only so that the directory has one rule.
