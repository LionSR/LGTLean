# Reading notes: arXiv:1710.11013v2 (gauged Gaussian fermionic PEPS)

Source `Papers/1710.11013/MC.tex` (fetch with `scripts/fetch_papers.py`). Line numbers refer to that file.

## Formalized
- **States in background fields** (`psibig`, L.65-75): `Realization/BackgroundExpansion.lean`, for any matter space and finite $G$. Gauge invariance of $|\Psi\rangle$ is covariance of $\psi(\mathcal G)$ (appendix `appc`).
- **Vertex and link operators** (`transver`, L.122-126; `translink`, L.127-136): `FermionicPEPS` in `States/PEPS/Fermionic/Defs.lean`, with arbitrary even operators in place of the Gaussian ones and arbitrary representations at vertices and link ends. The remark of L.136 on left transformations is false in general: `docs/paper-gaps/zc17_translink_left_right.tex`.
- **Gauged state** (`gaugedstate`, `psiG`, L.155-180; appendix `appb`): `States/PEPS/Fermionic/Gauged.lean`.
- **Expectation values** (`eigst` and Wilson loops, L.184-209; appendix `appe`, mesons and electric operators): averages over $p(\mathcal G)$, without the evaluation through covariance matrices.
- **Staggered representations** at even and odd vertices: `States/PEPS/Fermionic/Staggered.lean`.
- **Gaussian formalism** (appendix `appd`, L.418-523): `Realization/FermionGaussian/`. Output covariance matrix (L.465-471, with the sign of $\Gamma_{in}$ corrected: `docs/paper-gaps/zc17_gaussian_map_sign.tex`) and norm (`normcalc`, `nrmtrace`) in `Contraction.lean`; `overlap` (L.518-522) in `Overlap.lean`.
- **arXiv:1507.08837** (`U1PEPS.tex`), appendix `app:covariance`: the Statements at L.1947, 1975, 2005 and 2030 are in `FermionGaussian/GaugeInvariance.lean`; the norm of the fiducial state (L.2111-2127) is in `PairingOverlap.lean`. The Gaussian map (`app:gaussian`, from L.2197) is formalized in real space only.
- **arXiv:1507.08837**, vertex states: `th:gauss` (with its converse), `lemma:local` (I-III, L.1375-1500) after `reps`: `Examples/PEPS/FermionicU1Vertex.lean`; `rotinvt`, `lemma:rot`, `sqrtphase`, `eqtau`, `Tmatrix` at the level of the matrix $T$: `Examples/PEPS/FermionicU1Rotation.lean`. The source says that `rotcond` (L.571) requires $\eta_p^4=-1$; this holds only for $t\neq0$.
- **arXiv:1607.08115** (`SU2PEPS.tex`): Statement 1 (L.333-361), `TSU2` (L.412-488), `Urrel` and `mixedgauge`: `Examples/PEPS/FermionicSU2Vertex.lean`, `FermionicGaugedVertex.lean`. The proof of Statement 1 uses that the matrices $D(g)$ are closed under transposition, which holds for SU(2). The odd case of the physical Gauss law at L.866-872 is misprinted: the matter factor is $\widetilde\Theta^p$, as at L.966, not $\widetilde\Theta^{p\dagger}$ (`eq_of_forall_inverse_matter`). L.465 prints $\hat T^{LL}$ for $\hat T^{RL}$.
- **arXiv:1511.08426**, fermionic states: `AFermU1` and `AFermSU2` (L.576-765) with Gauss law and parity: `FermionicU1Vertex.lean`, `FermionicSU2ClebschGordan.lean`. `AFermSU2b` is open.
- **Gaussian instance** (L.121-140, 173-182), for any finite graph and any representations: `States/PEPS/Fermionic/Gaussian.lean`; phases on the modes: `GaussianAbelian.lean`.
- **Norm, $p(\mathcal G)$ and output covariance** (L.198-206; `appd`, L.434-522): `States/PEPS/Fermionic/GaussianProbability.lean`. The constant of proportionality of `normcalc` is $\langle A|A\rangle\langle\beta|\beta\rangle^2$.
- **Gauge invariance of $p(\mathcal G)$** (`appc`, L.388-400): `configProb_gaugeAct` in `Gauged.lean`.
- **$\mathbb Z_3$ illustration** (`appf`, L.612-701): `Examples/PEPS/GaussianZ3.lean`, the state and $p(\mathcal G)$ only.

## Not formalized
- Compact groups (`docs/paper-gaps/zc17_gauged_fermionic_peps.tex`).
- The sign of the two-point function in L.538-543 is suspected to be wrong and has not been decided; the formalized meson formula keeps $\langle\psi|\psi^\dagger\psi|\psi\rangle$ and does not use it.
- The Monte Carlo algorithm and the Wilson-loop numerics for $\mathbb Z_3$.
