# Reading notes: arXiv:1710.11013v2 (gauged Gaussian fermionic PEPS)

Source `Papers/1710.11013/MC.tex` (fetch with `scripts/fetch_papers.py`). Line numbers refer to that file.

## Formalized
- **States in background fields** (`psibig`, L.65-75): `Realization/BackgroundExpansion.lean`, for any matter space and finite $G$. Gauge invariance of $|\Psi\rangle$ is covariance of $\psi(\mathcal G)$ (appendix `appc`).
- **Vertex and link operators** (`transver`, L.122-126; `translink`, L.127-136): `FermionicPEPS` in `States/PEPS/Fermionic/Defs.lean`, with arbitrary even operators in place of the Gaussian ones and arbitrary representations at vertices and link ends. The remark of L.136 on left transformations is false in general: `docs/paper-gaps/zc17_translink_left_right.tex`.
- **Gauged state** (`gaugedstate`, `psiG`, L.155-180; appendix `appb`): `States/PEPS/Fermionic/Gauged.lean`.
- **Expectation values** (`eigst` and Wilson loops, L.184-209; appendix `appe`, mesons and electric operators): averages over $p(\mathcal G)$, without the evaluation through covariance matrices.
- **Staggered representations** at even and odd vertices: `States/PEPS/Fermionic/Staggered.lean`.

## Not formalized
- The Gaussian form of $A$, $V$, $\omega$ and the covariance-matrix formulas (appendix `appd`): in progress.
- Compact groups (`docs/paper-gaps/zc17_gauged_fermionic_peps.tex`).
- The sign of the two-point function in L.538-543 is suspected to be wrong and has not been decided; the formalized meson formula keeps $\langle\psi|\psi^\dagger\psi|\psi\rangle$ and does not use it.
- The Monte Carlo algorithm and the $\mathbb Z_3$ numerics.
