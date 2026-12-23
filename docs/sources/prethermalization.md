# Correspondence: arXiv:1509.05386v3 (Abanin, De Roeck, Ho, Huveneers), arXiv:2007.00668v2 (Halimeh, Lang, Mildenberger, Jiang, Hauke)

Line numbers refer to `Papers/1509.05386/slowheating_nonperturbative_submitted.tex` and
`Papers/2007.00668/main.tex` (fetch with `scripts/fetch_papers.py`).

The sites of 1509.05386 carry one number operator each. The Gauss laws of a gauge theory overlap in
space but commute; they fit the same theorem when the vertices are the sites of the net, and an
operator belongs to a region if it commutes with the Gauss laws outside (`LGT.gaussNet`).

| Source | Lean | Remarks |
|---|---|---|
| 1509.05386 lines 1247–1271, the commutator equation | `ManyBody.CommutatorSolution.periodic`, `.gap` | also for a spectrum with a gap, constant `2√3/Δ`; `.ofGap` has the optimal `π/(2Δ)` |
| `lem: main`, line 993 | `ManyBody.Potential.localNorm_conjPot_sub_le` | without the factor `1/κ'` |
| `thm: mainstatic`, line 795 | `ManyBody.CommutatorSolution.exists_unitary`, `.localNorm_offDiagPot_le_exp` | explicit constants; no logarithm in the exponent |
| `thm: conservation d`, line 823 | `ManyBody.CommutatorSolution.norm_flow_dressed_charge_sub_le`, `.norm_flow_dressed_effective_sub_le`, `.norm_flow_charge_sub_le` | |
| line 838, local observables | not formalized | false with a constant independent of the volume (`adhh15_local_observables.tex`); for local charges `.norm_flow_local_charge_sub_le` |
| `thm: main`, line 686, driven systems | not formalized | |
| 2007.00668 lines 197–254, linear protection | `LGT.IsGaussFamily.linear_protection`, `.linear_violation_le`, `.linear_protection_of_coloring` | with separation on small regions in place of `eq:c_j` (`hlmjh20_compliant_sequences.tex`) |
| 2007.00668 `eq:c_j`, line 258 | `LGT.two_pow_card_le_of_compliant` | `2^L ≤ L max\|c\| + 1` |
| 2007.00668 line 281, two-body penalty | `LGT.IsGaussFamily.penalty_violation_le` | at all times, by conservation of the energy |
