# `G`-injectivity of gauged tensor networks at corners

Lean files: `LGTLean/States/PEPS/GaugedRegionMap.lean`, `LGTLean/States/PEPS/GaugedRegion.lean`, `LGTLean/Examples/PEPS/GaugedCorner.lean`. Paper-gap note: `docs/paper-gaps/hvscv15_corners.tex`.

**Source.** arXiv:1407.1025v2 (Haegeman, Van Acoleyen, Schuch, Cirac, Verstraete), lines 189–218: gauging an injective projected entangled pair state gives a `G`-injective one. A footnote (line 193) sets aside the corner case, a vertex of the region with more than one boundary edge, which "can be avoided on the hexagonal lattice but not on the square lattice".

Setting: finite group `G`; a region `Γ` connected through its own links; `A_Γ` injective; `Q_v(g) A_v = V(g) A_v` at every vertex. `ΔΓ` are the vertices with a boundary leg, `∂Γ` the legs, `W` the boundary space of `A_Γ`.

| Statement | Status |
|---|---|
| `B_Γ` is `G`-injective on the legs if and only if no vertex has two legs (`G ≠ 1`, `W ≠ 0`) | Lean, `isGInjective_blockedMap_gauged_iff` |
| With one label for every boundary vertex, copied to its legs, `B_Γ` is `G`-injective, corners allowed | Lean, `isGInjective_blockedMap_gauged_comp_mergeLabels` |
| Rank of `B_Γ`: `\|G\|^{\|ΔΓ\|-1} dim W`; invariant boundary vectors: `\|G\|^{\|∂Γ\|-1} dim W` | Lean, `finrank_range_blockedMap_gauged`, `finrank_invariants_boundaryRep` |
| `ℤ₂` product state: `1` against `8` for one vertex with four legs, `8` against `128` for a plaquette | Lean, `GaugedCorner.vertex`, `GaugedCorner.plaquette` |
| The range of `B_Γ`, with corners: no flux in `Γ`, Gauss law at the vertices without legs, values in the gauged range of `A_Γ` | Lean, `mem_range_gaugedRegionMap_iff` |
| The projector formula `1 - h = 𝒢_Γ[1 - h_Γ] ∏ P_v` | not in Lean |
| `ℤ₂` product state, one vertex with three legs (trivalent graph): `1` against `4` | Lean, `GaugedCorner.trivalentVertex` |
| A region that contains its boundary links is `G`-injective on the legs, corners allowed | Lean for the explicit map, `isGInjective_withBoundaryLinks`; another session checked by computer one vertex with three legs for `ℤ₂` (`4` and `4`) and with two legs for `S₃` (`24` and `24`) |

**Proof.** The link labels `k(x) k(y)⁻¹` determine the vertex labels `k` up to a common right factor `c`, since `Γ` is connected. So the value of `B_Γ f` at the link labels of `k` is `U(k) A_Γ` applied to `Σ_c V(c) f(kc)`, a multiple of the average of `f` over `G`, read at the labels of `k` on the legs. If the legs have distinct vertices, every labelling of the legs comes from some `k`, and `B_Γ f = 0` gives that the average vanishes. If two legs share a vertex, an invariant `f` supported where their labels differ is nonzero and is annihilated. No orthogonality of the bulk states is used.

**Credit and novelty.** The failure at corners, the ranks, the corrected statement and the range were found in another session of this project. For regions without corners the statement and the proof are known: arXiv:1412.5604v3, lines 1339–1370, has them through `G_Γ† G_Γ`, for non-factorizing virtual symmetries as well, with `A_Γ` injective only on a subspace. That case is **not covered** here: we assume a finite group, `A_Γ` injective on the whole boundary space, and matrices on the single legs. That proof assumes only a connected region and does not mention corners; with corners its last step, `Σ_h ⊗_e |h_{v_e})(h_{v_e} g| = ⊗_e R_e(g)`, fails. The graphs of the paper are trivalent (line 186), and one vertex with three legs contradicts the claim for the region as defined on line 1341, without its boundary edges. Line 1342 mentions a variant in which the edge degrees of freedom are doubled and absorbed into the vertices; there the claim is true with corners, by the row on regions that contain their boundary links. So the claim is false for the region as printed and true for the variant. A short search found no treatment of the corner case; the repair is elementary and may well be known to experts.
