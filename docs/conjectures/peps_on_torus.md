# Projected entangled pair states on the torus

**Status, 2026-12-25.** A paper note, unrefereed; nothing here is in Lean unless a declaration is named. The question: a ground state on the `L × L` torus with a gap on the gauge-invariant states satisfies
the area law for every rectangle (`LGT.YangMills.IsLinkBasis.exists_configEntropy_le_torus`). Is it near a projected entangled pair state *on the torus* with bond dimension polynomial in `L`?

## Answer

1. **The network on the folded square cannot be unfolded in general.** There is a counterexample to the unfolding as a statement on networks.
2. **The network on the folded square itself is within reach**, as an instance of the theorem for placed sites. It is a weaker statement.
3. **A direct construction on the torus is plausible, but the area law for rectangles is not enough as an input.** What is missing is one estimate, the smallness of the mutual information for regions that are unions of rectangles, and no other placement in the plane can supply it. This is a long piece of work, not a corollary.
4. At strong coupling, without matter, tensor networks on the periodic lattice are proved in Lean, in every dimension, by the expansion (`LGT.YangMills.exists_groundVector_network_hypercubic`).

## 1. No unfolding

Fold the torus in the horizontal direction, so that the vertices `v` and `v'`, mirror images, have the same position. Give every vertex `q` states and let `Ω` be the product over the pairs `(v, v')` of maximally entangled states.

- On the folded square `Ω` is a product state of the positions: a network of bond dimension **one**. It is also the unique ground state, with gap one, of a sum of commuting terms on single positions.
- On the torus let `A` be an `L/4 × L/4` square inside one sheet. Its entropy is `(L²/16) log q`, and at most `L` links of the torus leave it. A network on the torus with bond dimension `χ` has `S(A) ≤ L log χ`. So `χ ≥ q^(L/16)`.
- An approximation does not help: a unit vector within `1/L` of `Ω` has an entropy of `A` of at least `(1 - O(1/L)) (L²/16) log q - O(1)`, by the continuity of the entropy.

So neither the network on the folded square nor the hypotheses of the theorem for placed lattices, which this `Ω` satisfies, imply the statement on the torus. A proof has to use that the Hamiltonian has no terms between the sheets, away from the folds.

## 2. The network on the folded square

`LGT.LocalCutoff.exists_hasNearbySitePEPS_of_height_le` allows any map of the sites to the vertices of a square with at most `b` sites at a vertex. For the folded torus `b = 12`. It should give a vector within `3/(2 L)` of `Ω` that is a network of polynomial bond dimension on the folded square.
In terms of the torus this is a network on the torus **with additional links between the at most four vertices of a position**. For the calculation of expectation values this is as good as a planar network. As a statement on the locality of the entanglement it is weaker, by section 1. Not yet in Lean as an instance.

## 3. A direct construction

The construction in TNLean distributes `Ω` from one party to the vertices along dyadic squares, by changes in patches. What it uses, and what holds on the torus:

| Input | On the torus |
|---|---|
| One cutoff for all links, `LGT.LocalCutoff.exists_uniform_cutoff` | Holds: only the number of sites and the tails enter, and the folded torus is an instance |
| Patches: area law for squares, and the energy of the terms at their boundary | Should hold: squares of side at most `L/4` are planar, and their area law is proved for commuting matter |
| Reset: locality of the evolution and the gap | Should hold: no planarity in the argument. The Lean statement is for regions of the plane and has to be stated for a graph |
| `I(T : E) ≤ L^(-p)` for `T` a **rectangle**, `E` any set outside of its collar | Should follow from the folding centred at `T`: then `T` and its collar are sets of positions, and `E` need not be symmetric, since the mutual information is monotone |
| `I(T : E)` for `T` a **union of rectangles**, or for a set `E` that comes close to `T` at a few marked points (`IsAngularScale`) | **Missing**, see below |
| The dyadic hierarchy, for `L` not a power of two | TNLean adds empty sites at the boundary, which is not possible on a torus. The map `x ↦ ⌊x N / L⌋`, `N` the next power of two, is injective, compatible with the period, and increases distances by a factor of at most three, so it should serve instead |
| The largest squares, of sides `L/2` and `L` | They are not planar. Begin with a fixed number of squares of side `L/8`; a fixed number of parties costs a fixed power of the bond dimension |

**The missing estimate.** In the plane it is proved for templates, that is, unions of a bounded number of rectangles (`CollarBound`, `Amplification` in `States/AreaLawInterface.lean`), and the proof of the bound for one cell cuts it into such unions.
On the torus the folding gives these bounds only for sets that are symmetric under the reflections. For an L-shaped `T` the set of positions contains the mirror images of `T`, and `E` may be close to these.

*No other placement helps.* A continuous map of the torus to the plane has degree zero. So a generic point in the image of a disc has a second preimage, and no placement with short links has the vertices of a disc alone at their positions.

*It does not follow from the bound for rectangles by the chain rule*: `I(T₁ T₂ : E) = I(T₁ : E) + I(T₂ : E | T₁)`, and the last term is bounded by `I(T₂ : E T₁)`, which is of the order of the common boundary when `T₁` and `T₂` touch.

So the scan and the amplification have to be proved on the torus itself. Their arguments use the number of vertices in a ball, the lengths of the layers around a region of diameter at most `L/8`, and the constraints, all of which are local, so we expect them to hold.
But they are formulated for finite sets of `ℤ × ℤ` with the graph `planeDomainGraph`: about 64000 lines of TNLean are on the area law, and the distribution protocol (cells, guides, frames, changes, routing) has about 37000 lines for the open square. An exact figure of what can be reused is not known.

## Recommendation

Do not start the direct construction now. Section 2 is a short instance and can be stated honestly as a network on the folded square. If the direct construction is wanted, the first step is to state the scan and the amplification for a graph that is planar only near the region; this step belongs in TNLean.
