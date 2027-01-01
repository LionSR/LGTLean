/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionGaussian.EmbedModes
import LGTLean.States.PEPS.Fermionic.GaussianSymmetry
import LGTLean.States.PEPS.Fermionic.SymmetryCompact
import LGTLean.States.PEPS.Fermionic.Unroll

/-!
# Fermionic projected entangled pair states with renamed vertices and links

A state on one graph and a state on another graph, with possibly different types of vertices and
links, are the same state when bijections of the vertices and of the links carry the operators of
the vertices and of the links and the representations at the sources of the links to each other.
Then the states in a background field are images of each other under the bijection of the modes,
which is an isometry of the Fock spaces, so that the probability densities of the gauge field agree
and so do the expectation values of all functions of the gauge field, in particular of Wilson loops.

The symmetries of `LGTLean.States.PEPS.Fermionic.Symmetry` compare two states on the same set of
modes, with a change of the modes by a matrix. Here the modes are renamed and the types differ, as
for a torus and the cyclic cover of a torus with fewer rows.

This is elementary; the states and their densities are those of Zohar and Cirac, arXiv:1710.11013,
`MC.tex`, lines 122–206.

## Main definitions

* `LGT.FermionicPEPS.relabelModes` — the bijection of the modes.
* `LGT.FermionicPEPS.IsRelabelling` — the comparison of two states.

## Main results

* `LGT.FermionicPEPS.IsRelabelling.backgroundState` — the states in a background field.
* `LGT.FermionicPEPS.IsRelabelling.integral_mul_density`,
  `LGT.FermionicPEPS.IsRelabelling.expect_wilsonLoop` — expectation values.
* `LGT.FermionicPEPS.embedModes_gaussianVertexOp`, `LGT.FermionicPEPS.embedModes_gaussianBondOp`
  — images of Gaussian operators under embeddings of the modes.
-/

open Matrix MeasureTheory ManyBody.FibreL2

noncomputable section

namespace LGT

open FermionFock

namespace FermionicPEPS

variable {V V' E E' : Type*} {n : V' → Type*} {r s : E' → Type*}

/-- **The bijection of the modes** given by bijections of the vertices and of the links. -/
def relabelModes (v : V ≃ V') (l : E ≃ E') :
    Mode (fun x ↦ n (v x)) (fun e ↦ r (l e)) (fun e ↦ s (l e)) ≃ Mode n r s :=
  (Equiv.sigmaCongrLeft v).sumCongr
    ((Equiv.sigmaCongrLeft l).sumCongr (Equiv.sigmaCongrLeft l))

theorem toEmbedding_relabelModes (v : V ≃ V') (l : E ≃ E') :
    (relabelModes (n := n) (r := r) (s := s) v l).toEmbedding =
      modeEmb v.toEmbedding l.toEmbedding l.toEmbedding := by
  ext (i | i | i) <;> rfl

variable [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] [Fintype E] [DecidableEq E]
  [Fintype E'] [DecidableEq E']
  [∀ x, Fintype (n x)] [∀ x, DecidableEq (n x)] [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)]
  [∀ e, Fintype (s e)] [∀ e, DecidableEq (s e)] {G : Type*} [Group G]
  {Λ : Lattice V E} {Λ' : Lattice V' E'} {v : V ≃ V'} {l : E ≃ E'}
  {Dm : ∀ x, G →* Matrix (n (v x)) (n (v x)) ℂ} {Dout : ∀ e, G →* Matrix (r (l e)) (r (l e)) ℂ}
  {Din : ∀ e, G →* Matrix (s (l e)) (s (l e)) ℂ}
  {Dm' : ∀ x, G →* Matrix (n x) (n x) ℂ} {Dout' : ∀ e, G →* Matrix (r e) (r e) ℂ}
  {Din' : ∀ e, G →* Matrix (s e) (s e) ℂ}

variable (v l) in
/-- **The state `T'` is the state `T` with the vertices and links renamed**: the bijections `v` of
the vertices and `l` of the links carry the operators of `T` to those of `T'` and the
representations at the sources of the links, by which the gauge field acts, to each other. -/
structure IsRelabelling (T : FermionicPEPS Λ Dm Dout Din) (T' : FermionicPEPS Λ' Dm' Dout' Din') :
    Prop where
  /-- The operators of the vertices correspond. -/
  A : ∀ x, embedModes (relabelModes v l).toEmbedding (T.A x) = T'.A (v x)
  /-- The operators of the links correspond. -/
  ω : ∀ e, embedModes (relabelModes v l).toEmbedding (T.ω e) = T'.ω (l e)
  /-- The representations at the sources of the links correspond. -/
  Dout : ∀ e, Dout' (l e) = Dout e

namespace IsRelabelling

private theorem map_noncommProd_equiv {ι κ A B : Type*} [Fintype ι] [Fintype κ] [Ring A] [Ring B]
    [Algebra ℂ A] [Algebra ℂ B] (F : A →ₐ[ℂ] B) (e : ι ≃ κ) {a : ι → A} {b : κ → B}
    (ha : ((Finset.univ : Finset ι) : Set ι).Pairwise fun i j ↦ Commute (a i) (a j))
    (hb : ((Finset.univ : Finset κ) : Set κ).Pairwise fun i j ↦ Commute (b i) (b j))
    (h : ∀ i, F (a i) = b (e i)) :
    F (Finset.univ.noncommProd a ha) = Finset.univ.noncommProd b hb := by
  rw [Finset.map_noncommProd]
  have hm : Finset.univ.val.map (fun i ↦ F (a i)) = Finset.univ.val.map b := by
    simp only [h]
    exact (Multiset.map_map b e _).symm.trans (congrArg _ (Multiset.map_univ_val_equiv e))
  simp only [Finset.noncommProd, hm]

variable {T : FermionicPEPS Λ Dm Dout Din} {T' : FermionicPEPS Λ' Dm' Dout' Din'}

/-- The gauging operators of all links correspond. -/
theorem embedModes_gaugingOps (h : IsRelabelling v l T T') (g : E' → G) :
    embedModes (relabelModes v l).toEmbedding (gaugingOps (n := fun x ↦ n (v x))
      (s := fun e ↦ s (l e)) Dout fun e ↦ g (l e)) = gaugingOps Dout' g := by
  rw [toEmbedding_relabelModes]
  have hD : Dout = fun e ↦ Dout' (l e) := (funext h.Dout).symm
  subst hD
  exact embedModes_modeAct (n := n) (r := r) (s := s) v.toEmbedding l.toEmbedding l.toEmbedding
    (1, fun e ↦ Dout' e (g e)⁻¹, 1) (fun _ _ ↦ rfl)
    (fun e he ↦ absurd ⟨l.symm e, l.apply_symm_apply e⟩ he) fun _ _ ↦ rfl

/-- **The states in a background field are images of each other** under the bijection of the
modes. -/
theorem backgroundState (h : IsRelabelling v l T T') (g : E' → G) :
    T'.backgroundState g =
      reindexFock (relabelModes v l) (T.backgroundState fun e ↦ g (l e)) := by
  have h1 : embedModes (relabelModes v l).toEmbedding T.vertexProduct = T'.vertexProduct :=
    map_noncommProd_equiv _ v _ _ h.A
  have h2 : embedModes (relabelModes v l).toEmbedding T.linkProduct = T'.linkProduct :=
    map_noncommProd_equiv _ l _ _ h.ω
  rw [FermionicPEPS.backgroundState, FermionicPEPS.backgroundState,
    ← embedModes_apply_reindexFock, ← embedModes_apply_reindexFock, h.embedModes_gaugingOps,
    ← embedModes_apply_reindexFock, h1, h2, map_one (reindexFock _)]

open scoped FermionFock

theorem norm_backgroundState (h : IsRelabelling v l T T') (g : E' → G) :
    ‖T'.backgroundState g‖ = ‖T.backgroundState fun e ↦ g (l e)‖ := by
  rw [h.backgroundState, norm_reindexFock]

section Compact

variable [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ]

omit [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] [DecidableEq E] [DecidableEq E']
  [Group G] in
/-- Integrals over the gauge field do not depend on the names of the links. -/
theorem integral_comp_link (l : E ≃ E') {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : (E → G) → F) :
    ∫ g, f (fun e ↦ g (l e)) ∂Measure.pi (fun _ : E' ↦ μ) =
      ∫ g, f g ∂Measure.pi (fun _ : E ↦ μ) := by
  rw [← (measurePreserving_piCongrLeft (fun _ : E ↦ μ) l.symm).integral_comp' f]
  refine integral_congr_ae (.of_forall fun g ↦ congrArg f (funext fun e ↦ ?_))
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  simp

/-- **The probability densities of the gauge field agree.** -/
theorem density_eq (h : IsRelabelling v l T T') (g : E' → G) :
    density (Measure.pi fun _ : E' ↦ μ) T'.backgroundState g =
      density (Measure.pi fun _ : E ↦ μ) T.backgroundState fun e ↦ g (l e) := by
  simp only [density, h.norm_backgroundState]
  rw [integral_comp_link μ l fun g ↦ ‖T.backgroundState g‖ ^ 2]

/-- **The averages of the functions of the gauge field agree.** -/
theorem integral_mul_density (h : IsRelabelling v l T T') (F : (E → G) → ℂ) :
    ∫ g, F (fun e ↦ g (l e)) * (density (Measure.pi fun _ : E' ↦ μ) T'.backgroundState g : ℂ)
        ∂Measure.pi (fun _ : E' ↦ μ) =
      ∫ g, F g * (density (Measure.pi fun _ : E ↦ μ) T.backgroundState g : ℂ)
        ∂Measure.pi (fun _ : E ↦ μ) := by
  simp only [h.density_eq μ]
  exact integral_comp_link μ l fun g ↦
    F g * (density (Measure.pi fun _ : E ↦ μ) T.backgroundState g : ℂ)

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
  [μ.IsMulLeftInvariant] {m : Type*} [Fintype m] [DecidableEq m] {D : G →* Matrix m m ℂ}
  (hD : Continuous D)

/-- **The expectation values of Wilson loops agree** for loops with the same holonomy. -/
theorem expect_wilsonLoop (h : IsRelabelling v l T T') (hDout : ∀ e, Continuous (Dout e))
    (hDout' : ∀ e, Continuous (Dout' e)) {x : V} {x' : V'} (p : Λ.Path x x) (p' : Λ'.Path x' x')
    (hp : ∀ g : E' → G, p'.holonomy g = p.holonomy fun e ↦ g (l e)) :
    expect ((compactSystem r s Λ' Dm' μ hD).wilsonLoop p') (T'.gaugedStateL2 μ hDout') =
      expect ((compactSystem (fun e ↦ r (l e)) (fun e ↦ s (l e)) Λ Dm μ hD).wilsonLoop p)
        (T.gaugedStateL2 μ hDout) := by
  rw [FermionicPEPS.expect_wilsonLoop, FermionicPEPS.expect_wilsonLoop]
  simp only [hp]
  exact h.integral_mul_density μ fun g ↦ (D (p.holonomy g)).trace

end Compact

end IsRelabelling

/-! ### Images of the modes of a vertex and of a link -/

omit [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] [Fintype E] [DecidableEq E]
  [Fintype E'] [DecidableEq E'] [∀ x, Fintype (n x)] [∀ x, DecidableEq (n x)]
  [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)] [∀ e, Fintype (s e)] [∀ e, DecidableEq (s e)] in
/-- An orientation-preserving isomorphism of the graphs carries the modes at a vertex to those at
its image. -/
theorem image_relabelModes_vertexModes (φ : Λ.Iso Λ') (hφ : ∀ e, φ.rev e = false) (x : V) :
    relabelModes (n := n) (r := r) (s := s) φ.vertex φ.link '' vertexModes Λ x =
      vertexModes Λ' (φ.vertex x) := by
  have h : ∀ i, modeVertex Λ' (relabelModes (n := n) (r := r) (s := s) φ.vertex φ.link i) =
      φ.vertex (modeVertex Λ i) := by
    rintro (⟨y, i⟩ | ⟨e, i⟩ | ⟨e, i⟩)
    · rfl
    · exact (φ.src_link e).trans (by rw [hφ]; rfl)
    · exact (φ.dst_link e).trans (by rw [hφ]; rfl)
  ext j
  obtain ⟨i, rfl⟩ := (relabelModes (n := n) (r := r) (s := s) φ.vertex φ.link).surjective j
  rw [Equiv.injective _ |>.mem_set_image]
  change modeVertex Λ i = x ↔ modeVertex Λ' _ = _
  rw [h, φ.vertex.apply_eq_iff_eq]

/-! ### Gaussian operators -/

section Gaussian

variable {W F : Type*} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
  {n₀ : W → Type*} {r₀ s₀ : F → Type*}
  [∀ x, Fintype (n₀ x)] [∀ x, DecidableEq (n₀ x)] [∀ e, Fintype (r₀ e)] [∀ e, DecidableEq (r₀ e)]
  [∀ e, Fintype (s₀ e)] [∀ e, DecidableEq (s₀ e)] {Γ : Lattice W F}
  (f : Mode n₀ r₀ s₀ ↪ Mode n r s)

/-- **The image of the Gaussian operator of a vertex** under an embedding of the modes that carries
the modes at `y` onto those at `x` and the antisymmetric parts of the matrices to each other. -/
theorem embedModes_gaussianVertexOp {y : W} {x : V'} (hf : f '' vertexModes Γ y = vertexModes Λ' x)
    {S : Matrix (VertexMode n₀ r₀ s₀ Γ y) (VertexMode n₀ r₀ s₀ Γ y) ℂ}
    {S' : Matrix (VertexMode n r s Λ' x) (VertexMode n r s Λ' x) ℂ}
    (h : ∀ (i j : VertexMode n₀ r₀ s₀ Γ y) (i' j' : VertexMode n r s Λ' x),
      f i.val = i'.val → f j.val = j'.val → (S - Sᵀ) i j = (S' - S'ᵀ) i' j') :
    embedModes f (gaussianVertexOp Γ y S) = gaussianVertexOp Λ' x S' :=
  embedModes_exp_pairingOf_subtype f (p := fun i ↦ modeVertex Γ i = y)
    (q := fun j ↦ modeVertex Λ' j = x) (fun j ↦ (Set.ext_iff.mp hf j).symm) h

/-- **The image of the Gaussian projector of a link** under an embedding of the modes that carries
the modes of the two ends of `e` to those of `e'` by `σ`. -/
theorem embedModes_gaussianBondOp {e : F} {e' : E'} (σ : r₀ e ⊕ s₀ e ≃ r e' ⊕ s e')
    (hf : ∀ i, f (linkIncl e i) = linkIncl e' (σ i)) (B : Matrix (r e' ⊕ s e') (r e' ⊕ s e') ℂ) :
    embedModes f (gaussianBondOp e (B.submatrix σ σ)) = gaussianBondOp e' B := by
  have h1 : f ∘ linkIncl e = linkIncl (n := n) (r := r) (s := s) e' ∘ σ := funext hf
  have h2 : f '' linkModes e = linkModes e' := by
    rw [← range_linkIncl, ← range_linkIncl, ← Set.range_comp, h1, σ.surjective.range_comp]
  rw [gaussianBondOp, gaussianBondOp, bondProjector, bondProjector, map_mul, map_mul,
    embedModes_exp_pairingOf, embedModes_exp_pairingOfAdj, embedModes_emptyProj, h1, h2,
    pairingOf_submatrix, pairingOfAdj_submatrix]

end Gaussian

end FermionicPEPS

end LGT

end
