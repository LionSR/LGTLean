/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDConstraints
import LGTLean.Examples.CompactQEDCutoffEntropy
import LGTLean.Examples.CompactQEDSubvolumeLaw
import LGTLean.States.AreaLawScan
import QICLean.ManyBody.Sites.Lattice.RectangleColumns

/-!
# The area law for compact QED without a cutoff, reduced to three bounds of the ground state

**This is an implication and not an area law.** Let `Ω` be the ground state of compact QED on the
`L × L` square lattice, with integer fluxes and no cutoff, among the states without static charges,
and let the energy have a gap `Δ` above it among these states. Let `Ψ` be the normalized restriction
of `Ω` to the fluxes `|l_e| ≤ M_e`, on the vertices of the lattice, each with its two outgoing
links. If `Ψ` satisfies the two bounds of the scan and the amplification bound for a set `A` of
vertices, then `S_Ψ(A) ≤ C |∂A|`, and `C` depends on `g`, `Δ` and the constants of the three bounds
only, not on `L`, `A` or the heights `M` (`LGT.CompactQED.exists_regionEntropy_le_of_scan`).

**The gap and the three bounds are hypotheses.** The bounds, `LGT.AreaLawInterface.RoughScanBound`,
`LGT.AreaLawInterface.SharpScanBound` and `LGT.AreaLawInterface.Amplification`, are open for compact
QED. The general theorem `LGT.AreaLawInterface.exists_regionEntropy_le_of_scan` has three more
hypotheses, which are proved here:

* the entropy of a vertex is at most a constant (`LGT.CompactQED.exists_vertex_bounds`);
* the entropy of `A ∩ Q`, for a rectangle `Q` far from the boundary of `A`, is at most
  `C₀ r^(1 + e₀)` with `e₀ < 1`, `r` the size of `Q` (the same theorem);
* the graph of the vertices is connected (`LGT.CompactQED.preconnected_rectangularDomain`).

*Proof.* The first two follow from the sub-volume law
(`LGT.CompactQED.exists_entropy_restrictVector_le_rpow`). It bounds the entropy of the vertices in a
rectangle `Q`, for the restriction of `Ω` to one finite set of fluxes for all links, multiplied by
the weight of the restriction. A smaller set of fluxes at some links does not increase this product.
If the weight outside `|l_e| ≤ M_e` is at most `1/4`, the factor can be removed. A vertex is a
rectangle. If no edge of the boundary of `A` meets `Q`, then `A ∩ Q` is empty or all of `Q`, since
the part of the lattice in `Q` is connected.

**The heights** are arbitrary with a weight of at most `1/4` outside. This holds for all heights
above `⌈log (n + d(e, c))⌉`, for one `n ≥ n₀(g, Δ)` and one point `c`, and every `L`
(`LGT.CompactQED.exists_norm_cut_compl_heightEmb_le`).

## Main definitions

* `LGT.CompactQED.vertexVector` — a vector of the links as a vector of the vertices.

## Main results

* `LGT.CompactQED.regionEntropy_vertexVector` — the entropy of vertices is that of their links.
* `LGT.CompactQED.exists_vertex_bounds` — the two bounds of the entropy.
* `LGT.CompactQED.exists_regionEntropy_le_of_scan` — **the reduction**.
-/

open ManyBody hiding cutMatrix
open Matrix LGT.FluxTail LGT.PlanarLinks LGT.SiteEntropy LGT.AreaLawInterface LGT.StrongCoupling
open LGT.ProductVacuum (cutMatrix L1)
open TNLean.PEPS
open scoped lp

noncomputable section

namespace LGT

namespace CompactQED

/-! ### The graph of the vertices -/

section Graph

variable {L : ℕ}

/-- **The part of the lattice in a rectangle is connected**: a property that two adjacent vertices
in the rectangle have or do not have together, holds for all vertices in the rectangle or for
none. -/
theorem iff_of_mem_rect {P : ↥(rectangularDomain L L) → Prop} {Q : IntRect}
    (h : ∀ u v, (planeDomainGraph (rectangularDomain L L)).Adj u v → u.val ∈ Q.toFinset →
      v.val ∈ Q.toFinset → (P u ↔ P v))
    {u v : ↥(rectangularDomain L L)} (hu : u.val ∈ Q.toFinset) (hv : v.val ∈ Q.toFinset) :
    P u ↔ P v := by
  -- horizontal and vertical segments
  have hx : ∀ k : ℕ, ∀ u v : ↥(rectangularDomain L L), u.val ∈ Q.toFinset → v.val ∈ Q.toFinset →
      v.val.1 = u.val.1 + k → v.val.2 = u.val.2 → (P u ↔ P v) := fun k ↦ by
    induction k with
    | zero =>
      intro u v _ _ h1 h2
      rw [show u = v from Subtype.ext (Prod.ext (by simpa using h1.symm) h2.symm)]
    | succ k ih =>
      intro u v hu hv h1 h2
      have hu1 := mem_rectangularDomain.1 u.property
      have hv1 := mem_rectangularDomain.1 v.property
      rw [IntRect.mem_toFinset] at hu hv
      push_cast at h1
      set w : ↥(rectangularDomain L L) := ⟨(u.val.1 + k, u.val.2), mem_rectangularDomain.2
        ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩⟩
      have hw : w.val ∈ Q.toFinset := by
        rw [IntRect.mem_toFinset]; simp only [w]; omega
      refine (ih u w (IntRect.mem_toFinset.2 hu) hw rfl rfl).trans
        (h w v ?_ hw (IntRect.mem_toFinset.2 hv))
      simp only [planeDomainGraph, w]
      omega
  have hy : ∀ k : ℕ, ∀ u v : ↥(rectangularDomain L L), u.val ∈ Q.toFinset → v.val ∈ Q.toFinset →
      v.val.2 = u.val.2 + k → v.val.1 = u.val.1 → (P u ↔ P v) := fun k ↦ by
    induction k with
    | zero =>
      intro u v _ _ h1 h2
      rw [show u = v from Subtype.ext (Prod.ext h2.symm (by simpa using h1.symm))]
    | succ k ih =>
      intro u v hu hv h1 h2
      have hu1 := mem_rectangularDomain.1 u.property
      have hv1 := mem_rectangularDomain.1 v.property
      rw [IntRect.mem_toFinset] at hu hv
      push_cast at h1
      set w : ↥(rectangularDomain L L) := ⟨(u.val.1, u.val.2 + k), mem_rectangularDomain.2
        ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩⟩
      have hw : w.val ∈ Q.toFinset := by
        rw [IntRect.mem_toFinset]; simp only [w]; omega
      refine (ih u w (IntRect.mem_toFinset.2 hu) hw rfl rfl).trans
        (h w v ?_ hw (IntRect.mem_toFinset.2 hv))
      simp only [planeDomainGraph, w]
      omega
  -- the corner
  have hu1 := mem_rectangularDomain.1 u.property
  have hv1 := mem_rectangularDomain.1 v.property
  have hu2 := IntRect.mem_toFinset.1 hu
  have hv2 := IntRect.mem_toFinset.1 hv
  set w : ↥(rectangularDomain L L) := ⟨(v.val.1, u.val.2), mem_rectangularDomain.2
    ⟨hv1.1, hv1.2.1, hu1.2.2.1, hu1.2.2.2⟩⟩
  have hw : w.val ∈ Q.toFinset := by
    rw [IntRect.mem_toFinset]; simp only [w]; omega
  have h1 : P u ↔ P w := by
    rcases le_total u.val.1 v.val.1 with hle | hle
    · exact hx (v.val.1 - u.val.1).toNat u w hu hw (by simp only [w]; omega) rfl
    · exact (hx (u.val.1 - v.val.1).toNat w u hw hu (by simp only [w]; omega) rfl).symm
  refine h1.trans ?_
  rcases le_total u.val.2 v.val.2 with hle | hle
  · exact hy (v.val.2 - u.val.2).toNat w v hw hv (by simp only [w]; omega) rfl
  · exact (hy (u.val.2 - v.val.2).toNat v w hv hw (by simp only [w]; omega) rfl).symm

/-- **The graph of the vertices is connected.** -/
theorem preconnected_rectangularDomain (L : ℕ) :
    (planeDomainGraph (rectangularDomain L L)).Preconnected := by
  intro u v
  have hmem (u : ↥(rectangularDomain L L)) :
      u.val ∈ (⟨0, L, 0, L, by omega, by omega⟩ : IntRect).toFinset := by
    have := mem_rectangularDomain.1 u.property
    rw [IntRect.mem_toFinset]
    simp only
    omega
  exact (iff_of_mem_rect (P := fun w ↦ (planeDomainGraph (rectangularDomain L L)).Reachable u w)
    (fun a b hab _ _ ↦ ⟨fun h ↦ h.trans hab.reachable, fun h ↦ h.trans hab.symm.reachable⟩)
    (hmem u) (hmem v)).1 (SimpleGraph.Reachable.refl u)

/-- **A rectangle far from the boundary of `A`** contains no vertex of `A`, or `A` contains all
vertices of the rectangle. -/
theorem rectRegion_eq_of_isSafe {A : Finset ↥(rectangularDomain L L)} {D₀ : ℕ} {Q : IntRect}
    (hQ : IsSafe _ A D₀ Q) : rectRegion A Q = ∅ ∨ rectRegion A Q = rectRegion Finset.univ Q := by
  have key : ∀ u v : ↥(rectangularDomain L L),
      (planeDomainGraph (rectangularDomain L L)).Adj u v → u.val ∈ Q.toFinset →
        v.val ∈ Q.toFinset → (u ∈ A ↔ v ∈ A) := fun u v huv hu _ ↦ by
    by_contra hne
    have he : s(u, v) ∈ edgeBoundary (planeDomainGraph (rectangularDomain L L)) A :=
      mk_mem_edgeBoundary_iff.2 ⟨huv, by tauto⟩
    have h0 := hQ _ he u (Sym2.mem_mk_left u v) u.val hu
    simp [supDist] at h0
  rcases (rectRegion A Q).eq_empty_or_nonempty with h | ⟨u, hu⟩
  · exact Or.inl h
  · refine Or.inr (Finset.ext fun v ↦ ?_)
    obtain ⟨huA, huQ⟩ := mem_rectRegion.1 hu
    simp only [mem_rectRegion, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    exact fun hv ↦ (iff_of_mem_rect key huQ hv).1 huA

end Graph

/-! ### Vectors of the links and vectors of the vertices -/

section Regroup

variable {m n m' n' : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype m'] [DecidableEq m'] [Fintype n'] [DecidableEq n']

omit [DecidableEq n] [DecidableEq n'] in
/-- The weighted entropy does not depend on the names of the states. -/
theorem weightedEntropy_submatrix_of_bijective (M : Matrix m n ℂ) {f : m' → m} {g : n' → n}
    (hf : Function.Bijective f) (hg : Function.Bijective g) :
    weightedEntropy (M.submatrix f g) = weightedEntropy M := by
  classical
  refine (entropy_submatrix_le M hf.1 hg.1).antisymm ?_
  have h := entropy_submatrix_le (M.submatrix f g) (Equiv.ofBijective f hf).symm.injective
    (Equiv.ofBijective g hg).symm.injective
  rwa [Matrix.submatrix_submatrix, show f ∘ (Equiv.ofBijective f hf).symm = id from
    funext (Equiv.ofBijective f hf).apply_symm_apply, show g ∘ (Equiv.ofBijective g hg).symm = id
    from funext (Equiv.ofBijective g hg).apply_symm_apply, Matrix.submatrix_id_id] at h

variable {L : ℕ} {M : Link L → ℕ}

/-- **A vector of the links as a vector of the vertices**, each with its two outgoing links. -/
def vertexVector (χ : EuclideanSpace ℂ (Config (Window M))) : EuclideanSpace ℂ (VertexConfig M) :=
  WithLp.toLp 2 fun σ ↦ χ ((windowEquiv M).symm σ)

theorem norm_vertexVector (χ : EuclideanSpace ℂ (Config (Window M))) : ‖vertexVector χ‖ = ‖χ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  exact (windowEquiv M).symm.sum_comp fun l ↦ ‖χ l‖ ^ 2

/-- The outgoing links of a set of vertices. -/
def outgoingLinks (A : Finset ↥(rectangularDomain L L)) : Finset (Link L) :=
  Finset.univ.filter fun e ↦ rectangleSiteEquiv L L e.1 ∈ A

theorem mem_outgoingLinks {A : Finset ↥(rectangularDomain L L)} {e : Link L} :
    e ∈ outgoingLinks A ↔ rectangleSiteEquiv L L e.1 ∈ A := by
  simp [outgoingLinks]

theorem outgoingLinks_rectRegion (Q : IntRect) :
    outgoingLinks (rectRegion Finset.univ Q) = boxLinks L Q := by
  ext e
  rw [mem_outgoingLinks, mem_rectRegion, rectangleSiteEquiv_val]
  simp [boxLinks, boxVertices]

theorem windowOf_congr {σ τ : VertexConfig M} {e : Link L}
    (h : σ (rectangleSiteEquiv L L e.1) = τ (rectangleSiteEquiv L L e.1)) :
    windowOf σ e = windowOf τ e :=
  Subtype.ext (by simp only [windowOf, fluxOf, h])

/-- **The entropy of a set of vertices is that of their outgoing links.** -/
theorem regionEntropy_vertexVector {χ : EuclideanSpace ℂ (Config (Window M))} (hχ : ‖χ‖ = 1)
    (A : Finset ↥(rectangularDomain L L)) :
    regionEntropy (vertexVector χ) A = regionEntropy χ (outgoingLinks A) := by
  classical
  have hΨ : ‖vertexVector χ‖ = 1 := (norm_vertexVector χ).trans hχ
  obtain ⟨σ₀⟩ : Nonempty (VertexConfig M) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : vertexVector χ = 0 := by ext σ; exact h.elim σ
    rw [this, norm_zero] at hΨ
    exact zero_ne_one hΨ
  set B := outgoingLinks A
  set c := cutEquiv (fun u ↦ Fin (vertexDim M u)) A
  set c' := cutEquiv (Window M) B
  obtain ⟨a₀, b₀⟩ := c σ₀
  let f := fun a ↦ (c' (windowOf (c.symm (a, b₀)))).1
  let g := fun b ↦ (c' (windowOf (c.symm (a₀, b)))).2
  have hfg : ∀ a b, windowOf (c.symm (a, b)) = c'.symm (f a, g b) := fun a b ↦ by
    funext e
    by_cases he : e ∈ B
    · have h1 : rectangleSiteEquiv L L e.1 ∈ A := mem_outgoingLinks.1 he
      have h2 : c'.symm (f a, g b) e = windowOf (c.symm (a, b₀)) e := by
        simp [c', f, he, cutEquiv]
      rw [h2]
      exact windowOf_congr (by simp [c, h1])
    · have h1 : rectangleSiteEquiv L L e.1 ∉ A := fun h ↦ he (mem_outgoingLinks.2 h)
      have h2 : c'.symm (f a, g b) e = windowOf (c.symm (a₀, b)) e := by
        simp [c', g, he, cutEquiv]
      rw [h2]
      exact windowOf_congr (by simp [c, h1])
  have hbij : Function.Bijective (Prod.map f g) := by
    have h1 : Prod.map f g = c' ∘ windowOf ∘ c.symm := by
      funext ⟨a, b⟩
      simp only [Function.comp_apply, hfg, Equiv.apply_symm_apply, Prod.map_apply]
    rw [h1]
    exact c'.bijective.comp (windowOf_bijective.comp c.symm.bijective)
  have hf : Function.Bijective f := by
    refine ⟨fun a a' h ↦ congrArg Prod.fst (hbij.1 (Prod.ext h rfl :
      Prod.map f g (a, b₀) = Prod.map f g (a', b₀))), fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := hbij.2 (y, g b₀)
    exact ⟨x.1, congrArg Prod.fst hx⟩
  have hg : Function.Bijective g := by
    refine ⟨fun b b' h ↦ congrArg Prod.snd (hbij.1 (Prod.ext rfl h :
      Prod.map f g (a₀, b) = Prod.map f g (a₀, b'))), fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := hbij.2 (f a₀, y)
    exact ⟨x.2, congrArg Prod.snd hx⟩
  rw [← weightedEntropy_cutMatrix_of_norm_eq_one hΨ, ← weightedEntropy_cutMatrix_of_norm_eq_one hχ,
    ← weightedEntropy_submatrix_of_bijective _ hf hg]
  congr 1
  ext a b
  exact congrArg (WithLp.ofLp χ) (hfg a b)

end Regroup

/-! ### The entropy with heights that depend on the link -/

section Heights

variable {E : Type*} [Fintype E] [DecidableEq E]

omit [Fintype E] [DecidableEq E] in
private theorem half_le_norm_cut {Ω : ℓ²(E → ℤ, ℂ)} (hΩ : ‖Ω‖ = 1) {M : E → ℕ}
    (h : ‖cut (Set.range (heightEmb M))ᶜ Ω‖ ≤ 1 / 2) :
    1 / 2 ≤ ‖cut (Set.range (heightEmb M)) Ω‖ := by
  have h1 : Ω = cut (Set.range (heightEmb M)) Ω + cut (Set.range (heightEmb M))ᶜ Ω := by
    ext x
    by_cases hx : x ∈ Set.range (heightEmb M)
    · rw [lp.coeFn_add, Pi.add_apply, cut_apply_of_mem hx, cut_apply_of_notMem (by simpa using hx),
        add_zero]
    · rw [lp.coeFn_add, Pi.add_apply, cut_apply_of_notMem hx, cut_apply_of_mem hx, zero_add]
  have h2 := norm_add_le (cut (Set.range (heightEmb M)) Ω) (cut (Set.range (heightEmb M))ᶜ Ω)
  rw [← h1, hΩ] at h2
  linarith

/-- **One cutoff for all links and heights that depend on the link**: if the weight outside
`|l_e| ≤ M_e` is at most `1/4`, and the weighted entropy for one finite set `K` of fluxes at all
links is at most `b` for every `K`, then the entropy with the heights `M` is at most `4 b`. -/
theorem regionEntropy_heightState_le {Ω : ℓ²(E → ℤ, ℂ)} (hΩ : ‖Ω‖ = 1) {M : E → ℕ}
    (h : ‖cut (Set.range (heightEmb M))ᶜ Ω‖ ≤ 1 / 2) {B : Finset E} {b : ℝ}
    (hb : ∀ (K : Finset ℤ) (n : ℝ), 0 < n →
      n = ‖WithLp.toLp 2 (WithLp.ofLp (restrictVector K Ω))‖ →
      n ^ 2 * regionEntropy (((n⁻¹ : ℝ) : ℂ) •
        WithLp.toLp 2 (WithLp.ofLp (restrictVector K Ω))) B ≤ b) :
    regionEntropy (heightState Ω M) B ≤ 4 * b := by
  classical
  set n := ‖cut (Set.range (heightEmb M)) Ω‖ with hn
  have hn2 : 1 / 2 ≤ n := half_le_norm_cut hΩ h
  have hn0 : 0 < n := by linarith
  -- the largest height
  set K : Finset ℤ := Finset.Icc (-((Finset.univ.sup M : ℕ) : ℤ)) (Finset.univ.sup M : ℕ)
  have hMK : ∀ e, (Finset.Icc (-(M e : ℤ)) (M e) : Finset ℤ) ⊆ K := fun e ↦ by
    have : M e ≤ Finset.univ.sup M := Finset.le_sup (Finset.mem_univ e)
    exact Finset.Icc_subset_Icc (by omega) (by omega)
  -- the restriction to the heights
  set v : L1 (HeightConfig M) := WithLp.toLp 1 (WithLp.ofLp (boxRestr (heightEmb M) Ω)) with hv
  have hvn : n = ‖WithLp.toLp 2 (WithLp.ofLp v)‖ := by
    rw [hn, ← boxIncl_boxRestr, LinearIsometry.norm_map]
  have h1 := sq_mul_regionEntropy_eq (B := B) v hn0 hvn
  have h2 : ((n⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 (WithLp.ofLp v) = heightState Ω M := by
    rw [heightState, Complex.ofReal_inv]
  rw [h2] at h1
  have h3 : cutMatrix B v = (cutMatrix B (restrictVector K Ω)).submatrix
      (fun a e ↦ ⟨a e, hMK _ (a e).property⟩) fun a e ↦ ⟨a e, hMK _ (a e).property⟩ := by
    ext a b
    rw [Matrix.submatrix_apply, cutMatrix, cutMatrix, Matrix.of_apply, Matrix.of_apply]
    refine congrArg (fun x ↦ Ω x) (funext fun e ↦ ?_)
    change ((cutEquiv _ B).symm (a, b) e : ℤ) = ((cutEquiv (fun _ : E ↦ K) B).symm
      (fun e ↦ ⟨a e, hMK _ (a e).property⟩, fun e ↦ ⟨b e, hMK _ (b e).property⟩) e : ℤ)
    by_cases he : e ∈ B <;> simp [he]
  have h4 : weightedEntropy (cutMatrix B v) ≤
      weightedEntropy (cutMatrix B (restrictVector K Ω)) := by
    rw [h3]
    refine entropy_submatrix_le _ ?_ ?_ <;>
    · intro a a' haa
      funext e
      have := congrArg Subtype.val (congrFun haa e)
      exact Subtype.ext this
  -- the restriction to one set of fluxes is not zero
  have hK0 : 0 < ‖WithLp.toLp 2 (WithLp.ofLp (restrictVector K Ω))‖ := by
    refine norm_pos_iff.2 fun h0 ↦ hn0.ne' ?_
    rw [hvn, norm_eq_zero]
    ext y
    exact congrArg (fun w : EuclideanSpace ℂ (Config fun _ : E ↦ K) ↦
      w fun e ↦ ⟨y e, hMK e (y e).property⟩) h0
  have h5 := hb K _ hK0 rfl
  rw [sq_mul_regionEntropy_eq _ hK0 rfl] at h5
  have h6 : 0 ≤ regionEntropy (heightState Ω M) B := regionEntropy_nonneg (norm_heightState hΩ h) _
  have h7 : 1 / 4 ≤ n ^ 2 := by nlinarith
  nlinarith

end Heights

/-! ### Compact QED -/

/-- **Heights with a small weight outside**, uniformly in the size of the lattice. There is `n₀`,
which depends on `g` and `Δ`, such that for every `L`, every ground state `Ω` with a gap `Δ` among
the states without static charges, every point `c` and `n ≥ n₀`, the weight of `Ω` outside
`|l_e| ≤ M_e` is at most `1/4` for all heights `M_e ≥ ⌈log (n + d(e, c))⌉`. -/
theorem exists_norm_cut_compl_heightEmb_le {g : ℝ} (hg : g ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ (L : ℕ) (Ω : ℓ²(Link L → ℤ, ℂ)) (E₀ : ℝ),
      (hopData (squareLinks L) (plaquettes L) g).IsGappedGroundStateOn
        (fluxSector (squareLinks L) 0) Ω E₀ Δ →
      ∀ (c : ℤ × ℤ) (M : Link L → ℕ), (∀ e, logHeight n c e ≤ M e) →
        ‖cut (Set.range (heightEmb M))ᶜ Ω‖ ≤ 1 / 2 := by
  obtain ⟨lam, k, -, H⟩ := exists_isGapped_boxMatrix_logHeight hg hΔ
  obtain ⟨n₀, H⟩ := H 1
  refine ⟨max n₀ 2, fun n hn L Ω E₀ hsec c M hM ↦ ?_⟩
  obtain ⟨E, Φ, -, -, -, hd⟩ := H n ((le_max_left _ _).trans hn) L Ω E₀ hsec c
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  refine ((norm_cut_le_of_subset (Set.compl_subset_compl.2 (range_heightEmb_mono hM)) Ω).trans
    ((norm_cut_compl_le_norm_sub Ω Φ).trans hd)).trans ?_
  rw [pow_one, one_div]
  exact inv_anti₀ two_pos hn2

/-- **The entropy of a vertex and of the rectangles far from the boundary**, for the ground state of
compact QED with a gap. The constants `s`, `C₀` and `e₀ < 1` depend on `g` and `Δ` only. The state
is the normalized restriction of `Ω` to `|l_e| ≤ M_e`, for all heights with a weight of at most
`1/4` outside. -/
theorem exists_vertex_bounds {g : ℝ} (hg : g ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ s C₀ e₀ : ℝ, 0 ≤ s ∧ 0 ≤ C₀ ∧ 0 < e₀ ∧ e₀ < 1 ∧
      ∀ (L : ℕ) (Ω : ℓ²(Link L → ℤ, ℂ)) (E₀ : ℝ),
        (hopData (squareLinks L) (plaquettes L) g).IsGappedGroundStateOn
          (fluxSector (squareLinks L) 0) Ω E₀ Δ →
        ∀ M : Link L → ℕ, ‖cut (Set.range (heightEmb M))ᶜ Ω‖ ≤ 1 / 2 →
          (∀ x, regionEntropy (vertexVector (heightState Ω M)) {x} ≤ s) ∧
          ∀ (A : Finset ↥(rectangularDomain L L)) (D₀ : ℕ),
            SafeBoxBound (vertexVector (heightState Ω M)) A D₀ e₀ C₀ := by
  obtain ⟨C, e₀, hC, h0, h1, H⟩ := exists_entropy_restrictVector_le_rpow hg hΔ
  refine ⟨4 * C, 4 * C, e₀, by positivity, by positivity, h0, h1, fun L Ω E₀ hsec M hM ↦ ?_⟩
  have hΩ := hsec.norm_eq_one
  have hunit := norm_heightState hΩ hM
  have key (Q : IntRect) :
      regionEntropy (vertexVector (heightState Ω M)) (rectRegion Finset.univ Q) ≤
        4 * C * (Q.size : ℝ) ^ (1 + e₀) := by
    rw [regionEntropy_vertexVector hunit, outgoingLinks_rectRegion, mul_assoc]
    exact regionEntropy_heightState_le hΩ hM fun K n hn hnK ↦ H L Ω E₀ hsec Q K n hn hnK
  refine ⟨fun x ↦ ?_, fun A D₀ Q hQ ↦ ?_⟩
  · let Q : IntRect := ⟨x.val.1, x.val.1, x.val.2, x.val.2, le_rfl, le_rfl⟩
    have hx : rectRegion Finset.univ Q = {x} := by
      ext u
      simp only [mem_rectRegion, Finset.mem_univ, true_and, IntRect.mem_toFinset,
        Finset.mem_singleton, Q]
      constructor
      · rintro h
        exact Subtype.ext (Prod.ext (by omega) (by omega))
      · rintro rfl
        omega
    have hs : Q.size = 1 := by simp [IntRect.size, Q]
    have h2 := key Q
    rwa [hx, hs, Nat.cast_one, Real.one_rpow, mul_one] at h2
  · rcases rectRegion_eq_of_isSafe hQ with h | h
    · rw [h, regionEntropy_empty _ _ ((norm_vertexVector _).trans hunit)]
      positivity
    · rw [h]
      exact key Q

/-- **The area law for compact QED without a cutoff, from the two bounds of the scan and the
amplification.** For every coupling `g ≠ 0` and every `Δ > 0` there is `e₀ ∈ (0, 1)` such that for
all constants `ℓ, θ, a, N, K, N', C₂, N₂` of the three bounds there is `C ≥ 0` with the following
property. Let `Ω` be a normalized ground state of the untruncated Hamiltonian on the `L × L` square
lattice, for any `L`, among the states without static charges, with a gap `Δ` among these states.
Let `M` be heights with a weight of at most `1/4` outside `|l_e| ≤ M_e`, and `Ψ` the normalized
restriction of `Ω` to `|l_e| ≤ M_e`, on the vertices with their two outgoing links. Let `A` be a set
of vertices for which `Ψ` satisfies the two bounds of the scan and the amplification bound for every
input constant. Then `S_Ψ(A) ≤ C |∂A|`.

`C` does not depend on `L`, `Ω`, `M` or `A`. **The gap and the three bounds are hypotheses**, and
the three bounds are not proved for compact QED: this is an implication and not an area law. -/
theorem exists_regionEntropy_le_of_scan {g : ℝ} (hg : g ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ e₀ < 1 ∧ ∀ {ℓ θ a : ℝ}, 0 < ℓ → ℓ < 1 → 0 < θ → θ < 1 → 0 ≤ a →
      ∀ (N : ℝ → ℕ) (K : ℝ → ℝ) (N' : ℝ → ℕ) (C₂ : ℝ → ℝ) (N₂ : ℝ → ℕ),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) (Ω : ℓ²(Link L → ℤ, ℂ)) (E₀ : ℝ),
        (hopData (squareLinks L) (plaquettes L) g).IsGappedGroundStateOn
          (fluxSector (squareLinks L) 0) Ω E₀ Δ →
        ∀ M : Link L → ℕ, ‖cut (Set.range (heightEmb M))ᶜ Ω‖ ≤ 1 / 2 →
        ∀ A : Finset ↥(rectangularDomain L L),
          RoughScanBound (vertexVector (heightState Ω M)) A e₀ ℓ θ a N →
          SharpScanBound (vertexVector (heightState Ω M)) A K N' →
          (∀ C₁, Amplification (vertexVector (heightState Ω M)) A C₁ (C₂ C₁) (N₂ C₁)) →
          regionEntropy (vertexVector (heightState Ω M)) A ≤
            C * (edgeBoundary (planeDomainGraph (rectangularDomain L L)) A).card := by
  obtain ⟨s, C₀, e₀, hs, hC₀, h0, h1, H⟩ := exists_vertex_bounds hg hΔ
  refine ⟨e₀, h0, h1, fun hℓ hℓ1 hθ hθ1 ha N K N' C₂ N₂ ↦ ?_⟩
  obtain ⟨C, hC, harea⟩ := AreaLawInterface.exists_regionEntropy_le_of_scan hs hC₀ h0 h1 hℓ hℓ1 hθ
    hθ1 ha le_rfl N K N' C₂ N₂
  refine ⟨C, hC, fun L Ω E₀ hsec M hM A hrough hsharp hamp ↦ ?_⟩
  obtain ⟨hsite, hbox⟩ := H L Ω E₀ hsec M hM
  exact harea _ (preconnected_rectangularDomain L) _ _
    ((norm_vertexVector _).trans (norm_heightState hsec.norm_eq_one hM)) hsite A (hbox A 1) hrough
    hsharp hamp

end CompactQED

end LGT

end
