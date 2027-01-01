/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.FermionNetworkSites
import LGTLean.Models.YangMills.MatterSitesSymmetry
import LGTLean.Reduction.ProductSymmetry

/-!
# The gauge transformations as product symmetries of the strong-coupling expansion

The sites are the links and the vertices of a finite lattice, with the states `κ × m`, `κ` for the
gauge field of a compact group and `m` for the matter, as in
`LGTLean/Models/YangMills/MatterSites.lean`. The gauge transformation by `g` is the product of
matrices on the states of the sites. They preserve the electric energy of a link and the energy of
the matter at a vertex, fix the state without flux and with the matter in the invariant state `μ₀`,
and, for fermions, preserve the parity at every vertex, because the charges commute with the parity
of the fermions. So the gauge transformations are product symmetries in the sense of
`LGT.LocalCutoff.IsProductSymmetry`
(`LGT.YangMills.MatterSites.IsFermionMatter.isProductSymmetry_gaugeL2`), for every compact group and
without a cutoff. The states of a site with electric energy at most `r` are a finite union of blocks
of their matrices, if the matter has finitely many states
(`LGT.YangMills.MatterSites.exists_finset_blocks`).
-/

open ManyBody Matrix LGT.LocalCutoff LGT.FluxTail LGT.ProductVacuum LGT.FermionicPEPS
open scoped TensorProduct InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions

/-- An operator that commutes with a diagonal one has matrix elements only between states with the
same eigenvalue. -/
theorem eq_of_repr_ne_zero {κ M : Type*} [AddCommGroup M] [Module ℂ M] {c : Module.Basis κ ℂ M}
    {A F : Module.End ℂ M} {f : κ → ℂ} (hF : ∀ k, F (c k) = f k • c k) (h : Commute A F) {k l : κ}
    (hkl : c.repr (A (c l)) k ≠ 0) : f k = f l := by
  classical
  have h0 : c.repr (F (A (c l))) k = f k * c.repr (A (c l)) k := by
    have h1 : Finsupp.lapply k ∘ₗ c.repr.toLinearMap ∘ₗ F =
        f k • (Finsupp.lapply k ∘ₗ c.repr.toLinearMap : M →ₗ[ℂ] ℂ) := c.ext fun j ↦ by
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, hF, map_smul,
        LinearEquiv.coe_toLinearMap,
        Module.Basis.repr_self, Finsupp.lapply_apply, Finsupp.single_apply, smul_eq_mul]
      by_cases hj : j = k
      · rw [hj]
      · simp [Ne.symm hj]
    exact LinearMap.congr_fun h1 (A (c l))
  rw [← mul_apply_eq_comp, ← h.eq, mul_apply_eq_comp, hF, map_smul, map_smul, Finsupp.smul_apply,
    smul_eq_mul] at h0
  exact (mul_right_cancel₀ hkl h0).symm

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] {b : Module.Basis κ ℂ (Space D)}
  {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)}

variable (b bm Λ matter) in
/-- The matrices of a gauge transformation on the states of the sites. -/
def gaugeMatrices (g : V → G) (s : E ⊕ V) : Matrix (κ × m) (κ × m) ℂ :=
  basisMatrix (b.tensorProduct bm) (gaugeFactor Λ matter g s)

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem gaugeMatrices_inl (g : V → G) (e : E) (x y : κ × m) :
    gaugeMatrices b bm Λ matter g (.inl e) x y =
      b.repr ((leftHom D (g (Λ.src e)) * rightHom D (g (Λ.dst e))) (b y.1)) x.1 *
        bm.repr (bm y.2) x.2 := by
  change (b.tensorProduct bm).repr ((leftHom D (g (Λ.src e)) * rightHom D (g (Λ.dst e))).rTensor Mm
    (b.tensorProduct bm y)) x = _
  rw [Module.Basis.tensorProduct_apply, LinearMap.rTensor_tmul,
    Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem gaugeMatrices_inr (g : V → G) (v : V) (x y : κ × m) :
    gaugeMatrices b bm Λ matter g (.inr v) x y =
      b.repr (b y.1) x.1 * bm.repr (((matter v).charge (g v)).val (bm y.2)) x.2 := by
  change (b.tensorProduct bm).repr (((matter v).charge (g v)).val.lTensor (Space D)
    (b.tensorProduct bm y)) x = _
  rw [Module.Basis.tensorProduct_apply, LinearMap.lTensor_tmul,
    Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
/-- **The matrices of a gauge transformation preserve the electric energy and the invariant
functions of the matter.** -/
theorem eq_of_gaugeMatrices_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D}
    (hT : IsColourBasis T) {ev : κ → ℝ} (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
    {g : V → G} {s : E ⊕ V} {x y : κ × m} (h : gaugeMatrices b bm Λ matter g s x y ≠ 0) :
    ev x.1 = ev y.1 ∧ (∀ e, s = .inl e → x.2 = y.2) ∧
      ∀ v, s = .inr v → ∀ f : m → ℂ, Commute ((matter v).charge (g v)).val (diagonalEnd bm f) →
        f x.2 = f y.2 := by
  classical
  rcases s with e | v
  · rw [gaugeMatrices_inl] at h
    refine ⟨?_, fun _ _ ↦ ?_, fun _ h0 ↦ absurd h0 Sum.inl_ne_inr⟩
    · exact_mod_cast eq_of_repr_ne_zero (f := fun k ↦ (ev k : ℂ)) hev
        ((commute_casimir_leftHom hT _).mul_right (commute_casimir_rightHom T _)).symm
        (left_ne_zero_of_mul h)
    · have h1 := right_ne_zero_of_mul h
      rw [bm.repr_self, Finsupp.single_apply] at h1
      exact (ite_ne_right_iff.1 h1).1
  · rw [gaugeMatrices_inr] at h
    refine ⟨?_, fun _ h0 ↦ absurd h0 Sum.inr_ne_inl, fun v' h0 f hf ↦ ?_⟩
    · have h1 := left_ne_zero_of_mul h
      rw [b.repr_self, Finsupp.single_apply] at h1
      rw [(ite_ne_right_iff.1 h1).1]
    · obtain rfl := Sum.inr_injective h0
      exact eq_of_repr_ne_zero (fun μ ↦ diagonalEnd_basis f μ) hf (right_ne_zero_of_mul h)

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
/-- **Every finite set of states of a site is in a finite union of blocks** of the matrices of all
gauge transformations, the states with a bounded electric energy, if the matter has finitely many
states. -/
theorem exists_finset_blocks [Finite m] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) {ev : κ → ℝ}
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (hfin : ∀ r, {k | ev k ≤ r}.Finite)
    (t : Finset (κ × m)) : ∃ t', t ⊆ t' ∧ ∀ (g : V → G) (s : E ⊕ V) (x y : κ × m),
      gaugeMatrices b bm Λ matter g s x y ≠ 0 → (x ∈ t' ↔ y ∈ t') := by
  obtain ⟨r, hr⟩ := (t.finite_toSet.image fun x ↦ ev x.1).bddAbove
  have hfin' : {x : κ × m | ev x.1 ≤ r}.Finite :=
    ((hfin r).prod (Set.finite_univ (α := m))).subset fun x hx ↦ ⟨hx, Set.mem_univ _⟩
  refine ⟨hfin'.toFinset, fun x hx ↦ hfin'.mem_toFinset.2 (hr ⟨x, hx, rfl⟩), fun g s x y h ↦ ?_⟩
  rw [hfin'.mem_toFinset, hfin'.mem_toFinset, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    (eq_of_gaugeMatrices_ne_zero hT hev h).1]

variable [DecidableEq κ] [DecidableEq m] (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hM : ∀ v, IsUnitaryMatter bm (matter v))

include hl hr hM

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
/-- The gauge transformations fix the state of a site without flux and with the matter in an
invariant state, and preserve the other states. -/
theorem fixesVacuum_gaugeMatrices {o : κ} (ho : ∃ r, b o = algebraMap ℂ (Space D) r) {μ₀ : m}
    (hμ : ∀ v g, ((matter v).charge g).val (bm μ₀) = bm μ₀) (g : V → G) :
    FixesVacuum (X := fun _ : E ⊕ V ↦ κ × m) (fun _ ↦ (o, μ₀)) (gaugeMatrices b bm Λ matter g) := by
  have h1 : ∀ (g : V → G) (s : E ⊕ V) (x : κ × m),
      gaugeMatrices b bm Λ matter g s x (o, μ₀) = if x = (o, μ₀) then 1 else 0 := fun g s x ↦ by
    have h2 : b.repr (b o) x.1 * bm.repr (bm μ₀) x.2 = if x = (o, μ₀) then 1 else 0 := by
      obtain ⟨k, μ⟩ := x
      rw [b.repr_self, bm.repr_self, Finsupp.single_apply, Finsupp.single_apply]
      by_cases hk : k = o <;> by_cases hμ' : μ = μ₀ <;>
        simp [hk, hμ', Prod.ext_iff, eq_comm (a := o) (b := k), eq_comm (a := μ₀) (b := μ)]
    rcases s with e | v
    · rw [gaugeMatrices_inl, ← h2]
      obtain ⟨r, hr⟩ := ho
      have h3 : (leftHom D (g (Λ.src e)) * rightHom D (g (Λ.dst e))) (b o) = b o := by
        rw [hr]
        exact RepFunctions.ext fun _ ↦ rfl
      rw [h3]
    · rw [gaugeMatrices_inr, hμ, h2]
  refine ⟨h1 g, fun s x ↦ ?_⟩
  have h2 : gaugeMatrices b bm Λ matter g s (o, μ₀) x =
      star (gaugeMatrices b bm Λ matter g⁻¹ s x (o, μ₀)) := by
    rw [← star_star (gaugeMatrices b bm Λ matter g s (o, μ₀) x)]
    exact congrArg star (isAdjoint_iff.1 (isAdjoint_gaugeFactor hl hr hM g s) _ _)
  rw [h2, h1]
  split_ifs <;> simp

/-- **The gauge transformations are product symmetries**, for energies of the sites of the form
`w_s ev(k) + r_s(μ)` with a gauge-invariant energy `r_v` of the matter at a vertex, and for an
exchange factor that is preserved by their matrices. -/
theorem isProductSymmetry_gaugeL2 {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D}
    (hT : IsColourBasis T) {ev : κ → ℝ} (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
    (w : E ⊕ V → ℝ) (r : E ⊕ V → m → ℝ)
    (hmass : ∀ v g, Commute ((matter v).charge g).val
      (diagonalEnd bm fun μ ↦ (r (.inr v) μ : ℂ)))
    {o : κ} (ho : ∃ r, b o = algebraMap ℂ (Space D) r) {μ₀ : m}
    (hμ : ∀ v g, ((matter v).charge g).val (bm μ₀) = bm μ₀) {g : V → G}
    {σ : ExchangeFactor fun _ : E ⊕ V ↦ (o, μ₀)}
    (hσ : σ.IsPreservedBy (gaugeMatrices b bm Λ matter g)) :
    IsProductSymmetry σ (fun s x ↦ w s * ev x.1 + r s x.2) (gaugeL2 b bm Λ matter g)
      (gaugeMatrices b bm Λ matter g) where
  product x y := by
    rw [← toL2_configBasisL2, gaugeL2, extendL2_toL2 (isL2Bounded_gauge hl hr hM g), toL2_apply]
    exact isSiteProduct_gauge g x y
  fixesVacuum := fixesVacuum_gaugeMatrices hl hr hM ho hμ g
  energy s x y h := by
    obtain ⟨h1, h2, h3⟩ := eq_of_gaugeMatrices_ne_zero hT hev h
    rw [h1]
    congr 1
    rcases s with e | v
    · rw [h2 e rfl]
    · exact_mod_cast h3 v rfl _ (hmass v (g v))
  isPreservedBy := hσ

omit hM in
/-- **The gauge transformations are product symmetries of canonical fermions**: they preserve the
parity at every vertex. -/
theorem IsFermionMatter.isProductSymmetry_gaugeL2 {τ : V → Module.End ℂ Mm} {q : V → m → ℂ}
    (h : IsFermionMatter bm matter τ q) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra D}
    (hT : IsColourBasis T) {ev : κ → ℝ} (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
    (w : E ⊕ V → ℝ) (r : E ⊕ V → m → ℝ)
    (hmass : ∀ v g, Commute ((matter v).charge g).val
      (diagonalEnd bm fun μ ↦ (r (.inr v) μ : ℂ)))
    {o : κ} (ho : ∃ r, b o = algebraMap ℂ (Space D) r) {μ₀ : m}
    (hμ : ∀ v g, ((matter v).charge g).val (bm μ₀) = bm μ₀) (R : V ↪ ℕ) (g : V → G) :
    letI := rankOrder (siteRank V E R)
    IsProductSymmetry (siteFactor (o := fun _ : E ⊕ V ↦ (o, μ₀)) (vertexParity q μ₀)
        (vertexParity_vacuum q o μ₀)) (fun s x ↦ w s * ev x.1 + r s x.2) (gaugeL2 b bm Λ matter g)
      (gaugeMatrices b bm Λ matter g) := by
  let _ := rankOrder (siteRank V E R)
  refine MatterSites.isProductSymmetry_gaugeL2 hl hr h.unitary hT hev w r hmass ho hμ
    (ExchangeFactor.isPreservedBy_fermionic fun s x y hxy ↦ ?_)
  rcases s with e | v
  · rfl
  · have h1 : diagonalEnd bm (q v) = τ v :=
      bm.ext fun μ ↦ by rw [diagonalEnd_basis, h.string_apply]
    have h2 := (eq_of_gaugeMatrices_ne_zero hT hev hxy).2.2 v rfl (q v) (by
      rw [h1]
      exact ((matter v).mem_invariants_iff.1 (h.string v).mem_invariants) (g v))
    change (if q v x.2 = q v μ₀ then (0 : ZMod 2) else 1) = if q v y.2 = q v μ₀ then 0 else 1
    rw [h2]

end MatterSites

end YangMills

end LGT

end
