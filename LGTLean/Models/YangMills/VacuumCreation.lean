/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.SpecialUnitarySecondOrder
import LGTLean.Gauge.StringEnergy
import LGTLean.Gauge.VacuumEnergy
import LGTLean.Models.YangMills.BaryonOnset
import LGTLean.Reduction.Digital.TrotterMatter

/-!
# What a hop and a plaquette create from the vacuum of massive fermions

Consider a lattice gauge theory with fermions of masses `m_v` of either sign, on the untruncated
link spaces. The bare vacuum has the vertices with a negative mass filled, the others empty, and no
flux (`LGT.YangMills.bareVacuum`). Let `C` be the Casimir value of the representation of the
fermions.

* The hopping term of a link creates states with the electric energy `C` on this link and no flux on
  the others (`LGT.YangMills.link_of_repr_hopTerm`). Their mass energy is `|m_x| + |m_y|` above the
  vacuum (`LGT.YangMills.sum_mul_card_of_repr_fermionHopping`), and their norm squared is `|t|² N`
  if the link joins an empty and a filled vertex, and zero otherwise
  (`LGT.YangMills.basisInner_hopTerm_bareVacuum`). The norm uses the first two moments of the link
  variable of `SU(N)`, `N ≥ 3` (`LGT.GaugeLink.IsFluxFree`).
* A plaquette excites exactly its links, each to the energy `C`, and no vertex
  (`LGT.YangMills.link_of_repr_loopTerm`). The norm of the state does not depend on the masses
  (`LGT.YangMills.basisInner_loopTerm_bareVacuum`), so the plaquettes contribute the same to the
  energies of two different fillings.
-/

open Finset ManyBody Matrix MeasureTheory
open scoped TensorProduct Kronecker

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance high] LinearOrder.toDecidableEq

universe u

namespace LGT

namespace GaugeSystem

section Generic

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  [DecidableEq E] {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  {M : Type*} [AddCommGroup M] [Module ℂ M] [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)]
  [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)] {S : GaugeSystem Λ D AL AM (Module.End ℂ M)}
  {τ : ∀ v, AM v} [LinearOrder V] [Fintype V] {e : E} {p K : AL e} {E₁ : ℂ}

/-- A hopping term on a state without flux at its link gives a state with one flux quantum. -/
theorem linkEmb_hopTerm_apply (hK : (S.link e).IsFluxEnergy p K E₁) (t : E → ℂ) {Ψ : M}
    (hΨ : S.linkEmb e p Ψ = Ψ) :
    S.linkEmb e K (S.hopTerm τ t e Ψ) = E₁ • S.hopTerm τ t e Ψ := by
  have h := LinearMap.congr_fun (energy_mul_hopTerm (τ := τ) hK t) Ψ
  rwa [mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.smul_apply, mul_apply_eq_comp, hΨ] at h

/-- A hopping term does not change the other links. -/
theorem linkEmb_hopTerm_apply_of_ne {e' : E} (h : e' ≠ e) (a : AL e') (t : E → ℂ) {Ψ : M}
    (hΨ : S.linkEmb e' a Ψ = Ψ) :
    S.linkEmb e' a (S.hopTerm τ t e Ψ) = (1 : ℂ) • S.hopTerm τ t e Ψ := by
  have h1 := LinearMap.congr_fun (commute_linkEmb_hopTerm (S := S) (τ := τ) h a t).eq Ψ
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hΨ] at h1
  rw [h1, one_smul]

end Generic

section Tensor

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] {Λ : Lattice V E}
  {ML : E → Type*} {MM : V → Type*} [∀ e, AddCommGroup (ML e)] [∀ e, Module ℂ (ML e)]
  [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] {link : ∀ e, GaugeLink D (Module.End ℂ (ML e))}
  {matter : ∀ v, Matter D (Module.End ℂ (MM v))} {κM : V → Type*} {κL : E → Type*}
  {bM : ∀ v, Module.Basis (κM v) ℂ (MM v)} {bL : ∀ e, Module.Basis (κL e) ℂ (ML e)}
  {τ : ∀ v, Module.End ℂ (MM v)} {oM : ∀ v, κM v} {oL : ∀ e, κL e}

/-- The states of a link after a hop: the electric energy is that of one flux quantum. -/
theorem eigenvalue_of_repr_hopTerm {e : E} {p K : Module.End ℂ (ML e)} {E₁ : ℂ}
    (hK : (link e).IsFluxEnergy p K E₁) (hp : p (bL e (oL e)) = bL e (oL e)) {a : κL e → ℂ}
    (ha : ∀ k, K (bL e k) = a k • bL e k) (t : E → ℂ) {j : (∀ v, κM v) × (∀ e, κL e)}
    (hj : (productBasis bM bL).repr ((tensor Λ link matter).hopTerm τ t e
      (productBasis bM bL (oM, oL))) j ≠ 0) : a (j.2 e) = E₁ := by
  have hfac := isFactorAction_linkEmb Λ link matter bM bL e
  have h1 : (tensor Λ link matter).linkEmb e p (productBasis bM bL (oM, oL)) =
      productBasis bM bL (oM, oL) := by
    rw [hfac.apply_basis]
    simp [hp]
  exact eq_of_eigenvector_of_repr_ne_zero (hfac.apply_of_eigen ha)
    (linkEmb_hopTerm_apply (S := tensor Λ link matter) hK t h1) hj

/-- A hop does not excite the other links. -/
theorem link_eq_of_repr_hopTerm {e e' : E} (he : e' ≠ e) (t : E → ℂ)
    {j : (∀ v, κM v) × (∀ e, κL e)}
    (hj : (productBasis bM bL).repr ((tensor Λ link matter).hopTerm τ t e
      (productBasis bM bL (oM, oL))) j ≠ 0) : j.2 e' = oL e' := by
  classical
  have hfac := isFactorAction_linkEmb Λ link matter bM bL e'
  have h1 : (tensor Λ link matter).linkEmb e' (basisUnit (bL e') (oL e') (oL e'))
      (productBasis bM bL (oM, oL)) = productBasis bM bL (oM, oL) := by
    rw [hfac.apply_basis, basisUnit_basis_self]
    simp
  have h3 := eq_of_eigenvector_of_repr_ne_zero (hfac.apply_of_eigen (basisUnit_basis (oL e')))
    (linkEmb_hopTerm_apply_of_ne (S := tensor Λ link matter) he _ t h1) hj
  by_contra h5
  rw [ite_eq_right h5] at h3
  exact zero_ne_one h3

end Tensor

end GaugeSystem

namespace YangMills

open RepFunctions GaugeSystem StaticColour FermionFock

section Hop

variable {G : Type*} [Group G] {n : Type u} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] {Λ : Lattice V E}
  {m : V → ℝ} {κ : Type u} {b : Module.Basis κ ℂ (Space D)}

/-- A hop from `y` to `x` changes the weighted number of the fermions by `w_x - w_y`. -/
theorem sum_card_of_repr_fermionHopping (w : V → ℝ) {x y : V} (p : Λ.Path x y)
    {q j : (V → Finset n) × (E → κ)}
    (hj : (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b).repr
      ((system Λ fun v ↦ massiveMatter D (m v)).fermionHopping (fun _ ↦ parity) p
        (productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b) q)) j ≠ 0) :
    ∑ v, w v * (j.1 v).card = ∑ v, w v * (q.1 v).card + (w x - w y) := by
  set S := system Λ fun v ↦ massiveMatter D (m v) with hS
  have h := S.matterNumber_mul_fermionHopping
    (fun _ ↦ parity) (fun _ ↦ totalNumber n) (fun _ ↦ commute_totalNumber_parity)
    (fun _ i ↦ totalNumber_mul_cdag i) (fun _ i ↦ totalNumber_mul_c i) (fun v ↦ (w v : ℂ)) p
  have hdiag : ∀ k : (V → Finset n) × (E → κ), (∑ v, (w v : ℂ) • S.matterEmb v (totalNumber n))
      (productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b) k) =
        ((∑ v, w v * (k.1 v).card : ℝ) : ℂ) •
          productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b) k := fun k ↦ by
    rw [LinearMap.sum_apply, Complex.ofReal_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have h1 := matterEmb_productBasis Λ (fun _ ↦ gaugeLink D) (fun v ↦ massiveMatter D (m v))
      (fun _ ↦ basis n) (fun _ ↦ b) v (A := totalNumber n) (w := fun s : Finset n ↦ s.card)
      (fun s ↦ by rw [totalNumber_basis, Complex.ofReal_natCast]) k
    rw [LinearMap.smul_apply, Complex.ofReal_mul, ← smul_smul]
    exact congrArg _ h1
  have h2 := LinearMap.congr_fun h (productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b) q)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.add_apply, hdiag, Module.algebraMap_end_apply,
    ← add_smul, map_smul] at h2
  have h3 := eq_of_eigenvector_of_repr_ne_zero hdiag h2 hj
  exact_mod_cast h3

/-- A hop changes the number of the fermions only at its ends. -/
theorem card_of_repr_fermionHopping {x y : V} (p : Λ.Path x y)
    {q j : (V → Finset n) × (E → κ)}
    (hj : (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b).repr
      ((system Λ fun v ↦ massiveMatter D (m v)).fermionHopping (fun _ ↦ parity) p
        (productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b) q)) j ≠ 0) (v : V) :
    ((j.1 v).card : ℝ) = (q.1 v).card + ((if x = v then 1 else 0) - if y = v then 1 else 0) := by
  have h := sum_card_of_repr_fermionHopping (fun u ↦ if u = v then 1 else 0) p hj
  simpa using h

variable (m) in
/-- The product state in which the vertices with a negative mass are filled, the others empty, and
the links in the state `o`. -/
def bareVacuum (b : Module.Basis κ ℂ (Space D)) (o : κ) :
    (⨂[ℂ] _ : V, Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space D) :=
  productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b) (fun v ↦ massiveVacuum n (m v), fun _ ↦ o)

/-- **The mass energy of a hop from the vacuum**: a fermion leaves a vertex with a negative mass and
goes to one with a mass that is not negative. -/
theorem sum_mul_card_of_repr_fermionHopping {x y : V} (hxy : x ≠ y) (p : Λ.Path x y) {o : κ}
    {j : (V → Finset n) × (E → κ)}
    (hj : (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b).repr
      ((system Λ fun v ↦ massiveMatter D (m v)).fermionHopping (fun _ ↦ parity) p
        (bareVacuum (E := E) m b o)) j ≠ 0) :
    ∑ v, m v * (j.1 v).card =
      ∑ v, m v * (massiveVacuum n (m v)).card + (|m x| + |m y|) := by
  have hy : m y < 0 := by
    by_contra h0
    have h1 := card_of_repr_fermionHopping p hj y
    have h2 : (0 : ℝ) ≤ (j.1 y).card := Nat.cast_nonneg _
    simp [massiveVacuum, h0, hxy] at h1
    linarith
  have hx : 0 ≤ m x := by
    by_contra h0
    have h1 := card_of_repr_fermionHopping p hj x
    have h2 : ((j.1 x).card : ℝ) ≤ Fintype.card n := by exact_mod_cast Finset.card_le_univ _
    simp [massiveVacuum, not_le.1 h0, hxy.symm] at h1
    linarith
  rw [sum_card_of_repr_fermionHopping m p hj, abs_of_nonneg hx, abs_of_neg hy]
  ring

variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {hD : Continuous D} {hU : ∀ g, D g ∈ unitaryGroup n ℂ}
  {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D} {ev : κ → ℝ} {o : κ} {c : ℝ}

omit [μ.IsMulLeftInvariant] in
theorem constProj_vacuum (hb : IsLinkBasis μ hD hU T b ev o c) : constProj μ hD (b o) = b o := by
  obtain ⟨r, hr⟩ := hb.vacuum
  rw [constProj_apply, hr, integral_algebraMap]

omit [μ.IsMulLeftInvariant] in
/-- The projection onto the constant functions fixes the vacuum of a link. -/
theorem linkEmb_constProj_bareVacuum (hb : IsLinkBasis μ hD hU T b ev o c) (e : E) :
    (system Λ fun v ↦ massiveMatter D (m v)).linkEmb e (constProj μ hD)
        (bareVacuum (E := E) m b o) = bareVacuum (E := E) m b o := by
  have h1 := constProj_vacuum hb
  have h2 := (isFactorAction_linkEmb Λ (fun _ ↦ gaugeLink D) (fun v ↦ massiveMatter D (m v))
    (fun _ ↦ basis n) (fun _ ↦ b) e).apply_basis (constProj μ hD)
      (fun v ↦ massiveVacuum n (m v), fun _ ↦ o)
  change (system Λ fun v ↦ massiveMatter D (m v)).linkEmb e (constProj μ hD)
    (productBasis (fun _ ↦ basis n) (fun _ ↦ b) _) = productBasis (fun _ ↦ basis n) (fun _ ↦ b) _
  refine h2.trans ?_
  rw [h1, b.repr_self, Finsupp.sum_single_index (by rw [zero_smul]), one_smul]
  congr 1
  exact Prod.ext rfl (Function.update_eq_self e _)

/-- **The links after a hop from the vacuum**: the link of the hop has the electric energy of one
flux quantum, and the others are not excited. -/
theorem link_of_repr_hopTerm (hb : IsLinkBasis μ hD hU T b ev o c) {C : ℝ}
    (hC : ∑ e, (T e).val * (T e).val = (C : ℂ) • 1) (t : E → ℂ) (e : E)
    {j : (V → Finset n) × (E → κ)}
    (hj : (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b).repr
      ((system Λ fun v ↦ massiveMatter D (m v)).hopTerm (fun _ ↦ parity) t e
        (bareVacuum (E := E) m b o)) j ≠ 0) :
    ev (j.2 e) = C ∧ ∀ e' ≠ e, j.2 e' = o := by
  have h1 : (gaugeLink D).IsFluxEnergy (constProj μ hD) (casimir T) (C : ℂ) := by
    have h := isFluxEnergy_constProj μ hD hC 1
    rw [one_smul, one_mul] at h
    exact h
  exact ⟨Complex.ofReal_injective (eigenvalue_of_repr_hopTerm (bL := fun _ : E ↦ b)
    (a := fun k ↦ (ev k : ℂ)) h1 (constProj_vacuum hb) hb.casimir_eq t hj),
    fun e' he' ↦ link_eq_of_repr_hopTerm (oL := fun _ ↦ o) he' t hj⟩

omit [μ.IsMulLeftInvariant] in
/-- **The norm of a hop from the vacuum**, `|t|² N` for a link that joins an empty and a filled
vertex, and zero for the other links. -/
theorem basisInner_hopTerm_bareVacuum [Nonempty n] (hb : IsLinkBasis μ hD hU T b ev o c)
    (hP : (gaugeLink D).IsFluxFree (constProj μ hD)) (t : E → ℂ) {e : E}
    (he : Λ.src e ≠ Λ.dst e) :
    basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b)
        ((system Λ fun v ↦ massiveMatter D (m v)).hopTerm (fun _ ↦ parity) t e
          (bareVacuum (E := E) m b o))
        ((system Λ fun v ↦ massiveMatter D (m v)).hopTerm (fun _ ↦ parity) t e
          (bareVacuum (E := E) m b o)) =
      ((‖t e‖ ^ 2 * Fintype.card n * (1 - wallEnergy (Fintype.card n)
        (massiveVacuum n (m (Λ.src e))).card (massiveVacuum n (m (Λ.dst e))).card) : ℝ) : ℂ) := by
  have hS := isUnitary_of_isFermionSite (Λ := Λ) μ hb.haarInner_eq
    fun v ↦ isFermionSite_massiveMatter D (m v)
  have h1 : IsAdjoint (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b)
      ((system Λ fun v ↦ massiveMatter D (m v)).hopTerm (fun _ ↦ parity) t e)
      ((system Λ fun v ↦ massiveMatter D (m v)).hopTerm (fun _ ↦ parity) t e) :=
    ((hS.isAdjoint_fermionHopping (.forward e (.nil _))).smul (t e)).add_self
  have h2 : IsAdjoint (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b)
      ((system Λ fun v ↦ massiveMatter D (m v)).linkEmb e (constProj μ hD))
      ((system Λ fun v ↦ massiveMatter D (m v)).linkEmb e (constProj μ hD)) := by
    refine isAdjoint_linkEmb (bL := fun _ : E ↦ b) fun f f' ↦ ?_
    rw [← hb.haarInner_eq, ← hb.haarInner_eq, haarInner_constProj]
  have h3 : ∀ v, (system Λ fun v ↦ massiveMatter D (m v)).matterEmb v
      ((system Λ fun v ↦ massiveMatter D (m v)).matter v).number (bareVacuum (E := E) m b o) =
        ((massiveVacuum n (m v)).card : ℂ) • bareVacuum (E := E) m b o := fun v ↦ by
    have h4 := matterEmb_productBasis Λ (fun _ ↦ gaugeLink D) (fun v ↦ massiveMatter D (m v))
      (fun _ ↦ basis n) (fun _ ↦ b) v (A := totalNumber n) (w := fun s : Finset n ↦ s.card)
      (fun s ↦ by rw [totalNumber_basis, Complex.ofReal_natCast])
      (fun v ↦ massiveVacuum n (m v), fun _ ↦ o)
    rwa [Complex.ofReal_natCast] at h4
  have h5 := (system Λ fun v ↦ massiveMatter D (m v)).corner_hopTerm_mul_hopTerm_apply
    (τ := fun _ ↦ parity) hS.string hS.car hP he t
    (linkEmb_constProj_bareVacuum (Λ := Λ) (m := m) hb e) (h3 _) (h3 _) Fintype.card_ne_zero
  have h6 : basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b)
      (bareVacuum (E := E) m b o) (bareVacuum (E := E) m b o) = 1 := by
    rw [bareVacuum, basisInner_basis_left]
    simp
  rw [h1]
  conv_lhs => rw [← linkEmb_constProj_bareVacuum (Λ := Λ) (m := m) hb e]
  rw [h2, linkEmb_constProj_bareVacuum (Λ := Λ) (m := m) hb e, h5, map_smul, h6, smul_eq_mul,
    mul_one]

/-! ### The plaquettes -/

/-- The electric energy of `U_{ij}` and `(U†)_{ij}` on the vacuum of a link. -/
theorem casimir_linkU_vacuum (hb : IsLinkBasis μ hD hU T b ev o c) {C : ℝ}
    (hC : ∑ e, (T e).val * (T e).val = (C : ℂ) • 1) (i j : n) :
    casimir T ((gaugeLink D).U i j (b o)) = (C : ℂ) • (gaugeLink D).U i j (b o) ∧
      casimir T ((gaugeLink D).Urev i j (b o)) = (C : ℂ) • (gaugeLink D).Urev i j (b o) := by
  have h := isFluxEnergy_constProj μ hD hC 1
  rw [one_smul, one_mul] at h
  have h1 := LinearMap.congr_fun (h.K_U i j) (b o)
  have h2 := LinearMap.congr_fun (h.K_Urev i j) (b o)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.smul_apply, mul_apply_eq_comp,
    constProj_vacuum hb] at h1 h2
  exact ⟨h1, h2⟩

/-- **A plaquette on the vacuum** does not change the vertices, excites exactly its links, and
creates one flux quantum on each of them. -/
theorem link_of_repr_loopTerm (hb : IsLinkBasis μ hD hU T b ev o c) {C : ℝ} (hC0 : C ≠ 0)
    (hC : ∑ e, (T e).val * (T e).val = (C : ℂ) • 1) {P : Type*} (plaq : P → Σ x : V, Λ.Path x x)
    (β : P → ℂ) {p : P} (hp : (plaq p).2.links.card = (plaq p).2.length)
    {j : (V → Finset n) × (E → κ)}
    (hj : (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b).repr
      (GaugeSystem.loopTerm Λ (fun _ ↦ gaugeLink D) (fun v ↦ massiveMatter D (m v)) plaq β p
        (bareVacuum (E := E) m b o)) j ≠ 0) :
    (j.1 = fun v ↦ massiveVacuum n (m v)) ∧ (∀ e, j.2 e ≠ o ↔ e ∈ (plaq p).2.links) ∧
      ∑ e, ev (j.2 e) = C * (plaq p).2.length := by
  obtain ⟨p', hl, hlen, hj'⟩ := exists_path_of_repr_loopTerm Λ (fun _ ↦ gaugeLink D)
    (fun v ↦ massiveMatter D (m v)) (fun _ ↦ basis n) (fun _ ↦ b) plaq β hj
  have h0 : p'.links.card = p'.length := by rw [hl, hlen, hp]
  have h1 := fun (_ : E) i j ↦ (casimir_linkU_vacuum hb hC i j).1
  have h2 := fun (_ : E) i j ↦ (casimir_linkU_vacuum hb hC i j).2
  refine ⟨(eq_of_repr_wilsonLoop Λ _ _ _ _ hj').1, fun e ↦ ?_, ?_⟩
  · rw [← hl]
    exact ne_iff_of_repr_wilsonLoop_vacuum Λ _ _ _ _ _ (fun _ ↦ o) (C := fun _ ↦ casimir T)
      (a := fun _ ↦ ev) (c := C) (fun _ ↦ hb.casimir_eq) (fun _ ↦ hb.ev_vacuum) h1 h2 hC0 h0 hj' e
  · have h3 := sum_energy_of_repr_wilsonLoop Λ _ _ _ _ (fun _ ↦ o) (C := fun _ ↦ casimir T)
      (a := fun _ ↦ ev) (c := C) (fun _ ↦ hb.casimir_eq) (fun _ ↦ hb.ev_vacuum) h1 h2 h0
      (fun _ _ ↦ rfl) hj'
    rw [h3, Finset.sum_eq_zero fun e _ ↦ hb.ev_vacuum, zero_add, hlen]

/-- A permutation of the basis states of the vertices is an isometry. -/
theorem basisInner_siteMap_perm (π : V → Equiv.Perm (Finset n))
    (x y : (⨂[ℂ] _ : V, Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b)
        (siteMap (fun _ : E ↦ Space D) (fun v ↦ (basis n).constr ℂ fun s ↦ basis n (π v s)) x)
        (siteMap (fun _ : E ↦ Space D) (fun v ↦ (basis n).constr ℂ fun s ↦ basis n (π v s)) y) =
      basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) x y := by
  classical
  have h1 : ∀ (π : V → Equiv.Perm (Finset n)) (q : (V → Finset n) × (E → κ)),
      siteMap (fun _ : E ↦ Space D) (fun v ↦ (basis n).constr ℂ fun s ↦ basis n (π v s))
        (productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b) q) =
      productBasis (fun _ : V ↦ basis n) (fun _ : E ↦ b) (fun v ↦ π v (q.1 v), q.2) := fun π q ↦ by
    rw [productBasis_apply, siteMap_tprod, productBasis_apply]
    simp only [Module.Basis.constr_basis]
  have h2 : IsAdjoint (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b)
      (siteMap (fun _ : E ↦ Space D) fun v ↦ (basis n).constr ℂ fun s ↦ basis n (π v s))
      (siteMap (fun _ : E ↦ Space D) fun v ↦ (basis n).constr ℂ fun s ↦ basis n ((π v)⁻¹ s)) := by
    refine isAdjoint_iff.2 fun q q' ↦ ?_
    rw [h1, h1 fun v ↦ (π v)⁻¹, Module.Basis.repr_self, Module.Basis.repr_self,
      Finsupp.single_apply, Finsupp.single_apply, apply_ite star, star_one, star_zero]
    refine if_congr ?_ rfl rfl
    simp only [Prod.ext_iff, funext_iff, Equiv.Perm.inv_eq_iff_eq]
    exact ⟨fun h ↦ ⟨fun v ↦ (h.1 v).symm, fun e ↦ (h.2 e).symm⟩,
      fun h ↦ ⟨fun v ↦ (h.1 v).symm, fun e ↦ (h.2 e).symm⟩⟩
  rw [h2]
  congr 1
  refine LinearMap.congr_fun (f := siteMap (fun _ : E ↦ Space D) (fun v ↦ (basis n).constr ℂ
    fun s ↦ basis n ((π v)⁻¹ s)) ∘ₗ siteMap (fun _ : E ↦ Space D) (fun v ↦ (basis n).constr ℂ
      fun s ↦ basis n (π v s))) (g := LinearMap.id)
    ((productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b).ext fun q ↦ ?_) y
  rw [LinearMap.comp_apply, h1, h1 fun v ↦ (π v)⁻¹]
  simp

/-- **The norm of a plaquette on the vacuum does not depend on the masses.** -/
theorem basisInner_loopTerm_bareVacuum (m m' : V → ℝ) {P : Type*}
    (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (p : P) (o : κ) :
    basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b)
        (GaugeSystem.loopTerm Λ (fun _ ↦ gaugeLink D) (fun v ↦ massiveMatter D (m v)) plaq β p
          (bareVacuum (E := E) m b o))
        (GaugeSystem.loopTerm Λ (fun _ ↦ gaugeLink D) (fun v ↦ massiveMatter D (m v)) plaq β p
          (bareVacuum (E := E) m b o)) =
      basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b)
        (GaugeSystem.loopTerm Λ (fun _ ↦ gaugeLink D) (fun v ↦ massiveMatter D (m' v)) plaq β p
          (bareVacuum (E := E) m' b o))
        (GaugeSystem.loopTerm Λ (fun _ ↦ gaugeLink D) (fun v ↦ massiveMatter D (m' v)) plaq β p
          (bareVacuum (E := E) m' b o)) := by
  classical
  set F := siteMap (𝕜 := ℂ) (fun _ : E ↦ Space D) (fun v : V ↦ (basis n).constr ℂ fun s ↦
    basis n (Equiv.swap (massiveVacuum n (m' v)) (massiveVacuum n (m v)) s)) with hF
  have h1 : F (bareVacuum (E := E) m' b o) = bareVacuum (E := E) m b o := by
    rw [hF, bareVacuum, bareVacuum, productBasis_apply, siteMap_tprod, productBasis_apply]
    simp only [Module.Basis.constr_basis, Equiv.swap_apply_left]
  have h2 : ∀ {x : V} (q : Λ.Path x x) Ψ,
      (GaugeSystem.tensor Λ (fun _ ↦ gaugeLink D) fun v ↦ massiveMatter D (m v)).wilsonLoop q
        (F Ψ) = F ((GaugeSystem.tensor Λ (fun _ ↦ gaugeLink D)
          fun v ↦ massiveMatter D (m' v)).wilsonLoop q Ψ) := fun q Ψ ↦
    LinearMap.congr_fun (wilsonLoop_comp_siteMap Λ (fun _ : E ↦ gaugeLink D)
      (fun v ↦ massiveMatter D (m' v)) (fun v ↦ massiveMatter D (m v)) _ q) Ψ
  have h3 : GaugeSystem.loopTerm Λ (fun _ ↦ gaugeLink D) (fun v ↦ massiveMatter D (m v)) plaq β p
      (bareVacuum (E := E) m b o) = F (GaugeSystem.loopTerm Λ (fun _ ↦ gaugeLink D)
        (fun v ↦ massiveMatter D (m' v)) plaq β p (bareVacuum (E := E) m' b o)) := by
    rw [← h1, GaugeSystem.loopTerm, GaugeSystem.loopTerm, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, h2, h2, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, map_add, map_smul, map_smul]
  rw [h3, hF, basisInner_siteMap_perm]

end Hop

end YangMills

end LGT

end
