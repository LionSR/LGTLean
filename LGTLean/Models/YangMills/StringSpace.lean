/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ColourConfig

/-!
# A string of flux inside a set of sites

On a finite lattice let a string of flux in the irreducible representation `A` lie on a path with
the links `s_0, …, s_{r-1}` and the vertices `p_0, …, p_r`, all different. For a set `X` of sites
let `K_X` be the space of the states that have in `X` the representation `A` on the links of the
string, no flux on the other links and invariant matter at the vertices
(`LGT.YangMills.MatterSites.IsRefOn`), and **in which the colours of two consecutive links of the
string in `X` form a singlet** (`LGT.YangMills.MatterSites.stringSpace`). The state outside `X` is
arbitrary. The condition on the colours does not follow from the Gauss law, since a link outside
`X` can carry flux to the vertex between the two links.

`Π_X` is the projection on `K_X` (`LGT.YangMills.MatterSites.stringProj`). For an even
gauge-invariant operator `T` on `X`:

* `LGT.YangMills.MatterSites.stringProj_mem`: `Π_X` is itself an even operator on `X`;
* `LGT.YangMills.MatterSites.exists_stringProj_mul_mul`: **`Π_X T Π_X = c Π_X`**;
* `LGT.YangMills.MatterSites.labels_of_sub_ne_zero`: **a vector in the range of `(1 - Π_X) T Π_X`
  has in `X` other labels than those of the reference**, and if the only flux in `X` is on the links
  of the string, then one of these links has lost its flux or gained energy.

The first two follow from Schur's lemma at the ends of the intervals of the string in `X`, which
are different vertices. The intersection of `X` with the string need not be connected.
-/

open Matrix ManyBody Module LGT.CompactGroup LGT.ProductVacuum LGT.FluxTail
open scoped TensorProduct lp InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G]
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {R : IrrepFamily G d}
  {m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)} {r : ℕ} {o : Σ J, d J × d J} {μ₀ : m} {μ : V → m}
  {A : ι} {s : Fin r → E} {p : Fin (r + 1) → V} {X : Finset (E ⊕ V)}
  {x y : E ⊕ V → (Σ J, d J × d J) × m} {δ : V → m → ℝ} {t : V → m → ℂ} {rk : V ↪ ℕ}

/-! ### The space -/

variable (b bm Λ matter o μ₀ μ A s p) in
/-- **The states with a string of flux in `X`**: they have the labels of the reference in `X`, and
the rotations restricted to `X` fix them at the vertices between two links of the string in `X`. -/
def stringSpace (X : Finset (E ⊕ V)) :
    Submodule ℂ (ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)) where
  carrier := {ψ | (∀ x, ψ x ≠ 0 → IsRefOn o μ₀ μ A s X x) ∧
    ∀ k l : Fin r, k.succ = l.castSucc → .inl (s k) ∈ X → .inl (s l) ∈ X → ∀ h,
      partialL2 b bm Λ matter X (Pi.mulSingle (p k.succ) h) ψ = ψ}
  zero_mem' := ⟨fun _ h ↦ (h rfl).elim, fun _ _ _ _ _ _ ↦ map_zero _⟩
  add_mem' := fun {ψ φ} hψ hφ ↦ ⟨fun x hx ↦ by
    by_cases h0 : ψ x = 0
    · refine hφ.1 x fun h1 ↦ hx ?_
      change ψ x + φ x = 0
      rw [h0, h1, add_zero]
    · exact hψ.1 x h0, fun k l h1 h2 h3 h ↦ by
      rw [map_add, hψ.2 k l h1 h2 h3 h, hφ.2 k l h1 h2 h3 h]⟩
  smul_mem' := fun c ψ hψ ↦ ⟨fun x hx ↦ hψ.1 x (right_ne_zero_of_mul hx),
    fun k l h1 h2 h3 h ↦ by rw [map_smul, hψ.2 k l h1 h2 h3 h]⟩

omit [TopologicalSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem isClosed_stringSpace : IsClosed (stringSpace b bm Λ matter o μ₀ μ A s p X :
    Set (ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m))) := by
  have h1 : (stringSpace b bm Λ matter o μ₀ μ A s p X :
      Set (ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m))) =
      (⋂ x, ⋂ _ : ¬IsRefOn o μ₀ μ A s X x, {ψ | ψ x = 0}) ∩
      ⋂ k : Fin r, ⋂ l : Fin r, ⋂ _ : k.succ = l.castSucc, ⋂ _ : .inl (s k) ∈ X,
        ⋂ _ : .inl (s l) ∈ X, ⋂ h,
          {ψ | partialL2 b bm Λ matter X (Pi.mulSingle (p k.succ) h) ψ = ψ} := by
    ext ψ
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    change (∀ x, ψ x ≠ 0 → IsRefOn o μ₀ μ A s X x) ∧ _ ↔ _
    refine and_congr (forall_congr' fun x ↦ ?_) Iff.rfl
    exact not_imp_comm
  rw [h1]
  refine IsClosed.inter (isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦ isClosed_eq
    (lp.evalCLM ℂ (fun _ ↦ ℂ) 2 x).continuous continuous_const) ?_
  exact isClosed_iInter fun k ↦ isClosed_iInter fun l ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun h ↦
      isClosed_eq (ContinuousLinearMap.continuous _) continuous_id

instance : CompleteSpace (stringSpace b bm Λ matter o μ₀ μ A s p X) :=
  isClosed_stringSpace.completeSpace_coe

variable (b bm Λ matter o μ₀ μ A s p) in
/-- **The projection `Π_X` on the states with a string of flux in `X`.** -/
def stringProj (X : Finset (E ⊕ V)) : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m) →L[ℂ]
    ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m) :=
  (stringSpace b bm Λ matter o μ₀ μ A s p X).starProjection

local notation "𝐊" => stringSpace b bm Λ matter o μ₀ μ A s p X
local notation "𝐏" => stringProj b bm Λ matter o μ₀ μ A s p X
local notation "𝐑" => partialL2 b bm Λ matter X

omit [TopologicalSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem star_stringProj : star 𝐏 = 𝐏 := isSelfAdjoint_starProjection _

omit [TopologicalSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem stringProj_mem_space (ψ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)) : 𝐏 ψ ∈ 𝐊 :=
  Submodule.starProjection_apply_mem _ ψ

omit [TopologicalSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem stringProj_eq_self {ψ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)} (h : ψ ∈ 𝐊) : 𝐏 ψ = ψ :=
  Submodule.starProjection_eq_self_iff.2 h

omit [TopologicalSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem stringProj_mul_self : 𝐏 * 𝐏 = 𝐏 :=
  ContinuousLinearMap.ext fun ψ ↦ stringProj_eq_self (stringProj_mem_space ψ)

omit [TopologicalSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- The matrix elements of `Π_X` connect configurations with the labels of the reference. -/
theorem isRefOn_of_stringProj_ne_zero (h : 𝐏 (ketL2 y) x ≠ 0) :
    IsRefOn o μ₀ μ A s X x ∧ IsRefOn o μ₀ μ A s X y := by
  refine ⟨(stringProj_mem_space _).1 x h, (stringProj_mem_space (b := b) (bm := bm) (Λ := Λ)
    (matter := matter) (p := p) (ketL2 x)).1 y fun h0 ↦ h ?_⟩
  rw [← star_stringProj, star_ketL2_apply, h0, star_zero]

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hM : ∀ v, IsUnitaryMatter bm (matter v))
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-! ### The symmetries of the space -/

section Symmetry

include hl hr hM

omit hl hr hM [TopologicalSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- An operator that commutes with the restricted rotations and does not leave the labels of the
reference preserves the space. -/
theorem apply_mem_stringSpace {U : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m) →L[ℂ]
      ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)}
    (hU : ∀ x y, U (ketL2 y) x ≠ 0 → IsRefOn o μ₀ μ A s X y → IsRefOn o μ₀ μ A s X x)
    (hc : ∀ v h, Commute (𝐑 (Pi.mulSingle v h)) U)
    {ψ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)} (hψ : ψ ∈ 𝐊) : U ψ ∈ 𝐊 := by
  refine ⟨fun x hx ↦ ?_, fun k l h1 h2 h3 h ↦ ?_⟩
  · obtain ⟨y, hy, hxy⟩ := exists_ne_zero_of_apply_ne_zero hx
    exact hU x y hxy (hψ.1 y hy)
  · have h4 := DFunLike.congr_fun (hc (p k.succ) h).eq ψ
    change 𝐑 _ (U ψ) = U (𝐑 _ ψ) at h4
    rw [h4, hψ.2 k l h1 h2 h3 h]

variable (hb : IsIrrepBasis R b)
  (hδ : ∀ v g ν ν', bm.repr (((matter v).charge g).val (bm ν)) ν' ≠ 0 → δ v ν' = δ v ν)
  (hμ : ∀ v ν, δ v ν = δ v (μ v) → ν = μ v)

include hb hδ hμ

/-- The parts of the gauge transformations on `X` preserve the space. -/
theorem partialL2_mem_stringSpace (g : V → G) {ψ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)}
    (hψ : ψ ∈ 𝐊) : 𝐑 g ψ ∈ 𝐊 := by
  refine ⟨fun x hx ↦ ?_, fun k l h1 h2 h3 h ↦ ?_⟩
  · obtain ⟨y, hy, hxy⟩ := exists_ne_zero_of_apply_ne_zero hx
    exact (hψ.1 y hy).of_sameSector hμ (sameSector_of_partialL2_ne_zero hl hr hM hb hδ g hxy)
  · set v := p k.succ with hv
    have h4 : (Pi.mulSingle v h : V → G) * g = g * Pi.mulSingle v ((g v)⁻¹ * h * g v) := by
      funext w
      by_cases hw : w = v
      · subst hw
        simp only [Pi.mul_apply, Pi.mulSingle_eq_same]
        group
      · simp [Pi.mulSingle_eq_of_ne hw]
    rw [← mul_apply_eq_comp, ← partialL2_mul hl hr hM, h4, partialL2_mul hl hr hM,
      mul_apply_eq_comp, hψ.2 k l h1 h2 h3]

/-- **`Π_X` commutes with the parts of the gauge transformations on `X`.** -/
theorem commute_stringProj_partialL2 (g : V → G) : Commute 𝐏 (𝐑 g) := by
  refine commute_starProjection_of_mapsTo
    (fun ψ hψ ↦ partialL2_mem_stringSpace hl hr hM hb hδ hμ g hψ) fun ψ hψ ↦ ?_
  rw [star_partialL2 hl hr hM]
  exact partialL2_mem_stringSpace hl hr hM hb hδ hμ g⁻¹ hψ

omit [TopologicalSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] hb hδ hμ in
/-- **`Π_X` is an operator on `X`.** -/
theorem stringProj_mem_configNet :
    𝐏 ∈ (configNet (E ⊕ V) ((Σ J, d J × d J) × m)).region X := by
  classical
  have hloc : ∀ v h, 𝐑 (Pi.mulSingle v h) ∈
      Subalgebra.centralizer ℂ (configOutsideOperators (E ⊕ V) ((Σ J, d J × d J) × m) X) :=
    fun v h ↦ partialL2_mem hl hr hM X _
  change _ ∈ Subalgebra.centralizer ℂ _
  rw [Subalgebra.mem_centralizer_iff]
  have hpres : ∀ U ∈ configOutsideOperators (E ⊕ V) ((Σ J, d J × d J) × m) X, ∀ ψ ∈ 𝐊,
      U ψ ∈ 𝐊 := fun U hU ψ hψ ↦ by
    refine apply_mem_stringSpace (fun x y hxy hy ↦ ?_)
      (fun v h ↦ ((Subalgebra.mem_centralizer_iff ℂ).1 (hloc v h) U hU).symm) hψ
    rcases hU with ⟨π, hπ, rfl⟩ | ⟨e, he, a, rfl⟩
    · change embedL2 (configPerm π) (ketL2 y) x ≠ 0 at hxy
      rw [embedL2_ketL2, ketL2_apply] at hxy
      have h1 : x = configPerm π y := by_contra fun h ↦ hxy (ite_eq_right h)
      refine hy.congr fun u hu ↦ ?_
      rw [h1]
      change y u = π u (y u)
      rw [hπ u hu]
      rfl
    · rw [siteProjection_apply, ketL2_apply] at hxy
      have h1 : x = y := by_contra fun h ↦ hxy (by rw [ite_eq_right h, ite_self])
      rwa [h1]
  rintro U (⟨π, hπ, rfl⟩ | ⟨e, he, a, rfl⟩)
  · -- a permutation; its adjoint is the inverse permutation
    set U := (embedL2 (configPerm (E := E ⊕ V) (κ := (Σ J, d J × d J) × m) π)).toContinuousLinearMap
      with hU
    set U' := (embedL2 (configPerm (E := E ⊕ V) (κ := (Σ J, d J × d J) × m)
      fun e ↦ (π e).symm)).toContinuousLinearMap with hU'
    have h1 : ∀ ψ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m), U (U' ψ) = ψ := by
      have h2 : U * U' = 1 := ext_ketL2 fun y ↦ by
        change embedL2 (configPerm π) (embedL2 (configPerm fun e ↦ (π e).symm) (ketL2 y)) = _
        rw [embedL2_ketL2, embedL2_ketL2]
        change _ = ketL2 y
        congr 1
        funext e
        exact (π e).apply_symm_apply _
      exact DFunLike.congr_fun h2
    have h2 : star U = U' := by
      symm
      refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun ψ χ ↦ ?_
      rw [← (embedL2 (configPerm π)).inner_map_map (U' ψ) χ]
      exact congrArg (fun φ ↦ ⟪φ, U χ⟫_ℂ) (h1 ψ)
    refine (commute_starProjection_of_mapsTo (fun ψ hψ ↦ hpres _ (.inl ⟨π, hπ, rfl⟩) ψ hψ)
      fun ψ hψ ↦ ?_).eq.symm
    rw [h2]
    exact hpres _ (.inl ⟨fun e ↦ (π e).symm, fun e he ↦ by
      change (π e).symm = 1
      rw [hπ e he]; rfl, rfl⟩) ψ hψ
  · have h2 : star (siteProjection e a : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m) →L[ℂ] _) =
        siteProjection e a := by
      refine ext_ketL2_apply fun x y ↦ ?_
      rw [star_ketL2_apply, siteProjection_apply, siteProjection_apply, ketL2_apply, ketL2_apply]
      by_cases h : x = y
      · subst h; split_ifs <;> simp
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; simp
    refine (commute_starProjection_of_mapsTo (fun ψ hψ ↦ hpres _ (.inr ⟨e, he, a, rfl⟩) ψ hψ)
      fun ψ hψ ↦ ?_).eq.symm
    rw [h2]
    exact hpres _ (.inr ⟨e, he, a, rfl⟩) ψ hψ

omit [TopologicalSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] hb hδ hμ in
/-- **`Π_X` is an even operator on `X`.** -/
theorem stringProj_mem_evenNet :
    𝐏 ∈ (evenNet (E := E) (Σ J, d J × d J) t μ₀ rk).region X := by
  let _ := rankOrder rk
  have h1 := stringProj_mem_configNet (Λ := Λ) (p := p) (A := A) (s := s) (o := o) (μ₀ := μ₀)
    (μ := μ) (X := X) hl hr hM
  refine mem_fermionRegion_of_configNet h1 fun x y hxy u ↦ ?_
  by_cases hu : u ∈ X
  · obtain ⟨h2, h3⟩ := isRefOn_of_stringProj_ne_zero hxy
    rcases u with e | v
    · rfl
    · rw [h2.site v hu, h3.site v hu]
  · rw [by_contra fun hne ↦ hxy ((mem_configNet_region_iff.1 h1).1 x y ⟨u, hu, hne⟩)]

/-- **`Π_X` is gauge invariant.** -/
theorem commute_stringProj_gaugeL2 (g : V → G) : Commute 𝐏 (gaugeL2 b bm Λ matter g) := by
  rw [← partialL2_mul_compl hl hr hM X g]
  refine (commute_stringProj_partialL2 hl hr hM hb hδ hμ g).mul_right ?_
  exact (configNet (E ⊕ V) ((Σ J, d J × d J) × m)).commute_of_disjoint disjoint_compl_right
    (stringProj_mem_configNet hl hr hM) (partialL2_mem hl hr hM Xᶜ g)

/-- **The projection of a state with singlets inside the string** is the restriction to the labels
of the reference. -/
theorem stringProj_eq_cut {φ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)}
    (hφ : ∀ k l : Fin r, k.succ = l.castSucc → .inl (s k) ∈ X → .inl (s l) ∈ X → ∀ h,
      𝐑 (Pi.mulSingle (p k.succ) h) φ = φ) :
    𝐏 φ = cut {x | IsRefOn o μ₀ μ A s X x} φ := by
  set B := {x : E ⊕ V → (Σ J, d J × d J) × m | IsRefOn o μ₀ μ A s X x} with hB
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := 𝐊) ⟨fun x hx ↦ ?_,
    fun k l h1 h2 h3 h ↦ ?_⟩ fun χ hχ ↦ ?_)
  · by_contra h0
    exact hx (cut_apply_of_notMem (B := B) h0 φ)
  · have h4 : Commute (cut B) (𝐑 (Pi.mulSingle (p k.succ) h)) :=
      commute_cut_of_apply_ne_zero fun x y hxy ↦ by
        have h5 := sameSector_of_partialL2_ne_zero hl hr hM hb hδ _ hxy
        exact ⟨fun h6 ↦ h6.of_sameSector hμ ⟨fun e ↦ (h5.link e).symm, fun e ↦ (h5.idle e).symm,
          fun v ↦ (h5.site v).symm, fun v ↦ (h5.matter v).symm⟩, fun h6 ↦ h6.of_sameSector hμ h5⟩
    have h5 := DFunLike.congr_fun h4.eq φ
    change cut B (𝐑 _ φ) = 𝐑 _ (cut B φ) at h5
    rw [← h5, hφ k l h1 h2 h3 h]
  · rw [lp.inner_eq_tsum]
    refine (tsum_congr fun x ↦ ?_).trans tsum_zero
    by_cases hx : x ∈ B
    · have h1 : (φ - cut B φ) x = 0 := by
        rw [lp.coeFn_sub, Pi.sub_apply, cut_apply_of_mem hx, sub_self]
      rw [h1, inner_zero_left]
    · have h1 : χ x = 0 := by_contra fun h0 ↦ hx (hχ.1 x h0)
      rw [h1, inner_zero_right]

end Symmetry

end MatterSites

end YangMills

end LGT

end
