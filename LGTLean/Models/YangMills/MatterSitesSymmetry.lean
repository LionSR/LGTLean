/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.MatterSitesGauss
import LGTLean.Reduction.SiteProductSymmetry

/-!
# The gauge transformations of a theory with matter as a local symmetry

The sites are the links and the vertices of a finite lattice, all with the states `κ × m`, as in
`LGTLean/Models/YangMills/MatterSites.lean`: `κ` for the gauge field and `m` for the matter, of
which one factor is idle at every site.

* The gauge transformation by `g` is the product over the links `e` of `L(g_{src e}) R(g_{dst e})`
  and over the vertices `v` of the charge of `g_v`
  (`LGT.YangMills.MatterSites.isSiteProduct_gauge`).
* The physical states (`LGT.YangMills.MatterSites.physicalSubspace`) are the functions that are
  gauge invariant and vanish unless all idle factors are in the idle state. Without the idle factors
  they are **the gauge-invariant states of the links and the matter**.
* The gauge transformations at the vertices and the signs of the idle factors are a family of
  products of unitary operators in the sense of `LGT.LocalCutoff.IsUnitaryProductFamily`, if they
  commute with the terms of the Hamiltonian
  (`LGT.YangMills.MatterSites.isUnitaryProductFamily`). The functions fixed by the family are the
  physical states (`LGT.YangMills.MatterSites.mem_physicalSubspace_iff`).
-/

open ManyBody MeasureTheory LGT.LocalCutoff LGT.FluxTail
open scoped Matrix TensorProduct InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] {b : Module.Basis κ ℂ (Space D)}
  {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)}

local notation "𝐒" => siteSystem b bm Λ matter

/-! ### The factors of a gauge transformation -/

variable (Λ matter) in
/-- **The factor of a gauge transformation at a site**: `L(g_{src e}) R(g_{dst e})` on a link and
the charge of `g_v` at a vertex. -/
def gaugeFactor (g : V → G) : E ⊕ V → Module.End ℂ (Space D ⊗[ℂ] Mm) :=
  Sum.elim (fun e ↦ (leftHom D (g (Λ.src e)) * rightHom D (g (Λ.dst e))).rTensor Mm)
    fun v ↦ ((matter v).charge (g v)).val.lTensor (Space D)

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem gaugeFactor_mul (g h : V → G) :
    gaugeFactor Λ matter (g * h) = gaugeFactor Λ matter g * gaugeFactor Λ matter h := by
  funext s
  rcases s with e | v
  · change (leftHom D (g _ * h _) * rightHom D (g _ * h _)).rTensor Mm =
      (_ : Module.End ℂ _).rTensor Mm * (_ : Module.End ℂ _).rTensor Mm
    rw [← LinearMap.rTensor_mul, map_mul, map_mul]
    congr 1
    rw [mul_assoc, mul_assoc, ← mul_assoc (leftHom D (h _)), ← mul_assoc (rightHom D (g _)),
      (commute_leftHom_rightHom (h (Λ.src e)) (g (Λ.dst e))).eq]
  · change ((matter v).charge (g v * h v)).val.lTensor (Space D) = _
    rw [map_mul, Units.val_mul, LinearMap.lTensor_mul]
    rfl

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem gaugeFactor_one : gaugeFactor Λ matter 1 = 1 := by
  funext s
  rcases s with e | v
  · change (leftHom D 1 * rightHom D 1).rTensor Mm = 1
    rw [map_one, map_one, one_mul]
    exact LinearMap.rTensor_id _ _
  · change ((matter v).charge 1).val.lTensor (Space D) = 1
    rw [map_one, Units.val_one]
    exact LinearMap.lTensor_id _ _

/-- **A gauge transformation is the product of its factors.** -/
theorem isSiteProduct_gauge (g : V → G) :
    IsSiteProduct (b.tensorProduct bm) ((𝐒).gauge g).val (gaugeFactor Λ matter g) := by
  have h1 : gaugeFactor Λ matter g =
      Sum.elim (fun e ↦ gaugeFactor Λ matter g (.inl e)) (fun _ ↦ 1) *
        Sum.elim (fun _ ↦ 1) (fun v ↦ gaugeFactor Λ matter g (.inr v)) := by
    funext s
    rcases s with e | v
    exacts [(mul_one _).symm, (one_mul _).symm]
  rw [GaugeSystem.coe_gauge, h1]
  refine .mul ?_ ?_
  · exact IsSiteProduct.noncommProd (B := b.tensorProduct bm) Sum.inl Sum.inl_injective
      (fun e ↦ gaugeFactor Λ matter g (.inl e)) (fun e ↦ (𝐒).linkUnitHom e ((𝐒).linkAct e g))
      (fun _ ↦ rfl) Finset.univ
      (fun _ _ _ _ h ↦ (𝐒).linkUnitHom_pairwise h _ _) _ (fun _ _ ↦ rfl) fun s hs ↦ by
        rcases s with e | v
        exacts [(hs e (Finset.mem_univ e) rfl).elim, rfl]
  · exact IsSiteProduct.noncommProd (B := b.tensorProduct bm) Sum.inr Sum.inr_injective
      (fun v ↦ gaugeFactor Λ matter g (.inr v)) (fun v ↦ (𝐒).matterUnitHom v ((𝐒).matterAct v g))
      (fun _ ↦ rfl) Finset.univ
      (fun _ _ _ _ h ↦ (𝐒).matterUnitHom_pairwise h _ _) _ (fun _ _ ↦ rfl) fun s hs ↦ by
        rcases s with e | v
        exacts [rfl, (hs v (Finset.mem_univ v) rfl).elim]

/-! ### The signs of the idle factors -/

variable (b bm) in
/-- The sign of the idle factor as an operator on the states of the site `s`. -/
def idleFactor (o : κ) (μ₀ : m) (s : E ⊕ V) : Module.End ℂ (Space D ⊗[ℂ] Mm) := by
  classical
  exact Sum.elim
    (fun _ ↦ (diagonalEnd bm fun μ ↦ if μ = μ₀ then 1 else -1).lTensor (Space D))
    (fun _ ↦ (diagonalEnd b fun k ↦ if k = o then 1 else -1).rTensor Mm) s

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem idleFactor_basis (o : κ) (μ₀ : m) (s : E ⊕ V) (x : κ × m) :
    idleFactor b bm o μ₀ s (b.tensorProduct bm x) =
      idleValue o μ₀ s (fun _ ↦ x) • b.tensorProduct bm x := by
  classical
  rcases s with e | v
  · rw [Module.Basis.tensorProduct_apply]
    change (diagonalEnd bm _).lTensor (Space D) (b x.1 ⊗ₜ[ℂ] bm x.2) = _
    rw [LinearMap.lTensor_tmul, diagonalEnd_basis, TensorProduct.tmul_smul]
    rfl
  · rw [Module.Basis.tensorProduct_apply]
    change (diagonalEnd b _).rTensor Mm (b x.1 ⊗ₜ[ℂ] bm x.2) = _
    rw [LinearMap.rTensor_tmul, diagonalEnd_basis, TensorProduct.smul_tmul']
    rfl

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem idleFactor_mul_self (o : κ) (μ₀ : m) (s : E ⊕ V) :
    idleFactor b bm o μ₀ s * idleFactor b bm o μ₀ s = 1 :=
  (b.tensorProduct bm).ext fun x ↦ by
    rw [mul_apply_eq_comp, idleFactor_basis, map_smul, idleFactor_basis, smul_smul]
    rcases idleValue_cases o μ₀ s fun _ ↦ x with h | h <;> simp [h]

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem isAdjoint_idleFactor (o : κ) (μ₀ : m) (s : E ⊕ V) :
    IsAdjoint (b.tensorProduct bm) (idleFactor b bm o μ₀ s) (idleFactor b bm o μ₀ s) := by
  classical
  refine isAdjoint_iff.2 fun x y ↦ ?_
  rw [idleFactor_basis, idleFactor_basis, map_smul, map_smul, Finsupp.smul_apply,
    Finsupp.smul_apply, Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_apply,
    Finsupp.single_apply]
  by_cases h : x = y
  · subst h
    rcases idleValue_cases o μ₀ s fun _ ↦ x with h | h <;> simp [h]
  · simp [h, Ne.symm h]

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
/-- The signs of the idle factors commute with the gauge transformations. -/
theorem commute_idleFactor_gaugeFactor (o : κ) (μ₀ : m) (s : E ⊕ V) (g : V → G) :
    Commute (idleFactor b bm o μ₀ s) (gaugeFactor Λ matter g s) := by
  rcases s with e | v
  · exact TensorProduct.ext' fun x y ↦ rfl
  · exact TensorProduct.ext' fun x y ↦ rfl

/-! ### The physical states -/

variable (b bm Λ matter) in
/-- **The physical states**: the functions that are fixed by all gauge transformations and vanish
unless all idle factors are in the idle state. -/
def physicalSubspace (o : κ) (μ₀ : m) : Submodule ℂ (ConfigL2 (E ⊕ V) (κ × m)) where
  carrier := {ψ | (∀ g, gaugeL2 b bm Λ matter g ψ = ψ) ∧ ∀ k s, idleValue o μ₀ s k ≠ 1 → ψ k = 0}
  zero_mem' := ⟨fun g ↦ map_zero _, fun _ _ _ ↦ rfl⟩
  add_mem' h h' := ⟨fun g ↦ by rw [map_add, h.1 g, h'.1 g], fun k s hk ↦ by
    rw [lp.coeFn_add, Pi.add_apply, h.2 k s hk, h'.2 k s hk, add_zero]⟩
  smul_mem' c ψ h := ⟨fun g ↦ by rw [map_smul, h.1 g], fun k s hk ↦ by
    rw [lp.coeFn_smul, Pi.smul_apply, h.2 k s hk, smul_zero]⟩

variable (b bm Λ matter) in
/-- **The family of the symmetries**: the gauge transformations at a vertex, and the sign of the
idle factor of a site, with their factors. -/
def symmetryFamily (o : κ) (μ₀ : m) : V ⊕ (E ⊕ V) →
    Set (Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ) × (E ⊕ V → Module.End ℂ (Space D ⊗[ℂ] Mm))) :=
  Sum.elim
    (fun v ↦ Set.range fun g : G ↦
      (((𝐒).gauge (Pi.mulSingle v g)).val, gaugeFactor Λ matter (Pi.mulSingle v g)))
    fun s ↦ {(idleSign b bm o μ₀ s, Pi.mulSingle s (idleFactor b bm o μ₀ s))}

theorem gauge_mem_symmetryFamily (o : κ) (μ₀ : m) (v : V) (g : G) :
    (((𝐒).gauge (Pi.mulSingle v g)).val, gaugeFactor Λ matter (Pi.mulSingle v g)) ∈
      symmetryFamily b bm Λ matter o μ₀ (.inl v) :=
  ⟨g, rfl⟩

/-- The sites of a member of the family. -/
def symmetrySites (Λ : Lattice V E) : V ⊕ (E ⊕ V) → Finset (E ⊕ V) :=
  Sum.elim (gaussSites Λ) fun s ↦ {s}

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hM : ∀ v, IsUnitaryMatter bm (matter v))

include hl hr hM

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem isAdjoint_gaugeFactor (g : V → G) (s : E ⊕ V) : IsAdjoint (b.tensorProduct bm)
    (gaugeFactor Λ matter g s) (gaugeFactor Λ matter g⁻¹ s) := by
  rcases s with e | v
  · have h1 := ((hl (g (Λ.src e))).mul (hr (g (Λ.dst e)))).rTensor bm
    rw [← (commute_leftHom_rightHom _ _).eq] at h1
    exact h1
  · exact ((hM v).charge (g v)).lTensor

/-- **The functions that are fixed by the family are the physical states.** -/
theorem mem_physicalSubspace_iff (o : κ) (μ₀ : m) {ψ : ConfigL2 (E ⊕ V) (κ × m)} :
    ψ ∈ physicalSubspace b bm Λ matter o μ₀ ↔
      ∀ w, ∀ a ∈ symmetryFamily b bm Λ matter o μ₀ w,
        extendL2 (configBasisL2 (E ⊕ V) (κ × m)) a.1 ψ = ψ := by
  constructor
  · rintro ⟨h1, h2⟩ (v | s) a ha
    · obtain ⟨g, rfl⟩ := ha
      exact h1 (Pi.mulSingle v g)
    · obtain rfl := ha
      have h3 : idleSign b bm o μ₀ s =
          diagonalEnd (configBasisL2 (E ⊕ V) (κ × m)) (idleValue o μ₀ s) :=
        (configBasisL2 (E ⊕ V) (κ × m)).ext fun k ↦ by rw [idleSign_basis, diagonalEnd_basis]
      refine lp.ext (funext fun k ↦ ?_)
      simp only [h3]
      rw [extendL2_diagonalEnd_apply (C := 1) zero_le_one fun k ↦ ?_]
      · by_cases hk : idleValue o μ₀ s k = 1
        · rw [hk, one_mul]
        · rw [h2 k s hk, mul_zero]
      · rcases idleValue_cases o μ₀ s k with h | h <;> simp [h]
  · intro h
    refine ⟨gaugeL2_eq_of_vertex hl hr hM fun v g ↦ ?_, fun k s hk ↦ ?_⟩
    · have h0 := gauge_mem_symmetryFamily (b := b) (bm := bm) (Λ := Λ) (matter := matter) o μ₀ v g
      exact h (.inl v) (((𝐒).gauge (Pi.mulSingle v g)).val,
        gaugeFactor Λ matter (Pi.mulSingle v g)) h0
    · have h0 : (idleSign b bm o μ₀ s, Pi.mulSingle s (idleFactor b bm o μ₀ s)) ∈
          symmetryFamily b bm Λ matter o μ₀ (.inr s) := Set.mem_singleton _
      have h1 := h (.inr s) _ h0
      dsimp only at h1
      exact eq_zero_of_idleSign h1 hk

omit hl hr hM in
/-- The members of the family are products of operators on the sites. -/
theorem isSiteProduct_of_mem_symmetryFamily (o : κ) (μ₀ : m) :
    ∀ w, ∀ a ∈ symmetryFamily b bm Λ matter o μ₀ w, IsSiteProduct (b.tensorProduct bm) a.1 a.2 := by
  rintro (v | s) a ha
  · obtain ⟨g, rfl⟩ := ha
    exact isSiteProduct_gauge _
  · obtain rfl := ha
    have h1 := IsSiteProduct.siteAction (B := b.tensorProduct bm) s (idleFactor b bm o μ₀ s)
    rcases s with e | v <;> exact h1

/-- **The gauge transformations and the signs of the idle factors are a family of products of
unitary operators**, if they commute with the terms and if the energies and the height are functions
of a function `ev` of the states of a link that the translations preserve. -/
theorem isUnitaryProductFamily_of_translate {P : Type*} {ev : κ → ℝ}
    (hev : ∀ g g' k l, b.repr ((leftHom D g * rightHom D g') (b l)) k ≠ 0 → ev k = ev l)
    {𝔅 : PlanarBounds} {Λ' : Finset (ℤ × ℤ)} {pos : E ⊕ V → ↥Λ'}
    {Tm : P → ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)} {f : κ × m → ℕ}
    {u : E ⊕ V → κ × m → ℝ} (hf : ∀ x y : κ × m, ev x.1 = ev y.1 → f x = f y)
    (hu : ∀ s, ∀ x y : κ × m, ev x.1 = ev y.1 → u s x = u s y) (o : κ) (μ₀ : m)
    (hg : ∀ g p, Commute (gaugeL2 b bm Λ matter g) (Tm p))
    (hi : ∀ s p, Commute (extendL2 (configBasisL2 (E ⊕ V) (κ × m)) (idleSign b bm o μ₀ s)) (Tm p))
    (hR : ∀ w, ∀ s ∈ symmetrySites Λ w, ∀ s' ∈ symmetrySites Λ w,
      (planeDomainGraph Λ').edist (pos s) (pos s') ≤ 𝔅.R)
    (hn : ∀ s, (Finset.univ.filter fun w ↦ s ∈ symmetrySites Λ w).card ≤ 𝔅.n) :
    IsUnitaryProductFamily (b.tensorProduct bm) 𝔅 pos Tm f u
      (symmetryFamily b bm Λ matter o μ₀) (symmetrySites Λ) where
  product := isSiteProduct_of_mem_symmetryFamily o μ₀
  adjoint := by
    rintro (v | s) a ha
    · obtain ⟨g, rfl⟩ := ha
      refine ⟨_, ⟨g⁻¹, rfl⟩, fun s ↦ ?_⟩
      have h1 : (Pi.mulSingle v g⁻¹ : V → G) = (Pi.mulSingle v g)⁻¹ :=
        Pi.mulSingle_inv (f := fun _ : V ↦ G) v g
      simp only [h1]
      refine ⟨isAdjoint_gaugeFactor hl hr hM _ s, ?_, ?_⟩
      · rw [← Pi.mul_apply, ← gaugeFactor_mul, inv_mul_cancel, gaugeFactor_one, Pi.one_apply]
      · rw [← Pi.mul_apply, ← gaugeFactor_mul, mul_inv_cancel, gaugeFactor_one, Pi.one_apply]
    · obtain rfl := ha
      refine ⟨_, rfl, fun t ↦ ?_⟩
      by_cases ht : t = s
      · subst ht
        simp only [Pi.mulSingle_eq_same]
        exact ⟨isAdjoint_idleFactor o μ₀ t, idleFactor_mul_self o μ₀ t, idleFactor_mul_self o μ₀ t⟩
      · simp only [Pi.mulSingle_eq_of_ne ht]
        exact ⟨.one, one_mul 1, one_mul 1⟩
  eq_of_ne_zero := by
    have key : ∀ w, ∀ a ∈ symmetryFamily b bm Λ matter o μ₀ w, ∀ s (x y : κ × m),
        (b.tensorProduct bm).repr (a.2 s (b.tensorProduct bm y)) x ≠ 0 → ev x.1 = ev y.1 := by
      classical
      have h1 (y x : κ × m) (h0 : (b.tensorProduct bm).repr (b.tensorProduct bm y) x ≠ 0) :
          ev x.1 = ev y.1 := by
        rw [Module.Basis.repr_self, Finsupp.single_apply] at h0
        rw [(ite_ne_right_iff.1 h0).1]
      rintro (v | s) a ha t x y h0
      · obtain ⟨g, rfl⟩ := ha
        rcases t with e | v'
        · set A := leftHom D ((Pi.mulSingle v g : V → G) (Λ.src e)) *
            rightHom D ((Pi.mulSingle v g : V → G) (Λ.dst e)) with hA
          have h2 : (b.tensorProduct bm).repr (A.rTensor Mm (b.tensorProduct bm y)) x ≠ 0 := h0
          rw [Module.Basis.tensorProduct_apply, LinearMap.rTensor_tmul,
            Module.Basis.tensorProduct_repr_tmul_apply] at h2
          have h3 : b.repr (A (b y.1)) x.1 ≠ 0 := by
            intro h4
            simp [h4] at h2
          exact hev _ _ _ _ h3
        · have h2 : (b.tensorProduct bm).repr (((matter v').charge
              ((Pi.mulSingle v g : V → G) v')).val.lTensor (Space D) (b.tensorProduct bm y)) x ≠ 0
              := h0
          rw [Module.Basis.tensorProduct_apply, LinearMap.lTensor_tmul,
            Module.Basis.tensorProduct_repr_tmul_apply, b.repr_self, Finsupp.single_apply] at h2
          by_contra h3
          refine h2 ?_
          rw [ite_eq_right fun h4 ↦ h3 (by rw [h4])]
          simp
      · obtain rfl := ha
        by_cases ht : t = s
        · subst ht
          simp only [Pi.mulSingle_eq_same, idleFactor_basis, map_smul, Finsupp.smul_apply] at h0
          exact h1 y x (right_ne_zero_of_smul h0)
        · simp only [Pi.mulSingle_eq_of_ne ht] at h0
          exact h1 y x h0
    exact fun w a ha s x y h0 ↦ ⟨hf _ _ (key w a ha s x y h0), hu s _ _ (key w a ha s x y h0)⟩
  eq_one := by
    rintro (v | s) a ha t ht
    · obtain ⟨g, rfl⟩ := ha
      rcases t with e | v'
      · have h1 : ¬(Λ.src e = v ∨ Λ.dst e = v) := fun h0 ↦ ht (Finset.mem_insert_of_mem
          (Finset.mem_map_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ e, h0⟩)))
        push Not at h1
        change (leftHom D ((Pi.mulSingle v g : V → G) _) *
          rightHom D ((Pi.mulSingle v g : V → G) _)).rTensor Mm = 1
        rw [Pi.mulSingle_eq_of_ne h1.1, Pi.mulSingle_eq_of_ne h1.2, map_one, map_one, one_mul]
        exact LinearMap.rTensor_id _ _
      · have h1 : v' ≠ v := fun h0 ↦ ht (h0 ▸ Finset.mem_insert_self _ _)
        change ((matter v').charge ((Pi.mulSingle v g : V → G) v')).val.lTensor (Space D) = 1
        rw [Pi.mulSingle_eq_of_ne h1, map_one, Units.val_one]
        exact LinearMap.lTensor_id _ _
    · obtain rfl := ha
      exact Pi.mulSingle_eq_of_ne (fun h0 ↦ ht (Finset.mem_singleton.2 h0)) _
  commute := by
    have h1 (s : E ⊕ V) (g : V → G) (t : E ⊕ V) :
        Commute ((Pi.mulSingle s (idleFactor b bm o μ₀ s) : E ⊕ V → _) t)
          (gaugeFactor Λ matter g t) := by
      by_cases ht : t = s
      · subst ht
        rw [Pi.mulSingle_eq_same]
        exact commute_idleFactor_gaugeFactor o μ₀ t g
      · rw [Pi.mulSingle_eq_of_ne ht]
        exact Commute.one_left _
    intro w w' hw a ha a' ha'
    refine (isSiteProduct_of_mem_symmetryFamily o μ₀ w a ha).commute
      (isSiteProduct_of_mem_symmetryFamily o μ₀ w' a' ha') fun t ↦ ?_
    rcases w with v | s <;> rcases w' with v' | s'
    · obtain ⟨g, rfl⟩ := ha
      obtain ⟨g', rfl⟩ := ha'
      have h2 := (Pi.mulSingle_commute (f := fun _ : V ↦ G) (fun h0 ↦ hw (by rw [h0]) : v ≠ v')
        g g').eq
      change _ * _ = _ * _
      simp only
      rw [← Pi.mul_apply, ← gaugeFactor_mul, h2, gaugeFactor_mul, Pi.mul_apply]
    · obtain ⟨g, rfl⟩ := ha
      obtain rfl := ha'
      exact (h1 s' _ t).symm
    · obtain rfl := ha
      obtain ⟨g, rfl⟩ := ha'
      exact h1 s _ t
    · obtain rfl := ha
      obtain rfl := ha'
      by_cases ht : t = s
      · have h2 : t ≠ s' := fun h0 ↦ hw (by rw [← ht, h0])
        simp only [Pi.mulSingle_eq_of_ne h2]
        exact Commute.one_right _
      · simp only [Pi.mulSingle_eq_of_ne ht]
        exact Commute.one_left _
  commute_term := by
    rintro (v | s) a ha p
    · obtain ⟨g, rfl⟩ := ha
      exact hg _ p
    · obtain rfl := ha
      exact hi s p
  nonempty w := by
    rcases w with v | s
    exacts [⟨_, Finset.mem_insert_self _ _⟩, Finset.singleton_nonempty s]
  edist_le := hR
  card_le := hn

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] hl hr hM in
/-- The translations preserve the electric energy. -/
theorem eq_of_translate_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D}
    (hT : IsColourBasis T) {ev : κ → ℝ} (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (g g' : G)
    (k l : κ) (h0 : b.repr ((leftHom D g * rightHom D g') (b l)) k ≠ 0) : ev k = ev l := by
  have h1 : Commute (casimir T) (leftHom D g * rightHom D g') :=
    (commute_casimir_leftHom hT _).mul_right (commute_casimir_rightHom T _)
  have h2 := repr_apply_of_eigenbasis b hev ((leftHom D g * rightHom D g') (b l)) k
  rw [← mul_apply_eq_comp, h1.eq, mul_apply_eq_comp, hev, map_smul, map_smul,
    Finsupp.smul_apply, smul_eq_mul] at h2
  exact_mod_cast (mul_right_cancel₀ h0 h2).symm

/-- **A gauge transformation commutes with the restriction to a set of configurations** that is
given by a function `ev` of the states of a link that the translations preserve. This is
`LGT.YangMills.MatterSites.cut_box_gaugeL2` without the electric energy. -/
theorem cut_gaugeL2_of_translate {Y : Type*} {ev : κ → Y}
    (hev : ∀ g g' k l, b.repr ((leftHom D g * rightHom D g') (b l)) k ≠ 0 → ev k = ev l)
    (g : V → G) {B : Set (E ⊕ V → κ × m)}
    (hB : ∀ k k' : E ⊕ V → κ × m, (∀ s, ev (k s).1 = ev (k' s).1) → (k ∈ B ↔ k' ∈ B))
    (ψ : ConfigL2 (E ⊕ V) (κ × m)) :
    cut B (gaugeL2 b bm Λ matter g ψ) = gaugeL2 b bm Λ matter g (cut B ψ) := by
  classical
  refine cut_extendL2 (isL2Bounded_gauge hl hr hM g) (fun k k' h0 ↦ (hB k' k fun s ↦ ?_).symm) ψ
  rw [isSiteProduct_gauge g, Finset.prod_ne_zero_iff] at h0
  have h3 := h0 s (Finset.mem_univ s)
  rcases s with e | v
  · change (b.tensorProduct bm).repr ((leftHom D _ * rightHom D _).rTensor Mm _) _ ≠ 0 at h3
    rw [Module.Basis.tensorProduct_apply, LinearMap.rTensor_tmul,
      Module.Basis.tensorProduct_repr_tmul_apply] at h3
    exact hev _ _ _ _ (right_ne_zero_of_smul h3)
  · change (b.tensorProduct bm).repr (((matter v).charge (g v)).val.lTensor _ _) _ ≠ 0 at h3
    rw [Module.Basis.tensorProduct_apply, LinearMap.lTensor_tmul,
      Module.Basis.tensorProduct_repr_tmul_apply, Module.Basis.repr_self,
      Finsupp.single_apply] at h3
    rw [(ite_ne_right_iff.1 (right_ne_zero_of_smul h3)).1]

/-- **The gauge transformations and the signs of the idle factors are a family of products of
unitary operators**, if they commute with the terms and if the energies and the height are functions
of the electric energy. -/
theorem isUnitaryProductFamily {ι P : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D}
    (hT : IsColourBasis T) {ev : κ → ℝ} (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
    {𝔅 : PlanarBounds} {Λ' : Finset (ℤ × ℤ)} {pos : E ⊕ V → ↥Λ'}
    {Tm : P → ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)} {f : κ × m → ℕ}
    {u : E ⊕ V → κ × m → ℝ} (hf : ∀ x y : κ × m, ev x.1 = ev y.1 → f x = f y)
    (hu : ∀ s, ∀ x y : κ × m, ev x.1 = ev y.1 → u s x = u s y) (o : κ) (μ₀ : m)
    (hg : ∀ g p, Commute (gaugeL2 b bm Λ matter g) (Tm p))
    (hi : ∀ s p, Commute (extendL2 (configBasisL2 (E ⊕ V) (κ × m)) (idleSign b bm o μ₀ s)) (Tm p))
    (hR : ∀ w, ∀ s ∈ symmetrySites Λ w, ∀ s' ∈ symmetrySites Λ w,
      (planeDomainGraph Λ').edist (pos s) (pos s') ≤ 𝔅.R)
    (hn : ∀ s, (Finset.univ.filter fun w ↦ s ∈ symmetrySites Λ w).card ≤ 𝔅.n) :
    IsUnitaryProductFamily (b.tensorProduct bm) 𝔅 pos Tm f u
      (symmetryFamily b bm Λ matter o μ₀) (symmetrySites Λ) :=
  isUnitaryProductFamily_of_translate hl hr hM (eq_of_translate_ne_zero hT hev) hf hu o μ₀ hg hi hR
    hn

end MatterSites

end YangMills

end LGT

end
