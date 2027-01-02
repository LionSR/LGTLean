/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FreeVertexSymmetry
import LGTLean.Reduction.EffectiveEmbedding
import LGTLean.Gauge.Z2Chains

/-!
# The energy of a few hopping terms does not depend on the lattice around them

Fermions with a free sublattice, as in `LGTLean/Examples/FreeVertexEnergy.lean`. Let `Λ'` be a part
of the lattice `Λ`: embeddings `iV` of the vertices and `iE` of the links that respect the ends of
the links. A configuration of `Λ'` is extended by a fixed configuration `y` of `Λ`. The operators of
a link and of a vertex respect the extension, and the Jordan–Wigner string of a vertex of `Λ'` in
`Λ` is the string in `Λ'` times the sign of the vertices of `Λ` outside `Λ'` in the state `y`
(`LGT.YangMills.MatterSites.jwString_extend`). So a hopping term of `Λ` extends the hopping term of
`Λ'` with the amplitude multiplied by the signs of its ends
(`LGT.YangMills.MatterSites.quarkTerm_extend`), and the energies of the couplings of `Λ'` in the
orders two to four are the same in both lattices
(`LGT.YangMills.MatterSites.couplingEnergy_map`).

The energy does not depend on the order of the vertices
(`LGT.YangMills.MatterSites.couplingEnergy_congr_rank`), and for at most two links it depends on the
moduli of the amplitudes only. So **the energy of one or two links is a function of the shape of the
links and the state at their ends** (`LGT.YangMills.MatterSites.couplingEnergy_map_eq`).

Without plaquettes the energy of a filling is a sum over single links and pairs of links
(`LGT.YangMills.MatterSites.fillingEnergy_eq_sum_pairs`), and disjoint links do not interact. So
**the energy of one full vertex of the free sublattice is the same in every lattice that contains
its neighbourhood** (`LGT.YangMills.MatterSites.fillingEnergy_oneFilled_sub_map`).
-/

open LGT.Z2Chains (oneBit)
open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum
open scoped lp TensorProduct InnerProductSpace

noncomputable section

namespace LGT

/-! ### Operators on finitely supported functions -/

namespace PatternGap

variable {𝔼 𝔼' σ : Type*}

/-- The extension of the finitely supported functions by the configuration `y`. -/
def extendFinsupp (φ : 𝔼' ↪ 𝔼) (y : 𝔼 → σ) : ((𝔼' → σ) →₀ ℂ) →ₗ[ℂ] ((𝔼 → σ) →₀ ℂ) :=
  Finsupp.lmapDomain ℂ ℂ (extendEmb φ y)

theorem extendFinsupp_basis (φ : 𝔼' ↪ 𝔼) (y : 𝔼 → σ) (z : 𝔼' → σ) :
    extendFinsupp φ y (configBasisL2 𝔼' σ z) = configBasisL2 𝔼 σ (extendEmb φ y z) := by
  rw [configBasisL2_apply, configBasisL2_apply]
  exact Finsupp.mapDomain_single

theorem extendL2ᵢ_toL2 (φ : 𝔼' ↪ 𝔼) (y : 𝔼 → σ) (x : (𝔼' → σ) →₀ ℂ) :
    extendL2ᵢ φ y (toL2 (configBasisL2 𝔼' σ) x) =
      toL2 (configBasisL2 𝔼 σ) (extendFinsupp φ y x) := by
  have h : (extendL2ᵢ φ y).toLinearMap ∘ₗ toL2 (configBasisL2 𝔼' σ) =
      toL2 (configBasisL2 𝔼 σ) ∘ₗ extendFinsupp φ y :=
    (configBasisL2 𝔼' σ).ext fun k ↦ by
      change extendL2ᵢ φ y (toL2 _ _) = toL2 _ (extendFinsupp φ y _)
      rw [extendFinsupp_basis, toL2_configBasisL2, toL2_configBasisL2]
      exact embedL2_ketL2 _ _
  exact LinearMap.congr_fun h x

/-- **Bounded operators that respect the extension.** -/
theorem extendL2_extendL2ᵢ (φ : 𝔼' ↪ 𝔼) (y : 𝔼 → σ) {A : Module.End ℂ ((𝔼 → σ) →₀ ℂ)}
    {A' : Module.End ℂ ((𝔼' → σ) →₀ ℂ)} {C C' : ℝ} (hA : IsL2Bounded (configBasisL2 𝔼 σ) A C)
    (hA' : IsL2Bounded (configBasisL2 𝔼' σ) A' C')
    (h : ∀ x, A (extendFinsupp φ y x) = extendFinsupp φ y (A' x)) (f : ConfigL2 𝔼' σ) :
    extendL2 (configBasisL2 𝔼 σ) A (extendL2ᵢ φ y f) =
      extendL2ᵢ φ y (extendL2 (configBasisL2 𝔼' σ) A' f) := by
  refine (denseRange_toL2 (configBasisL2 𝔼' σ)).induction_on
    (p := fun f ↦ extendL2 (configBasisL2 𝔼 σ) A (extendL2ᵢ φ y f) =
      extendL2ᵢ φ y (extendL2 (configBasisL2 𝔼' σ) A' f)) f
    (isClosed_eq ((extendL2 _ A).continuous.comp (extendL2ᵢ φ y).continuous)
      ((extendL2ᵢ φ y).continuous.comp (extendL2 _ A').continuous)) fun x ↦ ?_
  rw [extendL2ᵢ_toL2, extendL2_toL2 hA, extendL2_toL2 hA', extendL2ᵢ_toL2, h]

variable [DecidableEq 𝔼] [DecidableEq 𝔼'] {M : Type*} [AddCommGroup M] [Module ℂ M]
  (B : Module.Basis σ ℂ M)

/-- **An operator on one site respects the extension.** -/
theorem siteAction_extendFinsupp (φ : 𝔼' ↪ 𝔼) (y : 𝔼 → σ) (c : 𝔼') (A : Module.End ℂ M)
    (x : (𝔼' → σ) →₀ ℂ) :
    siteAction B (φ c) A (extendFinsupp φ y x) = extendFinsupp φ y (siteAction B c A x) := by
  have h1 : ∀ (z : 𝔼' → σ) (m : M), extendFinsupp φ y (placeSite B c z m) =
      placeSite B (φ c) (extendEmb φ y z) m := fun z m ↦ by
    have h2 : extendFinsupp φ y ∘ₗ placeSite B c z = placeSite B (φ c) (extendEmb φ y z) :=
      B.ext fun a ↦ by
        rw [LinearMap.comp_apply, placeSite_basis, placeSite_basis, extendFinsupp_basis]
        congr 1
        funext d
        by_cases hd : ∃ d', φ d' = d
        · obtain ⟨d', rfl⟩ := hd
          rw [extendEmb_apply]
          by_cases h3 : d' = c
          · rw [h3, Function.update_self, Function.update_self]
          · rw [Function.update_of_ne h3, Function.update_of_ne (φ.injective.ne h3),
              extendEmb_apply]
        · rw [extendEmb_apply_of_notMem φ y _ hd, Function.update_of_ne fun h ↦ hd ⟨c, h.symm⟩,
            extendEmb_apply_of_notMem φ y _ hd]
    exact LinearMap.congr_fun h2 m
  have h3 : siteAction B (φ c) A ∘ₗ extendFinsupp φ y = extendFinsupp φ y ∘ₗ siteAction B c A :=
    (configBasisL2 𝔼' σ).ext fun z ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, extendFinsupp_basis, siteAction_basis,
        siteAction_basis, h1, extendEmb_apply]
  exact LinearMap.congr_fun h3 x

end PatternGap

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

/-- **A part of a lattice.** -/
structure IsSublattice {V E V' E' : Type*} (Λ : Lattice V E) (Λ' : Lattice V' E') (iV : V' ↪ V)
    (iE : E' ↪ E) : Prop where
  src : ∀ e, Λ.src (iE e) = iV (Λ'.src e)
  dst : ∀ e, Λ.dst (iE e) = iV (Λ'.dst e)

section Terms

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E P V' E' P' : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  [DecidableEq V'] [DecidableEq E'] [Fintype V'] [Fintype E']
  {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {Λ' : Lattice V' E'}
  {plaq : P → Σ x : V, Λ.Path x x} {plaq' : P' → Σ x : V', Λ'.Path x x}
  {β : P → ℂ} {t : E → ℂ} {β' : P' → ℂ} {t' : E' → ℂ} {f : κ → ℕ}
  {iV : V' ↪ V} {iE : E' ↪ E} (y : E ⊕ V → κ × Finset n)

variable (iV iE) in
/-- The embedding of the sites. -/
abbrev siteEmb : E' ⊕ V' ↪ E ⊕ V := iE.sumMap iV

variable (iV) in
/-- **The sign of the vertices outside the part** that come before `v`, in the state `y`. -/
def outerSign (r : V ↪ ℕ) (v : V') : ℂ :=
  ∏ w ∈ rankBelow r (iV v) with w ∉ Set.range iV, (-1 : ℂ) ^ (y (.inr w)).2.card

theorem outerSign_mul_self (r : V ↪ ℕ) (v : V') : outerSign iV y r v * outerSign iV y r v = 1 := by
  rw [outerSign, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun w _ ↦ by rw [← mul_pow]; norm_num

theorem star_outerSign (r : V ↪ ℕ) (v : V') : star (outerSign iV y r v) = outerSign iV y r v := by
  rw [outerSign, star_prod]
  exact Finset.prod_congr rfl fun w _ ↦ by rw [star_pow, star_neg, star_one]

local notation "𝐋" => fun e A ↦ linkAlg V b (FermionFock.basis n) (e : E) A
local notation "𝐌" => fun v A ↦ matterAlg E b (FermionFock.basis n) (v : V) A

omit [Fintype V] [Fintype E] in
theorem parity_fock_basis (S : Finset n) : (FermionFock.parity : Module.End ℂ (FermionFock.Fock n))
    (FermionFock.basis n S) = (-1 : ℂ) ^ S.card • FermionFock.basis n S := by
  rw [FermionFock.parity_apply, FermionFock.involute_basis]

/-- A string on a configuration. -/
theorem jwStringOn_fock (S : Finset V) (k : E ⊕ V → κ × Finset n) :
    (siteSystem b (FermionFock.basis n) Λ fun _ : V ↦ FermionFock.matter D).jwStringOn
      (fun _ ↦ FermionFock.parity) S (configBasisL2 (E ⊕ V) (κ × Finset n) k) =
        (∏ v ∈ S, (-1 : ℂ) ^ (k (.inr v)).2.card) • configBasisL2 (E ⊕ V) (κ × Finset n) k := by
  induction S using Finset.induction_on with
  | empty => rw [jwStringOn_empty, Finset.prod_empty, one_smul]; rfl
  | insert v S hv ih =>
    have h0 : (siteSystem b (FermionFock.basis n) Λ fun _ : V ↦ FermionFock.matter D).matterEmb v
        FermionFock.parity (configBasisL2 (E ⊕ V) (κ × Finset n) k) =
          (-1 : ℂ) ^ (k (.inr v)).2.card • configBasisL2 (E ⊕ V) (κ × Finset n) k := by
      have h1 : ∀ a : κ × Finset n, (FermionFock.parity : Module.End ℂ (FermionFock.Fock n)).lTensor
          (Space D) (b.tensorProduct (FermionFock.basis n) a) =
            (-1 : ℂ) ^ a.2.card • b.tensorProduct (FermionFock.basis n) a := fun a ↦ by
        rw [Module.Basis.tensorProduct_apply, LinearMap.lTensor_tmul, parity_fock_basis,
          TensorProduct.tmul_smul]
      have h2 : (siteSystem b (FermionFock.basis n) Λ fun _ : V ↦
          FermionFock.matter D).matterEmb v FermionFock.parity =
            siteAction (b.tensorProduct (FermionFock.basis n)) (.inr v)
              ((FermionFock.parity : Module.End ℂ (FermionFock.Fock n)).lTensor (Space D)) := rfl
      rw [h2, siteAction_basis, h1, map_smul, placeSite_basis, Function.update_eq_self]
    rw [Finset.insert_eq, jwStringOn_union _ _ (Finset.disjoint_singleton_left.2 hv),
      jwStringOn_singleton, mul_apply_eq_comp, ih, map_smul, h0, smul_smul, ← Finset.insert_eq,
      Finset.prod_insert hv, mul_comm]

/-- **The string of a vertex of the part.** -/
theorem jwString_extend (r : V ↪ ℕ) (v : V') (x : (E' ⊕ V' → κ × Finset n) →₀ ℂ) :
    (siteSystem b (FermionFock.basis n) Λ fun _ : V ↦ FermionFock.matter D).jwStringOn
      (fun _ ↦ FermionFock.parity) (rankBelow r (iV v)) (extendFinsupp (siteEmb iV iE) y x) =
    outerSign iV y r v • extendFinsupp (siteEmb iV iE) y
      ((siteSystem b (FermionFock.basis n) Λ' fun _ : V' ↦ FermionFock.matter D).jwStringOn
        (fun _ ↦ FermionFock.parity) (rankBelow (iV.trans r) v) x) := by
  classical
  have h3 : (siteSystem b (FermionFock.basis n) Λ fun _ : V ↦ FermionFock.matter D).jwStringOn
      (fun _ ↦ FermionFock.parity) (rankBelow r (iV v)) ∘ₗ extendFinsupp (siteEmb iV iE) y =
    outerSign iV y r v • (extendFinsupp (siteEmb iV iE) y ∘ₗ
      (siteSystem b (FermionFock.basis n) Λ' fun _ : V' ↦ FermionFock.matter D).jwStringOn
        (fun _ ↦ FermionFock.parity) (rankBelow (iV.trans r) v)) := by
    refine (configBasisL2 (E' ⊕ V') (κ × Finset n)).ext fun z ↦ ?_
    rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, extendFinsupp_basis,
      jwStringOn_fock, jwStringOn_fock, map_smul, extendFinsupp_basis, smul_smul]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not (rankBelow r (iV v)) fun w ↦ w ∈ Set.range iV,
      mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun w hw ↦ ?_
      have h1 : ¬∃ c', siteEmb iV iE c' = (.inr w : E ⊕ V) := by
        rintro ⟨e | v', h⟩
        · cases h
        · exact (Finset.mem_filter.1 hw).2 ⟨v', Sum.inr.inj h⟩
      rw [extendEmb_apply_of_notMem _ _ _ h1]
    · have h1 : (rankBelow r (iV v)).filter (fun w ↦ w ∈ Set.range iV) =
          (rankBelow (iV.trans r) v).map iV := by
        ext w
        simp only [rankBelow, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · rintro ⟨h, w', rfl⟩
          exact ⟨w', h, rfl⟩
        · rintro ⟨w', h, rfl⟩
          exact ⟨h, w', rfl⟩
      rw [h1, Finset.prod_map]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      have h2 : extendEmb (siteEmb iV iE) y z (.inr (iV w)) = z (.inr w) :=
        extendEmb_apply (siteEmb iV iE) y z (.inr w)
      rw [h2]
  exact LinearMap.congr_fun h3 x

/-- An operator of a link of the part. -/
theorem linkAlg_extend (e : E') (A : Module.End ℂ (Space D))
    (x : (E' ⊕ V' → κ × Finset n) →₀ ℂ) :
    linkAlg V b (FermionFock.basis n) (iE e) A (extendFinsupp (siteEmb iV iE) y x) =
      extendFinsupp (siteEmb iV iE) y (linkAlg V' b (FermionFock.basis n) e A x) :=
  siteAction_extendFinsupp (b.tensorProduct (FermionFock.basis n)) (siteEmb iV iE) y (.inl e) _ x

/-- An operator of a vertex of the part. -/
theorem matterAlg_extend (v : V') (A : Module.End ℂ (FermionFock.Fock n))
    (x : (E' ⊕ V' → κ × Finset n) →₀ ℂ) :
    matterAlg E b (FermionFock.basis n) (iV v) A (extendFinsupp (siteEmb iV iE) y x) =
      extendFinsupp (siteEmb iV iE) y (matterAlg E' b (FermionFock.basis n) v A x) :=
  siteAction_extendFinsupp (b.tensorProduct (FermionFock.basis n)) (siteEmb iV iE) y (.inr v) _ x

/-- A hopping term, written out. -/
theorem fermionTerm_eq (r : V ↪ ℕ) (e : E) :
    fermionTerm b (FermionFock.basis n) Λ (fun _ ↦ FermionFock.matter D)
        (fun _ ↦ FermionFock.parity) r plaq (.inr e) =
      ∑ i, ((siteSystem b (FermionFock.basis n) Λ fun _ : V ↦ FermionFock.matter D).jwStringOn
          (fun _ ↦ FermionFock.parity) (rankBelow r (Λ.src e)) *
          matterAlg E b (FermionFock.basis n) (Λ.src e) ((FermionFock.matter D).ψdag i)) * ∑ j,
            linkAlg V b (FermionFock.basis n) e (linkU D i j) *
              ((siteSystem b (FermionFock.basis n) Λ fun _ : V ↦ FermionFock.matter D).jwStringOn
                (fun _ ↦ FermionFock.parity) (rankBelow r (Λ.dst e)) *
              matterAlg E b (FermionFock.basis n) (Λ.dst e) ((FermionFock.matter D).ψ j)) := by
  let _ := rankOrder r
  change (siteSystem b (FermionFock.basis n) Λ fun _ : V ↦ FermionFock.matter D).fermionHopping _
    (.forward e (.nil _)) = _
  rw [GaugeSystem.fermionHopping, GaugeSystem.wilsonLine_forward, GaugeSystem.wilsonLine_nil,
    mul_one]
  rfl

/-- The adjoint of a hopping term, written out. -/
theorem fermionTermAdjoint_eq (r : V ↪ ℕ) (e : E) :
    fermionTermAdjoint b (FermionFock.basis n) Λ (fun _ ↦ FermionFock.matter D)
        (fun _ ↦ FermionFock.parity) r plaq (.inr e) =
      ∑ i, ((siteSystem b (FermionFock.basis n) Λ fun _ : V ↦ FermionFock.matter D).jwStringOn
          (fun _ ↦ FermionFock.parity) (rankBelow r (Λ.dst e)) *
          matterAlg E b (FermionFock.basis n) (Λ.dst e) ((FermionFock.matter D).ψdag i)) * ∑ j,
            linkAlg V b (FermionFock.basis n) e (linkUrev D i j) *
              ((siteSystem b (FermionFock.basis n) Λ fun _ : V ↦ FermionFock.matter D).jwStringOn
                (fun _ ↦ FermionFock.parity) (rankBelow r (Λ.src e)) *
              matterAlg E b (FermionFock.basis n) (Λ.src e) ((FermionFock.matter D).ψ j)) := by
  let _ := rankOrder r
  change (siteSystem b (FermionFock.basis n) Λ fun _ : V ↦ FermionFock.matter D).fermionHopping _
    (.backward e (.nil _)) = _
  rw [GaugeSystem.fermionHopping, GaugeSystem.wilsonLine_backward, GaugeSystem.wilsonLine_nil,
    mul_one]
  rfl

/-- **A hop along a link of the part** respects the extension up to the signs of the ends. -/
theorem hop_extend (r : V ↪ ℕ) (e : E') (v w : V') (U : n → n → Module.End ℂ (Space D))
    (x : (E' ⊕ V' → κ × Finset n) →₀ ℂ) :
    (∑ i, ((siteSystem b (FermionFock.basis n) Λ fun _ : V ↦ FermionFock.matter D).jwStringOn
          (fun _ ↦ FermionFock.parity) (rankBelow r (iV v)) *
          matterAlg E b (FermionFock.basis n) (iV v) ((FermionFock.matter D).ψdag i)) * ∑ j,
            linkAlg V b (FermionFock.basis n) (iE e) (U i j) *
              ((siteSystem b (FermionFock.basis n) Λ fun _ : V ↦ FermionFock.matter D).jwStringOn
                (fun _ ↦ FermionFock.parity) (rankBelow r (iV w)) *
              matterAlg E b (FermionFock.basis n) (iV w) ((FermionFock.matter D).ψ j)))
        (extendFinsupp (siteEmb iV iE) y x) =
      (outerSign iV y r v * outerSign iV y r w) • extendFinsupp (siteEmb iV iE) y
        ((∑ i, ((siteSystem b (FermionFock.basis n) Λ' fun _ : V' ↦
            FermionFock.matter D).jwStringOn (fun _ ↦ FermionFock.parity)
              (rankBelow (iV.trans r) v) *
          matterAlg E' b (FermionFock.basis n) v ((FermionFock.matter D).ψdag i)) * ∑ j,
            linkAlg V' b (FermionFock.basis n) e (U i j) *
              ((siteSystem b (FermionFock.basis n) Λ' fun _ : V' ↦
                FermionFock.matter D).jwStringOn (fun _ ↦ FermionFock.parity)
                  (rankBelow (iV.trans r) w) *
              matterAlg E' b (FermionFock.basis n) w ((FermionFock.matter D).ψ j))) x) := by
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : ∀ j, (linkAlg V b (FermionFock.basis n) (iE e) (U i j) *
      ((siteSystem b (FermionFock.basis n) Λ fun _ : V ↦ FermionFock.matter D).jwStringOn
        (fun _ ↦ FermionFock.parity) (rankBelow r (iV w)) *
          matterAlg E b (FermionFock.basis n) (iV w) ((FermionFock.matter D).ψ j)))
            (extendFinsupp (siteEmb iV iE) y x) =
      outerSign iV y r w • extendFinsupp (siteEmb iV iE) y
        ((linkAlg V' b (FermionFock.basis n) e (U i j) *
          ((siteSystem b (FermionFock.basis n) Λ' fun _ : V' ↦ FermionFock.matter D).jwStringOn
            (fun _ ↦ FermionFock.parity) (rankBelow (iV.trans r) w) *
              matterAlg E' b (FermionFock.basis n) w ((FermionFock.matter D).ψ j))) x) := fun j ↦ by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, matterAlg_extend, jwString_extend (Λ' := Λ'),
      map_smul, linkAlg_extend]
    rfl
  rw [mul_apply_eq_comp, LinearMap.sum_apply, Finset.sum_congr rfl fun j _ ↦ h1 j,
    ← Finset.smul_sum, ← map_sum, map_smul, mul_apply_eq_comp, matterAlg_extend,
    jwString_extend (Λ' := Λ'), smul_smul, mul_comm (outerSign iV y r w)]
  congr 2
  rw [mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.sum_apply]

variable (h : IsSublattice Λ Λ' iV iE) (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
  (hUl : IsUnitaryLink b f (linkU D) (linkUrev D)) (r : V ↪ ℕ)

include h hU hUl

/-- **A hopping term of the lattice extends the hopping term of the part**, with the amplitude
multiplied by the signs of the ends. -/
theorem quarkTerm_extend (e : E')
    (ht : t' e = outerSign iV y r (Λ'.src e) * outerSign iV y r (Λ'.dst e) * t (iE e)) :
    Extends (siteEmb iV iE) y (quarkTerm b Λ plaq β t r (.inr (iE e)))
      (quarkTerm b Λ' plaq' β' t' (iV.trans r) (.inr e)) := by
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  have hF' := MatterLattice.isFermionMatter_fock_lattice (V := V') hU
  have key : ∀ φ, quarkTerm b Λ plaq β t r (.inr (iE e)) (extendL2ᵢ (siteEmb iV iE) y φ) =
      extendL2ᵢ (siteEmb iV iE) y (quarkTerm b Λ' plaq' β' t' (iV.trans r) (.inr e) φ) := by
    refine extendL2_extendL2ᵢ (siteEmb iV iE) y
      (hF.isL2Bounded_smul_add (Λ := Λ) (plaq := plaq) hUl r _ (.inr (iE e)))
      (hF'.isL2Bounded_smul_add (Λ := Λ') (plaq := plaq') hUl (iV.trans r) _ (.inr e)) fun x ↦ ?_
    simp only [Sum.elim_inr]
    rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, map_add, map_smul, map_smul, fermionTerm_eq,
      fermionTermAdjoint_eq, fermionTerm_eq, fermionTermAdjoint_eq, h.src, h.dst,
      hop_extend (Λ' := Λ') y r e (Λ'.src e) (Λ'.dst e) (fun i j ↦ linkU D i j),
      hop_extend (Λ' := Λ') y r e (Λ'.dst e) (Λ'.src e) (fun i j ↦ linkUrev D i j),
      smul_smul, smul_smul, ht, star_mul, star_mul,
      star_outerSign, star_outerSign]
    congr 2
    ring_nf
  exact ⟨key, fun φ ↦ by
    rw [(hF.isSelfAdjoint hUl r (.inr (iE e))).star_eq,
      (hF'.isSelfAdjoint hUl (iV.trans r) (.inr e)).star_eq]
    exact key φ⟩

omit [Fintype V] [Fintype E] [Fintype V'] [Fintype E'] hU hUl in
theorem hopSites_map (e : E') : hopSites Λ (iE e) = (hopSites Λ' e).map (siteEmb iV iE) := by
  rw [hopSites, hopSites, h.src, h.dst, Finset.map_insert, Finset.map_insert, Finset.map_singleton]
  rfl

/-- The family of a hopping term. -/
theorem couplingFamily_extend (e : E')
    (ht : t' e = outerSign iV y r (Λ'.src e) * outerSign iV y r (Λ'.dst e) * t (iE e)) :
    IsExtension (siteEmb iV iE) y (couplingFamily b Λ plaq β t r (.inr (iE e)))
      (couplingFamily b Λ' plaq' β' t' (iV.trans r) (.inr e)) where
  zero X hX := ite_eq_right fun h1 ↦ hX ⟨hopSites Λ' e, (hopSites_map h e).symm.trans h1⟩
  extend X := by
    have h1 : fermionSites (Λ := Λ) plaq (.inr (iE e)) = X.map (siteEmb iV iE) ↔
        fermionSites (Λ := Λ') plaq' (.inr e) = X := by
      change hopSites Λ (iE e) = _ ↔ hopSites Λ' e = X
      rw [hopSites_map h, (Finset.map_injective _).eq_iff]
    rw [couplingFamily, couplingFamily]
    simp only [h1]
    split_ifs
    · exact quarkTerm_extend y h hU hUl r e ht
    · exact Extends.zero

end Terms

/-! ### The energies -/

section Energy

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E P V' E' P' : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  [DecidableEq V'] [DecidableEq E'] [Fintype V'] [Fintype E']
  {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {Λ' : Lattice V' E'} {o : κ}
  {u : Bool → E → κ → ℝ} {u' : Bool → E' → κ → ℝ} {s : V → Bool} {s' : V' → Bool} {Ji m₀ : ℝ}
  {plaq : P → Σ x : V, Λ.Path x x} {plaq' : P' → Σ x : V', Λ'.Path x x}
  {β : P → ℂ} {t : E → ℂ} {β' : P' → ℂ} {t' : E' → ℂ} {f : κ → ℕ} {a₀ C : ℝ} {ev : κ → ℝ}
  {iV : V' ↪ V} {iE : E' ↪ E} (y : E ⊕ V → κ × Finset n)

omit [Fintype V] [Fintype E] [Fintype V'] [Fintype E'] in
/-- **The energies of the part.** -/
theorem isSubsystem_free (hs : ∀ v, s (iV v) = s' v) (hu : ∀ g e, u g (iE e) = u' g e) :
    IsSubsystem (freeEnergy (n := n) o u s m₀ Ji) freeSupport (freeEnergy (n := n) o u' s' m₀ Ji)
      freeSupport (siteEmb iV iE) y
      (Sum.map (Prod.map iE id) (Sum.map iV (siteEmb iV iE))) where
  injective := (iE.injective.prodMap Function.injective_id).sumMap
    (iV.injective.sumMap (siteEmb iV iE).injective)
  support i := by
    rcases i with ⟨e, g⟩ | v | c <;> rw [freeSupport, freeSupport, Finset.map_singleton] <;> rfl
  energy i z := by
    have h1 := extendEmb_apply (siteEmb iV iE) y z
    rcases i with ⟨e, g⟩ | v | c
    · change u g (iE e) (extendEmb (siteEmb iV iE) y z (siteEmb iV iE (.inl e))).1 =
        u' g e (z (.inl e)).1
      rw [hu, h1]
    · change (if s (iV v) then m₀ * (Fintype.card n -
          ((extendEmb (siteEmb iV iE) y z (siteEmb iV iE (.inr v))).2.card : ℝ)) else 0) =
        if s' v then m₀ * (Fintype.card n - ((z (.inr v)).2.card : ℝ)) else 0
      rw [hs, h1]
    · change (if idleValue o ∅ (siteEmb iV iE c) (extendEmb (siteEmb iV iE) y z) = 1 then 0
        else Ji) = if idleValue o ∅ c z = 1 then 0 else Ji
      have h4 : idleValue o ∅ (siteEmb iV iE c) (extendEmb (siteEmb iV iE) y z) =
          idleValue o ∅ c z := by
        have h2 := h1 c
        rcases c with e | v
        · change @ite ℂ ((extendEmb (siteEmb iV iE) y z (siteEmb iV iE (.inl e))).2 = ∅)
            (Classical.propDecidable _) 1 (-1) =
              @ite ℂ ((z (.inl e)).2 = ∅) (Classical.propDecidable _) 1 (-1)
          rw [h2]
        · change @ite ℂ ((extendEmb (siteEmb iV iE) y z (siteEmb iV iE (.inr v))).1 = o)
            (Classical.propDecidable _) 1 (-1) =
              @ite ℂ ((z (.inr v)).1 = o) (Classical.propDecidable _) 1 (-1)
          rw [h2]
      rw [h4]
  mem_range i X hi := by
    have h1 : freeSite i ∈ X.map (siteEmb iV iE) := Finset.singleton_subset_iff.1 hi
    obtain ⟨c, -, hc⟩ := Finset.mem_map.1 h1
    rcases i with ⟨e, g⟩ | v | c'
    · rcases c with e' | v'
      · exact ⟨.inl (e', g), by
          have h2 : iE e' = e := Sum.inl.inj hc
          change Sum.inl (iE e', g) = _
          rw [h2]⟩
      · cases hc
    · rcases c with e' | v'
      · cases hc
      · exact ⟨.inr (.inl v'), by
          have h2 : iV v' = v := Sum.inr.inj hc
          change Sum.inr (Sum.inl (iV v')) = _
          rw [h2]⟩
    · exact ⟨.inr (.inr c), by
        change Sum.inr (Sum.inr (siteEmb iV iE c)) = _
        rw [hc]; rfl⟩

variable [Nonempty n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant]
  {hD : Continuous D} {T : ι → lieAlgebra D} {c J : ℝ} (r : V ↪ ℕ)
  (hm : IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J)
  (hm' : IsFreeModel o u' Ji m₀ s' a₀ C ev n T Λ' J)
  (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
  (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))

omit [Nonempty n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
include hU hUl in
/-- **The energy of hopping terms of the part of a lattice.** -/
theorem couplingEnergy_map (h : IsSublattice Λ Λ' iV iE) (hs : ∀ v, s (iV v) = s' v)
    (hu : ∀ g e, u g (iE e) = u' g e) (S : Finset E')
    (ht : ∀ e, t' e = outerSign iV y r (Λ'.src e) * outerSign iV y r (Λ'.dst e) * t (iE e)) :
    couplingEnergy b Λ plaq β t hm r ((S.map iE).map Function.Embedding.inr) y =
      couplingEnergy b Λ' plaq' β' t' hm' (iV.trans r) (S.map Function.Embedding.inr)
        (y ∘ siteEmb iV iE) := by
  have h1 : IsExtension (siteEmb iV iE) y
      (∑ i ∈ (S.map iE).map Function.Embedding.inr, couplingFamily b Λ plaq β t r i)
      (∑ i ∈ S.map Function.Embedding.inr, couplingFamily b Λ' plaq' β' t' (iV.trans r) i) := by
    rw [Finset.map_map, Finset.sum_map S Function.Embedding.inr]
    exact IsExtension.sum _ S (F := fun i ↦ couplingFamily b Λ plaq β t r i) fun e _ ↦
      couplingFamily_extend y h hU hUl r e (ht e)
  exact (isSubsystem_free (n := n) (o := o) (m₀ := m₀) (Ji := Ji) y hs
    hu).expectation_effectiveTerms hm.pos hm.eq_zero_or_le hm'.eq_zero_or_le h1

/-! ### The order of the vertices -/

omit [Nonempty n] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
include hU hUl in
/-- **The energy does not depend on the order of the vertices.** -/
theorem couplingEnergy_congr_rank (r' : V ↪ ℕ) (S : Finset (P ⊕ E)) :
    couplingEnergy b Λ plaq β t hm r' S y = couplingEnergy b Λ plaq β t hm r S y := by
  classical
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  set W : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n) :=
    reorderL2 b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D)
      (fun _ ↦ FermionFock.parity) r r' with hW
  have hap : ∀ φ x, W φ x = orderValue (fockSign V n) r r' x * φ x :=
    reorderL2_apply hF.string_apply hF.mul_self hF.isAdjoint_string r r'
  have hsq : ∀ x : E ⊕ V → κ × Finset n,
      orderValue (fockSign V n) r r' x * orderValue (fockSign V n) r r' x = 1 :=
    orderValue_mul_self (string_value_mul_self hF.string_apply hF.mul_self) r r'
  have hWW : W * W = 1 := ContinuousLinearMap.ext fun φ ↦
    reorderL2_reorderL2 hF.string_apply hF.mul_self hF.isAdjoint_string r r' φ
  have hWs : star W = W := by
    refine ContinuousLinearMap.ext fun φ ↦ ext_inner_left ℂ fun χ ↦ ?_
    rw [← inner_star_left]
    have h1 := reorderL2_isometry (b := b) (Λ := Λ) (matter := fun _ : V ↦ FermionFock.matter D)
      hF.string_apply hF.mul_self hF.isAdjoint_string r r' χ (W φ)
    have h2 : W (W φ) = φ := DFunLike.congr_fun hWW φ
    change ⟪W χ, W (W φ)⟫_ℂ = _ at h1
    rw [h2] at h1
    exact h1
  have hsym : PatternGap.IsEnergySymmetry (freeEnergy (n := n) o u s m₀ Ji) freeSupport 1 1 W :=
    { mem_unitary := Unitary.mem_iff.2 ⟨by rw [hWs, hWW], by rw [hWs, hWW]⟩
      support := fun i ↦ (Finset.map_refl).symm
      energy := fun i x z hxz ↦ by
        rw [hap, ketL2_apply] at hxz
        have h1 : x = z := by
          by_contra h
          exact hxz (by rw [ite_eq_right h, mul_zero])
        rw [h1]; rfl }
  have hT : ∑ i ∈ S, couplingFamily b Λ plaq β t r' i =
      conjFamily 1 W (∑ i ∈ S, couplingFamily b Λ plaq β t r i) := by
    funext X
    have hX : X.map (Equiv.toEmbedding (Equiv.symm 1)) = X := by ext; simp
    change _ = W * (∑ i ∈ S, couplingFamily b Λ plaq β t r i)
      (X.map (Equiv.toEmbedding (Equiv.symm 1))) * star W
    rw [hX, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [couplingFamily, couplingFamily]
    split_ifs
    · have h1 : quarkTerm b Λ plaq β t r' i * W = W * quarkTerm b Λ plaq β t r i :=
        hF.fermionCoupling_reorderL2 hUl r r' i
      rw [← h1, hWs, mul_assoc, hWW, mul_one]
    · rw [mul_zero, zero_mul]
  have hket : W (ketL2 y) = orderValue (fockSign V n) r r' y • ketL2 y :=
    lp.ext (funext fun x ↦ by
      rw [hap, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply]
      by_cases hx : x = y
      · rw [hx]
      · rw [ite_eq_right hx, mul_zero, mul_zero])
  have hn : ‖orderValue (fockSign V n) r r' y‖ = 1 := by
    have h4 := congrArg norm (hsq y)
    rw [norm_mul, norm_one] at h4
    nlinarith [norm_nonneg (orderValue (fockSign V n) r r' y)]
  set F := effectiveTerms freeSupport hm.pos (hm.eq_zero_or_le (n := n))
    (∑ i ∈ S, couplingFamily b Λ plaq β t r i) with hF'
  rw [couplingEnergy, couplingEnergy, hT, hsym.effectiveTerms_conjFamily hm.pos hm.eq_zero_or_le,
    expectation_eq_inner, expectation_eq_inner, sum_conjFamily]
  change (⟪ketL2 y, W ((∑ X, F X) (star W (ketL2 y)))⟫_ℂ).re = _
  rw [hWs, hket, map_smul, map_smul]
  have h5 : ∀ χ, ⟪ketL2 y, W χ⟫_ℂ = orderValue (fockSign V n) r r' y * ⟪ketL2 y, χ⟫_ℂ := fun χ ↦ by
    rw [inner_ketL2, inner_ketL2, hap]
  rw [inner_smul_right, h5, ← mul_assoc, hsq, one_mul]

variable (hb : IsLinkBasis μ hD hU T b ev o c)
  (htr : ∀ g e x, Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (leftHom D x) ∧
    Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (rightHom D x))

section Ends

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [DecidableEq V'] [DecidableEq E']
  [Fintype V'] [Fintype E']

theorem fullEnd_map (h : IsSublattice Λ Λ' iV iE) (hs : ∀ v, s (iV v) = s' v) (e : E') :
    fullEnd Λ s (iE e) = iV (fullEnd Λ' s' e) := by
  rw [fullEnd, fullEnd, h.src, h.dst, hs]; split_ifs <;> rfl

theorem freeEnd_map (h : IsSublattice Λ Λ' iV iE) (hs : ∀ v, s (iV v) = s' v) (e : E') :
    freeEnd Λ s (iE e) = iV (freeEnd Λ' s' e) := by
  rw [freeEnd, freeEnd, h.src, h.dst, hs]; split_ifs <;> rfl

/-- A filling on a part of the lattice. -/
theorem fillingState_comp (hs : ∀ v, s (iV v) = s' v) (ν : V → Bool) :
    fillingState n E o s ν ∘ siteEmb iV iE = fillingState n E' o s' (ν ∘ iV) := by
  funext c
  rcases c with e | v
  · rfl
  · change (o, fill n (s (iV v) || ν (iV v))) = (o, fill n (s' v || ν (iV v)))
    rw [hs]

end Ends

include hb hUl htr

/-- **The energy of one or two links depends on the shape of the links and the filling at their ends
only**, not on the lattice, the order of the vertices and the phases of the amplitudes. -/
theorem couplingEnergy_map_eq (h : IsSublattice Λ Λ' iV iE) (hs : ∀ v, s (iV v) = s' v)
    (hu : ∀ g e, u g (iE e) = u' g e)
    (hΛ : ∀ e e', fullEnd Λ s e = fullEnd Λ s e' → freeEnd Λ s e = freeEnd Λ s e' → e = e')
    (r' : V' ↪ ℕ) (ht : ∀ e, ‖t' e‖ = ‖t (iE e)‖) (S : Finset E') (hS : S.card ≤ 2)
    (ν : V → Bool) :
    couplingEnergy b Λ plaq β t hm r ((S.map iE).map Function.Embedding.inr)
        (fillingState n E o s ν) =
      couplingEnergy b Λ' plaq' β' t' hm' r' (S.map Function.Embedding.inr)
        (fillingState n E' o s' (ν ∘ iV)) := by
  rw [couplingEnergy_map (plaq' := plaq') (β' := β') (fillingState n E o s ν) r hm hm' hU hUl h hs
    hu S (fun _ ↦ rfl), fillingState_comp hs,
    couplingEnergy_congr_rank _ r' hm' hU hUl (iV.trans r)]
  refine couplingEnergy_congr_norm r' hm' hU hUl hb (fun g e x ↦ ?_) (by rwa [Finset.card_map])
    (isFreeVacuum_fillingState _) (fun e e' h1 h2 ↦ iE.injective (hΛ _ _ ?_ ?_)) fun e ↦ ?_
  · rw [← hu]; exact htr g (iE e) x
  · rw [fullEnd_map h hs, fullEnd_map h hs, h1]
  · rw [freeEnd_map h hs, freeEnd_map h hs, h2]
  · have h1 : ∀ v, ‖outerSign iV (fillingState n E o s ν) r v‖ = 1 := fun v ↦ by
      have h4 := congrArg norm (outerSign_mul_self (iV := iV) (fillingState n E o s ν) r v)
      rw [norm_mul, norm_one] at h4
      nlinarith [norm_nonneg (outerSign iV (fillingState n E o s ν) r v)]
    rw [norm_mul, norm_mul, h1, h1, one_mul, one_mul, ht]

/-- **The energy of one full vertex is the same in every lattice that contains its neighbourhood.**
There are no plaquettes, `Λ'` is a part of the lattice `Λ` that contains every link that has a
common end with a link at the vertex `x`, and the gauge group has a central element that acts by a
phase `ω ≠ 1` with `ω ^ N₀ = 1`. -/
theorem fillingEnergy_oneFilled_sub_map [Fintype P] [IsEmpty P] [Fintype P'] [IsEmpty P']
    (h : IsSublattice Λ Λ' iV iE) (hs : ∀ v, s (iV v) = s' v) (hu : ∀ g e, u g (iE e) = u' g e)
    (hΛ : ∀ e e', fullEnd Λ s e = fullEnd Λ s e' → freeEnd Λ s e = freeEnd Λ s e' → e = e')
    (r' : V' ↪ ℕ) (ht : ∀ e, ‖t' e‖ = ‖t (iE e)‖)
    {z₀ : G} {ω : ℂˣ} (hz₀ : D z₀ = (ω : ℂ) • (1 : Matrix n n ℂ)) {N₀ : ℕ} (hN₀ : N₀ ≠ 0)
    (hω : ω ^ N₀ = 1) (hω1 : ω ≠ 1) {x : V'}
    (hx : ∀ e, freeEnd Λ s e = iV x → ∀ e', ¬Disjoint (hopSites Λ e) (hopSites Λ e') →
      e' ∈ Set.range iE) :
    fillingEnergy b plaq β t r hm (oneBit (iV x)) -
        fillingEnergy b plaq β t r hm (fun _ ↦ false) =
      fillingEnergy b plaq' β' t' r' hm' (oneBit x) -
        fillingEnergy b plaq' β' t' r' hm' fun _ ↦ false := by
  classical
  have hsp : HasSimplePlaquettes plaq :=
    ⟨fun p ↦ isEmptyElim p, fun p ↦ isEmptyElim p, fun p ↦ isEmptyElim p⟩
  have hsp' : HasSimplePlaquettes plaq' :=
    ⟨fun p ↦ isEmptyElim p, fun p ↦ isEmptyElim p, fun p ↦ isEmptyElim p⟩
  have htr' : ∀ g e x, Commute (diagonalEnd b fun k ↦ (u' g e k : ℂ)) (leftHom D x) ∧
      Commute (diagonalEnd b fun k ↦ (u' g e k : ℂ)) (rightHom D x) := fun g e x ↦ by
    rw [← hu]; exact htr g (iE e) x
  have hdec := fillingEnergy_eq_sum_pairs r hm hU hUl hb htr (β := β) (t := t) hsp hz₀ hN₀ hω hω1
  have hdec' := fillingEnergy_eq_sum_pairs r' hm' hU hUl hb htr' (β := β') (t := t') hsp' hz₀ hN₀
    hω hω1
  -- the change of the energy of a set of couplings
  set Δ : Finset (P ⊕ E) → ℝ := fun S ↦
    couplingEnergy b Λ plaq β t hm r S (fillingState n E o s (oneBit (iV x))) -
      couplingEnergy b Λ plaq β t hm r S (fillingState n E o s fun _ ↦ false) with hΔ
  set Δ' : Finset (P' ⊕ E') → ℝ := fun S ↦
    couplingEnergy b Λ' plaq' β' t' hm' r' S (fillingState n E' o s' (oneBit x)) -
      couplingEnergy b Λ' plaq' β' t' hm' r' S (fillingState n E' o s' fun _ ↦ false) with hΔ'
  have e1 : fillingEnergy b plaq β t r hm (oneBit (iV x)) -
      fillingEnergy b plaq β t r hm (fun _ ↦ false) = ∑ i, Δ {i} +
        ∑ v ∈ Finset.powersetCard 2 Finset.univ, (Δ v - ∑ i ∈ v, Δ {i}) := by
    rw [hdec, hdec, add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun v _ ↦ ?_)
    simp only [hΔ, Finset.sum_sub_distrib]
    ring
  have e2 : fillingEnergy b plaq' β' t' r' hm' (oneBit x) -
      fillingEnergy b plaq' β' t' r' hm' (fun _ ↦ false) = ∑ i, Δ' {i} +
        ∑ v ∈ Finset.powersetCard 2 Finset.univ, (Δ' v - ∑ i ∈ v, Δ' {i}) := by
    rw [hdec', hdec', add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun v _ ↦ ?_)
    simp only [hΔ', Finset.sum_sub_distrib]
    ring
  -- couplings that are not at the vertex
  have h0 : ∀ S : Finset (P ⊕ E), (∀ e, .inr e ∈ S → freeEnd Λ s e ≠ iV x) → Δ S = 0 :=
    fun S hS ↦ sub_eq_zero.2 (couplingEnergy_fillingState_congr r hm hU hUl hb htr S fun e he ↦
      decide_eq_false (hS e he))
  let j : E' ↪ P ⊕ E := iE.trans Function.Embedding.inr
  have hself : ∀ e, ¬Disjoint (hopSites Λ e) (hopSites Λ e) := fun e h1 ↦
    Finset.disjoint_left.1 h1 (inl_mem_hopSites.2 rfl) (inl_mem_hopSites.2 rfl)
  have hone : ∀ i ∉ Finset.univ.map j, Δ {i} = 0 := fun i hi ↦ h0 _ fun e he h1 ↦ hi (by
    obtain ⟨e', rfl⟩ := hx e h1 e (hself e)
    rw [← Finset.mem_singleton.1 he]
    exact Finset.mem_map_of_mem j (Finset.mem_univ e'))
  have htwo : ∀ v ∈ Finset.powersetCard 2 (Finset.univ : Finset (P ⊕ E)),
      v ∉ Finset.powersetCard 2 (Finset.univ.map j) → Δ v - ∑ i ∈ v, Δ {i} = 0 := fun v hv hv' ↦ by
    have hcard := (Finset.mem_powersetCard.1 hv).2
    obtain ⟨i, hi, hij⟩ : ∃ i ∈ v, i ∉ Finset.univ.map j := by
      by_contra h1
      push Not at h1
      exact hv' (Finset.mem_powersetCard.2 ⟨h1, hcard⟩)
    obtain ⟨k, hk⟩ := Finset.card_eq_one.1
      (by rw [Finset.card_erase_of_mem hi, hcard] : (v.erase i).card = 1)
    have hki : i ≠ k := fun h1 ↦ by
      have h2 : k ∈ v.erase i := by rw [hk]; exact Finset.mem_singleton_self _
      exact (Finset.mem_erase.1 h2).1 h1.symm
    have hvk : v = {i, k} := by rw [← Finset.insert_erase hi, hk]
    rcases i with p | e
    · exact isEmptyElim p
    rcases k with p | e'
    · exact isEmptyElim p
    rw [hvk, Finset.sum_pair hki, hone _ hij, zero_add]
    have he : freeEnd Λ s e ≠ iV x := fun h1 ↦ hij (by
      obtain ⟨e₁, rfl⟩ := hx e h1 e (hself e)
      exact Finset.mem_map_of_mem j (Finset.mem_univ e₁))
    by_cases he' : freeEnd Λ s e' = iV x
    · have hdis : Disjoint (fermionSites (Λ := Λ) plaq (.inr e)) (fermionSites plaq (.inr e')) := by
        by_contra h1
        obtain ⟨e₁, rfl⟩ := hx e' he' e fun h2 ↦ h1 h2.symm
        exact hij (Finset.mem_map_of_mem j (Finset.mem_univ e₁))
      have h1 := effectiveTerms_add_of_disjoint (I := freeSupport) hm.pos
        (hm.eq_zero_or_le (n := n)) hdis
        (isSupportedIn_couplingFamily (b := b) (β := β) (t := t) r (.inr e))
        (isSupportedIn_couplingFamily (b := b) (β := β) (t := t) r (.inr e'))
      have h2 : ∀ y : E ⊕ V → κ × Finset n, couplingEnergy b Λ plaq β t hm r {.inr e, .inr e'} y =
          couplingEnergy b Λ plaq β t hm r {.inr e} y +
            couplingEnergy b Λ plaq β t hm r {.inr e'} y := fun y ↦ by
        rw [couplingEnergy, couplingEnergy, couplingEnergy, Finset.sum_pair hki,
          Finset.sum_singleton, Finset.sum_singleton, h1, map_add]
      have h3 := hone _ hij
      simp only [hΔ] at h3 ⊢
      rw [h2, h2]
      linarith
    · rw [h0 _ fun e₁ h1 ↦ ?_, h0 _ fun e₁ h1 ↦ ?_, sub_zero]
      · rw [Finset.mem_singleton, Sum.inr.injEq] at h1
        rwa [h1]
      · simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq] at h1
        rcases h1 with rfl | rfl
        exacts [he, he']
  -- the couplings of the part
  have hmap : ∀ S : Finset E', S.card ≤ 2 → Δ (S.map j) = Δ' (S.map Function.Embedding.inr) :=
    fun S hS ↦ by
      have h1 : S.map j = (S.map iE).map Function.Embedding.inr := (Finset.map_map _ _ _).symm
      have h2 : oneBit (iV x) ∘ iV = oneBit x := funext fun v ↦
        decide_eq_decide.2 iV.injective.eq_iff
      have h3 := couplingEnergy_map_eq (plaq := plaq) (plaq' := plaq') (β := β) (β' := β') (t := t)
        (t' := t') r hm hm' hU hUl hb htr h hs hu hΛ r' ht S hS
      simp only [hΔ, hΔ']
      rw [h1, h3, h3, h2]
      rfl
  have huniv : (Finset.univ : Finset (P' ⊕ E')) = Finset.univ.map Function.Embedding.inr := by
    ext i
    rcases i with p | e
    · exact isEmptyElim p
    · simp
  rw [e1, e2, huniv, Finset.powersetCard_map, Finset.sum_map, Finset.sum_map,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map j)) fun i _ hi ↦ hone i hi,
    ← Finset.sum_subset (Finset.powersetCard_mono (Finset.subset_univ (Finset.univ.map j))) htwo,
    Finset.powersetCard_map, Finset.sum_map, Finset.sum_map]
  have h1 : ∀ e : E', Δ {j e} = Δ' {.inr e} := fun e ↦ by
    have h2 := hmap {e} (by simp)
    rwa [Finset.map_singleton, Finset.map_singleton] at h2
  refine congrArg₂ _ (Finset.sum_congr rfl fun e _ ↦ h1 e) (Finset.sum_congr rfl fun v hv ↦ ?_)
  change Δ (v.map j) - ∑ i ∈ v.map j, Δ {i} = Δ' (v.map Function.Embedding.inr) -
    ∑ i ∈ v.map Function.Embedding.inr, Δ' {i}
  rw [hmap v (Finset.mem_powersetCard.1 hv).2.le, Finset.sum_map, Finset.sum_map]
  exact congrArg _ (Finset.sum_congr rfl fun e _ ↦ h1 e)

end Energy

end MatterSites

end YangMills

end LGT

end
