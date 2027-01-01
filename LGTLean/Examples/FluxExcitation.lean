/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.SpecialUnitarySecondOrder
import LGTLean.Models.YangMills.FermionVacuumLink

/-!
# The flux that a term of the Hamiltonian creates

A hopping term or a plaquette with different links acts on a state without flux on its links. We
prove for a link basis `b k` with the energies `ev k` and the constant function `b o`:

* the term changes neither another link nor an idle factor
  (`LGT.YangMills.MatterSites.IsFermionMatter.link_eq_of_ne_zero`,
  `LGT.YangMills.MatterSites.IsFermionMatter.idleValue_eq_of_ne_zero`);
* every link of the term has afterwards the energy `C` of the representation of the link variables
  (`LGT.YangMills.MatterSites.IsFermionMatter.energy_eq_of_ne_zero`);
* for `SU(N)`, `N ≥ 3`, or any link with the same first two moments of the link variable, the square
  of the plaquette term is the number `2 |β|²` between the states without flux
  (`LGT.YangMills.MatterSites.IsFermionMatter.plaquette_sq`).
-/

open ManyBody MeasureTheory LGT.LocalCutoff
open scoped TensorProduct lp

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions GaugeSystem

/-! ### One link -/

section Link

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : Measure G}
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {T : ι → lieAlgebra D} {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}

/-- The projection onto the constant functions is the projection onto the vector `b o`. -/
theorem IsLinkBasis.vacuumEnd_eq_constProj [IsFiniteMeasure μ]
    (hb : IsLinkBasis μ hD hU T b ev o c) [IsProbabilityMeasure μ] :
    MatterSites.vacuumEnd b o = constProj μ hD := by
  classical
  obtain ⟨r, hr⟩ := hb.vacuum
  have hr0 : r ≠ 0 := fun h ↦ b.ne_zero o (by rw [hr, h, map_zero])
  refine b.ext fun k ↦ ?_
  rw [MatterSites.vacuumEnd, diagonalEnd_basis]
  by_cases hk : k = o
  · rw [ite_eq_left hk, one_smul, hk, hr, constProj_apply, integral_algebraMap]
  · rw [ite_eq_right hk, zero_smul, constProj_apply]
    have h1 := hb.haarInner_eq (b o) (b k)
    rw [basisInner_basis, ite_eq_right (Ne.symm hk), RepFunctions.haarInner_eq] at h1
    have h2 : ∀ g, star ((b o).val g) * (b k).val g = star r * (b k).val g := fun g ↦ by
      rw [hr]; rfl
    simp_rw [h2] at h1
    rw [integral_const_mul] at h1
    have h3 := (mul_eq_zero.1 h1).resolve_left (star_ne_zero.2 hr0)
    rw [integral_apply, h3, map_zero]

/-- **A link variable applied to the state without flux has the energy of the representation.** -/
theorem IsLinkBasis.diagonalEnd_mul_stepMatrix [IsFiniteMeasure μ]
    (hb : IsLinkBasis μ hD hU T b ev o c) [IsProbabilityMeasure μ] {C : ℝ}
    (hC : ∑ e, (T e).val * (T e).val = (C : ℂ) • (1 : Matrix n n ℂ)) (s : Bool) (i j : n) :
    diagonalEnd b (fun k ↦ (ev k : ℂ) - C) * stepMatrix D s i j *
      MatterSites.vacuumEnd b o = 0 := by
  have h1 : diagonalEnd b (fun k ↦ (ev k : ℂ) - C) = casimir T - (C : ℂ) • 1 := b.ext fun k ↦ by
    rw [diagonalEnd_basis, LinearMap.sub_apply, hb.casimir_eq, LinearMap.smul_apply,
      one_apply_eq_self, sub_smul]
  rw [h1, hb.vacuumEnd_eq_constProj, sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul,
    sub_eq_zero]
  cases s
  · exact casimir_mul_linkU_mul_constProj μ hD hC i j
  · exact casimir_mul_linkUrev_mul_constProj μ hD hC i j

end Link

namespace MatterSites

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
  {V E P : Type*} [DecidableEq V] [DecidableEq E]
  {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)}

local notation "𝐒" => siteSystem b bm Λ matter

local notation "𝐁" => configBasisL2 (E ⊕ V) (κ × m)

/-! ### Diagonal operators of a link -/

variable (V b bm) in
theorem linkAlg_diagonalEnd (e : E) (α : κ → ℂ) :
    linkAlg V b bm e (diagonalEnd b α) = diagonalEnd 𝐁 fun x ↦ α (x (.inl e)).1 := by
  refine (𝐁).ext fun y ↦ ?_
  rw [diagonalEnd_basis]
  refine (isFactorAction_siteAction (b.tensorProduct bm) (Sum.inl e)).apply_of_eigen
    (a := fun x ↦ α x.1) (fun x ↦ ?_) y
  rw [Module.Basis.tensorProduct_apply]
  change (diagonalEnd b α) (b x.1) ⊗ₜ[ℂ] bm x.2 = _
  rw [diagonalEnd_basis, TensorProduct.smul_tmul']

omit [DecidableEq V] [DecidableEq E] in
/-- A product with diagonal operators on both sides. -/
theorem repr_diagonalEnd_mul (α α' : (E ⊕ V → κ × m) → ℂ)
    (X : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)) (x y : E ⊕ V → κ × m) :
    (𝐁).repr ((diagonalEnd 𝐁 α * X * diagonalEnd 𝐁 α') (𝐁 y)) x =
      α x * α' y * (𝐁).repr (X (𝐁 y)) x := by
  rw [mul_apply_eq_comp, mul_apply_eq_comp, diagonalEnd_basis, repr_diagonalEnd, map_smul, map_smul,
    Finsupp.smul_apply, smul_eq_mul]
  ring

/-! ### Products with an operator of one link -/

/-- A factor `Y (A_e) Y'` between operators of the link `e`. -/
private theorem sandwich {e : E} {A A' Q : Module.End ℂ (Space D)} (hA : A' * A * Q = 0)
    {X Y : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)} (hX : Commute (linkAlg V b bm e A') X)
    (hY : Commute (linkAlg V b bm e Q) Y) :
    linkAlg V b bm e A' * (X * (linkAlg V b bm e A * Y)) * linkAlg V b bm e Q = 0 := by
  calc _ = X * (linkAlg V b bm e A' * linkAlg V b bm e A * linkAlg V b bm e Q) * Y := by
        rw [← mul_assoc _ X, hX.eq, mul_assoc, mul_assoc, mul_assoc, ← hY.eq]
        simp only [mul_assoc]
    _ = 0 := by rw [← map_mul, ← map_mul, hA, map_zero, mul_zero, zero_mul]

/-- **A Wilson line excites each of its links**, if it uses it once. -/
theorem sandwich_wilsonLine {e : E} {A' Q : Module.End ℂ (Space D)}
    (hA : ∀ s i j, A' * stepMatrix D s i j * Q = 0) :
    ∀ {x y : V} (p : Λ.Path x y), p.linkList.Nodup → e ∈ p.linkList → ∀ i j,
      linkAlg V b bm e A' * (𝐒).wilsonLine p i j * linkAlg V b bm e Q = 0
  | _, _, .nil _, _, he, _, _ => by simp [Lattice.Path.linkList] at he
  | _, _, .forward e' p, hp, he, i, j => by
    rw [Lattice.Path.linkList_forward, List.nodup_cons] at hp
    rw [Lattice.Path.linkList_forward, List.mem_cons] at he
    rw [wilsonLine_forward, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hee : e = e'
    · subst hee
      have h1 := sandwich (V := V) (b := b) (bm := bm) (hA false i k) (Commute.one_right _)
        (commute_linkAlg_wilsonLine (matter := matter) Q p hp.1 k j)
      rwa [one_mul] at h1
    · have h1 := sandwich_wilsonLine hA p hp.2 (he.resolve_left hee) k j
      have h2 : Commute (linkAlg V b bm e A') ((𝐒).U e' i k) := commute_linkAlg b bm hee _ _
      rw [← mul_assoc, h2.eq, mul_assoc, mul_assoc, ← mul_assoc (linkAlg V b bm e A'), h1, mul_zero]
  | _, _, .backward e' p, hp, he, i, j => by
    rw [Lattice.Path.linkList_backward, List.nodup_cons] at hp
    rw [Lattice.Path.linkList_backward, List.mem_cons] at he
    rw [wilsonLine_backward, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hee : e = e'
    · subst hee
      have h1 := sandwich (V := V) (b := b) (bm := bm) (hA true i k) (Commute.one_right _)
        (commute_linkAlg_wilsonLine (matter := matter) Q p hp.1 k j)
      rwa [one_mul] at h1
    · have h1 := sandwich_wilsonLine hA p hp.2 (he.resolve_left hee) k j
      have h2 : Commute (linkAlg V b bm e A') ((𝐒).Urev e' i k) := commute_linkAlg b bm hee _ _
      rw [← mul_assoc, h2.eq, mul_assoc, mul_assoc, ← mul_assoc (linkAlg V b bm e A'), h1, mul_zero]

section Hop

variable [LinearOrder V] [Fintype V] {τ : V → Module.End ℂ Mm}

omit [LinearOrder V] [Fintype V] in
private theorem commute_linkAlg_jw (e : E) (A : Module.End ℂ (Space D)) (I : Finset V) (v : V)
    (B : Module.End ℂ Mm) :
    Commute (linkAlg V b bm e A) ((𝐒).jwStringOn τ I * matterAlg E b bm v B) :=
  (Finset.noncommProd_commute _ _ _ _ fun v _ ↦ commute_linkAlg_matterAlg b bm e v _ _).mul_right
    (commute_linkAlg_matterAlg b bm e v _ B)

/-- A hop along a path commutes with the operators of the links that it does not use. -/
theorem commute_linkAlg_fermionHopping {e : E} (A : Module.End ℂ (Space D)) {x y : V}
    (p : Λ.Path x y) (he : e ∉ p.linkList) :
    Commute (linkAlg V b bm e A) ((𝐒).fermionHopping τ p) := by
  simp only [fermionHopping, dotProduct, Matrix.mulVec]
  exact Commute.sum_right _ _ _ fun i _ ↦ (commute_linkAlg_jw e A _ x _).mul_right
    (Commute.sum_right _ _ _ fun j _ ↦ (commute_linkAlg_wilsonLine A p he i j).mul_right
      (commute_linkAlg_jw e A _ y _))

/-- **A hop along a path excites each of its links.** -/
theorem sandwich_fermionHopping {e : E} {A' Q : Module.End ℂ (Space D)}
    (hA : ∀ s i j, A' * stepMatrix D s i j * Q = 0) {x y : V} (p : Λ.Path x y)
    (hp : p.linkList.Nodup) (he : e ∈ p.linkList) :
    linkAlg V b bm e A' * (𝐒).fermionHopping τ p * linkAlg V b bm e Q = 0 := by
  simp only [fermionHopping, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have h1 := sandwich_wilsonLine (V := V) (b := b) (bm := bm) (matter := matter) hA p hp he i j
  have h2 : Commute (linkAlg V b bm e A') ((𝐒).jwCreation τ x i) := commute_linkAlg_jw e A' _ x _
  have h3 : Commute (linkAlg V b bm e Q) ((𝐒).jwAnnihilation τ y j) :=
    commute_linkAlg_jw e Q _ y _
  calc _ = (linkAlg V b bm e A' * (𝐒).jwCreation τ x i) * ((𝐒).wilsonLine p i j *
        ((𝐒).jwAnnihilation τ y j * linkAlg V b bm e Q)) := by simp only [mul_assoc]
    _ = (𝐒).jwCreation τ x i * (linkAlg V b bm e A' * (𝐒).wilsonLine p i j *
        linkAlg V b bm e Q) * (𝐒).jwAnnihilation τ y j := by
        rw [h2.eq, ← h3.eq]; simp only [mul_assoc]
    _ = 0 := by rw [h1, mul_zero, zero_mul]

end Hop

/-! ### The square of a Wilson loop -/

section Square

variable {Q : Module.End ℂ (Space D)}

variable (V b bm) in
/-- The product of the projections `Q` of the links of a path. -/
def pathProj (Q : Module.End ℂ (Space D)) {x y : V} (p : Λ.Path x y) :
    Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ) :=
  (p.linkList.map fun e ↦ linkAlg V b bm e Q).prod

private theorem commute_pathProj {e : E} (A : Module.End ℂ (Space D)) {x y : V} (p : Λ.Path x y)
    (he : e ∉ p.linkList) : Commute (linkAlg V b bm e A) (pathProj V b bm Q p) := by
  refine Commute.list_prod_right _ _ fun X hX ↦ ?_
  obtain ⟨e', he', rfl⟩ := List.mem_map.1 hX
  exact commute_linkAlg b bm (fun h ↦ he (by rwa [h])) _ _

/-- The factors of one link are taken together. -/
private theorem regroup {R : Type*} [Ring R] {q q' A A' B B' : R} (h1 : Commute A' B)
    (h2 : Commute A' B') (h3 : Commute q q') (h4 : Commute q B) (h5 : Commute q B')
    (h6 : Commute A q') (h7 : Commute A' q') :
    q * q' * (A * B * (B' * A')) * (q * q') = q * (A * A') * q * (q' * (B * B') * q') ∧
      q * q' * (A * B * (A' * B')) * (q * q') = q * (A * A') * q * (q' * (B * B') * q') := by
  have h8 : A * B * (B' * A') = A * A' * (B * B') := by
    rw [← h2.eq, mul_assoc A B, ← mul_assoc B, ← h1.eq]
    simp only [mul_assoc]
  have h9 : A * B * (A' * B') = A * A' * (B * B') := by
    rw [mul_assoc A B, ← mul_assoc B, ← h1.eq]
    simp only [mul_assoc]
  have h10 : q * q' * (A * A' * (B * B')) * (q * q') = q * (A * A') * q * (q' * (B * B') * q') := by
    have h11 : Commute q' (A * A') := (h6.mul_left h7).symm
    have h12 : Commute q (q' * (B * B')) := h3.mul_right (h4.mul_right h5)
    calc _ = q * (q' * (A * A')) * (B * B') * q * q' := by simp only [mul_assoc]
      _ = q * (A * A') * ((q' * (B * B')) * q) * q' := by rw [h11.eq]; simp only [mul_assoc]
      _ = _ := by rw [← h12.eq]; simp only [mul_assoc]
  exact ⟨by rw [h8, h10], by rw [h9, h10]⟩

/-- A path without links has trivial Wilson lines. -/
private theorem wilsonLine_eq_one : ∀ {x y : V} (p : Λ.Path x y), p.linkList = [] →
    (∀ i j, (𝐒).wilsonLine p i j = (1 : Matrix n n _) i j) ∧
      ∀ i j, (𝐒).wilsonLine p.reverse i j = (1 : Matrix n n _) i j
  | _, _, .nil _, _ => ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  | _, _, .forward e p, h => by simp [Lattice.Path.linkList_forward] at h
  | _, _, .backward e p, h => by simp [Lattice.Path.linkList_backward] at h

variable (hQ : (gaugeLink D).IsFluxFree Q)

include hQ

/-- **The second moments of a Wilson line with different links** between the states without
flux. -/
theorem pathProj_wilsonLine_mul : ∀ {x y : V} (p : Λ.Path x y), p.linkList.Nodup →
    p.linkList ≠ [] → ∀ i j k l,
      pathProj V b bm Q p * ((𝐒).wilsonLine p i j * (𝐒).wilsonLine p.reverse k l) *
          pathProj V b bm Q p =
        (if i = l ∧ j = k then (Fintype.card n : ℂ)⁻¹ • pathProj V b bm Q p else 0) ∧
      pathProj V b bm Q p * ((𝐒).wilsonLine p i j * (𝐒).wilsonLine p k l) *
          pathProj V b bm Q p = 0 := by
  -- one more link
  have key : ∀ (e : E) (s : Bool) {x y : V} (p : Λ.Path x y), e ∉ p.linkList →
      (p.linkList = [] → (∀ i j, (𝐒).wilsonLine p i j = (1 : Matrix n n _) i j) ∧
        ∀ i j, (𝐒).wilsonLine p.reverse i j = (1 : Matrix n n _) i j) →
      (p.linkList ≠ [] → ∀ i j k l,
        pathProj V b bm Q p * ((𝐒).wilsonLine p i j * (𝐒).wilsonLine p.reverse k l) *
            pathProj V b bm Q p =
          (if i = l ∧ j = k then (Fintype.card n : ℂ)⁻¹ • pathProj V b bm Q p else 0)) →
      ∀ i j k l,
        linkAlg V b bm e Q * pathProj V b bm Q p *
          ((∑ a, linkAlg V b bm e (stepMatrix D s i a) * (𝐒).wilsonLine p a j) *
            ∑ a, (𝐒).wilsonLine p.reverse k a * linkAlg V b bm e (stepMatrix D (!s) a l)) *
          (linkAlg V b bm e Q * pathProj V b bm Q p) =
          (if i = l ∧ j = k then (Fintype.card n : ℂ)⁻¹ •
            (linkAlg V b bm e Q * pathProj V b bm Q p) else 0) ∧
        linkAlg V b bm e Q * pathProj V b bm Q p *
          ((∑ a, linkAlg V b bm e (stepMatrix D s i a) * (𝐒).wilsonLine p a j) *
            ∑ a, linkAlg V b bm e (stepMatrix D s k a) * (𝐒).wilsonLine p a l) *
          (linkAlg V b bm e Q * pathProj V b bm Q p) = 0 := by
    intro e s x y p he hnil hcons i j k l
    have he' : e ∉ p.reverse.linkList := by
      rwa [Lattice.Path.linkList_reverse, List.mem_reverse]
    have hc : ∀ A i j, Commute (linkAlg V b bm e A) ((𝐒).wilsonLine p i j) := fun A i j ↦
      commute_linkAlg_wilsonLine A p he i j
    have hc' : ∀ A i j, Commute (linkAlg V b bm e A) ((𝐒).wilsonLine p.reverse i j) :=
      fun A i j ↦ commute_linkAlg_wilsonLine A p.reverse he' i j
    have hq : ∀ A, Commute (linkAlg V b bm e A) (pathProj V b bm Q p) := fun A ↦
      commute_pathProj A p he
    have hst : ∀ i a a' l, Q * (stepMatrix D s i a * stepMatrix D (!s) a' l) * Q =
        if i = l ∧ a = a' then (Fintype.card n : ℂ)⁻¹ • Q else 0 := fun i a a' l ↦ by
      cases s
      exacts [hQ.U_Urev i a a' l, hQ.Urev_U i a a' l]
    have hss : ∀ i a a' l, Q * (stepMatrix D s i a * stepMatrix D s a' l) * Q = 0 :=
      fun i a a' l ↦ by
        cases s
        exacts [hQ.U_U i a a' l, hQ.Urev_Urev i a a' l]
    constructor
    · rw [Finset.sum_mul_sum]
      simp only [Finset.mul_sum, Finset.sum_mul]
      have h1 : ∀ a a', linkAlg V b bm e Q * pathProj V b bm Q p *
          (linkAlg V b bm e (stepMatrix D s i a) * (𝐒).wilsonLine p a j *
            ((𝐒).wilsonLine p.reverse k a' * linkAlg V b bm e (stepMatrix D (!s) a' l))) *
          (linkAlg V b bm e Q * pathProj V b bm Q p) =
          if i = l ∧ a = a' then (Fintype.card n : ℂ)⁻¹ • (linkAlg V b bm e Q *
            (pathProj V b bm Q p * ((𝐒).wilsonLine p a j * (𝐒).wilsonLine p.reverse k a') *
              pathProj V b bm Q p)) else 0 := fun a a' ↦ by
        rw [(regroup (hc _ _ _) (hc' _ _ _) (hq _) (hc _ _ _) (hc' _ _ _) (hq _) (hq _)).1,
          ← map_mul, ← map_mul, ← map_mul, hst]
        split_ifs
        · rw [map_smul, smul_mul_assoc]
        · rw [map_zero, zero_mul]
      simp only [h1]
      by_cases hil : i = l
      swap
      · simp [hil]
      simp only [hil, true_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      by_cases h0 : p.linkList = []
      · obtain ⟨h2, h3⟩ := hnil h0
        have h4 : pathProj V b bm Q p = 1 := by rw [pathProj, h0]; rfl
        simp only [h2, h3, h4, one_mul, mul_one, Matrix.one_apply]
        rw [Finset.sum_eq_single j]
        · by_cases hjk : j = k
          · simp [hjk]
          · simp [hjk, Ne.symm hjk]
        · exact fun a _ ha ↦ by simp [ha]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      · have h2 : ∀ a, pathProj V b bm Q p * ((𝐒).wilsonLine p a j *
            (𝐒).wilsonLine p.reverse k a) * pathProj V b bm Q p =
              if j = k then (Fintype.card n : ℂ)⁻¹ • pathProj V b bm Q p else 0 := fun a ↦ by
          rw [hcons h0]; simp
        simp only [h2]
        split_ifs
        · have h3 : Nonempty n := ⟨i⟩
          have h4 : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
          rw [Finset.sum_const, Finset.card_univ, mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℂ,
            smul_smul, mul_inv_cancel₀ h4, one_smul]
        · simp
    · rw [Finset.sum_mul_sum]
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun a' _ ↦ ?_
      rw [(regroup (hc _ _ _) (hc _ _ _) (hq _) (hc _ _ _) (hc _ _ _) (hq _) (hq _)).2,
        ← map_mul, ← map_mul, ← map_mul, hss, map_zero, zero_mul]
  intro x y p
  induction p with
  | nil v => exact fun _ h ↦ absurd rfl h
  | forward e p ih =>
    intro hp _ i j k l
    rw [Lattice.Path.linkList_forward, List.nodup_cons] at hp
    have h1 := key e false p hp.1 (wilsonLine_eq_one p)
      (fun h i j k l ↦ (ih hp.2 h i j k l).1) i j k l
    have h2 : pathProj V b bm Q (.forward e p : Λ.Path _ _) =
        linkAlg V b bm e Q * pathProj V b bm Q p := by
      rw [pathProj, Lattice.Path.linkList_forward, List.map_cons, List.prod_cons]; rfl
    rw [wilsonLine_reverse_forward, wilsonLine_forward, h2]
    exact h1
  | backward e p ih =>
    intro hp _ i j k l
    rw [Lattice.Path.linkList_backward, List.nodup_cons] at hp
    have h1 := key e true p hp.1 (wilsonLine_eq_one p)
      (fun h i j k l ↦ (ih hp.2 h i j k l).1) i j k l
    have h2 : pathProj V b bm Q (.backward e p : Λ.Path _ _) =
        linkAlg V b bm e Q * pathProj V b bm Q p := by
      rw [pathProj, Lattice.Path.linkList_backward, List.map_cons, List.prod_cons]; rfl
    rw [wilsonLine_reverse_backward, wilsonLine_backward, h2]
    exact h1

/-- The same for the Wilson loops: `P W W† P = P` and `P W² P = 0`. -/
theorem pathProj_wilsonLoop_mul {x : V} (p : Λ.Path x x) (hp : p.linkList.Nodup)
    (h0 : p.linkList ≠ []) [Nonempty n] :
    pathProj V b bm Q p * ((𝐒).wilsonLoop p * (𝐒).wilsonLoop p.reverse) * pathProj V b bm Q p =
        pathProj V b bm Q p ∧
      pathProj V b bm Q p * ((𝐒).wilsonLoop p * (𝐒).wilsonLoop p) * pathProj V b bm Q p = 0 := by
  have h1 := pathProj_wilsonLine_mul (V := V) (b := b) (bm := bm) (matter := matter) hQ p hp h0
  simp only [wilsonLoop, Matrix.trace, Matrix.diag_apply, Finset.mul_sum, Finset.sum_mul]
  constructor
  · simp only [fun i k ↦ (h1 i i k k).1, and_self, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have h4 : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      mul_inv_cancel₀ h4, one_smul]
  · exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ (h1 k k i i).2

end Square

/-! ### The matrix elements of the terms -/

namespace IsFermionMatter

variable [Fintype V] [Fintype E] {τ : V → Module.End ℂ Mm} {q : V → m → ℂ}
  {plaq : P → Σ x : V, Λ.Path x x} {f : κ → ℕ} {β : P → ℂ} {t : E → ℂ}
  (h : IsFermionMatter bm matter τ q) (hUl : IsUnitaryLink b f (linkU D) (linkUrev D)) (r : V ↪ ℕ)

include h hUl

/-- The matrix elements of a term between products with diagonal operators of one link. -/
private theorem apply_eq_zero_of_sandwich {e : E} {α α' : κ → ℂ} (i : P ⊕ E)
    (h1 : linkAlg V b bm e (diagonalEnd b α) * fermionTerm b bm Λ matter τ r plaq i *
      linkAlg V b bm e (diagonalEnd b α') = 0)
    (h2 : linkAlg V b bm e (diagonalEnd b α) * fermionTermAdjoint b bm Λ matter τ r plaq i *
      linkAlg V b bm e (diagonalEnd b α') = 0)
    {x y : E ⊕ V → κ × m} (hx : α (x (.inl e)).1 ≠ 0) (hy : α' (y (.inl e)).1 ≠ 0) :
    fermionCoupling b bm Λ matter τ r plaq β t i (ketL2 y) x = 0 := by
  have key : ∀ X : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ), linkAlg V b bm e (diagonalEnd b α) * X *
      linkAlg V b bm e (diagonalEnd b α') = 0 → (𝐁).repr (X (𝐁 y)) x = 0 := fun X hX ↦ by
    rw [linkAlg_diagonalEnd, linkAlg_diagonalEnd] at hX
    have h3 := repr_diagonalEnd_mul (fun x : E ⊕ V → κ × m ↦ α (x (.inl e)).1)
      (fun x ↦ α' (x (.inl e)).1) X x y
    rw [hX, LinearMap.zero_apply, map_zero, Finsupp.zero_apply, eq_comm] at h3
    exact (mul_eq_zero.1 h3).resolve_left (mul_ne_zero hx hy)
  rw [fermionCoupling, hermitianTerm, extendL2_ketL2_apply (h.isL2Bounded_smul_add hUl r _ i),
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_add, map_smul, map_smul,
    Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, key _ h1, key _ h2, smul_zero,
    smul_zero, add_zero]

/-- **A term does not change the state of a link that it does not use.** -/
theorem link_eq_of_ne_zero {i : P ⊕ E} {e : E} (he : .inl e ∉ fermionSites plaq i)
    {x y : E ⊕ V → κ × m} (hxy : fermionCoupling b bm Λ matter τ r plaq β t i (ketL2 y) x ≠ 0) :
    (x (.inl e)).1 = (y (.inl e)).1 := by
  classical
  let _ := rankOrder r
  by_contra hne
  let α : κ → ℂ := fun k ↦ if k = (y (.inl e)).1 then 0 else 1
  let α' : κ → ℂ := fun k ↦ if k = (y (.inl e)).1 then 1 else 0
  have h0 : diagonalEnd b α * diagonalEnd b α' = 0 := b.ext fun k ↦ by
    rw [mul_apply_eq_comp, diagonalEnd_basis, map_smul, diagonalEnd_basis, smul_smul]
    by_cases hk : k = (y (.inl e)).1 <;> simp [α, α', hk]
  have hc : ∀ X : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ),
      (∀ A, Commute (linkAlg V b bm e A) X) → linkAlg V b bm e (diagonalEnd b α) * X *
        linkAlg V b bm e (diagonalEnd b α') = 0 := fun X hX ↦ by
    rw [(hX _).eq, mul_assoc, ← map_mul, h0, map_zero, mul_zero]
  refine hxy (h.apply_eq_zero_of_sandwich hUl r i (α := α) (α' := α') (hc _ fun A ↦ ?_)
    (hc _ fun A ↦ ?_) (by simp [α, hne]) (by simp [α'])) <;> rcases i with p | e'
  · have h1 : e ∉ (plaq p).2.linkList := fun h1 ↦ he (Finset.mem_map_of_mem _ (by
      rw [Lattice.Path.links_eq_toFinset_linkList]
      exact List.mem_toFinset.2 h1))
    exact Commute.sum_right _ _ _ fun j _ ↦ commute_linkAlg_wilsonLine A _ h1 j j
  · refine commute_linkAlg_fermionHopping A _ ?_
    rintro h1
    refine he ?_
    simp only [Lattice.Path.linkList_forward, Lattice.Path.linkList_nil, List.mem_singleton] at h1
    subst h1
    simp [fermionSites, hopSites]
  · have h1 : e ∉ (plaq p).2.reverse.linkList := fun h1 ↦ he (Finset.mem_map_of_mem _ (by
      rw [Lattice.Path.linkList_reverse, List.mem_reverse] at h1
      rw [Lattice.Path.links_eq_toFinset_linkList]
      exact List.mem_toFinset.2 h1))
    exact Commute.sum_right _ _ _ fun j _ ↦ commute_linkAlg_wilsonLine A _ h1 j j
  · refine commute_linkAlg_fermionHopping A _ ?_
    rintro h1
    refine he ?_
    simp only [Lattice.Path.linkList_backward, Lattice.Path.linkList_nil, List.mem_singleton] at h1
    subst h1
    simp [fermionSites, hopSites]

/-- **A term does not change the idle factors.** -/
theorem idleValue_eq_of_ne_zero (o : κ) (μ₀ : m) (s : E ⊕ V) {i : P ⊕ E} {x y : E ⊕ V → κ × m}
    (hxy : fermionCoupling b bm Λ matter τ r plaq β t i (ketL2 y) x ≠ 0) :
    idleValue o μ₀ s x = idleValue o μ₀ s y := by
  classical
  have h1 := congrArg (fun A ↦ A (ketL2 y) x)
    (h.commute_idleSign (Λ := Λ) (plaq := plaq) (β := β) (t := t) hUl r o μ₀ s i).eq
  have h2 : extendL2 𝐁 (idleSign b bm o μ₀ s) (ketL2 y) = idleValue o μ₀ s y • ketL2 y := by
    refine lp.ext (funext fun z ↦ ?_)
    rw [extendL2_idleSign_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply]
    by_cases hz : z = y
    · rw [hz]
    · simp [hz]
  change extendL2 𝐁 (idleSign b bm o μ₀ s) (fermionCoupling b bm Λ matter τ r plaq β t i
    (ketL2 y)) x = fermionCoupling b bm Λ matter τ r plaq β t i
      (extendL2 𝐁 (idleSign b bm o μ₀ s) (ketL2 y)) x at h1
  rw [extendL2_idleSign_apply, h2, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h1
  exact mul_right_cancel₀ hxy h1

section Energy

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {T : ι → lieAlgebra D} {ev : κ → ℝ} {o : κ} {c C : ℝ} (hb : IsLinkBasis μ hD hU T b ev o c)
  (hp : ∀ p, (plaq p).2.linkList.Nodup)

include hb hp

/-- **Every link of a term that had no flux has afterwards the energy of the representation of the
link variables.** -/
theorem energy_eq_of_ne_zero (hC : ∑ e, (T e).val * (T e).val = (C : ℂ) • (1 : Matrix n n ℂ))
    {i : P ⊕ E} {e : E} (he : .inl e ∈ fermionSites plaq i) {x y : E ⊕ V → κ × m}
    (hy : (y (.inl e)).1 = o)
    (hxy : fermionCoupling b bm Λ matter τ r plaq β t i (ketL2 y) x ≠ 0) :
    ev (x (.inl e)).1 = C := by
  classical
  let _ := rankOrder r
  by_contra hne
  have hA := hb.diagonalEnd_mul_stepMatrix hC
  have hloop : ∀ {v : V} (w : Λ.Path v v), w.linkList.Nodup → e ∈ w.linkList →
      linkAlg V b bm e (diagonalEnd b fun k ↦ (ev k : ℂ) - C) * (𝐒).wilsonLoop w *
        linkAlg V b bm e (vacuumEnd b o) = 0 := fun w hw he ↦ by
    rw [wilsonLoop, Matrix.trace, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_eq_zero fun j _ ↦ sandwich_wilsonLine hA w hw he j j
  refine hxy (h.apply_eq_zero_of_sandwich hUl r i (α := fun k ↦ (ev k : ℂ) - C)
    (α' := fun k ↦ if k = o then 1 else 0) ?_ ?_
    (sub_ne_zero.2 fun h1 ↦ hne (by exact_mod_cast h1)) (by simp [hy])) <;> rcases i with p | e'
  · have h1 : e ∈ (plaq p).2.linkList := by
      simpa [fermionSites, Lattice.Path.links_eq_toFinset_linkList] using he
    exact hloop _ (hp p) h1
  · obtain rfl : e = e' := by simpa [fermionSites, hopSites] using he
    exact sandwich_fermionHopping hA _ (by simp [Lattice.Path.linkList_forward])
      (by simp [Lattice.Path.linkList_forward])
  · have h1 : e ∈ (plaq p).2.reverse.linkList := by
      rw [Lattice.Path.linkList_reverse, List.mem_reverse]
      simpa [fermionSites, Lattice.Path.links_eq_toFinset_linkList] using he
    refine hloop _ ?_ h1
    rw [Lattice.Path.linkList_reverse]
    exact List.nodup_reverse.2 (hp p)
  · obtain rfl : e = e' := by simpa [fermionSites, hopSites] using he
    exact sandwich_fermionHopping hA _ (by simp [Lattice.Path.linkList_backward])
      (by simp [Lattice.Path.linkList_backward])

/-- **The square of a plaquette term between the states without flux is `2 |β|²`.** -/
theorem plaquette_sq [Nonempty n] (hQ : (gaugeLink D).IsFluxFree (constProj μ hD)) (p : P)
    (h0 : (plaq p).2.linkList ≠ []) {x y : E ⊕ V → κ × m}
    (hx : ∀ e ∈ (plaq p).2.linkList, (x (.inl e)).1 = o)
    (hy : ∀ e ∈ (plaq p).2.linkList, (y (.inl e)).1 = o) :
    fermionCoupling b bm Λ matter τ r plaq β t (.inl p)
        (fermionCoupling b bm Λ matter τ r plaq β t (.inl p) (ketL2 y)) x =
      ((2 * ‖β p‖ ^ 2 : ℝ) : ℂ) * ketL2 y x := by
  classical
  rw [← hb.vacuumEnd_eq_constProj] at hQ
  set W := (𝐒).wilsonLoop (plaq p).2 with hW
  set W' := (𝐒).wilsonLoop (plaq p).2.reverse with hW'
  -- the projections of the links are the identity on these states
  have hd : ∀ {x y : V} (p : Λ.Path x y), pathProj V b bm (vacuumEnd b o) p =
      diagonalEnd 𝐁 fun z ↦ (p.linkList.map fun e ↦ if (z (.inl e)).1 = o then (1 : ℂ) else 0).prod
      := fun p ↦ by
    rw [pathProj]
    induction p.linkList with
    | nil => exact ((𝐁).ext fun z ↦ by rw [diagonalEnd_basis]; simp)
    | cons e l ih =>
      rw [List.map_cons, List.prod_cons, ih, vacuumEnd, linkAlg_diagonalEnd]
      refine (𝐁).ext fun z ↦ ?_
      rw [mul_apply_eq_comp, diagonalEnd_basis, map_smul, diagonalEnd_basis, diagonalEnd_basis,
        smul_smul, List.map_cons, List.prod_cons, mul_comm]
  have hone : ∀ {z : E ⊕ V → κ × m} {l : List E}, (∀ e ∈ l, (z (.inl e)).1 = o) →
      (l.map fun e ↦ if (z (.inl e)).1 = o then (1 : ℂ) else 0).prod = 1 := fun {z l} hz ↦ by
    refine List.prod_eq_one fun a ha ↦ ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
    rw [ite_eq_left (hz e he)]
  have key : ∀ {v : V} (p : Λ.Path v v) (X : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)),
      (∀ e ∈ p.linkList, (x (.inl e)).1 = o) → (∀ e ∈ p.linkList, (y (.inl e)).1 = o) →
      (𝐁).repr ((pathProj V b bm (vacuumEnd b o) p * X * pathProj V b bm (vacuumEnd b o) p)
        (𝐁 y)) x = (𝐁).repr (X (𝐁 y)) x := fun p X hx hy ↦ by
    rw [hd, repr_diagonalEnd_mul, hone hx, hone hy, one_mul, one_mul]
  have hproj : ∀ {v : V} (p : Λ.Path v v), (∀ e ∈ p.linkList, (y (.inl e)).1 = o) →
      (𝐁).repr (pathProj V b bm (vacuumEnd b o) p (𝐁 y)) x = ketL2 y x := fun p hy ↦ by
    rw [hd, diagonalEnd_basis, hone hy, one_smul, (𝐁).repr_self, ketL2_apply,
      Finsupp.single_apply]
    by_cases hxy : x = y
    · simp [hxy]
    · simp [hxy, Ne.symm hxy]
  have hx' : ∀ e ∈ (plaq p).2.reverse.linkList, (x (.inl e)).1 = o := fun e he ↦ hx e (by
    rwa [Lattice.Path.linkList_reverse, List.mem_reverse] at he)
  have hy' : ∀ e ∈ (plaq p).2.reverse.linkList, (y (.inl e)).1 = o := fun e he ↦ hy e (by
    rwa [Lattice.Path.linkList_reverse, List.mem_reverse] at he)
  obtain ⟨h1, h2⟩ := pathProj_wilsonLoop_mul (V := V) (b := b) (bm := bm) (matter := matter) hQ
    (plaq p).2 (hp p) h0
  obtain ⟨h3, h4⟩ := pathProj_wilsonLoop_mul (V := V) (b := b) (bm := bm) (matter := matter) hQ
    (plaq p).2.reverse
    (by rw [Lattice.Path.linkList_reverse]; exact List.nodup_reverse.2 (hp p))
    (by rw [Lattice.Path.linkList_reverse]; exact fun h ↦ h0 (List.reverse_eq_nil_iff.1 h))
  rw [Lattice.Path.reverse_reverse] at h3
  have e1 : (𝐁).repr ((W * W') (𝐁 y)) x = ketL2 y x := by
    rw [← key _ _ hx hy, h1, hproj _ hy]
  have e2 : (𝐁).repr ((W * W) (𝐁 y)) x = 0 := by
    rw [← key _ _ hx hy, h2, LinearMap.zero_apply, map_zero, Finsupp.zero_apply]
  have e3 : (𝐁).repr ((W' * W) (𝐁 y)) x = ketL2 y x := by
    rw [← key _ _ hx' hy', h3, hproj _ hy']
  have e4 : (𝐁).repr ((W' * W') (𝐁 y)) x = 0 := by
    rw [← key _ _ hx' hy', h4, LinearMap.zero_apply, map_zero, Finsupp.zero_apply]
  have hbd := h.isL2Bounded_smul_add (Λ := Λ) (plaq := plaq) hUl r (β p) (.inl p)
  have hsq : fermionCoupling b bm Λ matter τ r plaq β t (.inl p) *
      fermionCoupling b bm Λ matter τ r plaq β t (.inl p) =
        extendL2 𝐁 ((β p • W + star (β p) • W') * (β p • W + star (β p) • W')) :=
    (extendL2_mul (by positivity) hbd hbd).symm
  change (fermionCoupling b bm Λ matter τ r plaq β t (.inl p) *
      fermionCoupling b bm Λ matter τ r plaq β t (.inl p)) (ketL2 y) x = _
  rw [hsq]
  refine (extendL2_ketL2_apply (hbd.mul (by positivity) hbd) _ _).trans ?_
  have hexp : (β p • W + star (β p) • W') * (β p • W + star (β p) • W') =
      (β p * β p) • (W * W) + (β p * star (β p)) • (W * W') +
        ((star (β p) * β p) • (W' * W) + (star (β p) * star (β p)) • (W' * W')) := by
    simp only [mul_add, add_mul, smul_mul_smul_comm]
    abel
  refine (congrArg (fun X ↦ (𝐁).repr (X (𝐁 y)) x) hexp).trans ?_
  simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, Finsupp.add_apply,
    Finsupp.smul_apply, e1, e2, e3, e4, smul_eq_mul, mul_zero, zero_add, add_zero]
  rw [← add_mul, mul_comm (star (β p)), ← two_mul, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  push_cast
  ring

end Energy

end IsFermionMatter

end MatterSites

end YangMills

end LGT

end
