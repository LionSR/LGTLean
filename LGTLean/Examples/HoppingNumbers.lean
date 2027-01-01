/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PatternSymmetry
import LGTLean.Examples.PatternTerms
import LGTLean.Gauge.StringEnergy
import LGTLean.Net.StaggeredDensity

/-!
# The change of the numbers of fermions by the terms of the Hamiltonian

In the basis of the configurations the hopping term `t ψ†_x U ψ_y + h.c.` of a link `e` moves one
fermion from one end of `e` to the other
(`LGT.YangMills.MatterSites.card_of_quarkTerm_hop_ne_zero`), and a plaquette term does not change
the number of fermions at any vertex
(`LGT.YangMills.MatterSites.card_of_quarkTerm_plaquette_ne_zero`). A hop between two sublattices
changes the sum of the staggered densities by exactly `± 4 / N`
(`LGT.YangMills.MatterSites.abs_sum_staggeredDensity_sub_of_hop`).
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum
open scoped lp InnerProductSpace TensorProduct

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

/-- The matrix elements of an operator that shifts a diagonal operator by a constant. -/
theorem elementsIn_of_isLadder {X M : Type*} [AddCommGroup M] [Module ℂ M]
    {b : Module.Basis X ℂ M} {Q A : Module.End ℂ M} {q : X → ℂ} (hQ : ∀ x, Q (b x) = q x • b x)
    {c : ℂ} (h : IsLadder Q c A) : ElementsIn b (fun x y ↦ q x = q y + c) A := fun x y hxy ↦ by
  have h1 := congrArg (fun z ↦ b.repr z x) (LinearMap.congr_fun h (b y))
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, hQ, map_smul, map_sub,
    Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, repr_of_diagonal hQ] at h1
  refine mul_right_cancel₀ hxy ?_
  linear_combination h1

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x}

local notation "𝐁" => configBasisL2 (E ⊕ V) (κ × Finset n)

omit [Fintype V] [Fintype E] in
/-- The number of fermions at a vertex is diagonal in the configurations. -/
theorem matterAlg_totalNumber_apply (v : V) (k : E ⊕ V → κ × Finset n) :
    matterAlg E b (FermionFock.basis n) v (FermionFock.totalNumber n) (𝐁 k) =
      ((k (.inr v)).2.card : ℂ) • 𝐁 k := by
  refine (isFactorAction_siteAction (b.tensorProduct (FermionFock.basis n))
    (Sum.inr v)).apply_of_eigen (A := (FermionFock.totalNumber n).lTensor _)
    (a := fun x ↦ (x.2.card : ℂ)) (fun x ↦ ?_) k
  rw [Module.Basis.tensorProduct_apply, LinearMap.lTensor_tmul, FermionFock.totalNumber_basis,
    TensorProduct.tmul_smul]

omit [Fintype E] in
/-- A hop along a path from `x` to `y` adds a fermion at `x` and removes one at `y`. -/
theorem elementsIn_fermionHopping (r : V ↪ ℕ) {x y : V} (p : Λ.Path x y) (v : V) :
    letI := rankOrder r
    ElementsIn 𝐁 (fun k k' ↦ ((k (.inr v)).2.card : ℂ) = (k' (.inr v)).2.card +
      ((if x = v then 1 else 0) + if y = v then -1 else 0))
      ((siteSystem b (FermionFock.basis n) Λ fun _ : V ↦ FermionFock.matter D).fermionHopping
        (fun _ ↦ FermionFock.parity) p) := by
  let _ := rankOrder r
  have h := (siteSystem b (FermionFock.basis n) Λ
    fun _ : V ↦ FermionFock.matter D).isLadder_sum_matterEmb_fermionHopping
      (fun _ ↦ FermionFock.parity) (fun _ ↦ FermionFock.totalNumber n)
      (fun _ ↦ FermionFock.commute_totalNumber_parity)
      (fun _ a ↦ by
        change FermionFock.totalNumber n * FermionFock.cdag a -
          FermionFock.cdag a * FermionFock.totalNumber n = (1 : ℂ) • FermionFock.cdag a
        rw [FermionFock.totalNumber_mul_cdag, mul_add, mul_one, add_sub_cancel_left, one_smul])
      (fun _ a ↦ by
        change FermionFock.totalNumber n * FermionFock.c a -
          FermionFock.c a * FermionFock.totalNumber n = (-1 : ℂ) • FermionFock.c a
        rw [FermionFock.totalNumber_mul_c, mul_sub, mul_one, sub_sub_cancel_left, neg_one_smul])
      {v} p
  simp only [Finset.sum_singleton, Finset.mem_singleton] at h
  exact elementsIn_of_isLadder (matterAlg_totalNumber_apply v) h

omit [Fintype V] [Fintype E] in
/-- A Wilson loop does not change the number of fermions. -/
theorem elementsIn_wilsonLoop {x : V} (p : Λ.Path x x) (v : V) :
    ElementsIn 𝐁 (fun k k' ↦ ((k (.inr v)).2.card : ℂ) = (k' (.inr v)).2.card + 0)
      ((siteSystem b (FermionFock.basis n) Λ fun _ : V ↦ FermionFock.matter D).wilsonLoop p) := by
  refine elementsIn_of_isLadder (matterAlg_totalNumber_apply (b := b) v) ?_
  rw [IsLadder, zero_smul, sub_eq_zero]
  exact Commute.sum_right _ _ _ fun i _ ↦ commute_matterEmb_wilsonLine
    (siteSystem b (FermionFock.basis n) Λ fun _ : V ↦ FermionFock.matter D) v
      (FermionFock.totalNumber n) p i i

variable {f : κ → ℕ} (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
  (hUl : IsUnitaryLink b f (linkU D) (linkUrev D)) (r : V ↪ ℕ) {β : P → ℂ} {t : E → ℂ}

include hU hUl

/-- A matrix element of a term is one of the term or of its adjoint. -/
theorem repr_ne_zero_of_quarkTerm (i : P ⊕ E) {x y : E ⊕ V → κ × Finset n}
    (hxy : quarkTerm b Λ plaq β t r i (ketL2 y) x ≠ 0) :
    (𝐁).repr (fermionTerm b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D)
        (fun _ ↦ FermionFock.parity) r plaq i (𝐁 y)) x ≠ 0 ∨
      (𝐁).repr (fermionTermAdjoint b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D)
        (fun _ ↦ FermionFock.parity) r plaq i (𝐁 y)) x ≠ 0 := by
  have h1 := (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).isL2Bounded_smul_add
    (Λ := Λ) (plaq := plaq) hUl r (Sum.elim β t i) i
  rw [quarkTerm, fermionCoupling, hermitianTerm, ← repr_eq_extendL2_ketL2 h1] at hxy
  by_contra! h
  refine hxy ?_
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_add, map_smul, map_smul,
    Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, h.1, h.2, smul_zero, smul_zero,
    add_zero]

/-- **A plaquette term does not change the numbers of fermions.** -/
theorem card_of_quarkTerm_plaquette_ne_zero (p : P) {x y : E ⊕ V → κ × Finset n}
    (hxy : quarkTerm b Λ plaq β t r (.inl p) (ketL2 y) x ≠ 0) (v : V) :
    (x (.inr v)).2.card = (y (.inr v)).2.card := by
  rcases repr_ne_zero_of_quarkTerm hU hUl r _ hxy with h | h
  · have h1 := elementsIn_wilsonLoop (plaq p).2 v x y h
    simp only [add_zero] at h1
    exact_mod_cast h1
  · have h1 := elementsIn_wilsonLoop (plaq p).2.reverse v x y h
    simp only [add_zero] at h1
    exact_mod_cast h1

/-- **The hopping term of a link moves one fermion** from one end of the link to the other. -/
theorem card_of_quarkTerm_hop_ne_zero (e : E) {x y : E ⊕ V → κ × Finset n}
    (hxy : quarkTerm b Λ plaq β t r (.inr e) (ketL2 y) x ≠ 0) :
    (∀ v, ((x (.inr v)).2.card : ℝ) = (y (.inr v)).2.card +
        ((if Λ.src e = v then 1 else 0) + if Λ.dst e = v then -1 else 0)) ∨
      ∀ v, ((x (.inr v)).2.card : ℝ) = (y (.inr v)).2.card +
        ((if Λ.dst e = v then 1 else 0) + if Λ.src e = v then -1 else 0) := by
  let _ := rankOrder r
  have key : ∀ (v a b : V) (k k' : ℕ), (k : ℂ) = k' +
      ((if a = v then 1 else 0) + if b = v then -1 else 0) → (k : ℝ) = k' +
        ((if a = v then 1 else 0) + if b = v then -1 else 0) := fun v a b k k' h ↦ by
    refine Complex.ofReal_injective (Eq.trans ?_ (h.trans ?_))
    · push_cast
      rfl
    · split_ifs <;> push_cast <;> ring
  rcases repr_ne_zero_of_quarkTerm hU hUl r _ hxy with h | h
  · exact .inl fun v ↦ key _ _ _ _ _ (elementsIn_fermionHopping r (.forward e (.nil _)) v x y h)
  · exact .inr fun v ↦ key _ _ _ _ _ (elementsIn_fermionHopping r (.backward e (.nil _)) v x y h)

/-- **The hopping term of a link between the two sublattices changes the sum of the staggered
densities by exactly `± 4 / N`.** -/
theorem abs_sum_staggeredDensity_sub_of_hop {s : V → Bool} (e : E)
    (hs : s (Λ.dst e) = !s (Λ.src e)) {x y : E ⊕ V → κ × Finset n}
    (hxy : quarkTerm b Λ plaq β t r (.inr e) (ketL2 y) x ≠ 0) :
    |∑ v, staggeredDensity (Fintype.card n) s v (x (.inr v)).2.card -
      ∑ v, staggeredDensity (Fintype.card n) s v (y (.inr v)).2.card| = 4 / Fintype.card n := by
  have key : ∀ a c : V, (s c = !s a) → (∀ v, ((x (.inr v)).2.card : ℝ) = (y (.inr v)).2.card +
      ((if a = v then 1 else 0) + if c = v then -1 else 0)) →
        |∑ v, staggeredDensity (Fintype.card n) s v (x (.inr v)).2.card -
          ∑ v, staggeredDensity (Fintype.card n) s v (y (.inr v)).2.card| =
            4 / Fintype.card n := by
    intro a c hac h
    have h1 : ∑ v, staggeredDensity (Fintype.card n) s v (x (.inr v)).2.card -
        ∑ v, staggeredDensity (Fintype.card n) s v (y (.inr v)).2.card =
          (if s a then 1 else -1) * (4 / Fintype.card n) := by
      rw [← Finset.sum_sub_distrib]
      have h2 : ∀ v, staggeredDensity (Fintype.card n) s v (x (.inr v)).2.card -
          staggeredDensity (Fintype.card n) s v (y (.inr v)).2.card =
            (if a = v then (if s v then 1 else -1) * (2 / (Fintype.card n : ℝ)) else 0) +
              if c = v then -((if s v then 1 else -1) * (2 / (Fintype.card n : ℝ))) else 0 := by
        intro v
        rw [staggeredDensity_sub, h v]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl fun v _ ↦ h2 v, Finset.sum_add_distrib,
        Finset.sum_ite_eq, Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ite_true, hac]
      cases s a <;> simp <;> ring
    rw [h1, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 / Fintype.card n)]
    split_ifs <;> simp
  rcases card_of_quarkTerm_hop_ne_zero hU hUl r e hxy with h | h
  · exact key _ _ hs h
  · exact key _ _ (by rw [hs, Bool.not_not]) h

end MatterSites

end YangMills

end LGT
