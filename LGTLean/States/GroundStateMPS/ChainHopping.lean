/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Schwinger.Defs
import LGTLean.Reduction.EnergyDensityProduct
import LGTLean.Reduction.GappedVacuum
import LGTLean.Reduction.HoppingMatter
import LGTLean.States.GroundStateMPS.UnconstrainedChain

/-!
# Hopping fermions on the open chain as terms on the links

On the open chain with the vertices `0, …, L` in their natural order, the Jordan–Wigner strings of a
hopping term `t_l ψ†_l U_l ψ_{l+1} + h.c.` cancel up to a sign that depends on the occupation of the
vertex `l`. In a product basis of the vertices and links the term therefore acts on the labels
`(n_l, x_l, n_{l+1})` only. This file states this for an arbitrary gauge theory with fermions that
is uniform in the sense of `LGT.GaugeSystem.IsUniformTheory`, after restriction of the labels of the
links to a finite set `B` (`LGT.GroundStateMPS.exists_boxMatrix_interactionOp_eq_linkTerm`). This is
the form of the Hamiltonian that `LGT.GroundStateMPS.exists_isOpenMPS_of_linkTerm_of_gap` takes.

That the fermions of a gauge theory in one dimension are eliminated by the Jordan–Wigner
transformation is standard. The statement is the library's own.

## Main definitions

* `LGT.GroundStateMPS.linkBox` — the configurations with the labels of the links in a finite set.

## Main results

* `LGT.IsGappedGroundStateIn.isGappedGroundState` — the ground state of a Hamiltonian on the states
  of finite support as the ground state of a diagonal operator plus a bounded one.
* `LGT.GroundStateMPS.boxMatrix_extend_apply` — the matrix of a bounded operator on a box.
* `LGT.GroundStateMPS.exists_boxMatrix_interactionOp_eq_linkTerm` — **a hopping term on the chain
  acts on a link and its ends**.
-/

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator lp InnerProductSpace

noncomputable section

namespace LGT

open FluxTail

/-- **A gapped ground state of `H = d + T`**, `d` diagonal and `T` bounded and symmetric, over all
configurations, in terms of the extension of `T` to `ℓ²`. -/
theorem IsGappedGroundStateIn.isGappedGroundState {X M : Type*} [AddCommGroup M] [Module ℂ M]
    {b : Module.Basis X ℂ M} {d : X → ℝ} {T : Module.End ℂ M} {κ : ℝ} {ψ : ℓ²(X, ℂ)}
    (h : IsGappedGroundStateIn b (diagOp b d + T) Set.univ κ ψ) {c : ℝ} (hc : 0 ≤ c)
    (hT : IsBoundedBy b T c) (hadj : IsAdjoint b T T) :
    IsGappedGroundState d (extend b T) ψ (groundEnergyOn b (diagOp b d + T) Set.univ) κ where
  norm_eq_one := h.norm_eq_one
  eigen x := by
    rw [← h.eigen x, actL2_eq_of_isAdjoint hc hT hadj fun x ↦ by
      rw [LinearMap.add_apply, diagOp_basis]]
  gap y hy h0 := by
    obtain ⟨y', -, rfl⟩ := (mem_trialStates_iff (b := b)).1
      (show y ∈ trialStates Set.univ from ⟨hy, Set.subset_univ _⟩)
    have h1 := h.gap y' (fun _ _ ↦ Set.mem_univ _) h0
    rw [← energy_toL2 hT d y', ← norm_sq_toL2] at h1
    exact h1

namespace GroundStateMPS

open GaugeSystem Schwinger

/-! ### The matrix of an operator on a box -/

section Box

variable {X I M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis X ℂ M} [Fintype I]
  [DecidableEq I] {e : I ↪ X}

theorem boxIncl_single (i : I) :
    boxIncl e (EuclideanSpace.single i 1) = toL2 b (b (e i)) := by
  classical
  refine lp.ext <| funext fun x ↦ ?_
  rw [toL2_apply, b.repr_self]
  by_cases hx : x ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hx
    rw [boxIncl_apply_self, Finsupp.single_apply]
    simp only [PiLp.single_apply]
    exact if_congr ⟨fun h ↦ by rw [h], fun h ↦ (e.injective h).symm⟩ rfl rfl
  · rw [boxIncl_apply_of_notMem e _ hx, Finsupp.single_eq_of_ne]
    rintro rfl
    exact hx ⟨i, rfl⟩

/-- The matrix elements of a diagonal operator plus a bounded operator on a box. -/
theorem boxMatrix_extend_apply {T : Module.End ℂ M} {c : ℝ} (hT : IsBoundedBy b T c) (d : X → ℝ)
    (i j : I) : boxMatrix e d (extend b T) i j =
      diagonal (fun i ↦ (d (e i) : ℂ)) i j + b.repr (T (b (e j))) (e i) := by
  rw [boxMatrix, Matrix.add_apply, of_apply, boxIncl_single (b := b), extend_toL2 hT, toL2_apply]

end Box

/-! ### The hopping terms -/

variable {L : ℕ} {Y Z B : Type*}

/-- The configurations of an open chain with labels of the links in `B`, a subset of the set `Z` of
all labels. -/
def linkBox (L : ℕ) (Y : Type*) (ι : B ↪ Z) :
    ((Fin (L + 1) → Y) × (Fin L → B)) ↪ ((Fin (L + 1) → Y) × (Fin L → Z)) :=
  ⟨fun i ↦ (i.1, fun l ↦ ι (i.2 l)), fun i j h ↦ by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (funext fun l ↦ ι.injective (congrFun h.2 l))⟩

theorem linkBox_apply (ι : B ↪ Z) (i : (Fin (L + 1) → Y) × (Fin L → B)) :
    linkBox L Y ι i = (i.1, fun l ↦ ι (i.2 l)) :=
  rfl

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {AL AM M : Type*} [Ring AL] [Algebra ℂ AL] [Ring AM] [Algebra ℂ AM] [AddCommGroup M] [Module ℂ M]
  {S : GaugeSystem (chain L) D (fun _ ↦ AL) (fun _ ↦ AM) (Module.End ℂ M)}
  {b : Module.Basis ((Fin (L + 1) → Y) × (Fin L → Z)) ℂ M} {ℓ : GaugeLink D AL} {μ : Matter D AM}
  {ρ : AL → Z → Z →₀ ℂ} {η : AM → Y → Y →₀ ℂ} {τ : AM} {ε : Y → ℂ} {z₀ : Z} [DecidableEq Z]
  {P : Type*} {plaq : P → Σ x, (chain L).Path x x} {β : P → ℂ} {t : Fin L → ℂ}

/-- **A hopping term on the open chain acts on the labels of a link and of its two ends.** Let the
theory be uniform, let the parity element of a vertex be `(-1)^{occ}`, and let the link variable
change the parity of the label `par` of a link. On the configurations with labels of the links in a
finite set `B`, the matrix of `t_l ψ†_l U_l ψ_{l+1} + h.c.` is a Hermitian matrix `K` on the labels
`(n_l, x_l, n_{l+1})`, and `‖K‖` is at most any bound `J` of the operator. -/
theorem exists_boxMatrix_interactionOp_eq_linkTerm (h : S.IsUniformTheory b ℓ μ ρ η τ ε z₀)
    [Fintype Y] [DecidableEq Y] [Fintype B] [DecidableEq B] {occ : Y → ℤ}
    (hocc : ∀ y, ε y = (-1) ^ occ y) {par : Z → ℤ}
    (hpar : ∀ i j z z', ρ (ℓ.U i j) z z' ≠ 0 → Odd (par z' - par z)) (ι : B ↪ Z)
    (i₀ : (Fin (L + 1) → Y) × (Fin L → B)) (l : Fin L) {J : ℝ} (hJ0 : 0 ≤ J)
    (hJ : IsBoundedBy b (S.interactionOp (fun _ ↦ τ) plaq β t (.inr l)) J) :
    ∃ K : Matrix (Y × B × Y) (Y × B × Y) ℂ,
      boxMatrix (linkBox L Y ι) 0 (extend b (S.interactionOp (fun _ ↦ τ) plaq β t (.inr l))) =
        linkTerm l K ∧ K.IsHermitian ∧ ‖K‖ ≤ J := by
  have hu := h.toIsUniform
  have hadj : ∀ e, IsAdjoint b (S.fermionHopping (fun _ ↦ τ)
      (.forward e (.nil ((chain L).dst e)) : (chain L).Path ((chain L).src e) ((chain L).dst e)))
        (S.fermionHopping (fun _ ↦ τ) (.backward e (.nil ((chain L).src e)) :
          (chain L).Path ((chain L).dst e) ((chain L).src e))) := fun e ↦
    S.isAdjoint_fermionHopping (τ := fun _ ↦ τ) h.isAdjoint_string h.isAdjoint_creation
      h.isAdjoint_Urev _
  set F : (Fin (L + 1) → Y) × (Fin L → Z) → (Fin (L + 1) → Y) × (Fin L → Z) → ℂ := fun x x' ↦
    phasedElement b (fun _ ↦ 1) (S.fermionHopping (fun _ ↦ τ)
      (.forward l (.nil ((chain L).dst l)) :
        (chain L).Path ((chain L).src l) ((chain L).dst l))) x x' with hF
  -- the matrix elements in terms of those of the hop in one direction
  have hT : ∀ i j, boxMatrix (linkBox L Y ι) 0
      (extend b (S.interactionOp (fun _ ↦ τ) plaq β t (.inr l))) i j =
        t l * F (linkBox L Y ι i) (linkBox L Y ι j) +
          star (t l * F (linkBox L Y ι j) (linkBox L Y ι i)) := fun i j ↦ by
    have h1 := phasedElement_interactionOp_inr (plaq := plaq) (β := β) (t := t) hadj (fun _ ↦ 1) l
      (linkBox L Y ι i) (linkBox L Y ι j)
    rw [boxMatrix_extend_apply hJ, ← h1, phasedElement, one_mul, star_one, mul_one]
    simp [diagonal_apply]
  -- a hop changes the labels of the link and its ends only
  have h0 : ∀ i j, ¬AgreeOff l i j → F (linkBox L Y ι i) (linkBox L Y ι j) = 0 := fun i j hij ↦ by
    rw [hF]
    simp only [phasedElement]
    rw [hu.repr_fermionHopping h.string_basis hocc, hu.repr_localHopping (chain_src_ne_dst l),
      ite_eq_right, mul_zero, mul_zero, zero_mul]
    exact fun h2 ↦ hij ⟨h2.1, fun l' hl' ↦ ι.injective (h2.2 l' hl')⟩
  have h1 : ∀ i j i' j', AgreeOff l i j → AgreeOff l i' j' → linkVars l i = linkVars l i' →
      linkVars l j = linkVars l j' →
        F (linkBox L Y ι i) (linkBox L Y ι j) = F (linkBox L Y ι i') (linkBox L Y ι j') :=
    fun i j i' j' hij hij' hi hj ↦ by
      simp only [linkVars, Prod.mk.injEq] at hi hj
      have hsign : (chain L).IsLocalSign (fun p : Empty ↦ p.elim) (fun _ _ ↦ 1) fun _ ↦ ∅ :=
        Lattice.isLocalSign_one (fun e ↦ Or.inl ⟨Fin.castSucc_lt_succ, fun c h1 h2 ↦ by
          rw [Fin.lt_def] at h1 h2
          simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
          omega⟩) _
      refine hu.phasedElement_fermionHopping_congr h.string_basis h.isJWString hocc hpar hsign
        (chain_src_ne_dst l) ?_ hi.1 hj.1 hi.2.2 hj.2.2 fun f hf ↦ by simp at hf
      rw [hu.repr_localHopping (chain_src_ne_dst l), hu.repr_localHopping (chain_src_ne_dst l),
        ite_eq_left ⟨hij.1, fun f hf ↦ congrArg ι (hij.2 f hf)⟩,
        ite_eq_left ⟨hij'.1, fun f hf ↦ congrArg ι (hij'.2 f hf)⟩]
      simp only [linkBox_apply]
      change ∑ a, ∑ c, η (μ.ψdag a) (j.1 l.castSucc) (i.1 l.castSucc) *
        (ρ (ℓ.U a c) (ι (j.2 l)) (ι (i.2 l)) * η (μ.ψ c) (j.1 l.succ) (i.1 l.succ)) =
          ∑ a, ∑ c, η (μ.ψdag a) (j'.1 l.castSucc) (i'.1 l.castSucc) *
        (ρ (ℓ.U a c) (ι (j'.2 l)) (ι (i'.2 l)) * η (μ.ψ c) (j'.1 l.succ) (i'.1 l.succ))
      rw [hi.1, hi.2.1, hi.2.2, hj.1, hj.2.1, hj.2.2]
  obtain ⟨K, hK, hKn, hKH⟩ := exists_eq_linkTerm l i₀ (M := boxMatrix (linkBox L Y ι) 0
    (extend b (S.interactionOp (fun _ ↦ τ) plaq β t (.inr l)))) (fun i j hij ↦ by
      rw [hT, h0 i j hij, h0 j i fun h ↦ hij h.symm]
      simp) fun i j i' j' hij hij' hi hj ↦ by
      rw [hT, hT, h1 i j i' j' hij hij' hi hj, h1 j i j' i' hij.symm hij'.symm hj hi]
  refine ⟨K, hK, hKH (IsHermitian.ext fun i j ↦ ?_),
    hKn.trans ((norm_boxMatrix_zero_le _).trans (norm_extend_le hJ0 hJ))⟩
  rw [hT, hT, star_add, star_star, add_comm]

end GroundStateMPS

end LGT
