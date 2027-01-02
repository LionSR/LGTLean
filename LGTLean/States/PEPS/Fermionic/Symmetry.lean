/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.LatticeIsoConfig
import LGTLean.States.PEPS.Fermionic.Gauged

/-!
# Symmetries of fermionic projected entangled pair states

Let `φ` be an isomorphism of lattices, which may reverse links, and `W` a linear change of the
modes with second quantization `Λ(W)`. Suppose that, up to scalars,

* `Λ(W) A(x) = a(x) A'(φ x) Λ(W)` for every vertex and `Λ(W) ω(e) = b(e) ω'(φ e) Λ(W)` for every
  link, and
* `Λ(W)` carries the action of `g` on the virtual modes at the source of a link `e` to the action
  of `α(g)` on the virtual modes at the corresponding end of `φ e`: its source, or its target where
  `φ` reverses `e`.

Then the states in a background field satisfy `Λ(W) |ψ(𝒢)⟩ = c |ψ'(φ𝒢)⟩` with
`c = ∏_x a(x) ∏_e b(e)`, where `φ𝒢` has the value `α(𝒢(e))` on `φ e`, inverted where `φ` reverses
`e` (`LGT.FermionicPEPS.IsSymmetry.secondQ_backgroundState`). If `W` does not mix physical and
virtual modes, its physical part alone maps the state with the virtual modes projected out to the
corresponding one (`LGT.FermionicPEPS.IsSymmetry.secondQ_projectedState`), and the ungauged states
are the case of the trivial background field.

For a reversed link the gauging operator is carried to the other end of the link, and the bond
operator, which absorbs the same group element at both ends, moves it back. This is the step from
`A_b'` to `A_b` in the proof of the rotational invariance in arXiv:1507.08837, lines 1482–1490.

Rotations, translations and charge conjugations of one state are the case in which the two states
agree. No assumption on `W` is needed; in applications it is unitary.

Source: Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837, `U1PEPS.tex`, lines 184–265, 512–534,
615–642 and 1472–1500.
-/

open Matrix

noncomputable section

namespace LGT

open FermionFock

namespace FermionicPEPS

/-- An operator that carries every factor of a product in any order to a multiple of a factor of
another product carries the products to each other. -/
private theorem mul_noncommProd_eq {β A : Type*} [Ring A] [Algebra ℂ A]
    {U : A} {f f' : β → A} {σ : β ≃ β} {a : β → ℂ}
    (h : ∀ x, U * f x = a x • (f' (σ x) * U)) (hc' : Pairwise fun x y ↦ Commute (f' x) (f' y))
    (t : Finset β) (hc : (t : Set β).Pairwise fun x y ↦ Commute (f x) (f y)) :
    U * t.noncommProd f hc =
      (∏ x ∈ t, a x) • ((t.map σ.toEmbedding).noncommProd f' (hc'.set_pairwise _) * U) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert b t hb ih =>
    have hb' : σ b ∉ t.map σ.toEmbedding := by simpa using hb
    have hm : (insert b t).map σ.toEmbedding = insert (σ b) (t.map σ.toEmbedding) :=
      Finset.map_insert _ _ _
    rw [Finset.noncommProd_insert_of_notMem t b f hc hb, ← mul_assoc, h, smul_mul_assoc, mul_assoc,
      ih, Finset.prod_insert hb, mul_smul_comm, smul_smul, ← mul_assoc]
    congr 2
    rw [← Finset.noncommProd_insert_of_notMem _ _ f' (hc'.set_pairwise _) hb']
    exact Finset.noncommProd_congr hm.symm (fun _ _ ↦ rfl) _

private theorem mul_noncommProd_univ_eq {β A : Type*} [Fintype β] [Ring A]
    [Algebra ℂ A] {U : A} {f f' : β → A} {σ : β ≃ β} {a : β → ℂ}
    (h : ∀ x, U * f x = a x • (f' (σ x) * U)) (hc' : Pairwise fun x y ↦ Commute (f' x) (f' y))
    (hc : ((Finset.univ : Finset β) : Set β).Pairwise fun x y ↦ Commute (f x) (f y)) :
    U * Finset.univ.noncommProd f hc =
      (∏ x, a x) • (Finset.univ.noncommProd f' (hc'.set_pairwise _) * U) := by
  rw [mul_noncommProd_eq h hc']
  congr 2
  exact Finset.noncommProd_congr (Finset.map_univ_equiv σ) (fun _ _ ↦ rfl) _

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {n : V → Type*} {r s : E → Type*}
  [∀ x, Fintype (n x)] [∀ x, DecidableEq (n x)] [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)]
  [∀ e, Fintype (s e)] [∀ e, DecidableEq (s e)] {G G' : Type*} [Group G] [Group G']
  {Λ Λ' : Lattice V E} {Dm : ∀ x, G →* Matrix (n x) (n x) ℂ}
  {Dout : ∀ e, G →* Matrix (r e) (r e) ℂ} {Din : ∀ e, G →* Matrix (s e) (s e) ℂ}
  {Dm' : ∀ x, G' →* Matrix (n x) (n x) ℂ}
  {Dout' : ∀ e, G' →* Matrix (r e) (r e) ℂ} {Din' : ∀ e, G' →* Matrix (s e) (s e) ℂ}

variable (n r s) in
/-- **The matrix of a group element on the virtual modes at one end of a link**: at the source, or
at the target if `b` holds. -/
def endMatrix (Dout : ∀ e, G →* Matrix (r e) (r e) ℂ) (Din : ∀ e, G →* Matrix (s e) (s e) ℂ)
    (b : Bool) (e : E) (h : G) : LocalMatrix n r s :=
  if b then (1, 1, Pi.mulSingle e (Din e h)) else (1, Pi.mulSingle e (Dout e h), 1)

/-- **A symmetry of fermionic projected entangled pair states**: an isomorphism `φ` of the lattices
with a change of modes `W` that carries, up to scalars, the vertex and link operators of `T` to
those of `T'` and the gauge action at the source of a link to that at the corresponding end of its
image. Source: arXiv:1507.08837, `projrot` and lines 512–534. -/
structure IsSymmetry (φ : Λ.Iso Λ') (α : G →* G') (T : FermionicPEPS Λ Dm Dout Din)
    (T' : FermionicPEPS Λ' Dm' Dout' Din') (W : Matrix (Mode n r s) (Mode n r s) ℂ)
    (a : V → ℂ) (b : E → ℂ) : Prop where
  /-- The change of modes carries the vertex operators to each other. -/
  vertex : ∀ x, secondQ W * T.A x = a x • (T'.A (φ.vertex x) * secondQ W)
  /-- The change of modes carries the link operators to each other. -/
  link : ∀ e, secondQ W * T.ω e = b e • (T'.ω (φ.link e) * secondQ W)
  /-- The change of modes carries the gauge action at the source of a link to that at the
  corresponding end of its image. -/
  gauge : ∀ e h, W * localMatrix (endMatrix n r s Dout Din false e h) =
    localMatrix (endMatrix n r s Dout' Din' (φ.rev e) (φ.link e) (α h)) * W

variable {φ : Λ.Iso Λ'} {α : G →* G'} {T : FermionicPEPS Λ Dm Dout Din}
  {T' : FermionicPEPS Λ' Dm' Dout' Din'} {W : Matrix (Mode n r s) (Mode n r s) ℂ}
  {a : V → ℂ} {b : E → ℂ}

/-- The transformation of the ends of the links chosen by `c`, absorbed by the bond operators, is
that of the sources by the elements inverted where `c` holds. -/
private theorem linkProduct_mul_ends (T : FermionicPEPS Λ Dm Dout Din) (c : E → Bool) (g : E → G) :
    T.linkProduct * modeAct (1, fun e ↦ if c e then 1 else Dout e (g e)⁻¹,
        fun e ↦ if c e then Din e (g e) else 1) = T.linkProduct * gaugingOps Dout g := by
  have h : (1, fun e ↦ if c e then 1 else Dout e (g e)⁻¹,
      fun e ↦ if c e then Din e (g e) else 1) =
      ((1, fun e ↦ Dout e (if c e then g e else 1), fun e ↦ Din e (if c e then g e else 1)) *
        (1, fun e ↦ Dout e (g e)⁻¹, 1) : LocalMatrix n r s) := by
    refine Prod.ext (one_mul 1).symm (Prod.ext (funext fun e ↦ ?_) (funext fun e ↦ ?_))
    · cases hc : c e
      · simp [hc]
      · simp [hc, ← map_mul]
    · cases hc : c e <;> simp [hc]
  rw [h, map_mul, ← mul_assoc, T.linkProduct_mul]
  rfl

/-- A family of matrices at both ends of the links as a homomorphism. -/
private def endsHom : (∀ e, Matrix (r e) (r e) ℂ × Matrix (s e) (s e) ℂ) →*
    Module.End ℂ (Fock (Mode n r s)) where
  toFun M := modeAct (1, fun e ↦ (M e).1, fun e ↦ (M e).2)
  map_one' := map_one modeAct
  map_mul' M N := by
    rw [← map_mul]
    exact congrArg modeAct (Prod.ext (one_mul 1).symm rfl)

private theorem modeAct_endMatrix (c : Bool) (e : E) (h : G) :
    modeAct (endMatrix n r s Dout Din c e h) =
      endsHom (Pi.mulSingle e (if c then 1 else Dout e h, if c then Din e h else 1)) := by
  refine congrArg modeAct ?_
  cases c
  · refine Prod.ext rfl (Prod.ext (funext fun e' ↦ ?_) (funext fun e' ↦ ?_)) <;>
    · by_cases he : e' = e
      · subst he
        simp [endMatrix]
      · simp [endMatrix, he]
  · refine Prod.ext rfl (Prod.ext (funext fun e' ↦ ?_) (funext fun e' ↦ ?_)) <;>
    · by_cases he : e' = e
      · subst he
        simp [endMatrix]
      · simp [endMatrix, he]

private theorem commute_endMatrix {e e' : E} (he : e ≠ e') (c c' : Bool) (h h' : G) :
    Commute (modeAct (endMatrix n r s Dout Din c e h))
      (modeAct (endMatrix n r s Dout Din c' e' h')) := by
  rw [modeAct_endMatrix, modeAct_endMatrix]
  exact (Pi.mulSingle_commute he _ _).map endsHom

namespace IsSymmetry

variable (hW : IsSymmetry φ α T T' W a b)
include hW

/-- **A symmetry carries the states in a background field to each other**:
`Λ(W) |ψ(𝒢)⟩ = ∏_x a(x) ∏_e b(e) |ψ'(φ𝒢)⟩`. Source: arXiv:1507.08837, lines 512–534 and
1476–1491. -/
theorem secondQ_backgroundState (g : E → G) :
    secondQ W (T.backgroundState g) =
      ((∏ e, b e) * ∏ x, a x) • T'.backgroundState (φ.mapConfig α g) := by
  have hg : secondQ W * gaugingOps Dout g =
      modeAct (1, fun e ↦ if φ.rev (φ.link.symm e) then 1 else Dout' e (φ.mapConfig α g e)⁻¹,
        fun e ↦ if φ.rev (φ.link.symm e) then Din' e (φ.mapConfig α g e) else 1) * secondQ W := by
    have hc : ((Finset.univ : Finset E) : Set E).Pairwise fun e e' ↦
        Commute (gaugingOp (n := n) (s := s) Dout e (g e)) (gaugingOp Dout e' (g e')) :=
      fun e _ e' _ he ↦ commute_endMatrix (Din := Din) he false false _ _
    have hmul : ∀ e, secondQ W * gaugingOp Dout e (g e) =
        (1 : ℂ) • (modeAct (endMatrix n r s Dout' Din' (φ.rev (φ.link.symm (φ.link e))) (φ.link e)
          (α (g (φ.link.symm (φ.link e))))⁻¹) * secondQ W) := fun e ↦ by
      rw [one_smul, Equiv.symm_apply_apply, ← map_inv, modeAct_apply, ← secondQ_mul,
        ← hW.gauge e (g e)⁻¹, secondQ_mul]
      rfl
    have h1 := gaugingOps_eq_noncommProd (n := n) (s := s) Dout g hc
    rw [← h1, mul_noncommProd_univ_eq (σ := φ.link) (a := fun _ ↦ 1)
      (f' := fun e ↦ modeAct (endMatrix n r s Dout' Din' (φ.rev (φ.link.symm e)) e
        (α (g (φ.link.symm e)))⁻¹)) hmul fun e e' he ↦ commute_endMatrix he _ _ _ _]
    rw [Finset.prod_const_one, one_smul]
    congr 1
    simp only [modeAct_endMatrix]
    have h2 := Finset.map_noncommProd Finset.univ
      (fun e ↦ Pi.mulSingle (M := fun e ↦ Matrix (r e) (r e) ℂ × Matrix (s e) (s e) ℂ) e
        (if φ.rev (φ.link.symm e) then 1 else Dout' e (α (g (φ.link.symm e)))⁻¹,
          if φ.rev (φ.link.symm e) then Din' e (α (g (φ.link.symm e)))⁻¹ else 1))
      (fun e _ e' _ he ↦ Pi.mulSingle_commute he _ _) (endsHom (n := n))
    rw [Finset.noncommProd_mulSingle] at h2
    refine h2.symm.trans (congrArg modeAct ?_)
    refine Prod.ext rfl (Prod.ext (funext fun e ↦ ?_) (funext fun e ↦ ?_)) <;>
      cases h : φ.rev (φ.link.symm e) <;> simp [Lattice.Iso.mapConfig, h]
  have hv : secondQ W (T.vertexProduct 1) = (∏ x, a x) • T'.vertexProduct 1 := by
    have h := mul_noncommProd_univ_eq (σ := φ.vertex) hW.vertex
      (fun x y h ↦ commute_of_mem_evenModeAlgebra (disjoint_vertexModes Λ' h) (T'.A_mem x)
        (mem_evenModeAlgebra_iff.mp (T'.A_mem y)).1)
      (fun x _ y _ h ↦ commute_of_mem_evenModeAlgebra (disjoint_vertexModes Λ h) (T.A_mem x)
        (mem_evenModeAlgebra_iff.mp (T.A_mem y)).1)
    have h' := LinearMap.congr_fun h 1
    rwa [mul_apply_eq_comp, LinearMap.smul_apply, mul_apply_eq_comp, secondQ_apply_one] at h'
  have hl : secondQ W * T.linkProduct = (∏ e, b e) • (T'.linkProduct * secondQ W) :=
    mul_noncommProd_univ_eq (σ := φ.link) hW.link
      (fun e e' h ↦ commute_of_mem_evenModeAlgebra (disjoint_linkModes h) (T'.ω_mem e)
        (mem_evenModeAlgebra_iff.mp (T'.ω_mem e')).1) _
  calc secondQ W (T.backgroundState g)
      = (secondQ W * T.linkProduct : Module.End ℂ (Fock (Mode n r s)))
          (gaugingOps Dout g (T.vertexProduct 1)) := rfl
    _ = (∏ e, b e) • T'.linkProduct ((secondQ W * gaugingOps Dout g :
          Module.End ℂ (Fock (Mode n r s))) (T.vertexProduct 1)) := by
        rw [hl]
        rfl
    _ = (∏ e, b e) • (∏ x, a x) • (T'.linkProduct * modeAct (1,
          fun e ↦ if φ.rev (φ.link.symm e) then 1 else Dout' e (φ.mapConfig α g e)⁻¹,
          fun e ↦ if φ.rev (φ.link.symm e) then Din' e (φ.mapConfig α g e) else 1) :
            Module.End ℂ (Fock (Mode n r s))) (T'.vertexProduct 1) := by
        rw [hg, mul_apply_eq_comp, hv, map_smul, map_smul]
        rfl
    _ = _ := by
        rw [linkProduct_mul_ends T' (fun e ↦ φ.rev (φ.link.symm e)), smul_smul]
        rfl

/-- **A symmetry of the ungauged states**: `Λ(W) |ψ₀⟩ = c |ψ₀'⟩`. Source: arXiv:1507.08837, lines
512–534. -/
theorem secondQ_ungaugedState :
    secondQ W T.ungaugedState = ((∏ e, b e) * ∏ x, a x) • T'.ungaugedState := by
  rw [← backgroundState_one, hW.secondQ_backgroundState, Lattice.Iso.mapConfig_one,
    backgroundState_one]

omit hW in
/-- **A symmetry carries the states with the virtual modes projected out to each other**: if the
change of modes is `P` on the physical modes and does not mix them with the virtual ones, then
`Λ(P) ⟨Ω_v|ψ(𝒢)⟩ = ∏_x a(x) ∏_e b(e) ⟨Ω_v|ψ'(φ𝒢)⟩`. Source: arXiv:1507.08837, lines 512–534 and
1476–1491. -/
theorem secondQ_projectedState {P : Matrix (Σ x, n x) (Σ x, n x) ℂ}
    {Q : Matrix ((Σ e, r e) ⊕ (Σ e, s e)) ((Σ e, r e) ⊕ (Σ e, s e)) ℂ}
    (hW : IsSymmetry φ α T T' (fromBlocks P 0 0 Q) a b) (g : E → G) :
    secondQ (fromBlocks P 0 0 1) (T.projectedState g) =
      ((∏ e, b e) * ∏ x, a x) • T'.projectedState (φ.mapConfig α g) := by
  have h0 : offDiag (virtualModes : Set (Mode n r s)) = fromBlocks 1 0 0 0 := by
    rw [offDiag, ← diagonal_one, ← diagonal_zero, fromBlocks_diagonal]
    congr 1
    funext i
    rcases i with i | i <;> simp [virtualModes]
  have h : secondQ (fromBlocks P 0 0 1) * emptyProj (virtualModes : Set (Mode n r s)) =
      emptyProj virtualModes * secondQ (fromBlocks P 0 0 Q) := by
    rw [emptyProj, ← secondQ_mul, ← secondQ_mul, h0, fromBlocks_multiply, fromBlocks_multiply]
    simp
  rw [projectedState, ← mul_apply_eq_comp, h, mul_apply_eq_comp, hW.secondQ_backgroundState,
    map_smul, projectedState]

end IsSymmetry

end FermionicPEPS

end LGT

end
