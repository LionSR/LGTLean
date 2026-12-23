/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.SU2ClebschGordanVertex
import LGTLean.Gauge.LinkMatter
import LGTLean.Models.SU2Lattice.MatterSpinNetwork
import LGTLean.Realization.RepresentationBasisSpinNetwork
import LGTLean.States.PEPS.StateVector

/-!
# The untruncated `SU(2)` gauge-invariant PEPS

The `SU(2)` state of Zohar and Burrello with all spins on the links and on the virtual legs. The
vertex tensor is the Clebsch–Gordan tensor `CGtensor` with arbitrary weights `α`, and the link
tensor is `B^{m n} = β^j |n)(m|` of `eqBten2` with arbitrary weights `β`. The physical states of
a link are the states `|j m n⟩` of the untruncated link space `⊕_j V_j ⊗ V_j^*`, over all spins
`j ∈ ½ℕ`.

* Every coefficient of the state is a finite sum: it is the product of the weights `β` of the links
  and of the entries of the vertex tensors (`LGT.PEPS.SU2CG.spinState_apply`), each a finite sum
  over intermediate spins by the triangle rule. The state is invariant under every gauge
  transformation, with no condition on the weights (`LGT.PEPS.SU2CG.spinState_invariant`).
* If every weight `β_e` has finite support, the state has finitely many nonzero coefficients and
  is a vector of the state space of the untruncated theory. It lies in the physical subspace of
  the gauge system with the link in the representation basis on every link
  (`LGT.SU2Irreps.normCoupling`, all spins) and, on every vertex, any matter whose charge is given
  by Wigner matrices in a basis `|j_p m_p⟩` (`LGT.PEPS.SU2CG.spinVector_mem_physical`). The spins in
  the support of `β_e` are arbitrary, and the spaces and operators are not truncated.
* The matter may be the site of two-colour fermions of the untruncated Kogut–Susskind theory
  (`LGT.PEPS.SU2CG.fermionVector_mem_physical`), absent (`LGT.PEPS.SU2CG.pureVector_mem_physical`),
  or a site with all spins (`LGT.PEPS.SU2CG.allSpinVector_mem_physical`).
* If the weights do not vanish for one spin `J` on all links and spin zero of the matter, the state
  is nonzero (`LGT.PEPS.SU2CG.spinState_ne_zero`); if they do not vanish for infinitely many such
  `J`, infinitely many coefficients are nonzero (`LGT.PEPS.SU2CG.infinite_support_spinState`).
  Such a state is given here by its coefficients only; if they are square summable it is a vector
  of the Hilbert space, see `LGTLean/Examples/PEPS/SU2Normalizable.lean`.

The states of a link are written in the orthonormal basis `|j m n⟩` (`LGT.SU2Irreps.linkBasis`), in
which the left and right translations are the matrices `D^j(g⁻¹)ᵀ ⊗ 1` and `1 ⊗ D^j(g)`
(`LGT.PEPS.SU2CG.basisMatrix_link_left`, `LGT.PEPS.SU2CG.basisMatrix_link_right`).

The lattice is any finite lattice with two incoming and two outgoing links at every vertex, with a
choice of their order (`LGT.PEPS.SU2CG.LegOrder`), as the square lattice of the source with
periodic boundary conditions.

**Scope restriction (finitely many nonzero coefficients):** for the statements about vectors; see
the module docstring of `LGTLean/States/PEPS/StateVector.lean` and
`docs/paper-gaps/zb15_finite_alphabets.tex`.

Source: Zohar and Burrello, arXiv:1511.08426, `CGtensor` (lines 325–331), `eqBten2`
(lines 434–437), `Lsym` (lines 341–345) and lines 414–432.

## Main definitions

* `LGT.PEPS.SU2CG.spinState` — the coefficients of the state.
* `LGT.PEPS.SU2CG.spinVector` — the state as a vector.
* `LGT.PEPS.SU2CG.fermionBasis`, `LGT.PEPS.SU2CG.pureBasis`, `LGT.PEPS.SU2CG.allSpinBasis` — bases
  `|j_p m_p⟩` of the three matter spaces.

## Main results

* `LGT.PEPS.SU2CG.spinState_apply`, `LGT.PEPS.SU2CG.spinState_invariant`,
  `LGT.PEPS.SU2CG.finite_support_spinState`, `LGT.PEPS.SU2CG.infinite_support_spinState`,
  `LGT.PEPS.SU2CG.spinState_ne_zero`.
* `LGT.PEPS.SU2CG.spinVector_mem_physical`, `LGT.PEPS.SU2CG.spinVector_ne_zero` — the state is a
  nonzero physical vector.
-/

open scoped TensorProduct Kronecker
open TNLean.Network.DependentBondNetwork Function Matrix LGT.SU2Irreps

noncomputable section

namespace LGT

namespace PEPS

namespace SU2CG

/-- The family of all (doubled) spins `J = 0, 1, 2, …`, each once: the representation basis of
`SU(2)`. Source: arXiv:1511.08426, lines 279–281. -/
abbrev allSpins (J : ℕ) : ℕ :=
  J

/-- The labels `|j m⟩`, `|j n⟩` which a state `|j m n⟩` of the link puts on the virtual legs. -/
def linkPair (t : Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) :
    SpinBasis allSpins × SpinBasis allSpins :=
  (⟨t.1, t.2.1⟩, ⟨t.1, t.2.2⟩)

theorem linkPair_injective : Injective linkPair := by
  rintro ⟨K, a, b⟩ ⟨K', a', b'⟩ h
  simp only [linkPair, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  cases h1
  cases h2
  rfl

theorem mem_range_linkPair (x y : SpinBasis allSpins) (h : x.1 = y.1) :
    (x, y) ∈ Set.range linkPair := by
  obtain ⟨K, a⟩ := x
  obtain ⟨K', b⟩ := y
  obtain rfl : K = K' := h
  exact ⟨⟨K, a, b⟩, rfl⟩

/-! ### The coefficients of the state -/

section State

variable {V E : Type*} [Fintype V] [Fintype E] {Λ : Lattice V E} (o : LegOrder Λ) {ιP : Type*}
  (sP : ιP → ℕ)

/-- The coefficients of the untruncated `SU(2)` state with the weights `α` of the vertex tensors
and `β` of the link tensors, on the configurations `|j_p m_p⟩` of the matter and `|j m n⟩` of the
links, over all spins. Source: arXiv:1511.08426, `CGtensor` (lines 325–331) and `eqBten2` (lines
434–437). -/
def spinState (α : V → ℕ → ℕ → ℕ → ℕ → ιP → ℕ → ℕ → ℂ) (β : E → ℕ → ℂ) :
    (V → SpinBasis sP) → (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) → ℂ :=
  gpeps Λ (fun _ ↦ SpinBasis allSpins) (cgTensor o allSpins sP α)
    fun e t ↦ RepBasis.linkTensor Sigma.fst (β e) (linkPair t)

variable (α : V → ℕ → ℕ → ℕ → ℕ → ιP → ℕ → ℕ → ℂ) (β : E → ℕ → ℂ)

/-- **The coefficients of the untruncated state**: the product of the weights of the links and of
the entries of the vertex tensors at the labels `|j_e m_e⟩`, `|j_e n_e⟩` which the links put on the
virtual legs. -/
theorem spinState_apply (σ : V → SpinBasis sP) (τ : E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) :
    spinState o sP α β σ τ = (∏ e, β e (τ e).1) *
      ∏ v, cgTensor o allSpins sP α v (RepBasis.pairConfig Λ (fun e ↦ linkPair (τ e)) v) (σ v) :=
  RepBasis.gpeps_linkTensor_apply Λ _ β σ (τ := fun e ↦ linkPair (τ e)) fun _ ↦ rfl

/-- **Gauge invariance of the untruncated `SU(2)` state**, for arbitrary weights and any spins of
the matter: the matter transforms by `D^{j_p}(g)`, and a link of spin `j` by `D^j(g⁻¹)ᵀ` on `m` at
its source and by `D^j(g)` on `n` at its target. Every sum is finite, and infinitely many
coefficients may be nonzero. Source: arXiv:1511.08426, `Lsym` (lines 341–345), `CGtensor` (lines
325–331), `eqBten2` (lines 434–437) and lines 414–432. -/
theorem spinState_invariant [DecidableEq ιP] {G : Type*} [Group G]
    {ρ : G →* Matrix (Fin 2) (Fin 2) ℂ} (hρ : ∀ g, (ρ g).det = 1) (k : V → G) :
    rowGaugeOp Λ (fun _ ↦ spinMatrix ρ sP)
        (fun _ g ↦ (RepBasis.leftMatrix (spinMatrix ρ allSpins) g).submatrix linkPair linkPair)
        (fun _ g ↦ (RepBasis.rightMatrix (spinMatrix ρ allSpins) g).submatrix linkPair linkPair) k
        (spinState o sP α β) = spinState o sP α β := by
  classical
  exact RepBasis.gpeps_rowInvariant_of_sectorPairs Λ linkPair_injective mem_range_linkPair
    finite_sector (fun g ↦ preservesLabels_spinMatrix g)
    (fun g ↦ by rw [finMul_spinMatrix, mul_inv_cancel, spinMatrix_one]) _
    (fun _ ↦ RepBasis.rowFinite_of_preserves finite_sector fun g ↦ preservesLabels_spinMatrix g)
    (cgTensor_rowSym o allSpins sP α · hρ) β k

variable {sP α β}

/-- **Finitely many nonzero coefficients**: if the weight of every link has finite support, the
state has finitely many nonzero coefficients. The weights `α` are arbitrary; the matter may carry
infinitely many spins, each finitely often. -/
theorem finite_support_spinState (hsP : ∀ N, {i | sP i ≤ N}.Finite)
    (hβ : ∀ e, (support (β e)).Finite) :
    (support fun q : (V → SpinBasis sP) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) ↦
      spinState o sP α β q.1 q.2).Finite := by
  refine finite_support_gpeps Λ (fun _ ↦ SpinBasis allSpins)
    (fun v η ↦ finite_support_cgTensor o allSpins α v η hsP) fun e ↦ ?_
  have hfin : (⋃ J ∈ support (β e), Set.range fun ab : Fin (J + 1) × Fin (J + 1) ↦
      (⟨J, ab⟩ : Σ K : ℕ, Fin (K + 1) × Fin (K + 1))).Finite :=
    (hβ e).biUnion fun J _ ↦ Set.finite_range _
  refine (hfin.image fun t ↦ (t, (linkPair t).2, (linkPair t).1)).subset ?_
  rintro ⟨t, a, b⟩ hq
  simp only [RepBasis.linkTensor, Set.mem_ofPred_eq, of_apply, ne_eq, ite_eq_right_iff,
    Classical.not_imp] at hq
  obtain ⟨⟨ha, hb, -⟩, h⟩ := hq
  exact ⟨t, Set.mem_biUnion (x := t.1) h ⟨t.2, rfl⟩, by rw [ha, hb]⟩

/-- **The coefficients at lowest weight**: with the doubled spins `J_e` on the links, all magnetic
numbers `m = -j`, and matter spins `j_p` with `j_l + j_d + j_p = j_r + j_u` at every vertex, the
coefficient is the product of the weights. -/
theorem spinState_lowestWeight (J : E → ℕ) (p : V → ιP)
    (hJ : ∀ v, J (o.inLeg v 0).val.val.1 + J (o.inLeg v 1).val.val.1 + sP (p v) =
      J (o.outLeg v 0).val.val.1 + J (o.outLeg v 1).val.val.1) :
    spinState o sP α β (fun v ↦ ⟨p v, 0⟩) (fun e ↦ ⟨J e, 0, 0⟩) =
      (∏ e, β e (J e)) * ∏ v, α v (J (o.inLeg v 0).val.val.1) (J (o.outLeg v 0).val.val.1)
        (J (o.outLeg v 1).val.val.1) (J (o.inLeg v 1).val.val.1) (p v)
        (J (o.inLeg v 0).val.val.1 + J (o.inLeg v 1).val.val.1)
        (J (o.outLeg v 0).val.val.1 + J (o.outLeg v 1).val.val.1) := by
  have h : ∀ v, RepBasis.pairConfig Λ (fun e ↦ linkPair ⟨J e, 0, 0⟩) v =
      fun q ↦ (⟨J q.val.1, 0⟩ : SpinBasis allSpins) := fun v ↦ funext fun q ↦ by
    unfold RepBasis.pairConfig
    split_ifs <;> rfl
  rw [spinState_apply]
  congr 1
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [h, cgTensor_of_lowestWeight (fun _ ↦ rfl) rfl (hJ v)]

/-- The state is nonzero at the configuration with the doubled spin `J` on all links and spin zero
of the matter, all at lowest weight, if the weights of this configuration do not vanish. -/
theorem spinState_uniform_ne_zero (J : ℕ) (hβ : ∀ e, β e J ≠ 0) {p : V → ιP}
    (hp : ∀ v, sP (p v) = 0) (hα : ∀ v, α v J J J J (p v) (J + J) (J + J) ≠ 0) :
    spinState o sP α β (fun v ↦ ⟨p v, 0⟩) (fun _ ↦ ⟨J, 0, 0⟩) ≠ 0 := by
  rw [spinState_lowestWeight o (fun _ ↦ J) p fun v ↦ by rw [hp, add_zero]]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun e _ ↦ hβ e)
    (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hα v)

/-- **The untruncated state is nonzero** if for one doubled spin `J` the weights `β^J` of the links
do not vanish, nor the weights `α` with `J` on the four legs, the intermediate spins at their
maximum `2J` and spin zero of the matter. For `J = 0` it is the configuration without electric
flux and charge. -/
theorem spinState_ne_zero (J : ℕ) (hβ : ∀ e, β e J ≠ 0) {p : V → ιP} (hp : ∀ v, sP (p v) = 0)
    (hα : ∀ v, α v J J J J (p v) (J + J) (J + J) ≠ 0) : spinState o sP α β ≠ 0 := fun h ↦
  spinState_uniform_ne_zero o J hβ hp hα (congrFun (congrFun h _) _)

/-- **Infinitely many nonzero coefficients**: if the weights do not vanish for infinitely many
spins `J` on all links, with spin zero of the matter, and the lattice has a link, the state is not
a finite combination of basis states. -/
theorem infinite_support_spinState [Nonempty E] {S : Set ℕ} (hS : S.Infinite)
    (hβ : ∀ e, ∀ J ∈ S, β e J ≠ 0) {p : V → ιP} (hp : ∀ v, sP (p v) = 0)
    (hα : ∀ v, ∀ J ∈ S, α v J J J J (p v) (J + J) (J + J) ≠ 0) :
    (support fun q : (V → SpinBasis sP) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) ↦
      spinState o sP α β q.1 q.2).Infinite := by
  let e₀ : E := Classical.arbitrary E
  refine Set.infinite_of_injOn_mapsTo (s := S)
    (f := fun J ↦ ((fun v ↦ ⟨p v, 0⟩), fun _ ↦ ⟨J, 0, 0⟩)) (fun J _ J' _ h ↦ ?_)
    (fun J hJ ↦ spinState_uniform_ne_zero o J (hβ · J hJ) hp (hα · J hJ)) hS
  exact congrArg Sigma.fst (congrFun (Prod.ext_iff.mp h).2 e₀)

end State

/-! ### The translations of a link in the basis `|j m n⟩` -/

section Link

variable {G : Type*} [Group G] {ρ : G →* Matrix (Fin 2) (Fin 2) ℂ}

/-- The coefficients of a state of a link in the basis `|j m n⟩`. -/
theorem linkBasis_repr_apply (Ψ : LGT.RepBasis.Space fun k : ℕ ↦ Fin (k + 1))
    (t : Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) :
    linkBasis.repr Ψ t = toOrthonormal t.1 t.1 (Ψ t.1) t.2.1 t.2.2 :=
  blockBasis_repr_apply t.1 (Ψ t.1) t.2

theorem toOrthonormal_linkBasis (y : Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) (K : ℕ)
    (a b : Fin (K + 1)) :
    toOrthonormal K K (linkBasis y K) a b = if y = ⟨K, a, b⟩ then 1 else 0 := by
  rw [← linkBasis_repr_apply (linkBasis y) ⟨K, a, b⟩, Module.Basis.repr_self,
    Finsupp.single_apply]

theorem one_allSpins_apply (K : ℕ) (a b : Fin (K + 1)) :
    (1 : Matrix (SpinBasis allSpins) (SpinBasis allSpins) ℂ) ⟨K, a⟩ ⟨K, b⟩ =
      if b = a then 1 else 0 := by
  by_cases h : b = a
  · rw [h, one_apply_eq, ite_eq_left rfl]
  · rw [ite_eq_right h]
    exact one_apply_ne fun h' ↦ h (eq_of_heq (Sigma.mk.inj h').2).symm

/-- **The left translations in the basis `|j m n⟩`**: `D^j(g⁻¹)ᵀ ⊗ 1`. Source: arXiv:1511.08426,
lines 403–409. -/
theorem basisMatrix_link_left (C : LGT.RepBasis.Coupling (irrep ρ) ρ) (g : G) :
    basisMatrix linkBasis (C.gaugeLink.left g : Module.End ℂ _) =
      (RepBasis.leftMatrix (spinMatrix ρ allSpins) g).submatrix linkPair linkPair := by
  ext ⟨K, a, b⟩ ⟨K', a', b'⟩
  change linkBasis.repr (LGT.RepBasis.leftHom (irrep ρ) g (linkBasis ⟨K', a', b'⟩)) ⟨K, a, b⟩ =
    spinMatrix ρ allSpins g⁻¹ ⟨K', a'⟩ ⟨K, a⟩ *
      (1 : Matrix (SpinBasis allSpins) (SpinBasis allSpins) ℂ) ⟨K, b⟩ ⟨K', b'⟩
  rw [linkBasis_repr_apply, LGT.RepBasis.leftHom_apply, toOrthonormal_mul, irrep_apply,
    toOrthonormal_transpose_rep, Matrix.mul_apply]
  simp only [toOrthonormal_linkBasis, transpose_apply]
  by_cases hK : K' = K
  · subst hK
    rw [show spinMatrix ρ allSpins g⁻¹ ⟨K', a'⟩ ⟨K', a⟩ = wigner K' (ρ g⁻¹) a' a from
      spinMatrix_apply_same _ _ _ _, Finset.sum_eq_single a' (fun c _ hc ↦ by simp [hc.symm])
      (by simp)]
    simp [one_allSpins_apply]
  · rw [spinMatrix_apply_ne _ _ _ hK, zero_mul]
    simp [hK]

/-- **The right translations in the basis `|j m n⟩`**: `1 ⊗ D^j(g)`. Source: arXiv:1511.08426,
lines 403–409. -/
theorem basisMatrix_link_right (C : LGT.RepBasis.Coupling (irrep ρ) ρ) (g : G) :
    basisMatrix linkBasis (C.gaugeLink.right g : Module.End ℂ _) =
      (RepBasis.rightMatrix (spinMatrix ρ allSpins) g).submatrix linkPair linkPair := by
  ext ⟨K, a, b⟩ ⟨K', a', b'⟩
  change linkBasis.repr (LGT.RepBasis.rightHom (irrep ρ) g (linkBasis ⟨K', a', b'⟩)) ⟨K, a, b⟩ =
    (1 : Matrix (SpinBasis allSpins) (SpinBasis allSpins) ℂ) ⟨K, a⟩ ⟨K', a'⟩ *
      spinMatrix ρ allSpins g ⟨K, b⟩ ⟨K', b'⟩
  rw [linkBasis_repr_apply, LGT.RepBasis.rightHom_apply, toOrthonormal_mul, irrep_apply,
    toOrthonormal_transpose_rep, Matrix.mul_apply]
  simp only [toOrthonormal_linkBasis, transpose_apply]
  by_cases hK : K' = K
  · subst hK
    rw [show spinMatrix ρ allSpins g ⟨K', b⟩ ⟨K', b'⟩ = wigner K' (ρ g) b b' from
      spinMatrix_apply_same _ _ _ _, Finset.sum_eq_single b' (fun c _ hc ↦ by simp [hc.symm])
      (by simp)]
    simp [one_allSpins_apply]
  · rw [spinMatrix_apply_ne _ _ _ (Ne.symm hK), mul_zero]
    simp [hK]

end Link

/-! ### The state as a vector of the untruncated theory -/

section Vector

variable {V E : Type*} [Fintype V] [Fintype E] {Λ : Lattice V E} (o : LegOrder Λ) {ιP : Type*}
  {sP : ιP → ℕ} {α : V → ℕ → ℕ → ℕ → ℕ → ιP → ℕ → ℕ → ℂ} {β : E → ℕ → ℂ}
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  (bM : (v : V) → Module.Basis (SpinBasis sP) ℂ (MM v))

variable (α) in
/-- The untruncated `SU(2)` state as a vector, for link weights with finite support: the matter at
the vertex `v` has the basis `bM v` of states `|j_p m_p⟩`, and every link carries the untruncated
link space `⊕_j V_j ⊗ V_j^*` with the basis `|j m n⟩`. -/
def spinVector (hsP : ∀ N, {i | sP i ≤ N}.Finite) (hβ : ∀ e, (support (β e)).Finite) :
    LGT.RepBasis.MatterSpace (fun k : ℕ ↦ Fin (k + 1)) E MM :=
  basisState bM (fun _ ↦ linkBasis) (spinState o sP α β) (finite_support_spinState o hsP hβ)

/-- The coefficients of the vector are those of the state. -/
theorem repr_spinVector (hsP : ∀ N, {i | sP i ≤ N}.Finite) (hβ : ∀ e, (support (β e)).Finite)
    (σ : V → SpinBasis sP) (τ : E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) :
    (productBasis bM fun _ ↦ linkBasis).repr (spinVector o α bM hsP hβ) (σ, τ) =
      spinState o sP α β σ τ :=
  repr_basisState _ _ _ σ τ

/-- **The untruncated `SU(2)` state is a nonzero vector** if for one doubled spin `J` the weights
`β^J` of the links do not vanish, nor the weights `α` with `J` on the four legs, the intermediate
spins at their maximum `2J` and spin zero of the matter. -/
theorem spinVector_ne_zero (hsP : ∀ N, {i | sP i ≤ N}.Finite)
    (hβ : ∀ e, (support (β e)).Finite) (J : ℕ) (hβJ : ∀ e, β e J ≠ 0) {p : V → ιP}
    (hp : ∀ v, sP (p v) = 0) (hα : ∀ v, α v J J J J (p v) (J + J) (J + J) ≠ 0) :
    spinVector o α bM hsP hβ ≠ 0 :=
  (basisState_eq_zero_iff _ _ _).not.mpr (spinState_ne_zero o J hβJ hp hα)

variable [DecidableEq V] [DecidableEq E] [DecidableEq ιP] {G : Type*} [Group G]
  {ρ : G →* Matrix (Fin 2) (Fin 2) ℂ}

/-- **The untruncated `SU(2)` state lies in the physical subspace** of the gauge system with the
untruncated link in the representation basis on every link, all spins included, and on every vertex
any matter on which the gauge group acts by the Wigner matrices `D^{j_p}(g)` in the basis
`|j_p m_p⟩`. The gauge group is any group mapped into the `2 × 2` matrices of determinant one, such
as `SU(2)`. Source: arXiv:1511.08426, `Lsym` (lines 341–345), `CGtensor` (lines 325–331) and
`eqBten2` (lines 434–437). -/
theorem spinVector_mem_physical (hρ : ∀ g, (ρ g).det = 1) (C : LGT.RepBasis.Coupling (irrep ρ) ρ)
    (matter : ∀ v, Matter ρ (Module.End ℂ (MM v)))
    (hM : ∀ v g, basisMatrix (bM v) ((matter v).charge g : Module.End ℂ (MM v)) =
      spinMatrix ρ sP g)
    (hsP : ∀ N, {i | sP i ≤ N}.Finite) (hβ : ∀ e, (support (β e)).Finite) :
    spinVector o α bM hsP hβ ∈ (LGT.RepBasis.matterSystem C Λ matter).physical := by
  refine (basisState_mem_physical_iff Λ bM _ _ matter _).mpr fun k ↦ ?_
  simp only [hM, basisMatrix_link_left, basisMatrix_link_right]
  exact spinState_invariant o sP α β hρ k

end Vector

/-! ### Fermions, no matter, and matter with all spins -/

section Matter

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {Λ : Lattice V E}
  (o : LegOrder Λ) {β : E → ℕ → ℂ} {G : Type*} [Group G] {ρ : G →* Matrix (Fin 2) (Fin 2) ℂ}
  (hρ : ∀ g, (ρ g).det = 1)

/-- The doubled spins `0, 1, 0` of a site of two-colour fermions: the empty state, the one-particle
states, and the pair. -/
def fermionSpins : Fin 3 → ℕ :=
  ![0, 1, 0]

/-- The states of a site of two-colour fermions as states `|j_p m_p⟩`. -/
def fermionEquiv : Unit ⊕ Fin 2 ⊕ Unit ≃ SpinBasis fermionSpins where
  toFun
    | .inl _ => ⟨0, (0 : Fin 1)⟩
    | .inr (.inl a) => ⟨1, (a : Fin 2)⟩
    | .inr (.inr _) => ⟨2, (0 : Fin 1)⟩
  invFun
    | ⟨0, _⟩ => .inl ()
    | ⟨1, a⟩ => .inr (.inl a)
    | ⟨2, _⟩ => .inr (.inr ())
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by
    rintro ⟨i, a⟩
    fin_cases i
    · exact congrArg (Sigma.mk _) (Subsingleton.elim (α := Fin 1) _ _)
    · rfl
    · exact congrArg (Sigma.mk _) (Subsingleton.elim (α := Fin 1) _ _)

/-- The basis `|j_p m_p⟩` of a site of two-colour fermions. -/
def fermionBasis : Module.Basis (SpinBasis fermionSpins) ℂ SU2Fermion.Site :=
  SU2Fermion.siteBasis.reindex fermionEquiv

include hρ in
/-- The gauge group acts on a site of two-colour fermions by `D^0 ⊕ D^{1/2} ⊕ D^0`. -/
theorem basisMatrix_fermion (g : G) :
    basisMatrix fermionBasis ((SU2Fermion.matter ρ).charge g : Module.End ℂ SU2Fermion.Site) =
      spinMatrix ρ fermionSpins g := by
  ext x y
  obtain ⟨x, rfl⟩ := fermionEquiv.surjective x
  obtain ⟨y, rfl⟩ := fermionEquiv.surjective y
  have h : basisMatrix fermionBasis ((SU2Fermion.matter ρ).charge g : Module.End ℂ SU2Fermion.Site)
      (fermionEquiv x) (fermionEquiv y) =
        (SU2Fermion.matter ρ).chargeMatrix SU2Fermion.siteBasis g x y := by
    simp [basisMatrix, fermionBasis, Matter.chargeMatrix, LinearMap.toMatrixAlgEquiv_apply]
  have h0 : ∀ i : Fin 3, ∀ a b : Fin (fermionSpins i + 1), fermionSpins i = 0 →
      spinMatrix ρ fermionSpins g ⟨i, a⟩ ⟨i, b⟩ = 1 := fun i ↦ by
    intro a b hi
    rw [spinMatrix_apply_same]
    revert a b
    rw [hi]
    intro a b
    rw [wigner_zero, Subsingleton.elim (α := Fin 1) a b, one_apply_eq]
  rw [h, SU2Fermion.chargeMatrix_siteBasis]
  rcases x with _ | a | _ <;> rcases y with _ | b | _
  · exact (h0 0 _ _ rfl).symm
  · exact (spinMatrix_apply_ne g _ _ (by decide)).symm
  · exact (spinMatrix_apply_ne g _ _ (by decide)).symm
  · exact (spinMatrix_apply_ne g _ _ (by decide)).symm
  · exact ((spinMatrix_apply_same (s := fermionSpins) g 1 a b).trans
      (congrFun (congrFun (wigner_spinHalf (ρ g)) a) b)).symm
  · exact (spinMatrix_apply_ne g _ _ (by decide)).symm
  · exact (spinMatrix_apply_ne g _ _ (by decide)).symm
  · exact (spinMatrix_apply_ne g _ _ (by decide)).symm
  · exact (hρ g).trans (h0 2 _ _ rfl).symm

/-- **The `SU(2)` state with fermions is a physical state of the untruncated Kogut–Susskind
theory**: with a site of two-colour fermions on every vertex and the untruncated link with all
spins and the normalized Clebsch–Gordan link variable on every link, the state lies in the
physical subspace of the gauge system of `LGT.SU2Lattice.Untruncated.hamiltonian`. Source:
arXiv:1511.08426, `Lsym` (lines 341–345) and `CGtensor` (lines 325–331). -/
theorem fermionVector_mem_physical (α : V → ℕ → ℕ → ℕ → ℕ → Fin 3 → ℕ → ℕ → ℂ)
    (hβ : ∀ e, (support (β e)).Finite) :
    spinVector o α (fun _ ↦ fermionBasis) (fun _ ↦ Set.toFinite _) hβ ∈
      (SU2Lattice.RepBasis.system ρ (normCoupling ρ hρ) Λ).physical :=
  spinVector_mem_physical o _ hρ (normCoupling ρ hρ) (fun _ ↦ SU2Fermion.matter ρ)
    (fun _ ↦ basisMatrix_fermion hρ) _ hβ

/-- The state with fermions for the gauge group `SU(2)` itself. -/
theorem fermionVector_mem_physical_SU2 (α : V → ℕ → ℕ → ℕ → ℕ → Fin 3 → ℕ → ℕ → ℂ)
    (hβ : ∀ e, (support (β e)).Finite) :
    spinVector o α (fun _ ↦ fermionBasis) (fun _ ↦ Set.toFinite _) hβ ∈
      (SU2Lattice.RepBasis.system fundamentalRep
        (normCoupling fundamentalRep fun g ↦ g.property.2) Λ).physical :=
  fermionVector_mem_physical o _ α hβ

/-- The matter of the pure gauge theory: one state of spin zero. -/
abbrev pureSpins : Unit → ℕ :=
  fun _ ↦ 0

/-- The basis `|0 0⟩` of the matter of the pure gauge theory. -/
def pureBasis : Module.Basis (SpinBasis pureSpins) ℂ (Unit →₀ ℂ) :=
  Finsupp.basisSingleOne.reindex
    { toFun := fun _ ↦ ⟨(), (0 : Fin 1)⟩
      invFun := fun _ ↦ ()
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ congrArg (Sigma.mk ()) (Subsingleton.elim (α := Fin 1) _ _) }

theorem basisMatrix_pure (g : G) :
    basisMatrix pureBasis
        ((Matter.trivial ρ (Module.End ℂ (Unit →₀ ℂ))).charge g : Module.End ℂ (Unit →₀ ℂ)) =
      spinMatrix ρ pureSpins g := by
  ext ⟨_, a⟩ ⟨_, b⟩
  obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) a 0
  obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) b 0
  rw [spinMatrix_apply_same]
  refine Eq.trans ?_ (congrFun (congrFun (wigner_zero (ρ g)) 0) 0).symm
  refine Eq.trans ?_ (one_apply_eq (α := ℂ) (0 : Fin 1)).symm
  simp [basisMatrix, pureBasis, Matter.trivial]

include hρ in
/-- **The `SU(2)` state without matter lies in the physical subspace of the pure gauge theory**
with all spins on every link. Source: arXiv:1511.08426, `CGtensor` (lines 325–331) with
`j_p = 0`. -/
theorem pureVector_mem_physical (C : LGT.RepBasis.Coupling (irrep ρ) ρ)
    (α : V → ℕ → ℕ → ℕ → ℕ → Unit → ℕ → ℕ → ℂ) (hβ : ∀ e, (support (β e)).Finite) :
    spinVector o α (fun _ ↦ pureBasis) (fun _ ↦ Set.toFinite _) hβ ∈
      (LGT.RepBasis.pureSystem C Λ).physical :=
  spinVector_mem_physical o _ hρ C (fun _ ↦ Matter.trivial ρ _) (fun _ ↦ basisMatrix_pure) _ hβ

/-- The spins of a matter site with the states `|j m n⟩` of a link, on which the gauge group acts
on `n`: every spin `j`, with `2j + 1` copies labelled by `m`. -/
abbrev copySpins (x : SpinBasis allSpins) : ℕ :=
  x.1

theorem finite_copySpins_le (N : ℕ) : {x | copySpins x ≤ N}.Finite :=
  ((Set.finite_Iic N).biUnion fun J _ ↦ finite_sector (s := allSpins) J).subset fun x hx ↦
    Set.mem_biUnion (x := x.1) hx rfl

/-- The basis `|j n⟩`, with copies labelled by `m`, of a matter site with the states of a link. -/
def allSpinBasis : Module.Basis (SpinBasis copySpins) ℂ
    (LGT.RepBasis.Space fun k : ℕ ↦ Fin (k + 1)) :=
  linkBasis.reindex
    { toFun := fun t ↦ ⟨⟨t.1, t.2.1⟩, t.2.2⟩
      invFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The right translations act on the states of a link by the Wigner matrices of all spins. -/
theorem basisMatrix_allSpin (C : LGT.RepBasis.Coupling (irrep ρ) ρ) (i : Fin 2) (g : G) :
    basisMatrix allSpinBasis ((C.gaugeLink.toMatter i).charge g : Module.End ℂ _) =
      spinMatrix ρ copySpins g := by
  ext ⟨⟨K, a⟩, b⟩ ⟨⟨K', a'⟩, b'⟩
  have h : basisMatrix allSpinBasis ((C.gaugeLink.toMatter i).charge g : Module.End ℂ _)
      ⟨⟨K, a⟩, b⟩ ⟨⟨K', a'⟩, b'⟩ =
        basisMatrix linkBasis (C.gaugeLink.right g : Module.End ℂ _) ⟨K, a, b⟩ ⟨K', a', b'⟩ := by
    simp [basisMatrix, allSpinBasis]
  rw [h, basisMatrix_link_right]
  change (1 : Matrix (SpinBasis allSpins) (SpinBasis allSpins) ℂ) ⟨K, a⟩ ⟨K', a'⟩ *
      spinMatrix ρ allSpins g ⟨K, b⟩ ⟨K', b'⟩ = _
  by_cases hK : (⟨K, a⟩ : SpinBasis allSpins) = ⟨K', a'⟩
  · cases hK
    rw [one_apply_eq, one_mul]
    exact (spinMatrix_apply_same (s := allSpins) g K b b').trans
      (spinMatrix_apply_same (s := copySpins) g ⟨K, a⟩ b b').symm
  · rw [one_apply_ne hK, zero_mul, spinMatrix_apply_ne g _ _ hK]

include hρ in
/-- **The `SU(2)` state with matter of all spins lies in the physical subspace**: the matter site
has the states and the gauge action of `LGT.GaugeLink.toMatter`, with every spin `j_p`, so neither
the links nor the matter are truncated. Source: arXiv:1511.08426, `CGtensor` (lines 325–331). -/
theorem allSpinVector_mem_physical (C : LGT.RepBasis.Coupling (irrep ρ) ρ) (i : Fin 2)
    (α : V → ℕ → ℕ → ℕ → ℕ → SpinBasis allSpins → ℕ → ℕ → ℂ)
    (hβ : ∀ e, (support (β e)).Finite) :
    spinVector o α (fun _ ↦ allSpinBasis) finite_copySpins_le hβ ∈
      (LGT.RepBasis.matterSystem C Λ fun _ ↦ C.gaugeLink.toMatter i).physical :=
  spinVector_mem_physical o _ hρ C (fun _ ↦ C.gaugeLink.toMatter i)
    (fun _ ↦ basisMatrix_allSpin C i) _ hβ

end Matter

end SU2CG

end PEPS

end LGT

end
