/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.RepresentationBasisL2
import LGTLean.Examples.PEPS.SU2Untruncated
import LGTLean.Examples.PEPS.SU2VertexNorm

/-!
# Normalizable `SU(2)` gauge-invariant PEPS with all spins

The `SU(2)` state of Zohar and Burrello with all spins on the links and on the virtual legs
(`LGT.PEPS.SU2CG.spinState`), as a vector of the Hilbert space of square-summable functions of the
configurations `|j_p m_p⟩` of the matter and `|j m n⟩` of the links. Spins are written doubled,
`J = 2j`.

* **The norm.** At fixed spins of the links and of the matter the magnetic numbers `m` and `n` of a
  link are independent, `m` at its source and `n` at its target, so the sum over them factors into
  the norms of the vertex tensors (`LGT.PEPS.SU2CG.vertexNormSq`). The state is normalizable exactly
  when

  `Σ_{(J_e), (j_p)} Π_e |β_e^{J_e}|² Π_v Σ_{J₁ J₂} (J₂ + 1) |α_v^{j_p J₁ J₂}|² < ∞`,

  over the spins allowed by the triangle rules, and this is its squared norm
  (`LGT.PEPS.SU2CG.memℓp_spinState_iff`, `LGT.PEPS.SU2CG.norm_sq_spinL2`).
* **A sufficient condition.** If the weights `α` are bounded, the matter carries finitely many
  spins, and `Σ_J (J + 1) |β_e^J|² < ∞` for every link, the state is normalizable
  (`LGT.PEPS.SU2CG.memℓp_spinState`).
* A normalizable state is fixed by every gauge transformation, for the unitary representation of
  the gauge group on the Hilbert space (`LGT.PEPS.SU2CG.spinL2_mem_physicalL2`). On the vectors
  with finitely many nonzero coefficients this is the representation of the gauge system with the
  untruncated link in the representation basis (`LGT.PEPS.SU2CG.gaugeL2_toL2`), and for link weights
  of finite support the state is the image of the vector of the algebraic theory
  (`LGT.PEPS.SU2CG.toL2_spinVector`).
* For `α = 1` and `β_e^J = q^J` with `0 < q < 1` the state is a nonzero physical vector with
  infinitely many nonzero coefficients (`LGT.PEPS.SU2CG.exists_normalizable`).

The gauge group is any group mapped to the unitary `2 × 2` matrices of determinant one, such as
`SU(2)` itself. The lattice is any finite lattice with two incoming and two outgoing links at every
vertex, as in `LGTLean/Examples/PEPS/SU2Untruncated.lean`.

Source: Zohar and Burrello, arXiv:1511.08426, `CGtensor` (lines 325–331), `eqBten2`
(lines 434–437), `Lsym` (lines 341–345). The source does not discuss normalizability; see
`docs/paper-gaps/zb15_finite_alphabets.tex`.
-/

open scoped TensorProduct Kronecker lp
open TNLean.Network.DependentBondNetwork Function Matrix LGT.SU2Irreps

noncomputable section

namespace LGT

namespace PEPS

namespace SU2CG

/-! ### Sums over the configurations with given spins -/

section LegSum

variable {V E : Type*} {Λ : Lattice V E} (o : LegOrder Λ) (v : V)

/-- The legs at a vertex: two at the targets of their links and two at the sources. -/
private def legEquiv : Fin 2 ⊕ Fin 2 ≃ IncidentEndpoint Λ.src Λ.dst v :=
  (Equiv.sumCongr (o.inLeg v) (o.outLeg v)).trans (Equiv.sumCompl _)

/-- Four labels on the legs at a vertex, as a configuration of the legs. -/
private def fourLegs (Y : IncidentEndpoint Λ.src Λ.dst v → Type*) :
    ((Y (o.inLeg v 0).val × Y (o.inLeg v 1).val) × (Y (o.outLeg v 0).val × Y (o.outLeg v 1).val)) ≃
      (∀ q, Y q) :=
  (((piFinTwoEquiv fun a ↦ Y (o.inLeg v a).val).prodCongr
    (piFinTwoEquiv fun a ↦ Y (o.outLeg v a).val)).symm.trans
      (Equiv.sumPiEquivProdPi fun a ↦ Y (legEquiv o v a)).symm).trans
        (Equiv.piCongrLeft Y (legEquiv o v))

variable {Y : IncidentEndpoint Λ.src Λ.dst v → Type*}
  (y : (Y (o.inLeg v 0).val × Y (o.inLeg v 1).val) × (Y (o.outLeg v 0).val × Y (o.outLeg v 1).val))

private theorem fourLegs_apply_legEquiv (a : Fin 2 ⊕ Fin 2) :
    fourLegs o v Y y (legEquiv o v a) = (Equiv.sumPiEquivProdPi fun a ↦ Y (legEquiv o v a)).symm
      (((piFinTwoEquiv fun a ↦ Y (o.inLeg v a).val).prodCongr
        (piFinTwoEquiv fun a ↦ Y (o.outLeg v a).val)).symm y) a :=
  Equiv.piCongrLeft_apply_apply Y (legEquiv o v) _ a

private theorem fourLegs_l : fourLegs o v Y y (o.inLeg v 0).val = y.1.1 :=
  fourLegs_apply_legEquiv o v y (Sum.inl 0)

private theorem fourLegs_d : fourLegs o v Y y (o.inLeg v 1).val = y.1.2 :=
  fourLegs_apply_legEquiv o v y (Sum.inl 1)

private theorem fourLegs_r : fourLegs o v Y y (o.outLeg v 0).val = y.2.1 :=
  fourLegs_apply_legEquiv o v y (Sum.inr 0)

private theorem fourLegs_u : fourLegs o v Y y (o.outLeg v 1).val = y.2.2 :=
  fourLegs_apply_legEquiv o v y (Sum.inr 1)

end LegSum

section Norm

variable {V E : Type*} [Fintype V] [Fintype E] {Λ : Lattice V E} (o : LegOrder Λ) {ιP : Type*}
  (sP : ιP → ℕ) (α : V → ℕ → ℕ → ℕ → ℕ → ιP → ℕ → ℕ → ℂ) (β : E → ℕ → ℂ)

/-- **The squared norm of the part of the state with given spins** `J_e` of the links and labels
`i_v` of the irreducible representations of the matter: the product of `|β_e^{J_e}|²` over the
links and of the squared norms of the vertex tensors at these spins. -/
def spinWeight (x : (V → ιP) × (E → ℕ)) : ℝ :=
  (∏ e, ‖β e (x.2 e)‖ ^ 2) * ∏ v, vertexNormSq
    (α v (x.2 (o.inLeg v 0).val.val.1) (x.2 (o.outLeg v 0).val.val.1) (x.2 (o.outLeg v 1).val.val.1)
      (x.2 (o.inLeg v 1).val.val.1) (x.1 v))
    (x.2 (o.inLeg v 0).val.val.1) (x.2 (o.inLeg v 1).val.val.1) (x.2 (o.outLeg v 0).val.val.1)
    (x.2 (o.outLeg v 1).val.val.1) (sP (x.1 v))

theorem spinWeight_nonneg (x : (V → ιP) × (E → ℕ)) : 0 ≤ spinWeight o sP α β x :=
  mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ vertexNormSq_nonneg ..)

/-- A configuration of the matter and the links as the spins together with the magnetic numbers;
those of the links are labels of the two ends of every link. -/
private def spinConfigEquiv :
    (Σ x : (V → ιP) × (E → ℕ), ((v : V) → Fin (sP (x.1 v) + 1)) ×
      EndpointConfig fun e ↦ Fin (x.2 e + 1)) ≃
      (V → SpinBasis sP) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) where
  toFun c := (fun v ↦ ⟨c.1.1 v, c.2.1 v⟩, fun e ↦ ⟨c.1.2 e, c.2.2 (e, false), c.2.2 (e, true)⟩)
  invFun q := ⟨(fun v ↦ (q.1 v).1, fun e ↦ (q.2 e).1), fun v ↦ (q.1 v).2,
    fun p ↦ if p.2 then (q.2 p.1).2.2 else (q.2 p.1).2.1⟩
  left_inv := by
    rintro ⟨x, m, b⟩
    refine congrArg (Sigma.mk x) (Prod.ext rfl (funext ?_))
    rintro ⟨e, _ | _⟩ <;> rfl
  right_inv _ := rfl

omit [Fintype V] in
/-- The norm of the vertex tensor at given spins `J` of the links, with the sum over the magnetic
numbers of the legs written over the configurations of the legs. -/
private theorem sum_norm_sq_cgTensor_leg [DecidableEq V] [DecidableEq E] (v : V) (J : E → ℕ)
    (i : ιP) :
    ∑ m : Fin (sP i + 1), ∑ ξ : LocalConfig Λ.src Λ.dst (fun e ↦ Fin (J e + 1)) v,
        ‖cgTensor o allSpins sP α v (fun q ↦ ⟨J q.val.1, ξ q⟩) ⟨i, m⟩‖ ^ 2 =
      vertexNormSq (α v (J (o.inLeg v 0).val.val.1) (J (o.outLeg v 0).val.val.1)
          (J (o.outLeg v 1).val.val.1) (J (o.inLeg v 1).val.val.1) i)
        (J (o.inLeg v 0).val.val.1) (J (o.inLeg v 1).val.val.1) (J (o.outLeg v 0).val.val.1)
        (J (o.outLeg v 1).val.val.1) (sP i) := by
  let Y : IncidentEndpoint Λ.src Λ.dst v → Type := fun q ↦ Fin (J q.val.1 + 1)
  refine Eq.trans (Finset.sum_congr rfl fun m _ ↦ ?_) (sum_norm_sq_cgTensor o allSpins sP α v
    (J (o.inLeg v 0).val.val.1) (J (o.inLeg v 1).val.val.1) (J (o.outLeg v 0).val.val.1)
    (J (o.outLeg v 1).val.val.1) i
    (η := fun a b c e q ↦ ⟨J q.val.1, fourLegs o v Y ((a, b), c, e) q⟩)
    (fun a b c e ↦ Sigma.ext rfl (heq_of_eq (fourLegs_l (Y := Y) o v ((a, b), c, e))))
    (fun a b c e ↦ Sigma.ext rfl (heq_of_eq (fourLegs_d (Y := Y) o v ((a, b), c, e))))
    (fun a b c e ↦ Sigma.ext rfl (heq_of_eq (fourLegs_r (Y := Y) o v ((a, b), c, e))))
    (fun a b c e ↦ Sigma.ext rfl (heq_of_eq (fourLegs_u (Y := Y) o v ((a, b), c, e)))))
  refine ((fourLegs o v Y).sum_comp
    fun ξ ↦ ‖cgTensor o allSpins sP α v (fun q ↦ ⟨J q.val.1, ξ q⟩) ⟨i, m⟩‖ ^ 2).symm.trans ?_
  simp only [Fintype.sum_prod_type]
  rfl

/-- **The sum over the magnetic numbers** at fixed spins is the product of the norms of the vertex
tensors: the two magnetic numbers of a link belong to different vertex tensors. -/
private theorem sum_norm_sq_spinConfig [DecidableEq V] [DecidableEq E] (x : (V → ιP) × (E → ℕ)) :
    ∑ y, ‖spinState o sP α β (spinConfigEquiv sP ⟨x, y⟩).1 (spinConfigEquiv sP ⟨x, y⟩).2‖ ^ 2 =
      spinWeight o sP α β x := by
  obtain ⟨i, J⟩ := x
  let F : (v : V) → LocalConfig Λ.src Λ.dst (fun e ↦ Fin (J e + 1)) v → Fin (sP (i v) + 1) → ℝ :=
    fun v ξ m ↦ ‖cgTensor o allSpins sP α v (fun q ↦ ⟨J q.val.1, ξ q⟩) ⟨i v, m⟩‖ ^ 2
  have hcoef : ∀ y : ((v : V) → Fin (sP (i v) + 1)) × EndpointConfig fun e ↦ Fin (J e + 1),
      ‖spinState o sP α β (spinConfigEquiv sP ⟨(i, J), y⟩).1
        (spinConfigEquiv sP ⟨(i, J), y⟩).2‖ ^ 2 =
      (∏ e, ‖β e (J e)‖ ^ 2) *
        ∏ v, F v (endpointSiteEquiv Λ.src Λ.dst (fun e ↦ Fin (J e + 1)) y.2 v) (y.1 v) := by
    rintro ⟨m, b⟩
    rw [spinState_apply, norm_mul, norm_prod, norm_prod, mul_pow, ← Finset.prod_pow,
      ← Finset.prod_pow]
    refine congrArg (fun y : ℝ ↦ (∏ e, ‖β e (J e)‖ ^ 2) * y) ?_
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hη : RepBasis.pairConfig Λ (fun e ↦ linkPair ((spinConfigEquiv sP ⟨(i, J), m, b⟩).2 e)) v =
        fun q ↦ (⟨J q.val.1, b q.val⟩ : SpinBasis allSpins) := funext fun q ↦ by
      obtain ⟨⟨e, c⟩, hq⟩ := q
      cases c <;> rfl
    rw [hη]
    rfl
  simp only [hcoef]
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  unfold spinWeight
  refine congrArg (fun y : ℝ ↦ (∏ e, ‖β e (J e)‖ ^ 2) * y) ?_
  simp only [← sum_norm_sq_cgTensor_leg o sP α _ J]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Fintype.prod_sum]
  exact (endpointSiteEquiv Λ.src Λ.dst fun e ↦ Fin (J e + 1)).sum_comp
    fun ξ ↦ ∏ v, F v (ξ v) (m v)

/-- **The `SU(2)` state is normalizable exactly when the sum over the spins of the squared norms of
its parts with given spins is finite.** -/
theorem memℓp_spinState_iff :
    Memℓp (fun q : (V → SpinBasis sP) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) ↦
      spinState o sP α β q.1 q.2) 2 ↔ Summable (spinWeight o sP α β) := by
  classical
  rw [LGT.FluxTail.memℓp_two_iff, ← (spinConfigEquiv sP).summable_iff,
    summable_sigma_of_nonneg fun _ ↦ by simp only [Function.comp_apply]; positivity]
  simp only [Function.comp_apply, tsum_fintype, sum_norm_sq_spinConfig]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun _ ↦ (hasSum_fintype _).summable, h⟩⟩

/-- **The normalizable `SU(2)` state** as a vector of the Hilbert space of the configurations of
the matter and the links, with all spins. Source: arXiv:1511.08426, `CGtensor` (lines 325–331) and
`eqBten2` (lines 434–437). -/
def spinL2 (h : Memℓp (fun q : (V → SpinBasis sP) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) ↦
    spinState o sP α β q.1 q.2) 2) :
    ℓ²((V → SpinBasis sP) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)), ℂ) :=
  l2State (spinState o sP α β) h

/-- **The squared norm of the `SU(2)` state** is the sum over the spins of the links and of the
matter of `Π_e |β_e^{J_e}|² Π_v Σ_{J₁ J₂} (J₂ + 1) |α_v^{j_p J₁ J₂}|²`. -/
theorem norm_sq_spinL2
    (h : Memℓp (fun q : (V → SpinBasis sP) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) ↦
      spinState o sP α β q.1 q.2) 2) :
    ‖spinL2 o sP α β h‖ ^ 2 = ∑' x, spinWeight o sP α β x := by
  classical
  have hs := (spinConfigEquiv sP).summable_iff.mpr (LGT.FluxTail.memℓp_two_iff.mp h)
  rw [← LGT.FluxTail.tsum_norm_sq, ← (spinConfigEquiv sP).tsum_eq]
  refine (Summable.tsum_sigma hs).trans ?_
  refine tsum_congr fun x ↦ ?_
  rw [tsum_fintype]
  exact sum_norm_sq_spinConfig o sP α β x

/-- The product over the vertices of the dimensions of the representations on the two outgoing legs
is the product over the links of the dimensions of their representations. -/
private theorem prod_outLeg (J : E → ℕ) :
    ∏ v, (((J (o.outLeg v 0).val.val.1 : ℝ) + 1) * ((J (o.outLeg v 1).val.val.1 : ℝ) + 1)) =
      ∏ e, ((J e : ℝ) + 1) := by
  classical
  refine Eq.trans (Finset.prod_congr rfl fun v _ ↦ ?_)
    ((prod_incident_eq_prod_edge Λ.src Λ.dst
      fun p ↦ if p.2 = true then (1 : ℝ) else (J p.1 : ℝ) + 1).trans (by simp))
  rw [← (legEquiv o v).prod_comp, Fintype.prod_sum_type]
  have hin : ∀ a, ((legEquiv o v (Sum.inl a)).val.2 = true) := fun a ↦ (o.inLeg v a).property
  have hout : ∀ a, ¬((legEquiv o v (Sum.inr a)).val.2 = true) := fun a ↦ (o.outLeg v a).property
  simp only [hin, hout, ite_true, Finset.prod_const_one, one_mul, Fin.prod_univ_two]
  rfl

variable {α β}

/-- **A sufficient condition for a normalizable `SU(2)` state**: bounded weights `α` of the
vertices, finitely many irreducible representations of the matter, and
`Σ_J (J + 1) |β_e^J|² < ∞` for the weights of every link, `J = 2j` running over all doubled
spins. -/
theorem memℓp_spinState [Finite ιP] {C : V → ℝ}
    (hα : ∀ v a b c d p J₁ J₂, ‖α v a b c d p J₁ J₂‖ ≤ C v)
    (hβ : ∀ e, Summable fun J : ℕ ↦ ((J : ℝ) + 1) * ‖β e J‖ ^ 2) :
    Memℓp (fun q : (V → SpinBasis sP) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) ↦
      spinState o sP α β q.1 q.2) 2 := by
  classical
  obtain ⟨S, hS⟩ : ∃ S, ∀ i, sP i ≤ S := by
    obtain ⟨S, hS⟩ := (Set.finite_range sP).bddAbove
    exact ⟨S, fun i ↦ hS ⟨i, rfl⟩⟩
  have h1 : Summable fun _ : V → ιP ↦ ∏ v, C v ^ 2 * ((S : ℝ) + 1) :=
    Summable.of_finite
  have h2 : Summable fun J : E → ℕ ↦ ∏ e, (((J e : ℝ) + 1) * ‖β e (J e)‖ ^ 2) :=
    summable_prod_pi (f := fun e (J : ℕ) ↦ ((J : ℝ) + 1) * ‖β e J‖ ^ 2) (fun _ _ ↦ by positivity) hβ
  refine (memℓp_spinState_iff o sP α β).mpr (Summable.of_nonneg_of_le (spinWeight_nonneg o sP α β)
    (fun x ↦ ?_) (h1.mul_of_nonneg h2 (fun _ ↦ by positivity) fun _ ↦ by positivity))
  calc spinWeight o sP α β x
      ≤ (∏ e, ‖β e (x.2 e)‖ ^ 2) * ∏ v, (C v ^ 2 * ((S : ℝ) + 1) *
          (((x.2 (o.outLeg v 0).val.val.1 : ℝ) + 1) *
            ((x.2 (o.outLeg v 1).val.val.1 : ℝ) + 1))) := by
        unfold spinWeight
        gcongr with v
        · exact fun v _ ↦ vertexNormSq_nonneg ..
        · refine (vertexNormSq_le (hα v _ _ _ _ _) _ _ _ _ _).trans ?_
          gcongr
          exact hS _
    _ = (∏ v, C v ^ 2 * ((S : ℝ) + 1)) * ∏ e, (((x.2 e : ℝ) + 1) * ‖β e (x.2 e)‖ ^ 2) := by
        rw [Finset.prod_mul_distrib, prod_outLeg,
          Finset.prod_mul_distrib (f := fun e ↦ (x.2 e : ℝ) + 1)]
        ring

variable {sP}

/-- The state is a nonzero vector if for one doubled spin `J` the weights `β^J` of the links do not
vanish, nor the weights `α` with `J` on the four legs, the intermediate spins at their maximum `2J`
and spin zero of the matter. -/
theorem spinL2_ne_zero
    (h : Memℓp (fun q : (V → SpinBasis sP) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) ↦
      spinState o sP α β q.1 q.2) 2) (J : ℕ) (hβ : ∀ e, β e J ≠ 0) {p : V → ιP}
    (hp : ∀ v, sP (p v) = 0) (hα : ∀ v, α v J J J J (p v) (J + J) (J + J) ≠ 0) :
    spinL2 o sP α β h ≠ 0 :=
  (l2State_eq_zero_iff h).not.mpr (spinState_ne_zero o J hβ hp hα)

end Norm

/-! ### The unitary representation of the gauge group -/

section Unitary

variable {G : Type*} [Group G] {ρ : G →* Matrix (Fin 2) (Fin 2) ℂ}
  (hU : ∀ g, ρ g ∈ Matrix.unitaryGroup (Fin 2) ℂ) {ι : Type*} [DecidableEq ι] (s : ι → ℕ)

include hU in
theorem conjTranspose_spinMatrix (g : G) : (spinMatrix ρ s g)ᴴ = spinMatrix ρ s g⁻¹ := by
  rw [spinMatrix, spinMatrix, blockDiagonal'_conjTranspose]
  apply congrArg Matrix.blockDiagonal'
  funext i
  have h1 := Matrix.mem_unitaryGroup_iff'.mp (wigner_mem_unitaryGroup (s i) (hU g))
  have h2 : wigner (s i) (ρ g) * wigner (s i) (ρ g⁻¹) = 1 := by
    rw [← wigner_mul, ← map_mul, mul_inv_cancel, map_one, wigner_one]
  exact left_inv_eq_right_inv h1 h2

/-- **The unitary representation** `⊕_i D^{s i}(ρ g)` on any family of spins, such as all spins.
Source: arXiv:1511.08426, the Wigner matrices `D^j(g)` of lines 282–285. -/
def spinUnitary : G →* RowFiniteUnitary (SpinBasis s) :=
  RowFiniteUnitary.ofHom (spinMatrix ρ s)
    (RepBasis.rowFinite_of_preserves finite_sector fun g ↦ preservesLabels_spinMatrix g)
    spinMatrix_one finMul_spinMatrix (conjTranspose_spinMatrix hU s)

@[simp]
theorem matrix_spinUnitary (g : G) : (spinUnitary hU s g).matrix = spinMatrix ρ s g :=
  rfl

/-- The states `|j m n⟩` of a link are the pairs of states `|j m⟩`, `|j n⟩` of one spin. -/
theorem mem_range_linkPair_iff (x : SpinBasis allSpins × SpinBasis allSpins) :
    x ∈ Set.range linkPair ↔ x.1.1 = x.2.1 := by
  refine ⟨?_, fun h ↦ mem_range_linkPair x.1 x.2 h⟩
  rintro ⟨t, rfl⟩
  rfl

/-- **The left translations of the link space** `⊕_j V_j ⊗ V_j^*`, all spins, in the basis
`|j m n⟩`: the unitary representation `D^j(g⁻¹)ᵀ ⊗ 1`. -/
def leftTranslation : G →* RowFiniteUnitary (Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) :=
  RepBasis.leftUnitary (spinUnitary hU allSpins) linkPair_injective mem_range_linkPair_iff
    fun g ↦ preservesLabels_spinMatrix g

/-- **The right translations of the link space** `⊕_j V_j ⊗ V_j^*`, all spins, in the basis
`|j m n⟩`: the unitary representation `1 ⊗ D^j(g)`. -/
def rightTranslation : G →* RowFiniteUnitary (Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) :=
  RepBasis.rightUnitary (spinUnitary hU allSpins) linkPair_injective mem_range_linkPair_iff
    fun g ↦ preservesLabels_spinMatrix g

theorem commute_leftTranslation_rightTranslation (g h : G) :
    Commute (leftTranslation hU g) (rightTranslation hU h) :=
  RepBasis.commute_leftUnitary_rightUnitary _ _ _ _ g h

end Unitary

section Gauge

variable {V E : Type*} [Fintype V] [Fintype E] {Λ : Lattice V E} (o : LegOrder Λ) {ιP : Type*}
  [DecidableEq ιP] {sP : ιP → ℕ} {α : V → ℕ → ℕ → ℕ → ℕ → ιP → ℕ → ℕ → ℂ} {β : E → ℕ → ℂ}
  {G : Type*} [Group G] {ρ : G →* Matrix (Fin 2) (Fin 2) ℂ}
  (hU : ∀ g, ρ g ∈ Matrix.unitaryGroup (Fin 2) ℂ)

variable (Λ sP) in
/-- **The unitary representation of the gauge group** on the Hilbert space of the matter with the
spins `sP` and of the links with all spins: the matter transforms by `D^{j_p}(g)`, and a link by
`D^j(g⁻¹)ᵀ` on `m` at its source and `D^j(g)` on `n` at its target. Source: arXiv:1511.08426,
`GaussOp`, lines 393–400. -/
abbrev spinGauge : (V → G) →*
    (ℓ²((V → SpinBasis sP) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)), ℂ) ≃ₗᵢ[ℂ]
      ℓ²((V → SpinBasis sP) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)), ℂ)) :=
  gaugeL2 Λ (fun _ ↦ spinUnitary hU sP) (fun _ ↦ leftTranslation hU)
    (fun _ ↦ rightTranslation hU) fun _ ↦ commute_leftTranslation_rightTranslation hU

variable (Λ sP) in
/-- The physical subspace of the Hilbert space of the matter with the spins `sP` and of the links
with all spins. -/
abbrev spinPhysical :
    Submodule ℂ ℓ²((V → SpinBasis sP) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)), ℂ) :=
  physicalL2 Λ (fun _ ↦ spinUnitary hU sP) (fun _ ↦ leftTranslation hU)
    (fun _ ↦ rightTranslation hU) fun _ ↦ commute_leftTranslation_rightTranslation hU

/-- **The normalizable `SU(2)` state is a physical vector of the Hilbert space**, for every gauge
group mapped to the unitary `2 × 2` matrices of determinant one. Source: arXiv:1511.08426, `Lsym`
(lines 341–345), `CGtensor` (lines 325–331) and `eqBten2` (lines 434–437). -/
theorem spinL2_mem_physicalL2 (hρ : ∀ g, (ρ g).det = 1)
    (h : Memℓp (fun q : (V → SpinBasis sP) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) ↦
      spinState o sP α β q.1 q.2) 2) :
    spinL2 o sP α β h ∈ spinPhysical Λ sP hU :=
  (l2State_mem_physicalL2_iff Λ _ _ _ _ h).mpr (spinState_invariant o sP α β hρ)

/-! ### Agreement with the algebraic theory -/

variable {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  (bM : (v : V) → Module.Basis (SpinBasis sP) ℂ (MM v))

/-- The coefficients of the vectors of the algebraic state space in the basis of the states
`|j_p m_p⟩` of the matter and `|j m n⟩` of the links, as square-summable functions. -/
abbrev spinToL2 : LGT.RepBasis.MatterSpace (fun k : ℕ ↦ Fin (k + 1)) E MM →ₗ[ℂ]
    ℓ²((V → SpinBasis sP) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)), ℂ) :=
  toL2 (productBasis bM fun _ ↦ linkBasis)

omit [DecidableEq ιP] in
/-- **For link weights of finite support** the normalizable state is the image of the vector of the
algebraic theory. -/
theorem toL2_spinVector (hsP : ∀ N, {i | sP i ≤ N}.Finite) (hβ : ∀ e, (support (β e)).Finite) :
    spinToL2 bM (spinVector o α bM hsP hβ) =
      spinL2 o sP α β (memℓp_two_of_finite (finite_support_spinState o hsP hβ)) :=
  toL2_basisState _ _ _

/-- **The unitary gauge transformations extend those of the gauge system** with the untruncated
link in the representation basis and any matter whose charge is given by the Wigner matrices in the
basis `bM`. -/
theorem gaugeL2_toL2 [DecidableEq V] [DecidableEq E] (C : LGT.RepBasis.Coupling (irrep ρ) ρ)
    (matter : ∀ v, Matter ρ (Module.End ℂ (MM v)))
    (hM : ∀ v g, basisMatrix (bM v) ((matter v).charge g : Module.End ℂ (MM v)) =
      spinMatrix ρ sP g)
    (k : V → G) (u : LGT.RepBasis.MatterSpace (fun k : ℕ ↦ Fin (k + 1)) E MM) :
    spinGauge Λ sP hU k (spinToL2 bM u) =
      spinToL2 bM (((LGT.RepBasis.matterSystem C Λ matter).gauge k : Module.End ℂ _) u) :=
  PEPS.gaugeL2_toL2 Λ _ _ _ _ bM _ hM (fun _ ↦ basisMatrix_link_left C)
    (fun _ ↦ basisMatrix_link_right C) k u

end Gauge

/-! ### A normalizable state with infinitely many nonzero coefficients -/

section Example

variable {V E : Type*} [Fintype V] [Fintype E] {Λ : Lattice V E} (o : LegOrder Λ)

/-- The weights `q^J` satisfy the condition of `LGT.PEPS.SU2CG.memℓp_spinState` for
`0 ≤ q < 1`. -/
theorem summable_geometricWeight {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    Summable fun J : ℕ ↦ ((J : ℝ) + 1) * ‖((q ^ J : ℝ) : ℂ)‖ ^ 2 := by
  have h2 : ‖q ^ 2‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_lt_one₀ h0 h1 two_ne_zero
  have h := (summable_pow_mul_geometric_of_norm_lt_one 1 h2).add
    (summable_geometric_of_norm_lt_one h2)
  refine h.congr fun J ↦ ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), pow_one, ← pow_mul, ← pow_mul,
    mul_comm J 2]
  ring

/-- **A normalizable `SU(2)` state with infinitely many nonzero coefficients**: with the weights
`α = 1` at the vertices and `β_e^J = q^J` on the links, `J = 2j` and `0 < q < 1`, the coefficients
are square summable and infinitely many of them are nonzero, and the state is a nonzero vector
fixed by every gauge transformation. The lattice is any finite lattice with a link and with two
incoming and two outgoing links at every vertex; the matter has finitely many irreducible
representations, one of them trivial, such as two-colour fermions
(`LGT.PEPS.SU2CG.fermionSpins`) or no matter (`LGT.PEPS.SU2CG.pureSpins`). -/
theorem exists_normalizable [Nonempty E] {ιP : Type*} [Finite ιP] [DecidableEq ιP] {sP : ιP → ℕ}
    {i₀ : ιP} (hi₀ : sP i₀ = 0) {q : ℝ} (h0 : 0 < q) (h1 : q < 1) {G : Type*} [Group G]
    {ρ : G →* Matrix (Fin 2) (Fin 2) ℂ} (hU : ∀ g, ρ g ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hρ : ∀ g, (ρ g).det = 1) :
    ∃ h : Memℓp (fun p : (V → SpinBasis sP) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) ↦
        spinState o sP (fun _ _ _ _ _ _ _ _ ↦ 1) (fun _ J ↦ ((q ^ J : ℝ) : ℂ)) p.1 p.2) 2,
      spinL2 o sP _ _ h ∈ spinPhysical Λ sP hU ∧ spinL2 o sP _ _ h ≠ 0 ∧
        (support (spinL2 o sP _ _ h)).Infinite := by
  have hq : ∀ J : ℕ, ((q ^ J : ℝ) : ℂ) ≠ 0 := fun J ↦
    Complex.ofReal_ne_zero.mpr (pow_pos h0 _).ne'
  refine ⟨memℓp_spinState o sP (C := fun _ ↦ 1) (fun _ _ _ _ _ _ _ _ ↦ by simp)
    fun _ ↦ summable_geometricWeight h0.le h1, spinL2_mem_physicalL2 o hU hρ _,
    spinL2_ne_zero o _ 0 (fun _ ↦ hq 0) (p := fun _ ↦ i₀) (fun _ ↦ hi₀) fun _ ↦ one_ne_zero, ?_⟩
  exact infinite_support_spinState o (S := Set.univ) Set.infinite_univ (fun _ J _ ↦ hq J)
    (p := fun _ ↦ i₀) (fun _ ↦ hi₀) fun _ _ _ ↦ one_ne_zero

end Example

end SU2CG

end PEPS

end LGT

end
