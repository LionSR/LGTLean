/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.Fermionic.RowTransfer
import LGTLean.States.PEPS.Fermionic.TransferGauge
import Mathlib.RepresentationTheory.Basic

/-!
# The gauge covariance of the row operator

The relations of one link and one vertex (`LGTLean/States/PEPS/Fermionic/TransferGauge.lean`) are
composed to relations of the row operator `𝒯(𝒢)` of a gauged fermionic projected entangled pair
state (`LGTLean/States/PEPS/Fermionic/Unroll.lean`) and of its averages. All representations are
unitary, and the observables of the vertices are invariant.

* **Gauge transformations of the vertices.** Let `θ(κ)` be the action of a gauge transformation
  `κ : X → G` on all modes of the row, and `Ad θ(κ)` the conjugation by it
  (`LGT.FermionicPEPS.rowGauge`). Then `𝒯(κ·𝒢) Ad θ(κ) = Ad θ(κ) 𝒯(𝒢)`
  (`LGT.FermionicPEPS.rowTransfer_gaugeAct`).
* **Transformations at the sources of the links of the cut.** Let `V(κ)` be the action of
  `κ : E → G` on the virtual modes at the sources of the links that enter the row
  (`LGT.FermionicPEPS.cutGauge`). Then `𝒯(κ𝒢) = Ad V(κ) 𝒯(𝒢)`
  (`LGT.FermionicPEPS.rowTransfer_mul_left`), for each link separately.

For the averaged row operator `Φ̄` this gives `Φ̄ Ad θ(κ) = Φ̄` and `Ad V(κ) Φ̄ = Φ̄`: the row
operator is nonzero only between operators without charges at the links of the cut
(`LGT.FermionicPEPS.cutGauge_mul_averagedRow`, `LGT.FermionicPEPS.averagedRow_mul_rowGauge`).

**With the two lines of a Wilson loop** along the links `e₁`, `e₂` of the cut, let `R(h, k)` be the
matrix `D(k) ⊗ (D(h)⁻¹)ᵀ` on the pairs of indices of the lines (`LGT.FermionicPEPS.lineRep`). Then
the row operator `𝕋` with the lines satisfies

`(R(κ(e₁), κ(e₂)) ⊗ Ad V(κ)) 𝕋 = 𝕋`, `𝕋 (R(κ(src e₁), κ(src e₂)) ⊗ Ad θ(κ)) = 𝕋`

(`LGT.FermionicPEPS.lineGauge_mul_lineRow`, `LGT.FermionicPEPS.lineRow_mul_lineGauge`): it acts in
the sector with the static charges of the representation `D` at one of the two links and of the
contragredient representation at the other one.

Source: Zohar, Wahl, Burrello and Cirac, arXiv:1607.08115, `SU2PEPS.tex`, `treeven`–`treodd2`
(lines 1322–1330) and `trfeven`–`trfodd2` (lines 1431–1439), for `SU(2)` on the square lattice.
-/

open Matrix MeasureTheory ManyBody LGT.GroupElement
open scoped Kronecker

noncomputable section

namespace LGT

open FermionFock

namespace FermionicPEPS

open scoped FermionFock

variable {X E : Type*} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
  {n : X → Type*} {r s : E → Type*} [∀ x, Fintype (n x)] [∀ x, DecidableEq (n x)]
  [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)] [∀ e, Fintype (s e)] [∀ e, DecidableEq (s e)]
  {G : Type*} [Group G] {Γ : Lattice X E} {Dm : ∀ x, G →* Matrix (n x) (n x) ℂ}
  {Dout : ∀ e, G →* Matrix (r e) (r e) ℂ} {Din : ∀ e, G →* Matrix (s e) (s e) ℂ}
  {C : Set E} [DecidablePred (· ∈ C)]

/-! ### Conjugation by transformations of the modes -/

private theorem conj_congr {A : Type*} [Monoid A] {m m' a a' z : A} (hm : m * m' = 1)
    (ha : a * a' = 1) (h : Commute (a' * m) z) : m * z * m' = a * z * a' :=
  calc m * z * m' = a * a' * m * z * m' := by rw [ha, one_mul]
    _ = a * (a' * m * z) * m' := by simp only [mul_assoc]
    _ = a * z * a' * (m * m') := by rw [h.eq]; simp only [mul_assoc]
    _ = _ := by rw [hm, mul_one]

/-- Two transformations of the modes that agree on a set of modes act in the same way on the
operators of these modes. -/
theorem conj_modeAct_congr {M M' A A' : LocalMatrix n r s} (hM : M * M' = 1) (hA : A * A' = 1)
    {S : Set (Mode n r s)} (h1 : ∀ x i, Sum.inl ⟨x, i⟩ ∈ S → A.1 x = M.1 x)
    (h2 : ∀ e i, Sum.inr (Sum.inl ⟨e, i⟩) ∈ S → A.2.1 e = M.2.1 e)
    (h3 : ∀ e i, Sum.inr (Sum.inr ⟨e, i⟩) ∈ S → A.2.2 e = M.2.2 e)
    {Z : Module.End ℂ (Fock (Mode n r s))} (hZ : Z ∈ modeAlgebra S) :
    modeAct M * Z * modeAct M' = modeAct A * Z * modeAct A' := by
  have hA1 : ∀ x, A'.1 x * A.1 x = 1 := fun x ↦
    _root_.mul_eq_one_comm.mp (congrFun (congrArg Prod.fst hA) x)
  have hA2 : ∀ e, A'.2.1 e * A.2.1 e = 1 := fun e ↦
    _root_.mul_eq_one_comm.mp (congrFun (congrArg (fun N ↦ N.2.1) hA) e)
  have hA3 : ∀ e, A'.2.2 e * A.2.2 e = 1 := fun e ↦
    _root_.mul_eq_one_comm.mp (congrFun (congrArg (fun N ↦ N.2.2) hA) e)
  refine conj_congr (by rw [← map_mul, hM, map_one]) (by rw [← map_mul, hA, map_one]) ?_
  rw [← map_mul]
  refine commute_secondQ_of_mem_modeAlgebra (isOneOn_localMatrix (fun x i hi ↦ ?_)
    (fun e i hi ↦ ?_) fun e i hi ↦ ?_) hZ
  · exact (congrArg (A'.1 x * ·) (h1 x i hi).symm).trans (hA1 x)
  · exact (congrArg (A'.2.1 e * ·) (h2 e i hi).symm).trans (hA2 e)
  · exact (congrArg (A'.2.2 e * ·) (h3 e i hi).symm).trans (hA3 e)

/-! ### The gauge transformations of a row -/

variable (Γ Dm Dout Din) in
/-- The action of a gauge transformation on all modes of the row. -/
def rowAct : (X → G) →* Module.End ℂ (Fock (Mode n r s)) :=
  modeAct.comp
    { toFun := fun κ ↦ (fun x ↦ Dm x (κ x), fun e ↦ Dout e (κ (Γ.src e)),
        fun e ↦ Din e (κ (Γ.dst e)))
      map_one' := by simp only [Pi.one_apply, map_one]; rfl
      map_mul' := fun κ κ' ↦ by simp only [Pi.mul_apply, map_mul]; rfl }

variable (n s Dout C) in
/-- The action of group elements on the virtual modes at the sources of the links of the cut. -/
def cutAct : (E → G) →* Module.End ℂ (Fock (Mode n r s)) :=
  modeAct.comp
    { toFun := fun κ ↦ (1, fun e ↦ if e ∈ C then Dout e (κ e) else 1, 1)
      map_one' := by simp only [Pi.one_apply, map_one, ite_self]; rfl
      map_mul' := fun κ κ' ↦ by
        refine Prod.ext (one_mul 1).symm (Prod.ext (funext fun e ↦ ?_) (one_mul 1).symm)
        by_cases h : e ∈ C <;> simp [h] }

variable (Γ Dm Dout Din) in
/-- **The conjugation by a gauge transformation of the modes of the row.** -/
def rowGauge : Representation ℂ (X → G) (Module.End ℂ (Fock (Mode n r s))) :=
  Representation.linHom (rowAct Γ Dm Dout Din) (rowAct Γ Dm Dout Din)

variable (n s Dout C) in
/-- **The conjugation by group elements acting at the sources of the links of the cut.** -/
def cutGauge : Representation ℂ (E → G) (Module.End ℂ (Fock (Mode n r s))) :=
  Representation.linHom (cutAct n s Dout C) (cutAct n s Dout C)

theorem rowGauge_apply (κ : X → G) (Y : Module.End ℂ (Fock (Mode n r s))) :
    rowGauge Γ Dm Dout Din κ Y = rowAct Γ Dm Dout Din κ * Y * rowAct Γ Dm Dout Din κ⁻¹ := rfl

theorem cutGauge_apply (κ : E → G) (Y : Module.End ℂ (Fock (Mode n r s))) :
    cutGauge n s Dout C κ Y = cutAct n s Dout C κ * Y * cutAct n s Dout C κ⁻¹ := rfl

section Conj

variable {K : Type*} [Group K] (ρ : K →* Module.End ℂ (Fock (Mode n r s)))

omit [DecidableEq X] [DecidableEq E] [∀ x, DecidableEq (n x)] [∀ e, DecidableEq (r e)]
  [∀ e, DecidableEq (s e)] in
private theorem conj_mul (k : K) (Y Z : Module.End ℂ (Fock (Mode n r s))) :
    ρ k * (Y * Z) * ρ k⁻¹ = ρ k * Y * ρ k⁻¹ * (ρ k * Z * ρ k⁻¹) := by
  calc ρ k * (Y * Z) * ρ k⁻¹ = ρ k * Y * (ρ k⁻¹ * ρ k) * (Z * ρ k⁻¹) := by
        rw [← map_mul, inv_mul_cancel, map_one, mul_one]; simp only [mul_assoc]
    _ = _ := by simp only [mul_assoc]

/-- The conjugation as a homomorphism. -/
private def conjHom (k : K) : Module.End ℂ (Fock (Mode n r s)) →* Module.End ℂ (Fock (Mode n r s))
    where
  toFun Y := ρ k * Y * ρ k⁻¹
  map_one' := by rw [mul_one, ← map_mul, mul_inv_cancel, map_one]
  map_mul' := conj_mul ρ k

end Conj

variable (T : FermionicPEPS Γ Dm Dout Din)

/-- **A transformation of the modes acts on the operator of a link by the group elements at its two
ends.** -/
theorem conj_modeAct_linkWeight (hDout : ∀ e g, Dout e g ∈ unitaryGroup (r e) ℂ)
    (hDin : ∀ e g, Din e g ∈ unitaryGroup (s e) ℂ) {M M' : LocalMatrix n r s} (hM : M * M' = 1)
    {e : E} {h k : G} (h2 : M.2.1 e = Dout e h) (h3 : M.2.2 e = Din e k) (g : G) :
    modeAct M * T.linkWeight e g * modeAct M' = T.linkWeight e (h * g * k⁻¹) := by
  have hA : ((1, Pi.mulSingle e (Dout e h), Pi.mulSingle e (Din e k)) : LocalMatrix n r s) *
      (1, Pi.mulSingle e (Dout e h⁻¹), Pi.mulSingle e (Din e k⁻¹)) = 1 := by
    simp only [Prod.mk_mul_mk, ← Pi.mulSingle_mul, ← map_mul, mul_inv_cancel, map_one, mul_one,
      Pi.mulSingle_one]
    rfl
  have hs : ∀ e' i, (Sum.inr (Sum.inl ⟨e', i⟩) : Mode n r s) ∈ linkModes e → e' = e :=
    fun e' i h ↦ Option.some_injective _ h
  have ht : ∀ e' i, (Sum.inr (Sum.inr ⟨e', i⟩) : Mode n r s) ∈ linkModes e → e' = e :=
    fun e' i h ↦ Option.some_injective _ h
  rw [conj_modeAct_congr hM hA (S := linkModes e) (fun x i h ↦ (Option.some_ne_none e h.symm).elim)
    (fun e' i h ↦ by obtain rfl := hs e' i h; exact (Pi.mulSingle_eq_same _ _).trans h2.symm)
    (fun e' i h ↦ by obtain rfl := ht e' i h; exact (Pi.mulSingle_eq_same _ _).trans h3.symm)
    (mem_evenModeAlgebra_iff.mp (T.linkWeight_mem e g)).1]
  have h4 : ∀ h k, (modeAct ((1, Pi.mulSingle e (Dout e h), Pi.mulSingle e (Din e k)) :
      LocalMatrix n r s)) = sourceAct n s Dout e h * targetAct n r Din e k := fun h k ↦ by
    refine Eq.trans ?_ (map_mul modeAct _ _)
    simp only [Prod.mk_mul_mk, mul_one, one_mul]
  rw [h4, h4]
  have h5 := T.star_targetAct_mul_linkWeight_mul e k⁻¹ g
  have h6 := T.star_sourceAct_mul_linkWeight_mul e h⁻¹ (g * k⁻¹)
  rw [star_targetAct hDin, inv_inv] at h5
  rw [star_sourceAct hDout, inv_inv] at h6
  calc sourceAct n s Dout e h * targetAct n r Din e k * T.linkWeight e g *
        (sourceAct n s Dout e h⁻¹ * targetAct n r Din e k⁻¹)
      = sourceAct n s Dout e h * (targetAct n r Din e k * T.linkWeight e g *
          targetAct n r Din e k⁻¹) * sourceAct n s Dout e h⁻¹ := by
        rw [(commute_sourceAct_targetAct e e h⁻¹ k⁻¹).eq]; simp only [mul_assoc]
    _ = _ := by rw [h5, h6, mul_assoc]

section Covariance

variable (hDm : ∀ x g, Dm x g ∈ unitaryGroup (n x) ℂ)
  (hDout : ∀ e g, Dout e g ∈ unitaryGroup (r e) ℂ) (hDin : ∀ e g, Din e g ∈ unitaryGroup (s e) ℂ)
  (O : ∀ x, vertexAlgebra n r s x)
  (hO : ∀ x g, Commute (virtualGauge Γ Dm Dout Din x g)
    (O x : Module.End ℂ (Fock (Mode n r s))))

private theorem conj_noncommProd {β : Type*} {A : Type*} [Monoid A] (φ : A →* A)
    (t : Finset β) {f f' : β → A} (hf : ∀ b ∈ t, φ (f b) = f' b)
    (h : (t : Set β).Pairwise fun a b ↦ Commute (f a) (f b))
    (h' : (t : Set β).Pairwise fun a b ↦ Commute (f' a) (f' b)) :
    φ (t.noncommProd f h) = t.noncommProd f' h' :=
  (Finset.map_noncommProd _ _ _ φ).trans (Finset.noncommProd_congr rfl hf _)

include hDout hDin in
/-- The links of the cut after a gauge transformation. -/
theorem rowAct_conj_rowBond (κ : X → G) (g : E → G) :
    rowAct Γ Dm Dout Din κ * T.rowBond C g * rowAct Γ Dm Dout Din κ⁻¹ =
      T.rowBond C (gaugeAct (Λ := Γ) κ g) :=
  conj_noncommProd (conjHom (rowAct Γ Dm Dout Din) κ) _ (fun e _ ↦
    T.conj_modeAct_linkWeight hDout hDin (by
      rw [← map_mul, mul_inv_cancel, map_one]) rfl rfl _) _ _

include hDm hDout hDin hO in
/-- A gauge transformation of the row leaves the operator of a vertex invariant. -/
theorem rowAct_conj_vertexWeight (κ : X → G) (x : X) :
    rowAct Γ Dm Dout Din κ * T.vertexWeight x (O x) * rowAct Γ Dm Dout Din κ⁻¹ =
      T.vertexWeight x (O x) := by
  have hA : ((Pi.mulSingle x (Dm x (κ x)), (fun e ↦ if Γ.src e = x then Dout e (κ x) else 1),
      fun e ↦ if Γ.dst e = x then Din e (κ x) else 1) : LocalMatrix n r s) *
      (Pi.mulSingle x (Dm x (κ x)⁻¹), (fun e ↦ if Γ.src e = x then Dout e (κ x)⁻¹ else 1),
        fun e ↦ if Γ.dst e = x then Din e (κ x)⁻¹ else 1) = 1 := by
    refine Prod.ext ?_ (Prod.ext (funext fun e ↦ ?_) (funext fun e ↦ ?_))
    · simp only [Prod.mk_mul_mk, ← Pi.mulSingle_mul, ← map_mul, mul_inv_cancel, map_one,
        Pi.mulSingle_one]
      rfl
    · by_cases h : Γ.src e = x <;> simp [h, ← map_mul]
    · by_cases h : Γ.dst e = x <;> simp [h, ← map_mul]
  refine (conj_modeAct_congr (S := vertexModes Γ x) (by
      rw [← map_mul, mul_inv_cancel, map_one]) hA ?_ ?_ ?_
    (mem_evenModeAlgebra_iff.mp (T.vertexWeight_mem (O x).property)).1).trans ?_
  · intro y i h
    obtain rfl : y = x := h
    exact Pi.mulSingle_eq_same _ _
  · intro e i h
    have h' : Γ.src e = x := h
    refine (ite_eq_left h').trans ?_
    rw [← h']
    rfl
  · intro e i h
    have h' : Γ.dst e = x := h
    refine (ite_eq_left h').trans ?_
    rw [← h']
    rfl
  · have h := T.commute_virtualGauge_vertexWeight hDm hDout hDin x (κ x) (hO x (κ x))
    refine (congrArg (· * _) h.eq).trans ((mul_assoc _ _ _).trans ?_)
    refine (congrArg (T.vertexWeight x (O x) * ·) ((map_mul modeAct _ _).symm.trans
      ((congrArg modeAct hA).trans (map_one modeAct)))).trans (mul_one _)

include hDm hDout hDin hO in
/-- The operators inside of the row after a gauge transformation. -/
theorem rowAct_conj_rowCell (κ : X → G) (g : E → G) :
    rowAct Γ Dm Dout Din κ * T.rowCell C O g * rowAct Γ Dm Dout Din κ⁻¹ =
      T.rowCell C O (gaugeAct (Λ := Γ) κ g) := by
  rw [rowCell, conj_mul]
  exact congrArg₂ (· * ·) (conj_noncommProd (conjHom (rowAct Γ Dm Dout Din) κ) _
      (fun x _ ↦ T.rowAct_conj_vertexWeight hDm hDout hDin O hO κ x) _ _)
    (conj_noncommProd (conjHom (rowAct Γ Dm Dout Din) κ) _ (fun e _ ↦
      T.conj_modeAct_linkWeight hDout hDin (by
        rw [← map_mul, mul_inv_cancel, map_one]) rfl rfl _) _ _)

variable (n s Dout C) in
theorem cutAct_mem (κ : E → G) :
    cutAct n s Dout C κ ∈ evenModeAlgebra (cutSource (n := n) (r := r) (s := s) C) := by
  refine secondQ_mem_evenModeAlgebra (isOneOn_localMatrix (fun _ _ _ ↦ rfl) (fun e i h ↦ ?_)
    fun _ _ _ ↦ rfl)
  exact ite_eq_right fun he ↦ h ⟨e, he, i, rfl⟩

/-- **On the operators of the modes at the sources of the cut** a gauge transformation of the row
acts by the group elements at the sources of the links. -/
theorem rowGauge_apply_of_mem (κ : X → G) {Z : Module.End ℂ (Fock (Mode n r s))}
    (hZ : Z ∈ modeAlgebra (cutSource C)) :
    rowGauge Γ Dm Dout Din κ Z = cutGauge n s Dout C (fun e ↦ κ (Γ.src e)) Z := by
  refine conj_modeAct_congr (by rw [← map_mul, mul_inv_cancel, map_one])
    (by rw [← map_mul, mul_inv_cancel, map_one]) ?_ ?_ ?_ hZ
  · rintro x i ⟨e, -, k, h⟩
    cases h
  · rintro e i ⟨e', he, k, h⟩
    cases h
    exact ite_eq_left he
  · rintro e i ⟨e', he, k, h⟩
    cases h

omit [DecidablePred (· ∈ C)] in
theorem rowAct_conj_mem_cutSource (κ : X → G) {Z : Module.End ℂ (Fock (Mode n r s))}
    (hZ : Z ∈ modeAlgebra (cutSource C)) :
    rowAct Γ Dm Dout Din κ * Z * rowAct Γ Dm Dout Din κ⁻¹ ∈ modeAlgebra (cutSource C) := by
  classical
  have h := rowGauge_apply_of_mem (Γ := Γ) (Dm := Dm) (Dout := Dout) (Din := Din) κ hZ
  rw [rowGauge_apply, cutGauge_apply] at h
  rw [h]
  exact mul_mem (mul_mem (mem_evenModeAlgebra_iff.mp (cutAct_mem n s Dout C _)).1 hZ)
    (mem_evenModeAlgebra_iff.mp (cutAct_mem n s Dout C _)).1

omit [DecidablePred (· ∈ C)] in
theorem rowAct_conj_mem_cutTarget (κ : X → G) {Z : Module.End ℂ (Fock (Mode n r s))}
    (hZ : Z ∈ modeAlgebra (cutTarget C)) :
    rowAct Γ Dm Dout Din κ * Z * rowAct Γ Dm Dout Din κ⁻¹ ∈ modeAlgebra (cutTarget C) := by
  classical
  let A : (X → G) → LocalMatrix n r s := fun κ ↦
    (1, 1, fun e ↦ if e ∈ C then Din e (κ (Γ.dst e)) else 1)
  have hA : A κ * A κ⁻¹ = 1 := by
    refine Prod.ext (mul_one 1) (Prod.ext (mul_one 1) (funext fun e ↦ ?_))
    by_cases h : e ∈ C <;> simp [A, h, ← map_mul]
  have hAm : ∀ κ, modeAct (A κ) ∈ modeAlgebra (cutTarget (n := n) (r := r) (s := s) C) := fun κ ↦
    (mem_evenModeAlgebra_iff.mp (secondQ_mem_evenModeAlgebra (S := cutTarget C) (isOneOn_localMatrix
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      fun e i h ↦ ite_eq_right fun he ↦ h ⟨e, he, i, rfl⟩))).1
  have h : rowAct Γ Dm Dout Din κ * Z * rowAct Γ Dm Dout Din κ⁻¹ =
      modeAct (A κ) * Z * modeAct (A κ⁻¹) := by
    refine conj_modeAct_congr (by rw [← map_mul, mul_inv_cancel, map_one]) hA ?_ ?_ ?_ hZ
    · rintro x i ⟨e, -, k, h⟩
      cases h
    · rintro e i ⟨e', he, k, h⟩
      cases h
    · rintro e i ⟨e', he, k, h⟩
      cases h
      exact ite_eq_left he
  rw [h]
  exact mul_mem (mul_mem (hAm _) hZ) (hAm _)

include hDm hDout hDin hO in
/-- **Gauge covariance of the row operator**: `𝒯(κ·𝒢) Ad θ(κ) = Ad θ(κ) 𝒯(𝒢)`. -/
theorem rowTransfer_gaugeAct (κ : X → G) (g : E → G) :
    T.rowTransfer C O (gaugeAct (Λ := Γ) κ g) * rowGauge Γ Dm Dout Din κ =
      rowGauge Γ Dm Dout Din κ * T.rowTransfer C O g := by
  refine LinearMap.ext fun Y ↦ ?_
  change cutTransfer (cutSource C) (T.rowBond C (gaugeAct (Λ := Γ) κ g))
      (rowAct Γ Dm Dout Din κ * Y * rowAct Γ Dm Dout Din κ⁻¹ *
        T.rowCell C O (gaugeAct (Λ := Γ) κ g)) =
    rowAct Γ Dm Dout Din κ * cutTransfer (cutSource C) (T.rowBond C g) (Y * T.rowCell C O g) *
      rowAct Γ Dm Dout Din κ⁻¹
  rw [← T.rowAct_conj_rowBond hDout hDin, ← T.rowAct_conj_rowCell hDm hDout hDin O hO, ← conj_mul]
  exact cutTransfer_conj (disjoint_cutSource_cutTarget C) (T.rowBond_mem g)
    (by rw [← map_mul, inv_mul_cancel, map_one])
    (fun Z hZ ↦ rowAct_conj_mem_cutSource κ hZ) (fun Z hZ ↦ rowAct_conj_mem_cutTarget κ hZ) _

include hDout hDin in
/-- **Covariance of the row operator at the sources of the cut**, for each link separately:
`𝒯(κ𝒢) = Ad V(κ) 𝒯(𝒢)`, where `κ` multiplies the gauge field on the links of the cut. -/
theorem rowTransfer_mul_left (κ : E → G) (g : E → G) :
    T.rowTransfer C O (fun e ↦ if e ∈ C then κ e * g e else g e) =
      cutGauge n s Dout C κ * T.rowTransfer C O g := by
  have hQ : T.rowBond C (fun e ↦ if e ∈ C then κ e * g e else g e) =
      cutAct n s Dout C κ * T.rowBond C g * cutAct n s Dout C κ⁻¹ := by
    refine (conj_noncommProd (conjHom (cutAct n s Dout C) κ) _ (fun e he ↦ ?_) _ _).symm
    have he' : e ∈ C := (Finset.mem_filter.mp he).2
    refine (T.conj_modeAct_linkWeight hDout hDin (h := κ e) (k := 1)
      (by rw [← map_mul, mul_inv_cancel, map_one]) (ite_eq_left he') (map_one _).symm _).trans ?_
    beta_reduce
    rw [ite_eq_left he', inv_one, mul_one]
  have hX : T.rowCell C O (fun e ↦ if e ∈ C then κ e * g e else g e) = T.rowCell C O g :=
    congrArg (_ * ·) (Finset.noncommProd_congr rfl (fun e he ↦ by
      beta_reduce
      rw [ite_eq_right (Finset.mem_filter.mp he).2]) _)
  refine LinearMap.ext fun Y ↦ ?_
  change cutTransfer (cutSource C) (T.rowBond C fun e ↦ if e ∈ C then κ e * g e else g e)
      (Y * T.rowCell C O fun e ↦ if e ∈ C then κ e * g e else g e) =
    cutAct n s Dout C κ * cutTransfer (cutSource C) (T.rowBond C g) (Y * T.rowCell C O g) *
      cutAct n s Dout C κ⁻¹
  rw [hQ, hX]
  exact cutTransfer_mul_left (disjoint_cutSource_cutTarget C) (T.rowBond_mem g)
    (cutAct_mem n s Dout C κ) (cutAct_mem n s Dout C κ⁻¹) _

/-- A gauge transformation of the row acts on the values of the row operator at the sources of the
links of the cut only. -/
theorem rowGauge_mul_rowTransfer (κ : X → G) (g : E → G) :
    rowGauge Γ Dm Dout Din κ * T.rowTransfer C O g =
      cutGauge n s Dout C (fun e ↦ κ (Γ.src e)) * T.rowTransfer C O g :=
  LinearMap.ext fun Y ↦ rowGauge_apply_of_mem (Z := T.rowTransfer C O g Y) κ
    (cutTransfer_mem (disjoint_cutSource_cutTarget C) (T.rowBond_mem g) (Y * T.rowCell C O g))

/-! ### The averaged row operator -/

section Average

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

omit [DecidableEq E] in
/-- The integral over the gauge field of a row is invariant under the multiplication by group
elements from the left and from the right. -/
theorem vectorIntegral_mul_mul [μ.IsMulRightInvariant] {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (a b : E → G) (F : (E → G) → W) :
    vectorIntegral (Measure.pi fun _ : E ↦ μ) (fun g ↦ F fun e ↦ a e * g e * b e) =
      vectorIntegral (Measure.pi fun _ : E ↦ μ) F :=
  vectorIntegral_comp (f := MeasurableEquiv.piCongrRight fun e ↦
      (MeasurableEquiv.mulLeft (a e)).trans (MeasurableEquiv.mulRight (b e)))
    (measurePreserving_pi _ _ fun e ↦
      (measurePreserving_mul_right μ (b e)).comp (measurePreserving_mul_left μ (a e))) F

omit [DecidableEq E] in
/-- The integral over the gauge field of a row is invariant under the multiplication by group
elements from the left. -/
theorem vectorIntegral_mul {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (a : E → G) (F : (E → G) → W) :
    vectorIntegral (Measure.pi fun _ : E ↦ μ) (fun g ↦ F fun e ↦ a e * g e) =
      vectorIntegral (Measure.pi fun _ : E ↦ μ) F :=
  vectorIntegral_comp (f := MeasurableEquiv.piCongrRight fun e ↦ MeasurableEquiv.mulLeft (a e))
    (measurePreserving_pi _ _ fun e ↦ measurePreserving_mul_left μ (a e)) F

omit [Fintype E] [DecidableEq E] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem ite_mul_eq (κ g : E → G) :
    (fun e ↦ if e ∈ C then κ e * g e else g e) = fun e ↦ (if e ∈ C then κ e else 1) * g e :=
  funext fun e ↦ by split_ifs <;> simp

include hDout hDin in
/-- **The values of the averaged row operator are invariant at each link of the cut separately**:
`Ad V(κ) Φ̄ = Φ̄`. Source: arXiv:1607.08115, `treeven` and `treodd`, lines
1322–1325. -/
theorem cutGauge_mul_averagedRow (hDc : ∀ e, Continuous (Dout e)) (κ : E → G) :
    cutGauge n s Dout C κ * T.averagedRow C O μ = T.averagedRow C O μ := by
  refine (map_vectorIntegral (T.coordBounded_rowTransfer C O hDc).coordIntegrable
    (LinearMap.mulLeft ℂ (cutGauge n s Dout C κ))).trans ?_
  refine Eq.trans ?_ (vectorIntegral_mul μ (fun e ↦ if e ∈ C then κ e else 1)
    fun g ↦ T.rowTransfer C O g)
  refine congrArg _ (funext fun g ↦ ?_)
  refine (T.rowTransfer_mul_left hDout hDin O κ g).symm.trans ?_
  rw [ite_mul_eq]

include hDm hDout hDin hO in
/-- **The averaged row operator commutes with the gauge transformations of the row.** -/
theorem commute_rowGauge_averagedRow [μ.IsMulRightInvariant] (hDc : ∀ e, Continuous (Dout e))
    (κ : X → G) : Commute (rowGauge Γ Dm Dout Din κ) (T.averagedRow C O μ) := by
  have hi := (T.coordBounded_rowTransfer C O hDc).coordIntegrable
    (μ := Measure.pi fun _ : E ↦ μ)
  have h1 := map_vectorIntegral hi (LinearMap.mulLeft ℂ (rowGauge Γ Dm Dout Din κ))
  have h2 := map_vectorIntegral hi (LinearMap.mulRight ℂ (rowGauge Γ Dm Dout Din κ))
  refine h1.trans (Eq.trans ?_ h2.symm)
  refine Eq.trans (congrArg _ (funext fun g ↦ ?_)) (vectorIntegral_mul_mul μ
    (fun e ↦ κ (Γ.src e)) (fun e ↦ (κ (Γ.dst e))⁻¹)
    fun g ↦ T.rowTransfer C O g * rowGauge Γ Dm Dout Din κ)
  exact (T.rowTransfer_gaugeAct hDm hDout hDin O hO κ g).symm

include hDm hDout hDin hO in
/-- **The averaged row operator depends on the gauge-invariant part of its argument only**:
`Φ̄ Ad θ(κ) = Φ̄`. -/
theorem averagedRow_mul_rowGauge [μ.IsMulRightInvariant] (hDc : ∀ e, Continuous (Dout e))
    (κ : X → G) : T.averagedRow C O μ * rowGauge Γ Dm Dout Din κ = T.averagedRow C O μ := by
  rw [← (T.commute_rowGauge_averagedRow hDm hDout hDin O hO μ hDc κ).eq]
  refine Eq.trans ?_ (T.cutGauge_mul_averagedRow hDout hDin O μ hDc fun e ↦ κ (Γ.src e))
  have hi := (T.coordBounded_rowTransfer C O hDc).coordIntegrable
    (μ := Measure.pi fun _ : E ↦ μ)
  refine (map_vectorIntegral hi (LinearMap.mulLeft ℂ (rowGauge Γ Dm Dout Din κ))).trans
    (Eq.trans ?_ (map_vectorIntegral hi (LinearMap.mulLeft ℂ
      (cutGauge n s Dout C fun e ↦ κ (Γ.src e)))).symm)
  exact congrArg _ (funext fun g ↦ T.rowGauge_mul_rowTransfer O κ g)

/-! ### The row operator with two lines -/

variable {l : Type*} [Fintype l] [DecidableEq l] (D : G →* Matrix l l ℂ)

/-- The action of a pair of group elements on the pairs of indices of the two lines: `k` in the
representation `D` and `h` in the contragredient representation. -/
def lineRep : G × G →* Matrix (l × l) (l × l) ℂ where
  toFun h := D h.2 ⊗ₖ (D h.1⁻¹)ᵀ
  map_one' := by simp
  map_mul' h k := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.transpose_mul, ← map_mul, ← map_mul,
      Prod.fst_mul, Prod.snd_mul, _root_.mul_inv_rev]

omit [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem lineWeight_eq_lineRep {x x' y y' : X} (c₁ : Γ.Path x x') (c₂ : Γ.Path y y') (g : E → G) :
    lineWeight D c₁ c₂ g = lineRep D (c₁.holonomy g, c₂.holonomy g) := rfl

/-- A transformation of the indices of the lines together with one of the operators of the row. -/
def withLines (R : Matrix (l × l) (l × l) ℂ) (A : Module.End ℂ (Module.End ℂ (Fock (Mode n r s)))) :
    Matrix (l × l) (l × l) (Module.End ℂ (Module.End ℂ (Fock (Mode n r s)))) :=
  .of fun y z ↦ R y z • A

omit [DecidableEq X] [DecidableEq E] [∀ x, DecidableEq (n x)] [∀ e, DecidableEq (r e)]
  [∀ e, DecidableEq (s e)] [DecidableEq l] in
theorem withLines_mul (R R' : Matrix (l × l) (l × l) ℂ)
    (A A' : Module.End ℂ (Module.End ℂ (Fock (Mode n r s)))) :
    withLines R A * withLines R' A' = withLines (R * R') (A * A') := by
  refine Matrix.ext fun y z ↦ ?_
  simp only [withLines, Matrix.mul_apply, Matrix.of_apply, smul_mul_smul_comm, Finset.sum_smul]

omit [μ.IsMulLeftInvariant] in
theorem lineRow_eq (hD : Continuous D) (hDc : ∀ e, Continuous (Dout e)) {x x' y y' : X}
    (c₁ : Γ.Path x x') (c₂ : Γ.Path y y') :
    T.lineRow C O μ D c₁ c₂ = vectorIntegral (Measure.pi fun _ : E ↦ μ) fun g ↦
      withLines (lineWeight D c₁ c₂ g) (T.rowTransfer C O g) :=
  lineMatrix_eq_vectorIntegral _ (coordBounded_lineWeight hD c₁ c₂)
    (T.coordBounded_rowTransfer C O hDc)

omit [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- The holonomy of a path without links of the cut does not depend on the gauge field there. -/
private theorem holonomy_ite (κ g : E → G) {x y : X} (p : Γ.Path x y)
    (hp : ∀ i ∈ p.steps, i.1 ∉ C) :
    p.holonomy (fun e ↦ if e ∈ C then κ e * g e else g e) = p.holonomy g := by
  induction p with
  | nil x => rfl
  | forward e p ih =>
    have he : e ∉ C := hp (e, false) (by simp [Lattice.Path.steps])
    rw [Lattice.Path.holonomy, Lattice.Path.holonomy, ite_eq_right he,
      ih fun i hi ↦ hp i (by simp [Lattice.Path.steps, hi])]
  | backward e p ih =>
    have he : e ∉ C := hp (e, true) (by simp [Lattice.Path.steps])
    rw [Lattice.Path.holonomy, Lattice.Path.holonomy, ite_eq_right he,
      ih fun i hi ↦ hp i (by simp [Lattice.Path.steps, hi])]

private theorem coordBounded_withLines (hD : Continuous D) (hDc : ∀ e, Continuous (Dout e))
    {x x' y y' : X} (c₁ : Γ.Path x x') (c₂ : Γ.Path y y') :
    CoordBounded fun g : E → G ↦ withLines (lineWeight D c₁ c₂ g) (T.rowTransfer C O g) :=
  coordBounded_matrix fun i j ↦ (coordBounded_lineWeight hD c₁ c₂ i j).smul
    (T.coordBounded_rowTransfer C O hDc)

include hDout hDin in
/-- **The row operator with two lines has its values in the sector with static charges at the links
`e₁` and `e₂` of the cut**: `(R(κ(e₁), κ(e₂)) ⊗ Ad V(κ)) 𝕋 = 𝕋` for every `κ` on the links. Source:
arXiv:1607.08115, `trfeven` and `trfodd`, lines 1431–1434. -/
theorem lineGauge_mul_lineRow (hD : Continuous D) (hDc : ∀ e, Continuous (Dout e)) {e₁ e₂ : E}
    (he₁ : e₁ ∈ C) (he₂ : e₂ ∈ C) {x y : X} (c₁ : Γ.Path (Γ.dst e₁) x) (c₂ : Γ.Path (Γ.dst e₂) y)
    (hc₁ : ∀ i ∈ c₁.steps, i.1 ∉ C) (hc₂ : ∀ i ∈ c₂.steps, i.1 ∉ C) (κ : E → G) :
    withLines (lineRep D (κ e₁, κ e₂)) (cutGauge n s Dout C κ) *
        T.lineRow C O μ D (.forward e₁ c₁) (.forward e₂ c₂) =
      T.lineRow C O μ D (.forward e₁ c₁) (.forward e₂ c₂) := by
  rw [lineRow_eq T O μ D hD hDc]
  refine (map_vectorIntegral (T.coordBounded_withLines (C := C) O D hD hDc _ _).coordIntegrable
    (LinearMap.mulLeft ℂ (withLines (lineRep D (κ e₁, κ e₂)) (cutGauge n s Dout C κ)))).trans ?_
  refine Eq.trans ?_ (vectorIntegral_mul μ (fun e ↦ if e ∈ C then κ e else 1) _)
  refine congrArg _ (funext fun g ↦ ?_)
  rw [← ite_mul_eq, T.rowTransfer_mul_left hDout hDin O κ g, LinearMap.mulLeft_apply,
    withLines_mul]
  refine congrArg (withLines · _) ?_
  rw [lineWeight_eq_lineRep, lineWeight_eq_lineRep, ← map_mul]
  refine congrArg (lineRep D) ?_
  simp only [Lattice.Path.holonomy, holonomy_ite κ g _ hc₁, holonomy_ite κ g _ hc₂,
    ite_eq_left he₁, ite_eq_left he₂, Prod.mk_mul_mk, mul_assoc]

include hDm hDout hDin hO in
/-- **Gauge covariance of the row operator with two lines**: a gauge transformation of the row acts
on the indices of the lines by its values at the end points of the lines. -/
theorem lineRow_mul_withLines_rowGauge [μ.IsMulRightInvariant] (hD : Continuous D)
    (hDc : ∀ e, Continuous (Dout e)) {x x' y y' : X} (c₁ : Γ.Path x x') (c₂ : Γ.Path y y')
    (κ : X → G) :
    T.lineRow C O μ D c₁ c₂ *
        withLines (lineRep D (κ x', κ y')) (rowGauge Γ Dm Dout Din κ) =
      withLines (lineRep D (κ x, κ y)) (rowGauge Γ Dm Dout Din κ) * T.lineRow C O μ D c₁ c₂ := by
  have hi := (T.coordBounded_withLines (C := C) O D hD hDc c₁ c₂).coordIntegrable
    (μ := Measure.pi fun _ : E ↦ μ)
  rw [lineRow_eq T O μ D hD hDc]
  refine (map_vectorIntegral hi (LinearMap.mulRight ℂ
    (withLines (lineRep D (κ x', κ y')) (rowGauge Γ Dm Dout Din κ)))).trans
    (Eq.trans ?_ (map_vectorIntegral hi (LinearMap.mulLeft ℂ
      (withLines (lineRep D (κ x, κ y)) (rowGauge Γ Dm Dout Din κ)))).symm)
  refine Eq.trans (vectorIntegral_mul_mul μ (fun e ↦ κ (Γ.src e)) (fun e ↦ (κ (Γ.dst e))⁻¹) _).symm
    (congrArg _ (funext fun g ↦ ?_))
  change withLines (lineWeight D c₁ c₂ (gaugeAct (Λ := Γ) κ g))
      (T.rowTransfer C O (gaugeAct (Λ := Γ) κ g)) * _ = _ * withLines _ _
  rw [withLines_mul, withLines_mul, T.rowTransfer_gaugeAct hDm hDout hDin O hO κ g]
  refine congrArg (withLines · _) ?_
  rw [lineWeight_eq_lineRep, lineWeight_eq_lineRep, ← map_mul, ← map_mul]
  refine congrArg (lineRep D) ?_
  simp only [holonomy_gaugeAct, Prod.mk_mul_mk, inv_mul_cancel_right]

include hDm hDout hDin hO in
/-- **The row operator with two lines depends on the part of its argument in the sector with static
charges only**: `𝕋 (R(κ(src e₁), κ(src e₂)) ⊗ Ad θ(κ)) = 𝕋`, for two lines that return to the vertex
above their beginning. Source: arXiv:1607.08115, `trfeven2` and `trfodd2`,
lines 1436–1439. -/
theorem lineRow_mul_lineGauge [μ.IsMulRightInvariant] (hD : Continuous D)
    (hDc : ∀ e, Continuous (Dout e)) {e₁ e₂ : E} (he₁ : e₁ ∈ C) (he₂ : e₂ ∈ C)
    (c₁ : Γ.Path (Γ.dst e₁) (Γ.src e₁)) (c₂ : Γ.Path (Γ.dst e₂) (Γ.src e₂))
    (hc₁ : ∀ i ∈ c₁.steps, i.1 ∉ C) (hc₂ : ∀ i ∈ c₂.steps, i.1 ∉ C) (κ : X → G) :
    T.lineRow C O μ D (.forward e₁ c₁) (.forward e₂ c₂) *
        withLines (lineRep D (κ (Γ.src e₁), κ (Γ.src e₂))) (rowGauge Γ Dm Dout Din κ) =
      T.lineRow C O μ D (.forward e₁ c₁) (.forward e₂ c₂) := by
  rw [T.lineRow_mul_withLines_rowGauge hDm hDout hDin O hO μ D hD hDc]
  refine Eq.trans ?_ (T.lineGauge_mul_lineRow hDout hDin O μ D hD hDc he₁ he₂ c₁ c₂ hc₁ hc₂
    fun e ↦ κ (Γ.src e))
  have hi := (T.coordBounded_withLines (C := C) O D hD hDc (.forward e₁ c₁)
    (.forward e₂ c₂)).coordIntegrable
    (μ := Measure.pi fun _ : E ↦ μ)
  rw [lineRow_eq T O μ D hD hDc]
  refine (map_vectorIntegral hi (LinearMap.mulLeft ℂ (withLines _ _))).trans
    (Eq.trans ?_ (map_vectorIntegral hi (LinearMap.mulLeft ℂ (withLines _ _))).symm)
  refine congrArg _ (funext fun g ↦ ?_)
  rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, withLines_mul, withLines_mul,
    T.rowGauge_mul_rowTransfer O κ g]

end Average

end Covariance

end FermionicPEPS

end LGT

end
