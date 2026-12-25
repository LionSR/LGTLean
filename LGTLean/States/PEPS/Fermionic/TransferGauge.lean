/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.Fermionic.Transfer

/-!
# The gauge covariance of the transfer operators

The local gauge symmetry of a gauged fermionic projected entangled pair state constrains the
operators from which its transfer operators are built
(`LGTLean/States/PEPS/Fermionic/Transfer.lean`). Let `V_h(e)` be the action of a group element `h`
on the virtual modes at one end of the link `e`.

* The operator of a link integrated over the gauge field with the weight `w` is transformed, by a
  gauge transformation at its source or at its target, into that with a translated weight
  (`LGT.FermionicPEPS.star_sourceAct_mul_averagedLink_mul`,
  `LGT.FermionicPEPS.star_targetAct_mul_averagedLink_mul`).
* Without a weight it is therefore invariant at each of its two ends separately
  (`LGT.FermionicPEPS.commute_sourceAct_averagedLink`,
  `LGT.FermionicPEPS.commute_targetAct_averagedLink`): only the operators of the virtual modes that
  are invariant at every link end enter the transfer operators.
* With the matrix element `D(g)_{ab}` of a Wilson line as the weight it transforms in the
  representation `D` with respect to the label at that end
  (`LGT.FermionicPEPS.star_sourceAct_mul_averagedLink_matrixCoeff_mul`,
  `LGT.FermionicPEPS.star_targetAct_mul_averagedLink_matrixCoeff_mul`).
* The operator of a vertex commutes with the gauge transformation of all the modes at the vertex
  (`LGT.FermionicPEPS.commute_virtualGauge_vertexWeight`).

The source states these relations for `SU(2)` on the square lattice, for a transfer operator written
as a vector of a doubled space, on which `X ↦ V X V'†` acts; here they are relations of operators,
for any compact group, lattice and unitary representations of the virtual modes. The staggering of
the source, by which left and right transformations are exchanged on odd sites, is part of the
choice of the representations.

Source: Zohar, Wahl, Burrello and Cirac, arXiv:1607.08115, `SU2PEPS.tex`: `treeven`, `treodd`,
`treeven2`, `treodd2` (lines 1322–1330), `trfeven`, `trfodd`, `trfeven2`, `trfodd2` (lines
1431–1439) and appendix `app:transfer` (lines 2190–2241).
-/

open Matrix MeasureTheory ManyBody

noncomputable section

namespace LGT

open FermionFock

namespace FermionicPEPS

open scoped FermionFock

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {n : V → Type*} {r s : E → Type*}
  [∀ x, Fintype (n x)] [∀ x, DecidableEq (n x)] [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)]
  [∀ e, Fintype (s e)] [∀ e, DecidableEq (s e)] {G : Type*} [Group G]
  {Λ : Lattice V E} {Dm : ∀ x, G →* Matrix (n x) (n x) ℂ}
  {Dout : ∀ e, G →* Matrix (r e) (r e) ℂ} {Din : ∀ e, G →* Matrix (s e) (s e) ℂ}

/-! ### The action of the group at the ends of a link -/

variable (n s Dout) in
/-- **The action of the group on the virtual modes at the source of the link `e`.** The gauging
operator is `𝒰_g(e) = V_{g⁻¹}(e)`. -/
def sourceAct (e : E) : G →* Module.End ℂ (Fock (Mode n r s)) where
  toFun h := modeAct (1, Pi.mulSingle e (Dout e h), 1)
  map_one' := by rw [map_one, Pi.mulSingle_one]; exact map_one modeAct
  map_mul' g h := by
    rw [← map_mul modeAct, map_mul, Pi.mulSingle_mul]
    simp only [Prod.mk_mul_mk, mul_one]

variable (n r Din) in
/-- **The action of the group on the virtual modes at the target of the link `e`.** -/
def targetAct (e : E) : G →* Module.End ℂ (Fock (Mode n r s)) where
  toFun h := modeAct (1, 1, Pi.mulSingle e (Din e h))
  map_one' := by rw [map_one, Pi.mulSingle_one]; exact map_one modeAct
  map_mul' g h := by
    rw [← map_mul modeAct, map_mul, Pi.mulSingle_mul]
    simp only [Prod.mk_mul_mk, mul_one]

theorem gaugingOp_eq_sourceAct (e : E) (g : G) :
    gaugingOp (n := n) (s := s) Dout e g = sourceAct n s Dout e g⁻¹ :=
  rfl

theorem linkAct_eq_mul (e : E) (g : G) :
    linkAct (n := n) Dout Din e g = sourceAct n s Dout e g * targetAct n r Din e g := by
  change _ = modeAct _ * modeAct _
  rw [← map_mul modeAct, linkAct]
  simp only [Prod.mk_mul_mk, mul_one, one_mul]

/-- The actions at the two ends of links commute. -/
theorem commute_sourceAct_targetAct (e e' : E) (g h : G) :
    Commute (sourceAct n s Dout e g) (targetAct n r Din e' h) :=
  Commute.map (f := modeAct) (Prod.commute_iff.mpr ⟨Commute.one_left _,
    Prod.commute_iff.mpr ⟨Commute.one_right _, Commute.one_left _⟩⟩)

omit [Group G] in
/-- The adjoint of the action of a family of matrices is the action of the adjoint matrices. -/
theorem star_modeAct (M : LocalMatrix n r s) :
    star (modeAct M) =
      modeAct (fun x ↦ (M.1 x)ᴴ, fun e ↦ (M.2.1 e)ᴴ, fun e ↦ (M.2.2 e)ᴴ) := by
  rw [modeAct_apply, star_secondQ, modeAct_apply]
  congr 1
  simp only [localMatrix, MonoidHom.coe_mk, OneHom.coe_mk, fromBlocks_conjTranspose,
    conjTranspose_zero, blockDiagonal'_conjTranspose]

omit [Group G] in
private theorem conjTranspose_mulSingle {β : Type*} [DecidableEq β] {κ : β → Type*}
    [∀ b, DecidableEq (κ b)] (b : β) (M : Matrix (κ b) (κ b) ℂ) :
    (fun c ↦ (Pi.mulSingle (M := fun b ↦ Matrix (κ b) (κ b) ℂ) b M c)ᴴ) = Pi.mulSingle b Mᴴ := by
  funext c
  by_cases h : c = b
  · subst h
    simp
  · simp [h]

private theorem conjTranspose_eq_inv {k : Type*} [Fintype k] [DecidableEq k]
    {D : G →* Matrix k k ℂ} (hD : ∀ g, D g ∈ unitaryGroup k ℂ) (g : G) : (D g)ᴴ = D g⁻¹ := by
  have h1 : (D g)ᴴ * D g = 1 := mem_unitaryGroup_iff'.mp (hD g)
  have h2 : D g * D g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  exact left_inv_eq_right_inv h1 h2

/-- The action at the source of a link is unitary for a unitary representation. -/
theorem star_sourceAct (hDout : ∀ e g, Dout e g ∈ unitaryGroup (r e) ℂ) (e : E) (h : G) :
    star (sourceAct n s Dout e h) = sourceAct n s Dout e h⁻¹ := by
  refine (star_modeAct _).trans (congrArg modeAct ?_)
  refine Prod.ext (funext fun _ ↦ conjTranspose_one)
    (Prod.ext ?_ (funext fun _ ↦ conjTranspose_one))
  exact (conjTranspose_mulSingle e _).trans (by rw [conjTranspose_eq_inv (hDout e)])

/-- The action at the target of a link is unitary for a unitary representation. -/
theorem star_targetAct (hDin : ∀ e g, Din e g ∈ unitaryGroup (s e) ℂ) (e : E) (h : G) :
    star (targetAct n r Din e h) = targetAct n r Din e h⁻¹ := by
  refine (star_modeAct _).trans (congrArg modeAct ?_)
  refine Prod.ext (funext fun _ ↦ conjTranspose_one)
    (Prod.ext (funext fun _ ↦ conjTranspose_one) ?_)
  exact (conjTranspose_mulSingle e _).trans (by rw [conjTranspose_eq_inv (hDin e)])

/-! ### The operator of a link in a gauge field -/

variable (T : FermionicPEPS Λ Dm Dout Din)

/-- A gauge transformation at the source of a link multiplies the gauge field from the left. -/
theorem star_sourceAct_mul_linkWeight_mul (e : E) (h g : G) :
    star (sourceAct n s Dout e h) * T.linkWeight e g * sourceAct n s Dout e h =
      T.linkWeight e (h⁻¹ * g) := by
  have h1 : T.ω e * gaugingOp Dout e g * sourceAct n s Dout e h =
      T.ω e * gaugingOp Dout e (h⁻¹ * g) := by
    rw [mul_assoc, gaugingOp_eq_sourceAct, gaugingOp_eq_sourceAct, ← map_mul, _root_.mul_inv_rev,
      inv_inv]
  rw [linkWeight, linkWeight, ← h1, star_mul (T.ω e * gaugingOp Dout e g)]
  simp only [mul_assoc]

/-- A gauge transformation at the target of a link multiplies the gauge field from the right: the
operator `ω(e)` carries it to the source. -/
theorem star_targetAct_mul_linkWeight_mul (e : E) (h g : G) :
    star (targetAct n r Din e h) * T.linkWeight e g * targetAct n r Din e h =
      T.linkWeight e (g * h) := by
  have h0 : T.ω e * targetAct n r Din e h = T.ω e * sourceAct n s Dout e h⁻¹ := by
    have hω := T.ω_mul_linkAct e h
    rw [linkAct_eq_mul, (commute_sourceAct_targetAct e e h h).eq, ← mul_assoc] at hω
    calc T.ω e * targetAct n r Din e h
        = T.ω e * targetAct n r Din e h * (sourceAct n s Dout e h * sourceAct n s Dout e h⁻¹) := by
          rw [← map_mul, mul_inv_cancel, map_one, mul_one]
      _ = _ := by rw [← mul_assoc, hω]
  have h1 : T.ω e * gaugingOp Dout e g * targetAct n r Din e h =
      T.ω e * gaugingOp Dout e (g * h) := by
    rw [mul_assoc, gaugingOp_eq_sourceAct, gaugingOp_eq_sourceAct,
      (commute_sourceAct_targetAct e e g⁻¹ h).eq, ← mul_assoc, h0, mul_assoc, ← map_mul,
      _root_.mul_inv_rev]
  rw [linkWeight, linkWeight, ← h1, star_mul (T.ω e * gaugingOp Dout e g)]
  simp only [mul_assoc]

/-! ### The integrated operator of a link -/

section Integral

variable [MeasurableSpace G] {μ : Measure G} [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [BorelSpace G]

/-- **Covariance at the source of a link**: a gauge transformation at the source of the link
translates the weight of the integrated operator, `V_h† X(w) V_h = X(w(h ·))`. Source:
arXiv:1607.08115, `trfeven2`, lines 1436–1439. -/
theorem star_sourceAct_mul_averagedLink_mul [μ.IsMulLeftInvariant]
    (hDout : ∀ e, Continuous (Dout e)) (e : E) (h : G) {w : G → ℂ} (hw : Integrable w μ) :
    star (sourceAct n s Dout e h) * T.averagedLink μ e w * sourceAct n s Dout e h =
      T.averagedLink μ e fun g ↦ w (h * g) := by
  refine (T.map_averagedLink (T.integrable_smul_linkWeight hDout e hw)
    (LinearMap.mulRight ℂ (sourceAct n s Dout e h) ∘ₗ
      LinearMap.mulLeft ℂ (star (sourceAct n s Dout e h)))).trans (congrArg _ ?_)
  rw [← integral_mul_left_eq_self _ h]
  refine integral_congr_ae (.of_forall fun g ↦ congrArg (w (h * g) • ·) (congrArg _ ?_))
  exact (T.star_sourceAct_mul_linkWeight_mul e h _).trans (by rw [inv_mul_cancel_left])

/-- **Covariance at the target of a link**: `V_h† X(w) V_h = X(w(· h⁻¹))`. Source:
arXiv:1607.08115, `trfeven`, lines 1431–1434. -/
theorem star_targetAct_mul_averagedLink_mul [μ.IsMulRightInvariant]
    (hDout : ∀ e, Continuous (Dout e)) (e : E) (h : G) {w : G → ℂ} (hw : Integrable w μ) :
    star (targetAct n r Din e h) * T.averagedLink μ e w * targetAct n r Din e h =
      T.averagedLink μ e fun g ↦ w (g * h⁻¹) := by
  refine (T.map_averagedLink (T.integrable_smul_linkWeight hDout e hw)
    (LinearMap.mulRight ℂ (targetAct n r Din e h) ∘ₗ
      LinearMap.mulLeft ℂ (star (targetAct n r Din e h)))).trans (congrArg _ ?_)
  rw [← integral_mul_right_eq_self _ h⁻¹]
  refine integral_congr_ae (.of_forall fun g ↦ congrArg (w (g * h⁻¹) • ·) (congrArg _ ?_))
  exact (T.star_targetAct_mul_linkWeight_mul e h _).trans (by rw [inv_mul_cancel_right])

variable [IsFiniteMeasure μ]

/-- **The integrated operator of a link is invariant at its source**, for unitary representations.
Source: arXiv:1607.08115, `treeven` and `treodd`, lines 1322–1325. -/
theorem commute_sourceAct_averagedLink [μ.IsMulLeftInvariant] (hDout : ∀ e, Continuous (Dout e))
    (hU : ∀ e g, Dout e g ∈ unitaryGroup (r e) ℂ) (e : E) (h : G) (z : ℂ) :
    Commute (sourceAct n s Dout e h) (T.averagedLink μ e fun _ ↦ z) := by
  have key := T.star_sourceAct_mul_averagedLink_mul hDout e h (integrable_const (μ := μ) z)
  rw [star_sourceAct hU] at key
  calc sourceAct n s Dout e h * T.averagedLink μ e (fun _ ↦ z)
      = sourceAct n s Dout e h * (sourceAct n s Dout e h⁻¹ * T.averagedLink μ e (fun _ ↦ z) *
          sourceAct n s Dout e h) := by rw [key]
    _ = _ := by rw [← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]

/-- **The integrated operator of a link is invariant at its target**, for unitary representations.
Source: arXiv:1607.08115, `treeven` and `treodd`, lines 1322–1325. -/
theorem commute_targetAct_averagedLink [μ.IsMulRightInvariant] (hDout : ∀ e, Continuous (Dout e))
    (hU : ∀ e g, Din e g ∈ unitaryGroup (s e) ℂ) (e : E) (h : G) (z : ℂ) :
    Commute (targetAct n r Din e h) (T.averagedLink μ e fun _ ↦ z) := by
  have key := T.star_targetAct_mul_averagedLink_mul hDout e h (integrable_const (μ := μ) z)
  rw [star_targetAct hU] at key
  calc targetAct n r Din e h * T.averagedLink μ e (fun _ ↦ z)
      = targetAct n r Din e h * (targetAct n r Din e h⁻¹ * T.averagedLink μ e (fun _ ↦ z) *
          targetAct n r Din e h) := by rw [key]
    _ = _ := by rw [← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]

omit [IsFiniteMeasure μ] in
/-- The integrated operator of a link is linear in the weight. -/
theorem averagedLink_sum_mul (hDout : ∀ e, Continuous (Dout e)) (e : E) {ι : Type*} [Fintype ι]
    (z : ι → ℂ) {w : ι → G → ℂ} (hw : ∀ i, Integrable (w i) μ) :
    T.averagedLink μ e (fun g ↦ ∑ i, z i * w i g) = ∑ i, z i • T.averagedLink μ e (w i) := by
  simp only [averagedLink, Finset.sum_smul, mul_smul]
  refine (congrArg _ (integral_finsetSum _ fun i _ ↦
    (T.integrable_smul_linkWeight hDout e (hw i)).smul (z i))).trans ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    (congrArg (Module.End.toContinuousLinearMap (Fock (Mode n r s))).symm
      (integral_smul (z i) _)).trans
        (map_smul (Module.End.toContinuousLinearMap (Fock (Mode n r s))).symm (z i) _)

variable {l : Type*} [Fintype l] [DecidableEq l] {D : G →* Matrix l l ℂ}

/-- **With a Wilson line along the link the operator transforms in the representation of the line at
the source**: `V_h† X(D_{ab}) V_h = Σ_c D(h)_{ac} X(D_{cb})`. Source: arXiv:1607.08115, `trfeven2`
and `trfodd2`, lines 1436–1439. -/
theorem star_sourceAct_mul_averagedLink_matrixCoeff_mul [μ.IsMulLeftInvariant]
    (hDout : ∀ e, Continuous (Dout e)) (hD : Continuous D) (e : E) (h : G) (a b : l) :
    star (sourceAct n s Dout e h) * T.averagedLink μ e (fun g ↦ D g a b) * sourceAct n s Dout e h =
      ∑ c, D h a c • T.averagedLink μ e fun g ↦ D g c b := by
  have hi : ∀ a b, Integrable (fun g ↦ D g a b) μ := fun a b ↦
    (hD.matrix_elem a b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [T.star_sourceAct_mul_averagedLink_mul hDout e h (hi a b),
    ← T.averagedLink_sum_mul hDout e _ fun c ↦ hi c b]
  simp only [map_mul, Matrix.mul_apply]

/-- **… and at the target**: `V_h† X(D_{ab}) V_h = Σ_c D(h⁻¹)_{cb} X(D_{ac})`. Source:
arXiv:1607.08115, `trfeven` and `trfodd`, lines 1431–1434. -/
theorem star_targetAct_mul_averagedLink_matrixCoeff_mul [μ.IsMulRightInvariant]
    (hDout : ∀ e, Continuous (Dout e)) (hD : Continuous D) (e : E) (h : G) (a b : l) :
    star (targetAct n r Din e h) * T.averagedLink μ e (fun g ↦ D g a b) * targetAct n r Din e h =
      ∑ c, D h⁻¹ c b • T.averagedLink μ e fun g ↦ D g a c := by
  have hi : ∀ a b, Integrable (fun g ↦ D g a b) μ := fun a b ↦
    (hD.matrix_elem a b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [T.star_targetAct_mul_averagedLink_mul hDout e h (hi a b),
    ← T.averagedLink_sum_mul hDout e _ fun c ↦ hi a c]
  simp only [map_mul, Matrix.mul_apply, mul_comm]

end Integral

/-! ### The operator of a vertex -/

/-- The virtual gauge transformation is unitary for unitary representations. -/
theorem star_virtualGauge (hDm : ∀ x g, Dm x g ∈ unitaryGroup (n x) ℂ)
    (hDout : ∀ e g, Dout e g ∈ unitaryGroup (r e) ℂ)
    (hDin : ∀ e g, Din e g ∈ unitaryGroup (s e) ℂ) (x : V) (g : G) :
    star (virtualGauge Λ Dm Dout Din x g) = virtualGauge Λ Dm Dout Din x g⁻¹ := by
  refine (star_modeAct _).trans (congrArg modeAct ?_)
  refine Prod.ext ?_ (Prod.ext (funext fun e ↦ ?_) (funext fun e ↦ ?_))
  · exact (conjTranspose_mulSingle x _).trans (by rw [conjTranspose_eq_inv (hDm x)])
  · by_cases h : Λ.src e = x <;> simp [h, conjTranspose_eq_inv (hDout e)]
  · by_cases h : Λ.dst e = x <;> simp [h, conjTranspose_eq_inv (hDin e)]

/-- **The operator of a vertex is gauge invariant**: `O A(x) Ω(x) A(x)†` commutes with the gauge
transformation of all the modes at `x`, for unitary representations and an observable `O` that
commutes with it. Source: arXiv:1607.08115, `treeven2` and `treodd2`, lines 1327–1330. -/
theorem commute_virtualGauge_vertexWeight (hDm : ∀ x g, Dm x g ∈ unitaryGroup (n x) ℂ)
    (hDout : ∀ e g, Dout e g ∈ unitaryGroup (r e) ℂ)
    (hDin : ∀ e g, Din e g ∈ unitaryGroup (s e) ℂ) (x : V) (g : G)
    {O : Module.End ℂ (Fock (Mode n r s))} (hO : Commute (virtualGauge Λ Dm Dout Din x g) O) :
    Commute (virtualGauge Λ Dm Dout Din x g) (T.vertexWeight x O) := by
  have hM : IsOneOn (localMatrix (Pi.mulSingle x (Dm x g),
      (fun e ↦ if Λ.src e = x then Dout e g else 1),
      fun e ↦ if Λ.dst e = x then Din e g else 1)) (vertexModes (n := n) (r := r) (s := s) Λ x)ᶜ :=
    isOneOn_localMatrix (fun y i h ↦ Pi.mulSingle_eq_of_ne h _)
      (fun e i h ↦ ite_eq_right h) fun e i h ↦ ite_eq_right h
  have hΩ : Commute (virtualGauge Λ Dm Dout Din x g) (emptyProj (vertexModes Λ x)) :=
    (secondQ_mul_emptyProj hM).trans (emptyProj_mul_secondQ hM).symm
  have hA : Commute (virtualGauge Λ Dm Dout Din x g) (star (T.A x)) := by
    have h := (T.A_invariant x g⁻¹).star_star
    rwa [star_virtualGauge hDm hDout hDin, inv_inv] at h
  exact hO.mul_right (((T.A_invariant x g).mul_right hΩ).mul_right hA)

end FermionicPEPS

end LGT

end
