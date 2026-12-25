/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.Digital.FullStep

/-!
# The gauge–matter step mediated by a register of controls

In the digital scheme of arXiv:1804.02082 the gauge field and the matter need not interact
directly: every interaction can go through controls, one in every second cube (lines 501–515).
The controls `j : C`, each a copy of the gauge group in `|e⟩`, are coupled to the links `ε j`:

1. every control copies the group element of its link, `∏_j 𝒰(ε j)`;
2. every control rotates the matter at the source of its link, `∏_j 𝒰̃_W†(j)`;
3. the fermions tunnel freely along the links `ε j`, `e^{-iτ Σ_j H_t(ε j)}`;
4. the rotation of step 2 is undone, `∏_j 𝒰̃_W(j)`;
5. the copies of step 1 are undone, `∏_j 𝒰†(ε j)`.

On `|ψ⟩ ⊗ |e, …, e⟩` this acts as `e^{-iτ Σ_j H_GM(ε j)}` on the links and the matter and returns
every control to `|e⟩` (`LGT.Digital.controlledGaugeMatterStep_mul_attachKet`), exactly and for
every lattice, provided that the links `ε j` start at different vertices and none of them ends
where another starts. This is the condition that makes the source place the controls in every
second cube and treat one direction at a time.

The reason is the stator relation for operators controlled by a register: if an operator `U` of
the system satisfies `F(k) P_k = P_k U` for every value `k` of the copied variable, with `P_k` the
projection onto that value, then the operators `F(k)` controlled by the register act on the stator
as `U` (`LGT.Digital.controlOp_mul_stator`). For `F(h) = ∏_j θ_{h j}(src ε_j)` the operator `U` is
the parallel gauge–matter interaction `∏_j 𝒰_W(ε j)`.

Source: Bender, Zohar, Farace and Cirac, arXiv:1804.02082, `main.tex`, lines 501–515, with the
isometry of lines 200–234 and `GMInt`, lines 425–427.

**Scope restriction (finite groups):** `G` is finite and the matter finite-dimensional, as in
`LGTLean.Reduction.Digital.Plaquette`; the source allows compact groups. Documented in
`docs/paper-gaps/bzfc18_trotter_constants.tex`.

## Main definitions

* `LGT.Digital.controlOp` — operators of the system controlled by an ancilla.
* `LGT.Digital.registerCopy` — the controls copy the group elements of the links.
* `LGT.Digital.registerCharge` — the gauge transformations of the matter at the sources of the
  links, by the group elements of the register.
* `LGT.Digital.controlledGaugeMatterStep` — the five-step sequence.

## Main results

* `LGT.Digital.controlOp_mul_stator` — the stator relation of a controlled operator.
* `LGT.Digital.controlOp_sequence_mul_attachKet` — a free evolution between two controlled
  operators, on the stator.
* `LGT.Digital.registerCharge_mul_linkIndicator` — on fixed group elements of the links, the
  parallel gauge–matter interaction is the gauge transformation by these elements.
* `LGT.Digital.controlledGaugeMatterStep_mul_attachKet` — the sequence is exact.
-/

open Matrix NormedSpace
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace Digital

/-! ### Operators controlled by the ancilla -/

section ControlOp

variable {𝕜 Y K : Type*} [CommRing 𝕜] [Fintype Y] [DecidableEq Y] [Group K] [Fintype K]
  [DecidableEq K]

/-- **An operator of the system controlled by the ancilla**, `Σ_k F(k) ⊗ |k⟩⟨k|`. For
`F(k) = θ_k` on the matter this is the interaction `𝒰̃_W` of the control with the matter.
Source: arXiv:1804.02082, lines 504–506. -/
def controlOp (F : K → Matrix Y Y 𝕜) : Matrix (Y × K) (Y × K) 𝕜 :=
  ∑ k, F k ⊗ₖ diagonal (Pi.single k 1)

omit [Fintype Y] [DecidableEq Y] [Group K] in
theorem controlOp_apply (F : K → Matrix Y Y 𝕜) (p q : Y × K) :
    controlOp F p q = if p.2 = q.2 then F q.2 p.1 q.1 else 0 := by
  simp only [controlOp, Matrix.sum_apply, kroneckerMap_apply, diagonal_apply, Pi.single_apply]
  by_cases h : p.2 = q.2
  · simp [h]
  · simp [h]

omit [Fintype Y] [DecidableEq Y] [Group K] in
/-- The operator that does not depend on the ancilla is `T ⊗ 1`. -/
theorem controlOp_const (T : Matrix Y Y 𝕜) :
    controlOp (fun _ : K ↦ T) = T ⊗ₖ (1 : Matrix K K 𝕜) := by
  ext p q
  simp [controlOp_apply, Matrix.one_apply]

/-- **The stator relation of a controlled operator**: let the ancilla hold a copy of `c`. If
`F(k) P_k = P_k U` for every `k`, with `P_k` the projection onto `c = k`, then the controlled
operator acts on the stator as `U`: `(Σ_k F(k) ⊗ |k⟩⟨k|) S = S U`. Source: arXiv:1804.02082,
lines 504 and 200–234. -/
theorem controlOp_mul_stator {c : Y → K} {F : K → Matrix Y Y 𝕜} {U : Matrix Y Y 𝕜}
    (h : ∀ k, F k * diagonal (fun y ↦ if c y = k then 1 else 0) =
      diagonal (fun y ↦ if c y = k then 1 else 0) * U) :
    controlOp F * stator (ctrlMul 𝕜 c) (Pi.single 1 1) =
      stator (ctrlMul 𝕜 c) (Pi.single 1 1) * U := by
  rw [stator_ctrlMul]
  ext ⟨y, k⟩ x
  have hk := congrFun (congrFun (h k) y) x
  rw [mul_diagonal, diagonal_mul] at hk
  simp only [Matrix.mul_apply, controlOp_apply, of_apply, Fintype.sum_prod_type]
  simp only [ite_and, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  by_cases hx : c x = k
  · subst hx
    simpa [eq_comm (a := c x)] using hk
  · simpa [hx, Ne.symm hx, eq_comm (a := k)] using hk

/-- **A free evolution between two controlled operators**: with the copy of `c` in the ancilla
created before and undone after, `(Σ_k F'(k) ⊗ |k⟩⟨k|)(T ⊗ 1)(Σ_k F(k) ⊗ |k⟩⟨k|)` acts on
`|ψ⟩ ⊗ |e⟩` as `U' T U` and returns the ancilla to `|e⟩`, for `U`, `U'` as in
`LGT.Digital.controlOp_mul_stator` and `T` commuting with the projections onto the values of
`c`. Source: arXiv:1804.02082, lines 501–515. -/
theorem controlOp_sequence_mul_attachKet [StarRing 𝕜] {c : Y → K} {F F' : K → Matrix Y Y 𝕜}
    {T U U' : Matrix Y Y 𝕜}
    (h : ∀ k, F k * diagonal (fun y ↦ if c y = k then 1 else 0) =
      diagonal (fun y ↦ if c y = k then 1 else 0) * U)
    (h' : ∀ k, F' k * diagonal (fun y ↦ if c y = k then 1 else 0) =
      diagonal (fun y ↦ if c y = k then 1 else 0) * U')
    (hT : ∀ k, Commute T (diagonal fun y ↦ if c y = k then 1 else 0)) :
    (ctrlMul 𝕜 c)ᴴ * controlOp F' * (T ⊗ₖ (1 : Matrix K K 𝕜)) * controlOp F * ctrlMul 𝕜 c *
        attachKet (Pi.single (1 : K) (1 : 𝕜)) =
      attachKet (Pi.single (1 : K) (1 : 𝕜)) * (U' * T * U) := by
  have h₁ := controlOp_mul_stator h
  have h₂ := controlOp_mul_stator (F := fun _ ↦ T) fun k ↦ (hT k).eq
  have h₃ := controlOp_mul_stator h'
  rw [controlOp_const] at h₂
  simp only [Matrix.mul_assoc]
  rw [← stator, h₁, ← Matrix.mul_assoc _ (stator _ _), h₂, Matrix.mul_assoc (stator _ _),
    ← Matrix.mul_assoc (controlOp F'), h₃, stator]
  simp only [← Matrix.mul_assoc]
  rw [conjTranspose_ctrlMul_mul_ctrlMul, Matrix.one_mul]

end ControlOp

/-! ### The interaction of a register with the matter -/

section Register

open GaugeSystem

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*} [Fintype n]
  [DecidableEq n] {D : G →* Matrix n n ℂ} {V E : Type*} [Fintype E] [DecidableEq E]
  {Λ : Lattice V E} {AL : E → Type*} {AM : V → Type*} [∀ e, Ring (AL e)]
  [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)] {M : Type*} [Fintype M]
  [DecidableEq M] {S : GaugeSystem Λ D AL AM (Matrix ((E → G) × M) ((E → G) × M) ℂ)}
  {Q : ∀ e, G → AL e} {C : Type*} [Fintype C] [DecidableEq C]

omit [Group G] [Fintype C] in
/-- An operator that commutes with the projections of every link onto its group elements commutes
with every function of the group elements of the links: it does not change them. -/
theorem commute_diagonal_of_forall_link {B : Matrix ((E → G) × M) ((E → G) × M) ℂ}
    (hB : ∀ (e : E) (g : G),
      Commute (diagonal fun q : (E → G) × M ↦ if q.1 e = g then (1 : ℂ) else 0) B)
    (f : (E → G) → ℂ) : Commute (diagonal fun q : (E → G) × M ↦ f q.1) B := by
  ext p q
  rw [diagonal_mul, mul_diagonal]
  by_cases h : p.1 = q.1
  · rw [h, mul_comm]
  · obtain ⟨e, he⟩ := Function.ne_iff.mp h
    have := congrFun (congrFun (hB e (p.1 e)) p) q
    rw [diagonal_mul, mul_diagonal] at this
    simp only [ite_true, one_mul, Ne.symm he, ite_false, mul_zero] at this
    rw [this, mul_zero, zero_mul]

variable (G M) in
/-- **The simultaneous interaction of the controls with one link each**, `∏_j 𝒰(ε j)`: the control
`j` is translated by the group element of the link `ε j`,
`|g, m⟩|h⟩ ↦ |g, m⟩|(g(ε j) h j)_j⟩`. Source: arXiv:1804.02082, `groupstatorcreate`, lines
278–281, and line 503. -/
def registerCopy (ε : C → E) : Matrix (((E → G) × M) × (C → G)) (((E → G) × M) × (C → G)) ℂ :=
  ctrlMul ℂ fun q j ↦ q.1 (ε j)

variable (S) in
/-- **The rotation of the matter by a register**: the product `∏_j θ_{h j}(src ε_j)` of the gauge
transformations of the matter at the sources of the links `ε j`, by the group elements `h j` of
the controls. Source: arXiv:1804.02082, lines 504–506. -/
def registerCharge (ε : C → E) (h : C → G) : (Matrix ((E → G) × M) ((E → G) × M) ℂ)ˣ :=
  (Finset.univ.toList.map fun j ↦ S.matterChargeUnit (Λ.src (ε j)) (h j)).prod

variable (hQ : ∀ e, (S.link e).IsGroupElementBasis (Q e)) (hdiag : IsLinkDiagonal S Q)

include hdiag in
omit [Fintype C] in
theorem commute_diagonal_matterEmb (f : (E → G) → ℂ) (x : V) (b : AM x) :
    Commute (diagonal fun q : (E → G) × M ↦ f q.1) (S.matterEmb x b) :=
  commute_diagonal_of_forall_link (fun e g ↦ by
    rw [← hdiag e g]
    exact S.link_matter_commute e x _ _) f

omit [DecidableEq C] in
include hdiag in
/-- **On fixed group elements of the links the parallel gauge–matter interaction is a gauge
transformation**: with `P_h` the projection onto `g(ε j) = h j` for all `j`,
`∏_j θ_{h j}(src ε_j) P_h = P_h ∏_j 𝒰_W(ε j)`. Source: arXiv:1804.02082, lines 405–427
and 504. -/
theorem registerCharge_mul_linkIndicator (ε : C → E) (h : C → G) :
    (registerCharge S ε h : Matrix _ _ ℂ) *
        diagonal (fun q : (E → G) × M ↦ if (fun j ↦ q.1 (ε j)) = h then (1 : ℂ) else 0) =
      diagonal (fun q : (E → G) × M ↦ if (fun j ↦ q.1 (ε j)) = h then (1 : ℂ) else 0) *
        (S.parallelGaugeMatterUnit hQ (Finset.univ.toList.map ε) : Matrix _ _ ℂ) := by
  set P : Matrix ((E → G) × M) ((E → G) × M) ℂ :=
    diagonal (fun q : (E → G) × M ↦ if (fun j ↦ q.1 (ε j)) = h then (1 : ℂ) else 0) with hP
  have hone : ∀ j, P * (S.gaugeMatterUnit (hQ (ε j)) (Λ.src (ε j)) : Matrix _ _ ℂ) =
      (S.matterChargeUnit (Λ.src (ε j)) (h j) : Matrix _ _ ℂ) * P := fun j ↦ by
    have hsel : ∀ g, P * S.linkEmb (ε j) (Q (ε j) g) = if g = h j then P else 0 := fun g ↦ by
      rw [hdiag, hP, diagonal_mul_diagonal]
      split_ifs with hg
      · subst hg
        congr 1
        funext q
        by_cases hq : (fun j ↦ q.1 (ε j)) = h
        · simp [hq, ← congrFun hq j]
        · simp [hq]
      · rw [← diagonal_zero]
        congr 1
        funext q
        by_cases hq : (fun j ↦ q.1 (ε j)) = h
        · have : ¬q.1 (ε j) = g := fun h' ↦ hg (h'.symm.trans (congrFun hq j))
          simp [this]
        · simp [hq]
    rw [gaugeMatterUnit_val, Finset.mul_sum]
    simp only [← Matrix.mul_assoc, hsel, ite_mul, Matrix.zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [matterChargeUnit_val]
    exact (commute_diagonal_matterEmb hdiag
      (fun g ↦ if (fun j ↦ g (ε j)) = h then (1 : ℂ) else 0) _ _).eq
  rw [registerCharge, parallelGaugeMatterUnit]
  generalize (Finset.univ : Finset C).toList = l
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.map_cons, List.prod_cons,
      Units.val_mul, Units.val_mul, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, ← hone,
      Matrix.mul_assoc]

omit [DecidableEq C] in
include hdiag in
/-- The inverse of `LGT.Digital.registerCharge_mul_linkIndicator`. -/
theorem registerCharge_inv_mul_linkIndicator (ε : C → E) (h : C → G) :
    (↑(registerCharge S ε h)⁻¹ : Matrix _ _ ℂ) *
        diagonal (fun q : (E → G) × M ↦ if (fun j ↦ q.1 (ε j)) = h then (1 : ℂ) else 0) =
      diagonal (fun q : (E → G) × M ↦ if (fun j ↦ q.1 (ε j)) = h then (1 : ℂ) else 0) *
        (↑(S.parallelGaugeMatterUnit hQ (Finset.univ.toList.map ε))⁻¹ : Matrix _ _ ℂ) := by
  rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, Units.eq_mul_inv_iff_mul_eq]
  exact (registerCharge_mul_linkIndicator hQ hdiag ε h).symm

/-! ### The five-step sequence -/

variable [LinearOrder V] [Fintype V] (sgn : ∀ v, AM v)

/-- The free tunnelling along a link commutes with the operators of the links. -/
theorem commute_linkEmb_hoppingTerm (e e' : E) (a : AL e) (t t' : ℂ) :
    Commute (S.linkEmb e a) (S.hoppingTerm sgn t t' e') := by
  have hcr : ∀ x i, Commute (S.linkEmb e a) (S.jwCreation sgn x i) := fun x i ↦
    (S.commute_jwStringOn_linkEmb sgn _ e a).symm.mul_right (S.link_matter_commute e x _ _)
  have han : ∀ x i, Commute (S.linkEmb e a) (S.jwAnnihilation sgn x i) := fun x i ↦
    (S.commute_jwStringOn_linkEmb sgn _ e a).symm.mul_right (S.link_matter_commute e x _ _)
  have hfree : ∀ x y, Commute (S.linkEmb e a) (S.freeHopping sgn x y) := fun x y ↦
    Commute.sum_right _ _ _ fun i _ ↦ (hcr x i).mul_right (han y i)
  exact ((hfree _ _).smul_right t).add_right ((hfree _ _).smul_right t')

variable (S) in
/-- **The gauge–matter step mediated by controls**: the controls `j` copy the group elements of
the links `ε j`, rotate the matter at the sources of these links, the fermions tunnel freely
along the links, and the rotation and the copies are undone. With `s = -iτ` this is
`∏_x 𝒰_1†(x) 𝒰̃_W(x, 1) e^{-iH_t(x,1)τ} 𝒰̃_W†(x, 1) 𝒰_1(x)`. Source: arXiv:1804.02082,
lines 501–515. -/
def controlledGaugeMatterStep (ε : C → E) (t t' : E → ℂ) (s : ℂ) :
    Matrix (((E → G) × M) × (C → G)) (((E → G) × M) × (C → G)) ℂ :=
  (registerCopy G M ε)ᴴ *
    controlOp (fun h : C → G ↦ (registerCharge S ε h : Matrix _ _ ℂ)) *
    (exp (s • ∑ j, S.hoppingTerm sgn (t (ε j)) (t' (ε j)) (ε j)) ⊗ₖ
      (1 : Matrix (C → G) (C → G) ℂ)) *
    controlOp (fun h : C → G ↦ (↑(registerCharge S ε h)⁻¹ : Matrix _ _ ℂ)) *
    registerCopy G M ε

include hQ hdiag in
/-- **The gauge–matter step mediated by controls is exact**: if the links `ε j` start at
different vertices and none of them ends where another starts, the five-step sequence acts on
`|ψ⟩ ⊗ |e, …, e⟩` as `e^{s Σ_j H_GM(ε j)}` on the links and the matter and returns every control
to `|e⟩`. Source: arXiv:1804.02082, lines 501–515. -/
theorem controlledGaugeMatterStep_mul_attachKet (hτ : ∀ v, sgn v ∈ (S.matter v).invariants)
    {ε : C → E} (hsrc : Function.Injective fun j ↦ Λ.src (ε j))
    (hsd : ∀ j j', Λ.src (ε j) ≠ Λ.dst (ε j')) (t t' : E → ℂ) (s : ℂ) :
    controlledGaugeMatterStep S sgn ε t t' s * attachKet (Pi.single (1 : C → G) (1 : ℂ)) =
      attachKet (Pi.single (1 : C → G) (1 : ℂ)) *
        exp (s • ∑ j, S.gaugeMatterTerm sgn (t (ε j)) (t' (ε j)) (ε j)) := by
  have hT : ∀ h : C → G, Commute
      (exp (s • ∑ j, S.hoppingTerm sgn (t (ε j)) (t' (ε j)) (ε j)))
      (diagonal fun q : (E → G) × M ↦ if (fun j ↦ q.1 (ε j)) = h then (1 : ℂ) else 0) :=
    fun h ↦ by
      refine Commute.exp_left ?_
      refine Commute.smul_left (Commute.symm ?_) s
      refine commute_diagonal_of_forall_link (fun e g ↦ ?_)
        fun g ↦ if (fun j ↦ g (ε j)) = h then (1 : ℂ) else 0
      rw [← hdiag e g]
      exact Commute.sum_right _ _ _ fun j _ ↦ commute_linkEmb_hoppingTerm sgn _ _ _ _ _
  have hnodup : ((Finset.univ.toList.map ε).map Λ.src).Nodup := by
    rw [List.map_map]
    exact (Finset.nodup_toList _).map hsrc
  have hsd' : ∀ e ∈ Finset.univ.toList.map ε, ∀ e' ∈ Finset.univ.toList.map ε,
      Λ.src e ≠ Λ.dst e' := by
    simpa using hsd
  have key := S.parallelGaugeMatter_evolution sgn hτ
    (fun e ↦ S.isGaugeMatterUnit_gaugeMatterUnit (hQ e) _) t t' s _ hnodup hsd'
  simp only [List.map_map, Function.comp_def, Finset.sum_map_toList] at key
  rw [controlledGaugeMatterStep, registerCopy, controlOp_sequence_mul_attachKet
    (registerCharge_inv_mul_linkIndicator hQ hdiag ε)
    (registerCharge_mul_linkIndicator hQ hdiag ε) hT]
  simp only [GaugeSystem.parallelGaugeMatterUnit, List.map_map, Function.comp_def]
  rw [key]

end Register

end Digital

end LGT
