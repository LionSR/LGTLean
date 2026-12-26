/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.QuantumLinkSU2.SymmetricPower

/-!
# Gauge-invariant states of the rishon family on one plaquette

On a plaquette with the vertices `0, 1, 2, 3` and the links `0 → 1`, `1 → 2`, `3 → 2`, `0 → 3`, with
`N` bosonic rishons on every link (`LGT.QuantumLinkSU2.rishonRep`), there are gauge-invariant states
different from zero for every `N` (`LGT.QuantumLinkSU2.gaussStates_rishonRep_ne_bot`): all rishons
of the two links at the vertex `0` are at this vertex and form a singlet, and so do those of the two
links at the vertex `2`.

So the failure of the Kogut–Susskind limit for this family on the gauge-invariant states of a
plaquette holds without a further hypothesis
(`LGT.QuantumLinkSU2.not_forall_tendsto_groundEnergy_rishonRep_plaquette`).
-/

open scoped InnerProductSpace
open Filter Topology

noncomputable section

namespace LGT.QuantumLinkSU2

/-! ### An invariant bilinear form -/

section Pairing

variable {N : ℕ}

/-- The bilinear form `∑_{p, q} ∏_k F (p k) (q k) f(p) g(q)`. -/
def pairing (F : Matrix (Fin 4) (Fin 4) ℂ) (f g : TensorSpace N) : ℂ :=
  ∑ p, ∑ q, (∏ k, F (p k) (q k)) * (f p * g q)

theorem pairing_swap (F : Matrix (Fin 4) (Fin 4) ℂ) (f g : TensorSpace N) :
    pairing F f g = pairing F.transpose g f := by
  rw [pairing, Finset.sum_comm, pairing]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
    simp only [Matrix.transpose_apply]; ring

/-- Exchange of the coordinate `k` with a further coordinate. -/
private def exchange (k : Fin N) : (Fin N → Fin 4) × Fin 4 ≃ (Fin N → Fin 4) × Fin 4 where
  toFun x := (Function.update x.1 k x.2, x.1 k)
  invFun x := (Function.update x.1 k x.2, x.1 k)
  left_inv x := by simp
  right_inv x := by simp

/-- A one-particle operator moved to the form. -/
theorem pairing_power_left (F A : Matrix (Fin 4) (Fin 4) ℂ) (f g : TensorSpace N) :
    pairing F (power N A f) g = ∑ k, ∑ p, ∑ q, ((∏ l ∈ Finset.univ.erase k, F (p l) (q l)) *
      (A.transpose * F) (p k) (q k)) * (f p * g q) := by
  have h1 : pairing F (power N A f) g = ∑ k, ∑ q, ∑ p, ∑ j,
      (∏ l, F (p l) (q l)) * (A (p k) j * f (Function.update p k j) * g q) := by
    simp only [pairing, power_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset (Fin N → Fin 4)))
      (t := (Finset.univ : Finset (Fin N)))]
  rw [h1]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin N → Fin 4)))
    (t := (Finset.univ : Finset (Fin N → Fin 4)))]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← Fintype.sum_prod_type', ← (exchange k).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [exchange, Equiv.coe_fn_mk, Function.update_self, Function.update_idem,
    Function.update_eq_self, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Function.update_self]
  have h2 : ∏ l ∈ Finset.univ.erase k, F (Function.update p k j l) (q l) =
      ∏ l ∈ Finset.univ.erase k, F (p l) (q l) :=
    Finset.prod_congr rfl fun l hl ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [h2]
  ring

theorem pairing_power_right (F A : Matrix (Fin 4) (Fin 4) ℂ) (f g : TensorSpace N) :
    pairing F f (power N A g) = ∑ k, ∑ p, ∑ q, ((∏ l ∈ Finset.univ.erase k, F (p l) (q l)) *
      (F * A) (p k) (q k)) * (f p * g q) := by
  rw [pairing_swap, pairing_power_left]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← Matrix.transpose_mul]
  simp only [Matrix.transpose_apply]
  ring

/-- **The form is invariant** under the sum of `A` on both sides if `Aᵀ F + F A = 0`. -/
theorem pairing_invariant {F A : Matrix (Fin 4) (Fin 4) ℂ} (h : A.transpose * F + F * A = 0)
    (f g : TensorSpace N) : pairing F (power N A f) g + pairing F f (power N A g) = 0 := by
  rw [pairing_power_left, pairing_power_right, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  have h1 : (A.transpose * F) (p k) (q k) + (F * A) (p k) (q k) = 0 :=
    congrFun (congrFun h (p k)) (q k)
  linear_combination ((∏ l ∈ Finset.univ.erase k, F (p l) (q l)) * (f p * g q)) * h1

theorem pairing_left_eq_zero {F A : Matrix (Fin 4) (Fin 4) ℂ} (h : A.transpose * F = 0)
    (f g : TensorSpace N) : pairing F (power N A f) g = 0 := by
  rw [pairing_power_left, h]; simp

theorem pairing_right_eq_zero {F A : Matrix (Fin 4) (Fin 4) ℂ} (h : F * A = 0)
    (f g : TensorSpace N) : pairing F f (power N A g) = 0 := by
  rw [pairing_power_right, h]; simp

/-- The form as a bilinear map. -/
def pairingMap (F : Matrix (Fin 4) (Fin 4) ℂ) :
    TensorSpace N →ₗ[ℂ] TensorSpace N →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (pairing F)
    (fun f f' g ↦ by simp [pairing, add_mul, mul_add, Finset.sum_add_distrib])
    (fun c f g ↦ by simp [pairing, Finset.mul_sum, mul_assoc, mul_left_comm])
    (fun f g g' ↦ by simp [pairing, mul_add, Finset.sum_add_distrib])
    (fun c f g ↦ by simp [pairing, Finset.mul_sum, mul_left_comm])

end Pairing

/-! ### Coordinates -/

section Coordinates

/-- A symmetric operator applied to the vector of a linear form. -/
theorem symmetric_apply_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Module.End ℂ (EuclideanSpace ℂ ι)} (hT : T.IsSymmetric)
    (lam : EuclideanSpace ℂ ι →ₗ[ℂ] ℂ) (i : ι) :
    T (WithLp.toLp 2 fun j ↦ star (lam (EuclideanSpace.single j 1))) i =
      star (lam (T (EuclideanSpace.single i 1))) := by
  have h1 : ∀ v : EuclideanSpace ℂ ι, v i = ⟪EuclideanSpace.single i (1 : ℂ), v⟫_ℂ := fun v ↦ by
    rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  have h2 : ∀ v : EuclideanSpace ℂ ι,
      ⟪v, WithLp.toLp 2 fun j ↦ star (lam (EuclideanSpace.single j 1))⟫_ℂ = star (lam v) :=
    fun v ↦ by
      have hv : v = ∑ j, v j • EuclideanSpace.single j (1 : ℂ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hv]
      simp [PiLp.inner_apply, map_sum, mul_comm]
  rw [h1, ← hT, h2]

/-- An operator of one link on a state that is a linear form in the coordinate of this link. -/
theorem linkOp_apply_of_form {E : Type*} [Fintype E] [DecidableEq E] {ι : E → Type*}
    [∀ e, Fintype (ι e)] [∀ e, DecidableEq (ι e)] {e : E}
    {T : Module.End ℂ (EuclideanSpace ℂ (ι e))} (hT : T.IsSymmetric) {ψ : LatticeSpace ι}
    {q : ∀ e, ι e} {lam : EuclideanSpace ℂ (ι e) →ₗ[ℂ] ℂ} {c : ℂ}
    (h : ∀ j, ψ (Function.update q e j) = c * star (lam (EuclideanSpace.single j 1))) :
    linkOp e T ψ q = c * star (lam (T (EuclideanSpace.single (q e) 1))) := by
  have h1 : slice e (Equiv.piSplitAt e ι q).2 ψ =
      c • WithLp.toLp 2 fun j ↦ star (lam (EuclideanSpace.single j 1)) := by
    ext j
    change ψ ((Equiv.piSplitAt e ι).symm (j, (Equiv.piSplitAt e ι q).2)) = _
    rw [piSplitAt_symm_eq, h]
    rfl
  change T (slice e (Equiv.piSplitAt e ι q).2 ψ) (q e) = _
  rw [h1, map_smul, PiLp.smul_apply, symmetric_apply_conj hT, smul_eq_mul]

end Coordinates

/-! ### The plaquette -/

section Plaquette

/-- The plaquette with the links `0 → 1`, `1 → 2`, `3 → 2`, `0 → 3`. -/
def plaquetteLattice : Lattice (Fin 4) (Fin 4) where
  src := ![0, 1, 3, 0]
  dst := ![1, 2, 2, 3]

/-- The antisymmetric form of the two states at the left end. -/
private def formL : Matrix (Fin 4) (Fin 4) ℂ := !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- The antisymmetric form of the two states at the right end. -/
private def formR : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]

local macro "entries" : tactic => `(tactic|
  (ext i j
   fin_cases i <;> fin_cases j <;>
     simp [spinorL, spinorR, formL, formR, Matrix.mul_apply, Fin.sum_univ_four] <;> ring_nf))

private theorem formL_left (a : Fin 3) :
    (spinorL a).transpose * formL + formL * spinorL a = 0 := by fin_cases a <;> entries
private theorem formR_right (a : Fin 3) :
    (spinorR a).transpose * formR + formR * spinorR a = 0 := by fin_cases a <;> entries
private theorem formL_right (a : Fin 3) :
    (spinorR a).transpose * formL = 0 ∧ formL * spinorR a = 0 := by
  constructor <;> fin_cases a <;> entries
private theorem formR_left (a : Fin 3) :
    (spinorL a).transpose * formR = 0 ∧ formR * spinorL a = 0 := by
  constructor <;> fin_cases a <;> entries

variable (N : ℕ)

/-- The basis vector `i` of the link space as a symmetric state. -/
private def vec : EuclideanSpace ℂ (Fin (Module.finrank ℂ (symmetricStates N))) →ₗ[ℂ]
    TensorSpace N := (coordinates (symmetricStates N)).toLinearMap

/-- The form in coordinates. -/
private def form (F : Matrix (Fin 4) (Fin 4) ℂ)
    (i j : Fin (Module.finrank ℂ (symmetricStates N))) : ℂ :=
  star (pairing F (vec N (EuclideanSpace.single i 1)) (vec N (EuclideanSpace.single j 1)))

/-- **A gauge-invariant state of the plaquette**: singlets at the vertices `0` and `2`. -/
private def plaquetteState :
    LatticeSpace fun _ : Fin 4 ↦ Fin (Module.finrank ℂ (symmetricStates N)) :=
  WithLp.toLp 2 fun q ↦ form N formL (q 0) (q 3) * form N formR (q 1) (q 2)

variable {N}

/-- The state is not zero if the forms are not zero on the symmetric states. -/
private theorem exists_form_ne_zero {F : Matrix (Fin 4) (Fin 4) ℂ} {v w : Fin 4} (h : F v w ≠ 0) :
    ∃ i j, form N F i j ≠ 0 := by
  by_contra hF
  push Not at hF
  have h1 : ∀ x y, pairing F (vec N x) (vec N y) = 0 := by
    have h2 : (pairingMap F).compl₁₂ (vec N) (vec N) = 0 := by
      refine (EuclideanSpace.basisFun _ ℂ).toBasis.ext fun i ↦
        (EuclideanSpace.basisFun _ ℂ).toBasis.ext fun j ↦ ?_
      have h3 := star_eq_zero.1 (hF i j)
      simp only [LinearMap.compl₁₂_apply, OrthonormalBasis.coe_toBasis,
        EuclideanSpace.basisFun_apply, LinearMap.zero_apply]
      exact h3
    exact fun x y ↦ LinearMap.congr_fun (LinearMap.congr_fun h2 x) y
  -- the states in which all particles are in the state `v`, and all in the state `w`
  let δ : Fin 4 → TensorSpace N := fun v ↦ WithLp.toLp 2 fun q ↦ if q = fun _ ↦ v then 1 else 0
  have hδ : ∀ v, ∃ x, vec N x = δ v := fun v ↦ by
    have hmem : δ v ∈ symmetricStates N := fun σ q ↦ by
      have e : q ∘ σ = (fun _ ↦ v) ↔ q = fun _ ↦ v :=
        ⟨fun h ↦ funext fun k ↦ by simpa using congrFun h (σ.symm k), fun h ↦ by rw [h]; rfl⟩
      exact if_congr e rfl rfl
    exact ⟨(stdOrthonormalBasis ℂ (symmetricStates N)).repr ⟨δ v, hmem⟩, by
      simp [vec, coordinates]⟩
  obtain ⟨x, hx⟩ := hδ v
  obtain ⟨y, hy⟩ := hδ w
  have h4 := h1 x y
  rw [hx, hy, pairing, Finset.sum_eq_single (fun _ ↦ v), Finset.sum_eq_single (fun _ ↦ w)] at h4
  · simp [δ, Finset.prod_const, h] at h4
  · intro q _ hq; simp [δ, hq]
  · simp
  · intro p _ hp; simp [δ, hp]
  · simp

private theorem plaquetteState_ne_zero : plaquetteState N ≠ 0 := fun h ↦ by
  obtain ⟨i, j, h1⟩ := exists_form_ne_zero (N := N) (F := formL) (v := 0) (w := 1)
    (by simp [formL])
  obtain ⟨i', j', h2⟩ := exists_form_ne_zero (N := N) (F := formR) (v := 2) (w := 3)
    (by simp [formR])
  exact mul_ne_zero h1 h2 (congrFun (congrArg WithLp.ofLp h) ![i, i', j', j])

private theorem vec_op {A : Matrix (Fin 4) (Fin 4) ℂ} (x) :
    vec N (inCoordinates (symmetricStates N) (power N A) (fun _ ↦ power_mem_symmetricStates A) x) =
      power N A (vec N x) := coordinates_inCoordinates _ _ _ _

/-- The four links: an operator of one link acts on one argument of a form. -/
private theorem linkOp_state {A : Matrix (Fin 4) (Fin 4) ℂ}
    (hA : (inCoordinates (symmetricStates N) (power N A)
      fun _ ↦ power_mem_symmetricStates A).IsSymmetric)
    (q : Fin 4 → Fin (Module.finrank ℂ (symmetricStates N))) :
    let T := inCoordinates (symmetricStates N) (power N A) fun _ ↦ power_mem_symmetricStates A
    let x := fun e ↦ vec N (EuclideanSpace.single (q e) 1)
    linkOp (0 : Fin 4) T (plaquetteState N) q =
        form N formR (q 1) (q 2) * star (pairing formL (power N A (x 0)) (x 3)) ∧
      linkOp (3 : Fin 4) T (plaquetteState N) q =
        form N formR (q 1) (q 2) * star (pairing formL (x 0) (power N A (x 3))) ∧
      linkOp (1 : Fin 4) T (plaquetteState N) q =
        form N formL (q 0) (q 3) * star (pairing formR (power N A (x 1)) (x 2)) ∧
      linkOp (2 : Fin 4) T (plaquetteState N) q =
        form N formL (q 0) (q 3) * star (pairing formR (x 1) (power N A (x 2))) := by
  intro T x
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (linkOp_apply_of_form (e := (0 : Fin 4)) hA (c := form N formR (q 1) (q 2))
      (lam := ((pairingMap formL).flip (x 3)).comp (vec N)) fun j ↦ ?_).trans ?_
    · exact mul_comm _ _
    · rw [LinearMap.comp_apply, vec_op]; rfl
  · refine (linkOp_apply_of_form (e := (3 : Fin 4)) hA (c := form N formR (q 1) (q 2))
      (lam := (pairingMap formL (x 0)).comp (vec N)) fun j ↦ ?_).trans ?_
    · exact mul_comm _ _
    · rw [LinearMap.comp_apply, vec_op]; rfl
  · refine (linkOp_apply_of_form (e := (1 : Fin 4)) hA (c := form N formL (q 0) (q 3))
      (lam := ((pairingMap formR).flip (x 2)).comp (vec N)) fun j ↦ ?_).trans ?_
    · rfl
    · rw [LinearMap.comp_apply, vec_op]; rfl
  · refine (linkOp_apply_of_form (e := (2 : Fin 4)) hA (c := form N formL (q 0) (q 3))
      (lam := (pairingMap formR (x 1)).comp (vec N)) fun j ↦ ?_).trans ?_
    · rfl
    · rw [LinearMap.comp_apply, vec_op]; rfl

private theorem state_left (a : Fin 3) (q : Fin 4 → Fin (Module.finrank ℂ (symmetricStates N))) :
    let x := fun e ↦ vec N (EuclideanSpace.single (q e) 1)
    linkOp (0 : Fin 4) ((rishonRep N).L a) (plaquetteState N) q =
        form N formR (q 1) (q 2) * star (pairing formL (power N (spinorL a) (x 0)) (x 3)) ∧
      linkOp (3 : Fin 4) ((rishonRep N).L a) (plaquetteState N) q =
        form N formR (q 1) (q 2) * star (pairing formL (x 0) (power N (spinorL a) (x 3))) ∧
      linkOp (1 : Fin 4) ((rishonRep N).L a) (plaquetteState N) q =
        form N formL (q 0) (q 3) * star (pairing formR (power N (spinorL a) (x 1)) (x 2)) ∧
      linkOp (2 : Fin 4) ((rishonRep N).L a) (plaquetteState N) q =
        form N formL (q 0) (q 3) * star (pairing formR (x 1) (power N (spinorL a) (x 2))) :=
  linkOp_state (A := spinorL a) ((rishonRep N).isLinkAlgebra.left.symm a) q

private theorem state_right (a : Fin 3) (q : Fin 4 → Fin (Module.finrank ℂ (symmetricStates N))) :
    let x := fun e ↦ vec N (EuclideanSpace.single (q e) 1)
    linkOp (0 : Fin 4) ((rishonRep N).R a) (plaquetteState N) q =
        form N formR (q 1) (q 2) * star (pairing formL (power N (spinorR a) (x 0)) (x 3)) ∧
      linkOp (3 : Fin 4) ((rishonRep N).R a) (plaquetteState N) q =
        form N formR (q 1) (q 2) * star (pairing formL (x 0) (power N (spinorR a) (x 3))) ∧
      linkOp (1 : Fin 4) ((rishonRep N).R a) (plaquetteState N) q =
        form N formL (q 0) (q 3) * star (pairing formR (power N (spinorR a) (x 1)) (x 2)) ∧
      linkOp (2 : Fin 4) ((rishonRep N).R a) (plaquetteState N) q =
        form N formL (q 0) (q 3) * star (pairing formR (x 1) (power N (spinorR a) (x 2))) :=
  linkOp_state (A := spinorR a) ((rishonRep N).isLinkAlgebra.right.symm a) q

variable (N) in
/-- **The rishon family has gauge-invariant states on a plaquette**, for every number of rishons. -/
theorem gaussStates_rishonRep_ne_bot :
    gaussStates (fun _ : Fin 4 ↦ rishonRep N) plaquetteLattice ≠ ⊥ := by
  refine (Submodule.ne_bot_iff _).2 ⟨plaquetteState N, ?_, plaquetteState_ne_zero⟩
  simp only [gaussStates, Submodule.mem_iInf, LinearMap.mem_ker]
  intro x a
  have key : ∀ {F A : Matrix (Fin 4) (Fin 4) ℂ}, A.transpose * F + F * A = 0 → ∀ (c : ℂ) f g,
      c * star (pairing F (power N A f) g) + c * star (pairing F f (power N A g)) = 0 :=
    fun h c f g ↦ by rw [← mul_add, ← star_add, pairing_invariant h, star_zero, mul_zero]
  have e0 : Finset.univ.filter (fun e ↦ plaquetteLattice.src e = 0) = {0, 3} := by decide
  have e1 : Finset.univ.filter (fun e ↦ plaquetteLattice.src e = 1) = {1} := by decide
  have e2 : Finset.univ.filter (fun e ↦ plaquetteLattice.src e = 2) = ∅ := by decide
  have e3 : Finset.univ.filter (fun e ↦ plaquetteLattice.src e = 3) = {2} := by decide
  have f0 : Finset.univ.filter (fun e ↦ plaquetteLattice.dst e = 0) = ∅ := by decide
  have f1 : Finset.univ.filter (fun e ↦ plaquetteLattice.dst e = 1) = {0} := by decide
  have f2 : Finset.univ.filter (fun e ↦ plaquetteLattice.dst e = 2) = {1, 2} := by decide
  have f3 : Finset.univ.filter (fun e ↦ plaquetteLattice.dst e = 3) = {3} := by decide
  ext q
  obtain ⟨l0, l3, l1, l2⟩ := state_left a q
  obtain ⟨r0, r3, r1, r2⟩ := state_right a q
  rw [LinearMap.add_apply, PiLp.add_apply]
  have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide +revert
  rcases hx with rfl | rfl | rfl | rfl
  · rw [e0, f0, Finset.sum_pair (by decide), Finset.sum_empty, LinearMap.add_apply,
      PiLp.add_apply, l0, l3, key (formL_left a), LinearMap.zero_apply]
    exact zero_add _
  · rw [e1, f1, Finset.sum_singleton, Finset.sum_singleton, l1, r0,
      pairing_left_eq_zero (formR_left a).1, pairing_left_eq_zero (formL_right a).1, star_zero,
      mul_zero, mul_zero, add_zero]
    rfl
  · rw [e2, f2, Finset.sum_pair (by decide), Finset.sum_empty, LinearMap.add_apply,
      PiLp.add_apply, r1, r2, key (formR_right a), LinearMap.zero_apply]
    exact zero_add _
  · rw [e3, f3, Finset.sum_singleton, Finset.sum_singleton, l2, r3,
      pairing_right_eq_zero (formR_left a).2, pairing_right_eq_zero (formL_right a).2, star_zero,
      mul_zero, mul_zero, add_zero]
    rfl

variable {P : Type*} [Fintype P] {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ}
  (hD : ∀ g, (D g).det = 1) (plaq : P → Σ x : Fin 4, plaquetteLattice.Path x x)

/-- **On the gauge-invariant states of a plaquette the rishon family does not have the
Kogut–Susskind limit**, for any magnetic term. -/
theorem not_forall_tendsto_groundEnergy_rishonRep_plaquette
    (B : ∀ N : ℕ, Module.End ℂ
      (LatticeSpace fun _ : Fin 4 ↦ Fin (Module.finrank ℂ (symmetricStates (N + 1))))) :
    ¬∀ g : ℝ, 0 < g → Tendsto (fun N ↦ groundEnergy
      (quantumLinkHamiltonian (fun _ : Fin 4 ↦ rishonRep (N + 1)) (B N) g)
        (gaussStates (fun _ : Fin 4 ↦ rishonRep (N + 1)) plaquetteLattice)) atTop
          (𝓝 (kogutSusskindEnergy hD plaq g)) :=
  not_forall_tendsto_groundEnergy_rishonRep hD plaq B fun N ↦ gaussStates_rishonRep_ne_bot (N + 1)

end Plaquette

end LGT.QuantumLinkSU2
