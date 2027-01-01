/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ClassHeatKernel
import LGTLean.Net.FiniteInvariantTrace
import LGTLean.Net.KernelReflection
import LGTLean.Net.ReflectionPositivity

/-!
# Reflection positivity for spins in a finite group on the links of a graph

Let `U : E → G` be configurations of a finite group on the links of a graph with a reflection that
exchanges a half `H` of the vertices with its complement (`LGT.IsLinkReflection`), and let

`A = -s Σ_e h_e + V(U)`

with the operator `h` of a real class function `c` on every link, and a real function `V` of the
configuration. Let `S(g)` be the gauge transformation `U_e ↦ g_{s(e)} U_e g_{t(e)}⁻¹`. The weight
`Z(g) = tr (e^A S(g))` is **reflection positive**:
`Σ_g Z(g) F(g) F(g ∘ ϑ)‾ ≥ 0` for every function `F` of the values on `H`
(`LGT.GroupFold.IsFold.exists_sum_eq`), if `V` splits (`LGT.GroupFold.Splits`).

*Proof.* A configuration is the image of a pair `(a, a')` of configurations
(`LGT.GroupFold.lift`): `U_e = a_e` for a link in `H`, `U_e` is `a'` on the reflected link for a
link in the complement, and `U_e = a_e a'_e⁻¹` or its inverse for a link between the halves. The
pull-back `W f = f ∘ lift` intertwines `A` with `B ⊗ 1 + 1 ⊗ B̄ + Σ_j M_j ⊗ M̄_j`, and `W W†` is a
sum of matrices `P_k ⊗ P̄_k`. So
`LGT.IsReflectionPositive.trace_exp_mul_nonneg` applies. There is no condition on the
determinants or on the sign of `c`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Matrix Finset Function ManyBody
open scoped Kronecker ComplexOrder

noncomputable section

namespace LGT

namespace GroupFold

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {V E : Type*} [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E]

/-! ### Operators on functions of the configurations -/

/-- The operator `Σ_h c(h) Θ_h` on the link `e`. -/
def linkOp (c : G → ℝ) (e : E) (f : (E → G) → ℂ) (U : E → G) : ℂ :=
  ∑ h, (c h : ℂ) * f (update U e (h⁻¹ * U e))

omit [Fintype E] in
/-- For a class function the right translations give the same operator. -/
theorem linkOp_eq_right {c : G → ℝ} (hc : ClassHeat.IsReal c) (e : E) (f : (E → G) → ℂ)
    (U : E → G) : linkOp c e f U = ∑ h, (c h : ℂ) * f (update U e (U e * h)) := by
  refine Fintype.sum_equiv ((Equiv.inv G).trans (MulAut.conj (U e)⁻¹).toEquiv) _ _ fun h ↦ ?_
  have h1 : ((Equiv.inv G).trans (MulAut.conj (U e)⁻¹).toEquiv) h = (U e)⁻¹ * h⁻¹ * (U e)⁻¹⁻¹ := rfl
  rw [h1, hc.conj, hc.inv]
  congr 3
  group

theorem oneSite_mulVec (c : G → ℝ) (e : E) (f : (E → G) → ℂ) :
    oneSite e (convolutionMatrix fun g ↦ (c g : ℂ)) *ᵥ f = linkOp c e f := by
  funext U
  rw [mulVec, dotProduct, linkOp]
  symm
  refine sum_of_injOn (fun h ↦ update U e (h⁻¹ * U e)) (fun h _ h' _ hh ↦ ?_)
    (fun _ _ ↦ mem_coe.2 (mem_univ _)) (fun U' _ hU' ↦ ?_) fun h _ ↦ ?_
  · have h1 := congrFun hh e
    simpa using h1
  · have h1 : oneSite e (convolutionMatrix fun g ↦ (c g : ℂ)) U U' = 0 := by
      rw [oneSite, piKronecker_apply]
      by_contra h2
      have h3 : ∀ e' ≠ e, U e' = U' e' := fun e' he' ↦ by
        have h4 := prod_ne_zero_iff.1 h2 e' (mem_univ _)
        rw [ite_eq_right he', Matrix.one_apply] at h4
        by_contra h5
        exact h4 (ite_eq_right h5)
      refine hU' ⟨U e * (U' e)⁻¹, mem_coe.2 (mem_univ _), ?_⟩
      funext e'
      by_cases he' : e' = e
      · subst he'
        simp
      · simp [he', h3 e' he']
    rw [h1, zero_mul]
  · congr 1
    rw [oneSite, piKronecker_apply, ← mul_prod_erase _ _ (mem_univ e), ite_eq_left rfl,
      prod_eq_one fun e' he' ↦ ?_, mul_one]
    · simp [convolutionMatrix]
    · rw [ite_eq_right (ne_of_mem_erase he'), update_of_ne (ne_of_mem_erase he'), one_apply_eq]

/-- The matrix of the map `f ↦ f ∘ T`. -/
def pull {X Y : Type*} [DecidableEq Y] (T : X → Y) : Matrix X Y ℂ :=
  .of fun x y ↦ if T x = y then 1 else 0

theorem pull_mulVec {X Y : Type*} [Fintype Y] [DecidableEq Y] (T : X → Y) (f : Y → ℂ) :
    pull T *ᵥ f = f ∘ T := by
  funext x
  simp [pull, mulVec, dotProduct]

theorem mul_pull_eq {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] {T : X → Y}
    {A : Matrix Y Y ℂ} {B : Matrix X X ℂ} (h : ∀ f : Y → ℂ, B *ᵥ (f ∘ T) = (A *ᵥ f) ∘ T) :
    pull T * A = B * pull T := by
  refine Matrix.ext_of_mulVec_single fun y ↦ ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, pull_mulVec, pull_mulVec, h]

/-! ### The folding -/

/-- **A reflection of a graph** with the links whose orientation is reversed. -/
structure IsFold (src dst : E → V) (R : Equiv.Perm V) (ρ : Equiv.Perm E) (H : V → Prop)
    (fl : E → Prop) : Prop where
  involutive : ∀ x, R (R x) = x
  exchange : ∀ x, H (R x) ↔ ¬ H x
  cross : ∀ e, ¬ (H (src e) ↔ H (dst e)) → dst e = R (src e)
  link_involutive : ∀ e, ρ (ρ e) = e
  link : ∀ e, ¬ fl e → src (ρ e) = R (src e) ∧ dst (ρ e) = R (dst e)
  link_flip : ∀ e, fl e → src (ρ e) = R (dst e) ∧ dst (ρ e) = R (src e)

variable (src dst : E → V) (R : Equiv.Perm V) (ρ : Equiv.Perm E) (H : V → Prop) (fl : E → Prop)
  [DecidablePred H] [DecidablePred fl]

/-- **The configuration of a pair of configurations.** -/
def lift (a a' : E → G) (e : E) : G :=
  if H (src e) then (if H (dst e) then a e else a e * (a' e)⁻¹)
  else if H (dst e) then a' e * (a e)⁻¹ else if fl e then (a' (ρ e))⁻¹ else a' (ρ e)

/-- **A function that splits** into the two halves and a reflection positive coupling. -/
def Splits (v : (E → G) → ℝ) : Prop :=
  ∃ (r : ℕ) (vL : (E → G) → ℝ) (M : Fin r → (E → G) → ℂ), ∀ a a',
    (v (lift src dst ρ H fl a a') : ℂ) = vL a + vL a' + ∑ j, M j a * star (M j a')

omit [Fintype G] [DecidableEq G] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- A splitting with a coupling of any finite number of terms. -/
theorem Splits.of_fintype {ι : Type*} [Fintype ι] {v : (E → G) → ℝ} (vL : (E → G) → ℝ)
    (M : ι → (E → G) → ℂ) (h : ∀ a a', (v (lift src dst ρ H fl a a') : ℂ) =
      vL a + vL a' + ∑ j, M j a * star (M j a')) : Splits src dst ρ H fl v :=
  ⟨Fintype.card ι, vL, fun j ↦ M ((Fintype.equivFin ι).symm j), fun a a' ↦ by
    rw [h]
    congr 1
    exact Fintype.sum_equiv (Fintype.equivFin ι) _ _ fun j ↦ by simp⟩

/-- The inverse gauge transformation of the configurations. -/
def act (g : V → G) (U : E → G) (e : E) : G := (g (src e))⁻¹ * U e * g (dst e)

/-- The gauge transformation of a half. -/
def halfAct (g : V → G) (a : E → G) (e : E) : G :=
  if H (src e) then (if H (dst e) then (g (src e))⁻¹ * a e * g (dst e) else (g (src e))⁻¹ * a e)
  else if H (dst e) then (g (dst e))⁻¹ * a e else a e

variable {src dst R ρ H fl} (hR : IsFold src dst R ρ H fl)

include hR

omit [Fintype G] [DecidableEq G] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [DecidablePred H] [DecidablePred fl] in
theorem IsFold.half_link (e : E) : (H (src (ρ e)) ∧ H (dst (ρ e))) ↔
    (¬ H (src e) ∧ ¬ H (dst e)) := by
  by_cases h : fl e
  · obtain ⟨h1, h2⟩ := hR.link_flip e h
    rw [h1, h2, hR.exchange, hR.exchange, and_comm]
  · obtain ⟨h1, h2⟩ := hR.link e h
    rw [h1, h2, hR.exchange, hR.exchange]

omit [Fintype G] [DecidableEq G] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The gauge transformations of the two halves. -/
theorem lift_halfAct (g : V → G) (a a' : E → G) :
    lift src dst ρ H fl (halfAct src dst H g a) (halfAct src dst H (g ∘ R) a') =
      act src dst g (lift src dst ρ H fl a a') := by
  funext e
  unfold lift act
  by_cases h1 : H (src e) <;> by_cases h2 : H (dst e)
  · simp only [h1, h2, ite_true, halfAct]
  · have h3 := hR.cross e (by simp [h1, h2])
    simp only [h1, h2, ite_true, ite_false, halfAct, Function.comp_apply, ← h3]
    group
  · have h3 := hR.cross e (by simp [h1, h2])
    have h4 : R (dst e) = src e := by rw [h3, hR.involutive]
    simp only [h1, h2, ite_true, ite_false, halfAct, Function.comp_apply, h4]
    group
  · obtain ⟨h3, h4⟩ := (hR.half_link e).2 ⟨h1, h2⟩
    by_cases h5 : fl e
    · obtain ⟨h6, h7⟩ := hR.link_flip e h5
      simp only [h1, h2, h5, ite_true, ite_false, halfAct, h3, h4, Function.comp_apply]
      rw [h6, h7, hR.involutive, hR.involutive]
      group
    · obtain ⟨h6, h7⟩ := hR.link e h5
      simp only [h1, h2, h5, ite_false, halfAct, h3, h4, ite_true, Function.comp_apply]
      rw [h6, h7, hR.involutive, hR.involutive]

/-! ### The electric energy on the pairs -/

omit [Fintype G] [DecidableEq G] [Fintype V] [DecidableEq V] [Fintype E] hR in
/-- A change of `a` on a link in `H` or between the halves. -/
theorem lift_update_left (a a' : E → G) (e : E) (he : H (src e) ∨ H (dst e)) (x : G) :
    lift src dst ρ H fl (update a e x) a' = update (lift src dst ρ H fl a a') e
      (if H (src e) then (if H (dst e) then x else x * (a' e)⁻¹) else a' e * x⁻¹) := by
  funext e'
  by_cases h : e' = e
  · subst h
    rw [update_self]
    by_cases h1 : H (src e')
    · simp [lift, h1]
    · have h2 := he.resolve_left h1
      simp [lift, h1, h2]
  · rw [update_of_ne h]
    simp only [lift, update_of_ne h]

omit [Fintype G] [DecidableEq G] [Fintype V] [DecidableEq V] [Fintype E] in
/-- A change of `a'` on a link in `H`. -/
theorem lift_update_right (a a' : E → G) (e : E) (h1 : H (src e)) (h2 : H (dst e)) (x : G) :
    lift src dst ρ H fl a (update a' e x) = update (lift src dst ρ H fl a a') (ρ e)
      (if fl (ρ e) then x⁻¹ else x) := by
  have h0 : ¬ H (src (ρ e)) ∧ ¬ H (dst (ρ e)) :=
    (hR.half_link (ρ e)).1 (by rw [hR.link_involutive]; exact ⟨h1, h2⟩)
  funext e'
  by_cases h : e' = ρ e
  · subst h
    rw [update_self]
    simp [lift, h0.1, h0.2, hR.link_involutive]
  · rw [update_of_ne h]
    have h3 : ρ e' ≠ e := fun h3 ↦ h (by rw [← h3, hR.link_involutive])
    unfold lift
    by_cases h4 : e' = e
    · subst h4
      simp [h1, h2]
    · simp only [update_of_ne h4, update_of_ne h3]

omit [Fintype G] [DecidableEq G] [Fintype V] [DecidableEq V] [Fintype E] hR in
/-- A change of `a'` on a link between the halves. -/
theorem lift_update_cross (hR : IsFold src dst R ρ H fl) (a a' : E → G) (e : E)
    (he : ¬ (H (src e) ↔ H (dst e))) (x : G) :
    lift src dst ρ H fl a (update a' e x) = update (lift src dst ρ H fl a a') e
      (if H (src e) then a e * x⁻¹ else x * (a e)⁻¹) := by
  funext e'
  by_cases h : e' = e
  · subst h
    rw [update_self]
    by_cases h1 : H (src e') <;> by_cases h2 : H (dst e') <;> simp_all [lift]
  · rw [update_of_ne h]
    unfold lift
    by_cases h1 : H (src e') <;> by_cases h2 : H (dst e') <;>
      simp only [h1, h2, ite_true, ite_false, update_of_ne h]
    have h3 : ρ e' ≠ e := fun h3 ↦ by
      have h4 := (hR.half_link e').2 ⟨h1, h2⟩
      rw [h3] at h4
      exact he (by simp [h4.1, h4.2])
    rw [update_of_ne h3]

variable {c : G → ℝ} (hc : ClassHeat.IsReal c) (f : (E → G) → ℂ)

omit [Fintype V] [DecidableEq V] [Fintype E] hR in
include hc in
/-- The operator of a link in `H` or between the halves, on the first configuration. -/
theorem linkOp_left (a a' : E → G) (e : E) (he : H (src e) ∨ H (dst e)) :
    linkOp c e (fun a ↦ f (lift src dst ρ H fl a a')) a =
      linkOp c e f (lift src dst ρ H fl a a') := by
  by_cases h1 : H (src e)
  · rw [linkOp, linkOp]
    refine sum_congr rfl fun h _ ↦ ?_
    rw [lift_update_left a a' e he]
    congr 3
    by_cases h2 : H (dst e) <;> simp [lift, h1, h2, mul_assoc]
  · have h2 := he.resolve_left h1
    rw [linkOp, linkOp_eq_right hc]
    refine sum_congr rfl fun h _ ↦ ?_
    rw [lift_update_left a a' e he]
    congr 3
    simp [lift, h1, h2, mul_assoc]

omit [Fintype V] [DecidableEq V] [Fintype E] in
include hc in
/-- The operator of a link in `H`, on the second configuration. -/
theorem linkOp_right (a a' : E → G) (e : E) (h1 : H (src e)) (h2 : H (dst e)) :
    linkOp c e (fun a' ↦ f (lift src dst ρ H fl a a')) a' =
      linkOp c (ρ e) f (lift src dst ρ H fl a a') := by
  have h0 : ¬ H (src (ρ e)) ∧ ¬ H (dst (ρ e)) :=
    (hR.half_link (ρ e)).1 (by rw [hR.link_involutive]; exact ⟨h1, h2⟩)
  by_cases h3 : fl (ρ e)
  · rw [linkOp, linkOp_eq_right hc]
    refine sum_congr rfl fun h _ ↦ ?_
    rw [lift_update_right hR a a' e h1 h2]
    congr 3
    simp [lift, h0.1, h0.2, h3, hR.link_involutive]
  · rw [linkOp, linkOp]
    refine sum_congr rfl fun h _ ↦ ?_
    rw [lift_update_right hR a a' e h1 h2]
    congr 3
    simp [lift, h0.1, h0.2, h3, hR.link_involutive]

omit [Fintype V] [DecidableEq V] [Fintype E] in
include hc in
/-- The operator of a link between the halves, on the second configuration. -/
theorem linkOp_cross (a a' : E → G) (e : E) (he : ¬ (H (src e) ↔ H (dst e))) :
    linkOp c e (fun a' ↦ f (lift src dst ρ H fl a a')) a' =
      linkOp c e f (lift src dst ρ H fl a a') := by
  by_cases h1 : H (src e)
  · have h2 : ¬ H (dst e) := fun h2 ↦ he (by simp [h1, h2])
    rw [linkOp, linkOp_eq_right hc]
    refine sum_congr rfl fun h _ ↦ ?_
    rw [lift_update_cross hR a a' e he]
    congr 3
    simp [lift, h1, h2, mul_assoc]
  · have h2 : H (dst e) := by_contra fun h2 ↦ he (by simp [h1, h2])
    rw [linkOp, linkOp]
    refine sum_congr rfl fun h _ ↦ ?_
    rw [lift_update_cross hR a a' e he]
    congr 3
    simp [lift, h1, h2, mul_assoc]

variable (src dst H) in
/-- The coefficients of the electric energy of a half. -/
def halfWeight (e : E) : ℝ :=
  if H (src e) ∧ H (dst e) then 1 else if H (src e) ∨ H (dst e) then 1 / 2 else 0

omit [Fintype V] [DecidableEq V] in
include hc in
/-- **The electric energy on the pairs.** -/
theorem sum_linkOp_lift (a a' : E → G) :
    ∑ e, linkOp c e f (lift src dst ρ H fl a a') =
      ∑ e, (halfWeight src dst H e : ℂ) * linkOp c e (fun a ↦ f (lift src dst ρ H fl a a')) a +
      ∑ e, (halfWeight src dst H e : ℂ) *
        linkOp c e (fun a' ↦ f (lift src dst ρ H fl a a')) a' := by
  set T : E → ℂ := fun e ↦ linkOp c e f (lift src dst ρ H fl a a') with hT
  have h1 : ∀ e, (halfWeight src dst H e : ℂ) *
      linkOp c e (fun a ↦ f (lift src dst ρ H fl a a')) a = (halfWeight src dst H e : ℂ) * T e :=
    fun e ↦ by
      by_cases he : H (src e) ∨ H (dst e)
      · rw [linkOp_left hc f a a' e he]
      · have h2 : halfWeight src dst H e = 0 := by
          rw [halfWeight, ite_eq_right fun h ↦ he (.inl h.1), ite_eq_right he]
        rw [h2, Complex.ofReal_zero, zero_mul, zero_mul]
  have h2 : ∀ e, (halfWeight src dst H e : ℂ) *
      linkOp c e (fun a' ↦ f (lift src dst ρ H fl a a')) a' =
        (if H (src e) ∧ H (dst e) then T (ρ e) else 0) +
          if H (src e) ↔ H (dst e) then 0 else 1 / 2 * T e := fun e ↦ by
    by_cases h3 : H (src e) <;> by_cases h4 : H (dst e)
    · rw [linkOp_right hR hc f a a' e h3 h4]
      simp [halfWeight, h3, h4, hT]
    · rw [linkOp_cross hR hc f a a' e (by simp [h3, h4])]
      simp [halfWeight, h3, h4, hT]
    · rw [linkOp_cross hR hc f a a' e (by simp [h3, h4])]
      simp [halfWeight, h3, h4, hT]
    · simp [halfWeight, h3, h4]
  have h3 : ∑ e, (if H (src e) ∧ H (dst e) then T (ρ e) else 0) =
      ∑ e, if ¬ H (src e) ∧ ¬ H (dst e) then T e else 0 := by
    refine Fintype.sum_equiv ρ _ _ fun e ↦ ?_
    have h4 := hR.half_link (ρ e)
    rw [hR.link_involutive] at h4
    simp only [h4]
  simp only [h1, h2, sum_add_distrib, h3]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  by_cases h4 : H (src e) <;> by_cases h5 : H (dst e) <;> simp [halfWeight, h4, h5]
  all_goals ring

/-! ### The trace -/

/-- The matrix `-s Σ_e h_e + v`. -/
def energy (c : G → ℝ) (s : ℝ) (v : (E → G) → ℝ) : Matrix (E → G) (E → G) ℂ :=
  -((s : ℂ) • ∑ e, oneSite e (convolutionMatrix fun g ↦ (c g : ℂ))) + diagonal fun U ↦ (v U : ℂ)

variable (src dst) in
/-- **The weight of a gauge transformation** `Z(g) = tr (e^A S(g))`. -/
def twisted (c : G → ℝ) (s : ℝ) (v : (E → G) → ℝ) (g : V → G) : ℂ :=
  (NormedSpace.exp (energy c s v) * pull (act src dst g)).trace

omit hR in
theorem energy_mulVec (c : G → ℝ) (s : ℝ) (v : (E → G) → ℝ) (f : (E → G) → ℂ) (U : E → G) :
    (energy c s v *ᵥ f) U = -((s : ℂ) * ∑ e, linkOp c e f U) + v U * f U := by
  rw [energy, add_mulVec, neg_mulVec, smul_mulVec, Matrix.sum_mulVec, Pi.add_apply, Pi.neg_apply,
    Pi.smul_apply, Finset.sum_apply, mulVec_diagonal, smul_eq_mul]
  simp only [oneSite_mulVec]

variable (src dst H) in
/-- The matrix of a half. -/
def halfEnergy (c : G → ℝ) (s : ℝ) (vL : (E → G) → ℝ) : Matrix (E → G) (E → G) ℂ :=
  (s : ℂ) • ∑ e, (halfWeight src dst H e : ℂ) • oneSite e (convolutionMatrix fun g ↦ (c g : ℂ)) -
    diagonal fun U ↦ (vL U : ℂ)

omit [Fintype V] [DecidableEq V] hR in
theorem halfEnergy_mulVec (c : G → ℝ) (s : ℝ) (vL : (E → G) → ℝ) (f : (E → G) → ℂ) (U : E → G) :
    (halfEnergy src dst H c s vL *ᵥ f) U =
      (s : ℂ) * ∑ e, (halfWeight src dst H e : ℂ) * linkOp c e f U - vL U * f U := by
  rw [halfEnergy, sub_mulVec, smul_mulVec, Matrix.sum_mulVec, Pi.sub_apply, Pi.smul_apply,
    Finset.sum_apply, mulVec_diagonal, smul_eq_mul]
  simp only [smul_mulVec, oneSite_mulVec, Pi.smul_apply, smul_eq_mul]

omit [Fintype V] [DecidableEq V] hR in
theorem conjMatrix_halfEnergy (c : G → ℝ) (s : ℝ) (vL : (E → G) → ℝ) :
    conjMatrix (halfEnergy src dst H c s vL) = halfEnergy src dst H c s vL := by
  ext U U'
  simp only [conjMatrix_apply, halfEnergy, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
    oneSite, piKronecker_apply, star_sub, smul_eq_mul, star_mul', star_sum, Complex.star_def,
    Complex.conj_ofReal, map_prod]
  congr 1
  · congr 1
    refine sum_congr rfl fun e _ ↦ ?_
    congr 1
    refine prod_congr rfl fun e' _ ↦ ?_
    split_ifs
    · simp [convolutionMatrix]
    · rw [Matrix.one_apply]
      split_ifs <;> simp
  · rw [diagonal_apply]
    split_ifs <;> simp

omit [Group G] [Fintype V] [DecidableEq V] hR in
theorem kronecker_one_mulVec (A : Matrix (E → G) (E → G) ℂ)
    (f : (E → G) × (E → G) → ℂ) (a a' : E → G) :
    ((A ⊗ₖ (1 : Matrix (E → G) (E → G) ℂ)) *ᵥ f) (a, a') = (A *ᵥ fun a ↦ f (a, a')) a := by
  classical
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

omit [Group G] [Fintype V] [DecidableEq V] hR in
theorem one_kronecker_mulVec (A : Matrix (E → G) (E → G) ℂ)
    (f : (E → G) × (E → G) → ℂ) (a a' : E → G) :
    (((1 : Matrix (E → G) (E → G) ℂ) ⊗ₖ A) *ᵥ f) (a, a') = (A *ᵥ fun a' ↦ f (a, a')) a' := by
  classical
  simp only [mulVec, dotProduct, Fintype.sum_prod_type_right, kroneckerMap_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

omit [Fintype V] [DecidableEq V] in
include hc in
/-- **The folding intertwines the energies.** -/
theorem IsFold.pull_mul_energy (s : ℝ) {v vL : (E → G) → ℝ} {r : ℕ} {M : Fin r → (E → G) → ℂ}
    (hv : ∀ a a', (v (lift src dst ρ H fl a a') : ℂ) =
      vL a + vL a' + ∑ j, M j a * star (M j a')) :
    pull (fun p : (E → G) × (E → G) ↦ lift src dst ρ H fl p.1 p.2) * energy c s v =
      ((-1 : ℝ) : ℂ) • (halfEnergy src dst H c s vL ⊗ₖ 1 +
        1 ⊗ₖ conjMatrix (halfEnergy src dst H c s vL) -
          ∑ j, diagonal (M j) ⊗ₖ conjMatrix (diagonal (M j))) *
        pull (fun p : (E → G) × (E → G) ↦ lift src dst ρ H fl p.1 p.2) := by
  refine mul_pull_eq fun f ↦ funext fun ⟨a, a'⟩ ↦ ?_
  have h1 : ∀ j, ((diagonal (M j) ⊗ₖ conjMatrix (diagonal (M j))) *ᵥ
      (f ∘ fun p : (E → G) × (E → G) ↦ lift src dst ρ H fl p.1 p.2)) (a, a') =
        M j a * star (M j a') * f (lift src dst ρ H fl a a') := fun j ↦ by
    have h2 : conjMatrix (diagonal (M j)) = diagonal fun a ↦ star (M j a) := by
      ext a b
      rw [conjMatrix_apply, diagonal_apply, diagonal_apply]
      split_ifs <;> simp
    rw [h2, diagonal_kronecker_diagonal, mulVec_diagonal]
    rfl
  rw [conjMatrix_halfEnergy, smul_mulVec, sub_mulVec, add_mulVec, Matrix.sum_mulVec, Pi.smul_apply,
    Pi.sub_apply, Pi.add_apply, Finset.sum_apply, kronecker_one_mulVec, one_kronecker_mulVec,
    halfEnergy_mulVec, halfEnergy_mulVec]
  simp only [h1]
  change _ = (energy c s v *ᵥ f) (lift src dst ρ H fl a a')
  rw [energy_mulVec, sum_linkOp_lift hR hc f a a', hv, ← sum_mul]
  simp only [Function.comp_apply, smul_eq_mul]
  push_cast
  ring

omit [Fintype V] [DecidableEq V] in
/-- The folding intertwines the gauge transformations. -/
theorem IsFold.pull_mul_act (g : V → G) :
    pull (fun p : (E → G) × (E → G) ↦ lift src dst ρ H fl p.1 p.2) * pull (act src dst g) =
      (pull (halfAct src dst H g) ⊗ₖ conjMatrix (pull (halfAct src dst H (g ∘ R)))) *
        pull (fun p : (E → G) × (E → G) ↦ lift src dst ρ H fl p.1 p.2) := by
  have h1 : pull (halfAct src dst H g) ⊗ₖ conjMatrix (pull (halfAct src dst H (g ∘ R))) =
      pull fun p : (E → G) × (E → G) ↦
        (halfAct src dst H g p.1, halfAct src dst H (g ∘ R) p.2) := by
    ext ⟨a, a'⟩ ⟨b, b'⟩
    simp only [pull, kroneckerMap_apply, conjMatrix_apply, of_apply, Prod.mk.injEq]
    by_cases h2 : halfAct src dst H g a = b <;> by_cases h3 : halfAct src dst H (g ∘ R) a' = b' <;>
      simp [h2, h3]
  rw [h1]
  refine mul_pull_eq fun f ↦ funext fun ⟨a, a'⟩ ↦ ?_
  rw [pull_mulVec, pull_mulVec]
  exact congrArg f (lift_halfAct hR g a a')

omit [Fintype V] [DecidableEq V] in
/-- The number of the pairs over a configuration does not depend on the configuration. -/
theorem IsFold.exists_card_fibre : ∃ N : ℕ, 0 < N ∧
    (pull (fun p : (E → G) × (E → G) ↦ lift src dst ρ H fl p.1 p.2))ᵀ *
      pull (fun p : (E → G) × (E → G) ↦ lift src dst ρ H fl p.1 p.2) = (N : ℂ) • 1 := by
  set π : (E → G) × (E → G) → E → G := fun p ↦ lift src dst ρ H fl p.1 p.2 with hπ
  set m : (E → G) → ℕ := fun U ↦ #{p | π p = U} with hm
  -- translations
  have h1 : ∀ k : E → G, ∃ τ : (E → G) × (E → G) → (E → G) × (E → G), Injective τ ∧
      ∀ p, π (τ p) = k * π p := fun k ↦ by
    refine ⟨fun p ↦ (fun e ↦ if H (src e) then k e * p.1 e else p.1 e,
      fun e ↦ if H (src e) ∧ H (dst e) then
        (if fl (ρ e) then p.2 e * (k (ρ e))⁻¹ else k (ρ e) * p.2 e)
          else if H (dst e) then k e * p.2 e else p.2 e), fun p p' h ↦ ?_, fun p ↦ ?_⟩
    · obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h
      refine Prod.ext (funext fun e ↦ ?_) (funext fun e ↦ ?_)
      · have h4 := congrFun h2 e
        by_cases h5 : H (src e) <;> simpa [h5] using h4
      · have h4 := congrFun h3 e
        by_cases h5 : H (src e) <;> by_cases h6 : H (dst e) <;> by_cases h7 : fl (ρ e) <;>
          simpa [h5, h6, h7] using h4
    · funext e
      simp only [hπ, lift, Pi.mul_apply]
      by_cases h5 : H (src e) <;> by_cases h6 : H (dst e)
      · simp [h5, h6]
      · simp [h5, h6, mul_assoc]
      · simp [h5, h6, mul_assoc]
      · obtain ⟨h7, h8⟩ := (hR.half_link e).2 ⟨h5, h6⟩
        by_cases h9 : fl e <;> simp [h5, h6, h7, h8, h9, hR.link_involutive]
  have h2 : ∀ U U', m U ≤ m U' := fun U U' ↦ by
    obtain ⟨τ, h3, h4⟩ := h1 (U' * U⁻¹)
    refine card_le_card_of_injOn τ (fun p hp ↦ ?_) h3.injOn
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hp ⊢
    rw [h4, hp, inv_mul_cancel_right]
  refine ⟨m 1, ?_, ?_⟩
  · refine (card_pos.2 ⟨(1, 1), ?_⟩ : 0 < m (π (1, 1))).trans_le (h2 _ _)
    simp
  · ext U U'
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simp only [transpose_apply, pull, of_apply]
    by_cases h : U = U'
    · subst h
      rw [ite_eq_left rfl, mul_one, le_antisymm (h2 1 U) (h2 U 1), hm]
      simp only [mul_ite, mul_one, mul_zero]
      rw [card_filter]
      push_cast
      exact sum_congr rfl fun p _ ↦ by split_ifs <;> rfl
    · rw [ite_eq_right h, mul_zero]
      refine sum_eq_zero fun p _ ↦ ?_
      by_cases h3 : π p = U
      · rw [ite_eq_right (fun h4 ↦ h (h3.symm.trans h4)), mul_zero]
      · rw [ite_eq_right h3, zero_mul]

omit [Fintype V] [DecidableEq V] in
/-- **The projection onto the functions of the configuration is reflection positive.** -/
theorem IsFold.isReflectionPositive_pull :
    IsReflectionPositive (pull (fun p : (E → G) × (E → G) ↦ lift src dst ρ H fl p.1 p.2) *
      (pull (fun p : (E → G) × (E → G) ↦ lift src dst ρ H fl p.1 p.2))ᵀ) := by
  set B : (E → G) → Matrix (E → G) (E → G) ℂ := fun k ↦ .of fun a b ↦
    if (∀ e, (H (src e) ∧ H (dst e) → a e = b e) ∧
      k e = if H (src e) ↔ H (dst e) then 1 else (b e)⁻¹ * a e) then 1 else 0 with hB
  have h1 : pull (fun p : (E → G) × (E → G) ↦ lift src dst ρ H fl p.1 p.2) *
      (pull (fun p : (E → G) × (E → G) ↦ lift src dst ρ H fl p.1 p.2))ᵀ =
        ∑ k, B k ⊗ₖ conjMatrix (B k) := by
    ext ⟨a, a'⟩ ⟨b, b'⟩
    rw [Matrix.mul_apply, Matrix.sum_apply]
    simp only [transpose_apply, pull, of_apply, kroneckerMap_apply, conjMatrix_apply, hB]
    -- the left side
    rw [sum_eq_single (lift src dst ρ H fl a a')
      (fun U _ hU ↦ by rw [ite_eq_right hU.symm, zero_mul]) (fun h ↦ (h (mem_univ _)).elim),
      ite_eq_left rfl, one_mul]
    -- the right side
    rw [sum_eq_single (fun e ↦ if H (src e) ↔ H (dst e) then 1 else (b e)⁻¹ * a e)
      (fun k _ hk ↦ by
        rw [ite_eq_right fun h ↦ hk (funext fun e ↦ (h e).2), zero_mul])
      (fun h ↦ (h (mem_univ _)).elim)]
    have h2 : lift src dst ρ H fl b b' = lift src dst ρ H fl a a' ↔
        (∀ e, H (src e) ∧ H (dst e) → a e = b e) ∧ (∀ e, H (src e) ∧ H (dst e) → a' e = b' e) ∧
          ∀ e, ¬ (H (src e) ↔ H (dst e)) → (b e)⁻¹ * a e = (b' e)⁻¹ * a' e := by
      rw [funext_iff]
      constructor
      · intro h
        refine ⟨fun e he ↦ ?_, fun e he ↦ ?_, fun e he ↦ ?_⟩
        · have h3 := h e
          simpa [lift, he.1, he.2] using h3.symm
        · have h0 : ¬ H (src (ρ e)) ∧ ¬ H (dst (ρ e)) :=
            (hR.half_link (ρ e)).1 (by rw [hR.link_involutive]; exact he)
          have h3 := h (ρ e)
          by_cases h4 : fl (ρ e) <;>
            simpa [lift, h0.1, h0.2, h4, hR.link_involutive] using h3.symm
        · have h3 := h e
          by_cases h4 : H (src e)
          · have h5 : ¬ H (dst e) := fun h5 ↦ he (by simp [h4, h5])
            simp only [lift, h4, h5, ite_true, ite_false] at h3
            rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_inv_eq_iff_eq_mul]
            exact h3.symm
          · have h5 : H (dst e) := by_contra fun h5 ↦ he (by simp [h4, h5])
            simp only [lift, h4, h5, ite_true, ite_false] at h3
            symm
            rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_inv_eq_iff_eq_mul]
            exact h3.symm
      · rintro ⟨h3, h4, h5⟩ e
        by_cases h6 : H (src e) <;> by_cases h7 : H (dst e)
        · simp [lift, h6, h7, h3 e ⟨h6, h7⟩]
        · have h8 := h5 e (by simp [h6, h7])
          rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_inv_eq_iff_eq_mul] at h8
          simp only [lift, h6, h7, ite_true, ite_false]
          exact h8.symm
        · have h8 := (h5 e (by simp [h6, h7])).symm
          rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_inv_eq_iff_eq_mul] at h8
          simp only [lift, h6, h7, ite_true, ite_false]
          exact h8.symm
        · have h8 := h4 (ρ e) ((hR.half_link e).2 ⟨h6, h7⟩)
          simp [lift, h6, h7, h8]
    by_cases h : lift src dst ρ H fl b b' = lift src dst ρ H fl a a'
    · obtain ⟨h3, h4, h5⟩ := h2.1 h
      have h6 : ∀ e, (if H (src e) ↔ H (dst e) then 1 else (b e)⁻¹ * a e) =
          if H (src e) ↔ H (dst e) then 1 else (b' e)⁻¹ * a' e := fun e ↦ by
        split_ifs with h7
        exacts [rfl, h5 e h7]
      rw [ite_eq_left h, ite_eq_left fun e ↦ ⟨h3 e, rfl⟩, ite_eq_left fun e ↦ ⟨h4 e, h6 e⟩,
        star_one, mul_one]
    · rw [ite_eq_right h]
      by_cases h3 : ∀ e, (H (src e) ∧ H (dst e) → a e = b e)
      · rw [ite_eq_right (c := ∀ e, (H (src e) ∧ H (dst e) → a' e = b' e) ∧ _) fun h4 ↦
          h (h2.2 ⟨h3, fun e ↦ (h4 e).1, fun e he ↦ ?_⟩), star_zero, mul_zero]
        have h5 := (h4 e).2
        simpa [he] using h5
      · rw [ite_eq_right fun h4 ↦ h3 fun e ↦ (h4 e).1, zero_mul]
  rw [h1]
  exact .sum _ fun k _ ↦ .kronecker _

omit [Group G] [DecidableEq G] [DecidableEq V] [Fintype E] [DecidableEq E] [DecidablePred fl] in
/-- **The values on the two halves are independent.** -/
theorem IsFold.sum_halves {A : Type*} [AddCommMonoid A] (Φ : (V → G) → (V → G) → A)
    (h1 : ∀ g g' u, (∀ x, H x → g x = g' x) → Φ g u = Φ g' u)
    (h2 : ∀ g u u', (∀ x, H x → u x = u' x) → Φ g u = Φ g u') [DecidableEq V] :
    ∑ g, ∑ u, Φ g u = Fintype.card (V → G) • ∑ g, Φ g (g ∘ R) := by
  let θ : (V → G) × (V → G) ≃ (V → G) × (V → G) :=
    { toFun := fun p ↦ (fun v ↦ if H v then p.1 v else p.2 (R v),
        fun v ↦ if H v then p.2 (R v) else p.1 v)
      invFun := fun p ↦ (fun v ↦ if H v then p.1 v else p.2 v,
        fun v ↦ if H v then p.1 (R v) else p.2 (R v))
      left_inv := fun p ↦ by
        refine Prod.ext (funext fun v ↦ ?_) (funext fun v ↦ ?_)
        · by_cases hv : H v <;> simp [hv]
        · by_cases hv : H v <;> simp [hv, hR.exchange, hR.involutive]
      right_inv := fun p ↦ by
        refine Prod.ext (funext fun v ↦ ?_) (funext fun v ↦ ?_)
        · by_cases hv : H v <;> simp [hv, hR.exchange, hR.involutive]
        · by_cases hv : H v <;> simp [hv, hR.exchange, hR.involutive] }
  calc ∑ g, ∑ u, Φ g u = ∑ p : (V → G) × (V → G), Φ p.1 p.2 := 
        (Fintype.sum_prod_type (f := fun p : (V → G) × (V → G) ↦ Φ p.1 p.2)).symm
    _ = ∑ p : (V → G) × (V → G), Φ p.1 (p.1 ∘ R) := by
        refine Fintype.sum_equiv θ _ _ fun p ↦ ?_
        rw [h1 p.1 (θ p).1 p.2 fun x hx ↦ by simp [θ, hx]]
        exact h2 _ _ _ fun x hx ↦ by simp [θ, hx, hR.exchange, hR.involutive]
    _ = _ := by
        rw [Fintype.sum_prod_type_right]
        simp

include hc in
/-- **Reflection positivity.** `Σ_g Z(g) F(g) F(g ∘ ϑ)‾ ≥ 0` for every function `F` of the values on
`H`. -/
theorem IsFold.exists_sum_eq (s : ℝ) {v : (E → G) → ℝ} (hv : Splits src dst ρ H fl v)
    (F : (V → G) → ℂ) (hF : ∀ g g', (∀ x, H x → g x = g' x) → F g = F g') :
    ∃ r : ℝ, 0 ≤ r ∧ ∑ g, twisted src dst c s v g * (F g * star (F (g ∘ R))) = r := by
  classical
  obtain ⟨r, vL, M, hv⟩ := hv
  obtain ⟨N, hN, hfib⟩ := hR.exists_card_fibre (G := G)
  set W := pull (fun p : (E → G) × (E → G) ↦ lift src dst ρ H fl p.1 p.2) with hW
  set Q := halfEnergy src dst H c s vL with hQ
  set K := ∑ j, diagonal (M j) ⊗ₖ conjMatrix (diagonal (M j)) with hK
  set X := ((-1 : ℝ) : ℂ) • (Q ⊗ₖ 1 + 1 ⊗ₖ conjMatrix Q - K) with hX
  set S : (V → G) → Matrix (E → G) (E → G) ℂ := fun g ↦ pull (halfAct src dst H g) with hS
  have hexp : W * NormedSpace.exp (energy c s v) = NormedSpace.exp X * W :=
    ClusterExpansion.mul_exp_of_mul_eq (hR.pull_mul_energy hc s hv)
  have htr : ∀ g, (N : ℂ) * twisted src dst c s v g =
      (NormedSpace.exp X * (W * Wᵀ) * (S g ⊗ₖ conjMatrix (S (g ∘ R)))).trace := fun g ↦ by
    have h1 := hR.pull_mul_act (G := G) g
    rw [← hW] at h1
    calc (N : ℂ) * twisted src dst c s v g =
        (((N : ℂ) • (1 : Matrix (E → G) (E → G) ℂ)) *
          (pull (act src dst g) * NormedSpace.exp (energy c s v))).trace := by
          rw [smul_mul_assoc, Matrix.one_mul, trace_smul, smul_eq_mul, twisted, trace_mul_comm]
      _ = (Wᵀ * (W * pull (act src dst g) * NormedSpace.exp (energy c s v))).trace := by
          rw [← hfib]
          simp only [Matrix.mul_assoc]
      _ = (Wᵀ * ((S g ⊗ₖ conjMatrix (S (g ∘ R))) * (NormedSpace.exp X * W))).trace := by
          rw [h1, Matrix.mul_assoc, hexp]
      _ = _ := by
          rw [trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]
  -- the sum over the gauge transformations
  set A : (V → G) → Matrix (E → G) (E → G) ℂ := fun g ↦ F g • S g with hA
  have hAH : ∀ g g', (∀ x, H x → g x = g' x) → A g = A g' := fun g g' h ↦ by
    have h1 : halfAct src dst H g = halfAct src dst H g' := by
      funext a e
      unfold halfAct
      by_cases h2 : H (src e) <;> by_cases h3 : H (dst e) <;> simp [h2, h3, h]
    simp only [hA, hS, hF g g' h, h1]
  have hsum := hR.sum_halves (fun g u ↦ A g ⊗ₖ conjMatrix (A u))
    (fun g g' u h ↦ by rw [hAH g g' h]) (fun g u u' h ↦ by rw [hAH u u' h])
  have hprod : ∑ g, ∑ u, A g ⊗ₖ conjMatrix (A u) = (∑ g, A g) ⊗ₖ conjMatrix (∑ g, A g) := by
    ext ⟨a, a'⟩ ⟨b, b'⟩
    simp only [Matrix.sum_apply, kroneckerMap_apply, conjMatrix_apply, star_sum, sum_mul_sum]
  rw [hprod] at hsum
  have hpos := IsReflectionPositive.trace_exp_mul_nonneg (H := Q) (K := K)
    (.sum _ fun j _ ↦ .kronecker _)
    hR.isReflectionPositive_pull zero_le_one (∑ g, A g)
  have hX' : (-(1 : ℝ) : ℂ) • (Q ⊗ₖ 1 + 1 ⊗ₖ conjMatrix Q - K) = X := by
    rw [hX]
    push_cast
    rfl
  rw [hX', hsum, ← hW] at hpos
  have hfin : (NormedSpace.exp X * (W * Wᵀ) *
      (Fintype.card (V → G) • ∑ g, A g ⊗ₖ conjMatrix (A (g ∘ R)))).trace =
        (Fintype.card (V → G) : ℂ) * ((N : ℂ) *
          ∑ g, twisted src dst c s v g * (F g * star (F (g ∘ R)))) := by
    rw [← Nat.cast_smul_eq_nsmul ℂ, mul_smul_comm, trace_smul, smul_eq_mul, Matrix.mul_sum,
      trace_sum]
    refine congrArg _ ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun g _ ↦ ?_
    have h1 : A g ⊗ₖ conjMatrix (A (g ∘ R)) =
        (F g * star (F (g ∘ R))) • (S g ⊗ₖ conjMatrix (S (g ∘ R))) := by
      ext ⟨a, a'⟩ ⟨b, b'⟩
      simp only [hA, kroneckerMap_apply, conjMatrix_apply, Matrix.smul_apply, smul_eq_mul,
        star_mul']
      ring
    rw [h1, mul_smul_comm, trace_smul, smul_eq_mul, ← htr]
    ring
  rw [hfin] at hpos
  obtain ⟨t, ht, hte⟩ : ∃ t : ℝ, 0 ≤ t ∧ (Fintype.card (V → G) : ℂ) * ((N : ℂ) *
      ∑ g, twisted src dst c s v g * (F g * star (F (g ∘ R)))) = t := by
    refine ⟨_, ?_, Complex.eq_re_of_ofReal_le hpos⟩
    exact (Complex.nonneg_iff.1 hpos).1
  have hcN : ((Fintype.card (V → G) * N : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.mul_ne_zero Fintype.card_ne_zero hN.ne')
  refine ⟨t / (Fintype.card (V → G) * N : ℕ), by positivity, ?_⟩
  have h2 : ((Fintype.card (V → G) * N : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hcN
  push_cast at h2 ⊢
  rw [eq_div_iff h2, ← hte]
  ring

end GroupFold

end LGT

end
