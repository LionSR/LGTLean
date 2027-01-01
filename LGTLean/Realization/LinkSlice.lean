/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.ConfigurationValue
import LGTLean.Net.TensorSites
import LGTLean.Gauge.LinkSupport

/-!
# A wave function as a function of one link

A wave function of the links is a function `u ↦ ψ(u)` of the configurations. With all links but `e`
held at the values of `u` it is a representative function of the group element `g` on the link `e`
(`LGT.RepFunctions.linkSlice`), and an operator `K` of the link space of `e` acts on this function
(`LGT.RepFunctions.linkSlice_siteEnd`). So if `ψ(u; u_e = g) = f(g) m` for all `g`, then
`(K_e ψ)(u) = (K f)(u_e) m` (`LGT.RepFunctions.value_lTensor_siteEnd`).

The holonomy of a path that follows no link twice is `a g b` or `a g⁻¹ b` as a function of the group
element `g` of one of its links (`LGT.Lattice.Path.exists_holonomy_update`).
-/

open ManyBody
open scoped TensorProduct

noncomputable section

namespace LGT

namespace Lattice.Path

variable {V E : Type*} [DecidableEq E] {Λ : Lattice V E} {G : Type*} [Group G]

/-- The holonomy does not depend on the links that the path does not follow. -/
theorem holonomy_update_of_notMem (u : E → G) {e : E} (g : G) : ∀ {x y : V} (p : Λ.Path x y),
    e ∉ p.links → p.holonomy (Function.update u e g) = p.holonomy u
  | _, _, nil _, _ => rfl
  | _, _, forward e' p, h => by
    rw [links, Finset.mem_insert, not_or] at h
    rw [holonomy, holonomy, holonomy_update_of_notMem u g p h.2,
      Function.update_of_ne (Ne.symm h.1)]
  | _, _, backward e' p, h => by
    rw [links, Finset.mem_insert, not_or] at h
    rw [holonomy, holonomy, holonomy_update_of_notMem u g p h.2,
      Function.update_of_ne (Ne.symm h.1)]

/-- **The holonomy as a function of one link** of a path that follows no link twice: `a g b` if the
path follows the link forwards and `a g⁻¹ b` if it follows it backwards. -/
theorem exists_holonomy_update (u : E → G) {e : E} : ∀ {x y : V} (p : Λ.Path x y),
    p.links.card = p.length → e ∈ p.links →
      ∃ a b : G, (∀ g, p.holonomy (Function.update u e g) = a * g * b) ∨
        ∀ g, p.holonomy (Function.update u e g) = a * g⁻¹ * b
  | _, _, nil _, _, h => absurd h (Finset.notMem_empty _)
  | _, _, forward e' p, hp, h => by
    obtain ⟨he', hp'⟩ := notMem_links_of_card p e' hp
    by_cases he : e = e'
    · subst he
      refine ⟨1, p.holonomy u, .inl fun g ↦ ?_⟩
      rw [holonomy, holonomy_update_of_notMem u g p he', Function.update_self, one_mul]
    · obtain ⟨a, b, hab⟩ := exists_holonomy_update u p hp'
        ((Finset.mem_insert.mp h).resolve_left he)
      refine ⟨u e' * a, b, hab.imp (fun h1 g ↦ ?_) fun h1 g ↦ ?_⟩ <;>
        rw [holonomy, h1, Function.update_of_ne (Ne.symm he)] <;> simp only [mul_assoc]
  | _, _, backward e' p, hp, h => by
    obtain ⟨he', hp'⟩ := notMem_links_of_card p e' hp
    by_cases he : e = e'
    · subst he
      refine ⟨1, p.holonomy u, .inr fun g ↦ ?_⟩
      rw [holonomy, holonomy_update_of_notMem u g p he', Function.update_self, one_mul]
    · obtain ⟨a, b, hab⟩ := exists_holonomy_update u p hp'
        ((Finset.mem_insert.mp h).resolve_left he)
      refine ⟨(u e')⁻¹ * a, b, hab.imp (fun h1 g ↦ ?_) fun h1 g ↦ ?_⟩ <;>
        rw [holonomy, h1, Function.update_of_ne (Ne.symm he)] <;> simp only [mul_assoc]

end Lattice.Path

namespace RepFunctions

variable {𝕜 : Type*} [Field 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n 𝕜} {E : Type*} [Fintype E] [DecidableEq E]

variable (D) in
/-- **A wave function of the links as a function of the link `e`**, with the values of `u` on the
other links. -/
def linkSlice (u : E → G) (e : E) : (⨂[𝕜] _ : E, Space D) →ₗ[𝕜] Space D :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra 𝕜 E (Space D)).compLinearMap fun e' ↦
    if e' = e then LinearMap.id else
      (Algebra.linearMap 𝕜 (Space D)).comp (eval (u e')).toLinearMap)

theorem linkSlice_tprod (u : E → G) (e : E) (f : E → Space D) :
    linkSlice D u e (PiTensorProduct.tprod 𝕜 f) =
      (∏ e' ∈ Finset.univ.erase e, (f e').val (u e')) • f e := by
  rw [linkSlice, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ e),
    ite_eq_left rfl, LinearMap.id_apply, mul_comm, Algebra.smul_def, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun e' he' ↦ ?_
  rw [ite_eq_right (Finset.ne_of_mem_erase he')]
  rfl

@[simp]
theorem linkSlice_apply (u : E → G) (e : E) (l : ⨂[𝕜] _ : E, Space D) (g : G) :
    (linkSlice D u e l).val g = linkEval (Function.update u e g) l := by
  have h : (eval g).toLinearMap ∘ₗ linkSlice D u e =
      linkEval (D := D) (Function.update u e g) := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun f ↦ ?_)
    change eval g (linkSlice D u e (PiTensorProduct.tprod 𝕜 f)) =
      linkEval (Function.update u e g) (PiTensorProduct.tprod 𝕜 f)
    rw [linkSlice_tprod, map_smul, linkEval_tprod, smul_eq_mul, mul_comm,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ e), Function.update_self]
    refine congrArg₂ _ rfl (Finset.prod_congr rfl fun e' he' ↦ ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase he')]
  exact LinearMap.congr_fun h l

/-- An operator of the link `e` acts on the function of this link. -/
theorem linkSlice_siteEnd (u : E → G) (e : E) (K : Module.End 𝕜 (Space D))
    (l : ⨂[𝕜] _ : E, Space D) : linkSlice D u e (siteEnd e K l) = K (linkSlice D u e l) := by
  have h : linkSlice D u e ∘ₗ siteEnd e K = K ∘ₗ linkSlice D u e := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun f ↦ ?_)
    change linkSlice D u e (siteEnd e K (PiTensorProduct.tprod 𝕜 f)) =
      K (linkSlice D u e (PiTensorProduct.tprod 𝕜 f))
    rw [siteEnd_tprod, linkSlice_tprod, linkSlice_tprod, map_smul, Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun e' he' ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase he')]
  exact LinearMap.congr_fun h l

variable {N : Type*} [AddCommGroup N] [Module 𝕜 N]

/-- **An operator `K` of one link at a configuration**: if `ψ(u; u_e = g) = f(g) m` for all `g`,
then `(K_e ψ)(u) = (K f)(u_e) m`. -/
theorem value_lTensor_siteEnd (u : E → G) (e : E) (K : Module.End 𝕜 (Space D))
    {x : N ⊗[𝕜] (⨂[𝕜] _ : E, Space D)} {f : Space D} {m : N}
    (h : ∀ g, value (Function.update u e g) x = f.val g • m) :
    value u ((siteEnd e K).lTensor N x) = (K f).val (u e) • m := by
  -- the components of the values
  let c : Module.Dual 𝕜 N → N ⊗[𝕜] (⨂[𝕜] _ : E, Space D) →ₗ[𝕜] ⨂[𝕜] _ : E, Space D := fun φ ↦
    (TensorProduct.lid 𝕜 _).toLinearMap ∘ₗ φ.rTensor _
  have hc : ∀ φ n l, c φ (n ⊗ₜ l) = φ n • l := fun φ n l ↦ by simp [c]
  have h1 : ∀ φ (u : E → G) y, φ (value u y) = linkEval u (c φ y) := fun φ u y ↦ by
    induction y with
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul n l => rw [hc, value_tmul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  have h2 : ∀ φ y, c φ ((siteEnd e K).lTensor N y) = siteEnd e K (c φ y) := fun φ y ↦ by
    induction y with
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul n l => rw [LinearMap.lTensor_tmul, hc, hc, map_smul]
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff 𝕜]
  intro φ
  have h3 : linkSlice D u e (c φ x) = φ m • f :=
    RepFunctions.ext fun g ↦ by
      rw [linkSlice_apply, ← h1, h, map_smul, smul_eq_mul, mul_comm]
      rfl
  rw [map_sub, h1, h2, map_smul, sub_eq_zero, smul_eq_mul]
  have h4 := linkSlice_apply u e (siteEnd e K (c φ x)) (u e)
  rw [Function.update_eq_self] at h4
  rw [← h4, linkSlice_siteEnd, h3, map_smul, mul_comm]
  rfl

end RepFunctions

end LGT

end
