/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.WilsonColumnSum
import LGTLean.Net.SiteTail

/-!
# Tails of the flux on one link

Let `H = Σ_e u_e + Σ_p T_p` act on the states of a lattice gauge theory with arbitrary matter at the
vertices, where `u_e` is a function of the label of the link `e` in a basis of the link space, such
as the electric energy, and `T_p` is a bounded function of the Wilson loop of the closed path `p`.
The operators of the paths that do not contain `e` act trivially on the link `e`, so the theorem of
`LGTLean/Net/SiteTail.lean` applies to every link: the tails of the flux on the link `e` are
controlled by the electric energy of this link and by the norms of the terms whose paths contain
`e`. The size of the lattice does not enter (`LGT.GaugeSystem.hasTailEnergy_link`).
-/

open ManyBody
open scoped TensorProduct

noncomputable section

namespace LGT

namespace GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {V E : Type*} [DecidableEq V] [DecidableEq E] [Finite V] [Fintype E]
  {Λ : Lattice V E} {ML : E → Type*} [∀ e, AddCommGroup (ML e)] [∀ e, Module ℂ (ML e)]
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  {link : ∀ e, GaugeLink D (Module.End ℂ (ML e))}
  {matter : ∀ v, Matter D (Module.End ℂ (MM v))}
  {κM : V → Type*} {κL : E → Type*}
  (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) (bL : ∀ e, Module.Basis (κL e) ℂ (ML e))

variable (link matter Λ) in
omit [Fintype E] in
/-- Resetting the label of a link is an operator of this link. -/
theorem resetEnd_productBasis [Finite E] [∀ e, DecidableEq (κL e)] (e : E) (l₀ l : κL e) :
    resetEnd (productBasis bM bL) (fun q ↦ q.2 e) (fun q ↦ (q.1, Function.update q.2 e l₀)) l =
      (GaugeSystem.tensor Λ link matter).linkEmb e (moveEnd bL e l l₀) := by
  refine (productBasis bM bL).ext fun ⟨m, y⟩ ↦ ?_
  rw [resetEnd_basis, linkEmb_productBasis, moveEnd, LinearMap.smulRight_apply]
  by_cases h : y e = l
  · subst h
    simp [Finsupp.sum_single_index]
  · simp [h]

/-- **The tails of the flux on one link have local constants.** Let `H` be a sum of functions `u e`
of the labels of the links and of the terms `T p`, where `T p` commutes with the operators of the
links outside the closed path `plaq p`, and let `w` be a bound for the sum of the norms of the
terms whose paths contain the link `e`. If `E₀` is a lower bound of `H` on all states, `η` is a
height of the labels of the link that these terms raise by at most one, and the energy `u e` of the
link is at least `Λ' n` at the heights above `n`, then the energy of the tails is at least
`E₀ + Λ' n - u_e(l₀) - 2 w`, and their coupling is at most `w`. -/
theorem hasTailEnergy_link {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x)
    {H : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] e, ML e))}
    {T : P → Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] e, ML e))} {c : P → ℝ}
    {u : ∀ e, κL e → ℝ}
    (h : IsDiagonalAddTerms (productBasis bM bL) H (fun q ↦ ∑ e, u e (q.2 e)) T c)
    (hT : ∀ p e, e ∉ (plaq p).2.links → ∀ K : Module.End ℂ (ML e),
      Commute ((GaugeSystem.tensor Λ link matter).linkEmb e K) (T p))
    {E₀ : ℝ} (hE₀ : ∀ x, E₀ * ‖toL2 (productBasis bM bL) x‖ ^ 2 ≤
      (basisInner (productBasis bM bL) x (H x)).re) (e : E) (l₀ : κL e) {w : ℝ}
    (hw : ∑ p with e ∈ (plaq p).2.links, c p ≤ w) {η : κL e → ℕ}
    (hη : ∀ p, e ∈ (plaq p).2.links → RaisesBy (productBasis bM bL) (fun q ↦ η (q.2 e)) 1 (T p))
    {Λ' : ℕ → ℝ} (hΛ : ∀ n l, n < η l → Λ' n ≤ u e l) :
    HasTailEnergy (productBasis bM bL) H (fun q ↦ η (q.2 e)) w
      fun n ↦ E₀ + Λ' n - u e l₀ - 2 * w := by
  classical
  refine h.hasTailEnergy_site (y := fun q ↦ q.2 e)
    (σ := fun q ↦ (q.1, Function.update q.2 e l₀)) (fun q q' h1 h2 ↦ ?_)
    (fun q ↦ Function.update_self ..) (fun q ↦ ?_)
    (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links) (fun p hp l ↦ ?_) hw hE₀
    (fun p hp ↦ hη p (Finset.mem_filter.1 hp).2) hΛ
  · obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
    refine Prod.ext h3 (funext fun e' ↦ ?_)
    by_cases he : e' = e
    · subst he; exact h1
    · simpa [he] using congrFun h4 e'
  · have h1 : ∑ e' ∈ Finset.univ.erase e, u e' (Function.update q.2 e l₀ e') =
        ∑ e' ∈ Finset.univ.erase e, u e' (q.2 e') := Finset.sum_congr rfl fun e' he' ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase he')]
    have h2 := Finset.add_sum_erase _ (fun e' ↦ u e' (Function.update q.2 e l₀ e'))
      (Finset.mem_univ e)
    have h3 := Finset.add_sum_erase _ (fun e' ↦ u e' (q.2 e')) (Finset.mem_univ e)
    simp only [Function.update_self] at h2
    change ∑ e', u e' (Function.update q.2 e l₀ e') + u e (q.2 e) =
      ∑ e', u e' (q.2 e') + u e l₀
    linarith
  · rw [resetEnd_productBasis Λ link matter bM bL]
    exact (hT p e (fun h ↦ hp (Finset.mem_filter.2 ⟨Finset.mem_univ p, h⟩)) _).symm

end GaugeSystem

end LGT

end
