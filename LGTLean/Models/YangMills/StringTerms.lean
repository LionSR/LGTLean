/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.EvenFermionNet
import LGTLean.Reduction.ProductVacuum.InfiniteFermionNet

/-!
# The plaquettes and the hopping terms of a finite or infinite lattice with fermions

The lattice may have infinitely many links and vertices. The Jordan–Wigner string of the vertex `v`
passes through a finite set `N v` of vertices, for example those with a smaller number, and

`ψ†_x U_e ψ_y = Σ_{ij} (∏_{l ∈ N x} τ_l) ψ†_{x,i} U_{e,ij} (∏_{l ∈ N y} τ_l) ψ_{y,j}`

is an operator on finitely many sites. The terms are `β_p tr U_p + h.c.` for the plaquettes and
`t_e ψ†_x U_e ψ_y + h.c.` for the links (`LGT.YangMills.MatterSites.stringCoupling`), as bounded
operators on the square-summable functions of the configurations.

* `LGT.YangMills.MatterSites.fermionCoupling_eq_stringCoupling`: on a finite lattice these are the
  terms of `LGT.YangMills.MatterSites.fermionCoupling`, if `N v` are the vertices before `v`.
* `LGT.YangMills.MatterSites.IsFermionMatter.stringCoupling_mem_stringRegion`
  (`LGTLean/Models/YangMills/StringTermLocality.lean`): a hop is an even operator of its link and
  the two ends, however long the strings are.
* `LGT.YangMills.MatterSites.IsFermionMatter.isSelfAdjoint_stringCoupling`,
  `LGT.YangMills.MatterSites.IsFermionMatter.norm_stringCoupling_le`.
-/

open ManyBody Matrix LGT.ProductVacuum LGT.LocalCutoff
open scoped InnerProductSpace TensorProduct lp

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

section Defs

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
  {V E P : Type*} [DecidableEq V] [DecidableEq E]

variable (b : Module.Basis κ ℂ (Space D)) (bm : Module.Basis m ℂ Mm) (Λ : Lattice V E)
  (matter : V → Matter D (Module.End ℂ Mm)) (τ : V → Module.End ℂ Mm) (N : V → Finset V)
  (plaq : P → Σ x : V, Λ.Path x x)

/-- The hop `Σ_{ij} (∏_{l ∈ N v} τ_l) ψ†_{v,i} U_{ij} (∏_{l ∈ N w} τ_l) ψ_{w,j}` from `w` to `v`,
with operators `U_{ij}` of the link `e` and strings through the sets `N`. -/
def hopThrough (e : E) (v w : V) (U : Matrix n n (Module.End ℂ (Space D))) :
    Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ) :=
  ∑ i, ((siteSystem b bm Λ matter).jwStringOn τ (N v) *
      matterAlg E b bm v ((matter v).ψdag i)) * ∑ j, linkAlg V b bm e (U i j) *
    ((siteSystem b bm Λ matter).jwStringOn τ (N w) * matterAlg E b bm w ((matter w).ψ j))

/-- **The Wilson loops of the plaquettes and the hopping terms `ψ†_x U_e ψ_y` of the links**, with
strings through the sets `N`. -/
def stringTerm : P ⊕ E → Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ) :=
  Sum.elim (fun p ↦ (siteSystem b bm Λ matter).wilsonLoop (plaq p).2)
    fun e ↦ hopThrough b bm Λ matter τ N e (Λ.src e) (Λ.dst e) (linkU D)

/-- The adjoints of the terms. -/
def stringTermAdjoint : P ⊕ E → Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ) :=
  Sum.elim (fun p ↦ (siteSystem b bm Λ matter).wilsonLoop (plaq p).2.reverse)
    fun e ↦ hopThrough b bm Λ matter τ N e (Λ.dst e) (Λ.src e) (linkUrev D)

/-- **The plaquettes and the hopping terms** as bounded operators, `β_p tr U_p + h.c.` and
`t_e ψ†_x U_e ψ_y + h.c.`, on a finite or infinite lattice. -/
def stringCoupling (β : P → ℂ) (t : E → ℂ) (p : P ⊕ E) :
    ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m) :=
  hermitianTerm (Sum.elim β t p) (stringTerm b bm Λ matter τ N plaq p)
    (stringTermAdjoint b bm Λ matter τ N plaq p)

theorem fermionTerm_inr_eq [Fintype V] (r : V ↪ ℕ) (e : E) :
    fermionTerm b bm Λ matter τ r plaq (.inr e) =
      hopThrough b bm Λ matter τ (rankBelow r) e (Λ.src e) (Λ.dst e) (linkU D) := by
  let _ := rankOrder r
  change (siteSystem b bm Λ matter).fermionHopping τ (.forward e (.nil _)) = _
  rw [GaugeSystem.fermionHopping, GaugeSystem.wilsonLine_forward, GaugeSystem.wilsonLine_nil,
    mul_one]
  rfl

theorem fermionTermAdjoint_inr_eq [Fintype V] (r : V ↪ ℕ) (e : E) :
    fermionTermAdjoint b bm Λ matter τ r plaq (.inr e) =
      hopThrough b bm Λ matter τ (rankBelow r) e (Λ.dst e) (Λ.src e) (linkUrev D) := by
  let _ := rankOrder r
  change (siteSystem b bm Λ matter).fermionHopping τ (.backward e (.nil _)) = _
  rw [GaugeSystem.fermionHopping, GaugeSystem.wilsonLine_backward, GaugeSystem.wilsonLine_nil,
    mul_one]
  rfl

/-- **On a finite lattice** these are the terms with the strings of the order `r`. -/
theorem fermionCoupling_eq_stringCoupling [Fintype V] [Fintype E] (r : V ↪ ℕ) (β : P → ℂ)
    (t : E → ℂ) (p : P ⊕ E) : fermionCoupling b bm Λ matter τ r plaq β t p =
      stringCoupling b bm Λ matter τ (rankBelow r) plaq β t p := by
  rcases p with p | e
  · have h1 : fermionTerm b bm Λ matter τ r plaq (.inl p) =
        stringTerm b bm Λ matter τ (rankBelow r) plaq (.inl p) := by
      simp only [fermionTerm, stringTerm, Sum.elim_inl]
    have h2 : fermionTermAdjoint b bm Λ matter τ r plaq (.inl p) =
        stringTermAdjoint b bm Λ matter τ (rankBelow r) plaq (.inl p) := by
      simp only [fermionTermAdjoint, stringTermAdjoint, Sum.elim_inl]
    rw [fermionCoupling, stringCoupling, h1, h2]
  · rw [fermionCoupling, stringCoupling, fermionTerm_inr_eq, fermionTermAdjoint_inr_eq]
    rfl

end Defs

namespace IsFermionMatter

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
  {V E P : Type*} [DecidableEq V] [DecidableEq E]
  {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ}
  {plaq : P → Σ x : V, Λ.Path x x} {f : κ → ℕ} {β : P → ℂ} {t : E → ℂ} {B : ℝ} {N : V → Finset V}
  (h : IsFermionMatter bm matter τ q) (hU : IsUnitaryLink b f (linkU D) (linkUrev D))

local notation "𝐁" => configBasisL2 (E ⊕ V) (κ × m)

local notation "𝐒" => siteSystem b bm Λ matter

include h hU

/-- The operators of a vertex with a string that does not contain it. -/
theorem isAdjoint_string_mul {T : Finset V} {v : V} (hv : v ∉ T) (a : n) :
    IsAdjoint 𝐁 ((𝐒).jwStringOn τ T * matterAlg E b bm v ((matter v).ψ a))
      ((𝐒).jwStringOn τ T * matterAlg E b bm v ((matter v).ψdag a)) := by
  have h1 := ((h.isUnitary (Λ := Λ) hU).isAdjoint_jwStringOn T).mul
    ((h.isUnitary (Λ := Λ) hU).matter_adjoint v a)
  have h2 : matterAlg E b bm v ((matter v).ψdag a) * (𝐒).jwStringOn τ T =
      (𝐒).jwStringOn τ T * matterAlg E b bm v ((matter v).ψdag a) :=
    ((𝐒).commute_jwStringOn_matterEmb τ hv _).eq.symm
  change IsAdjoint 𝐁 _ (matterAlg E b bm v ((matter v).ψdag a) * (𝐒).jwStringOn τ T) at h1
  rwa [h2] at h1

theorem isL2Bounded_string_mul {T : Finset V} {v : V} (hv : v ∉ T) (a : n) :
    IsL2Bounded 𝐁 ((𝐒).jwStringOn τ T * matterAlg E b bm v ((matter v).ψ a)) 1 ∧
      IsL2Bounded 𝐁 ((𝐒).jwStringOn τ T * matterAlg E b bm v ((matter v).ψdag a)) 1 := by
  have h1 := h.isAdjoint_string_mul (Λ := Λ) hU hv a
  have h2 : ∀ A B : Module.End ℂ Mm, (𝐒).jwStringOn τ T * matterAlg E b bm v A *
      ((𝐒).jwStringOn τ T * matterAlg E b bm v B) = matterAlg E b bm v (A * B) := fun A B ↦ by
    have h3 : Commute ((𝐒).jwStringOn τ T) (matterAlg E b bm v A) :=
      (𝐒).commute_jwStringOn_matterEmb τ hv A
    rw [h3.eq, mul_assoc, ← mul_assoc ((𝐒).jwStringOn τ T) ((𝐒).jwStringOn τ T),
      (𝐒).jwStringOn_mul_self τ h.mul_self, one_mul, map_mul]
  have h3 : (matter v).ψ a * (matter v).ψdag a + (matter v).ψdag a * (matter v).ψ a = 1 := by
    simpa using (h.car v).ψ_ψdag a a
  exact ⟨h1.isL2Bounded_of_car (by rw [h2, h2, ← map_add, h3, map_one]),
    h1.symm.isL2Bounded_of_car (by rw [h2, h2, ← map_add, add_comm, h3, map_one])⟩

/-- **A hop has norm at most the size of the matrices**, and the hop back is its adjoint. -/
theorem isL2Bounded_hopThrough (hN : ∀ v, v ∉ N v) (e : E) (v w : V) :
    IsL2Bounded 𝐁 (hopThrough b bm Λ matter τ N e v w (linkU D)) (Fintype.card n) ∧
      IsL2Bounded 𝐁 (hopThrough b bm Λ matter τ N e w v (linkUrev D)) (Fintype.card n) ∧
      IsAdjoint 𝐁 (hopThrough b bm Λ matter τ N e v w (linkU D))
        (hopThrough b bm Λ matter τ N e w v (linkUrev D)) := by
  have hS := h.isUnitary (Λ := Λ) hU
  have key : ∀ (v w : V) (U : Matrix n n (Module.End ℂ (Space D)))
      (W : Matrix n n (Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ))),
      (∀ i j, linkAlg V b bm e (U i j) = W i j) → hopThrough b bm Λ matter τ N e v w U =
        (fun i ↦ (𝐒).jwStringOn τ (N v) * matterAlg E b bm v ((matter v).ψdag i)) ⬝ᵥ
          (W *ᵥ fun j ↦ (𝐒).jwStringOn τ (N w) * matterAlg E b bm w ((matter w).ψ j)) :=
    fun v w U W hW ↦ by
      simp only [hopThrough, dotProduct, Matrix.mulVec, hW]
  have k1 := key v w (linkU D) ((𝐒).U e) fun _ _ ↦ rfl
  have k2 := key w v (linkUrev D) ((𝐒).Urev e) fun _ _ ↦ rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [k1]
    exact isL2Bounded_dotProduct_mulVec (hS.link_adjoint e)
      ((𝐒).Urev_mul_U e (hS.link_invertible e))
      (fun a ↦ (h.isL2Bounded_string_mul hU (hN v) a).2)
      fun a ↦ (h.isL2Bounded_string_mul hU (hN w) a).1
  · rw [k2]
    exact isL2Bounded_dotProduct_mulVec (fun i j ↦ (hS.link_adjoint e j i).symm)
      ((𝐒).U_mul_Urev e (hS.link_invertible e))
      (fun a ↦ (h.isL2Bounded_string_mul hU (hN w) a).2)
      fun a ↦ (h.isL2Bounded_string_mul hU (hN v) a).1
  · have k3 : hopThrough b bm Λ matter τ N e w v (linkUrev D) =
        ∑ i, ∑ j, (𝐒).jwStringOn τ (N w) * matterAlg E b bm w ((matter w).ψdag j) *
          (𝐒).Urev e j i * ((𝐒).jwStringOn τ (N v) * matterAlg E b bm v ((matter v).ψ i)) := by
      rw [k2, Finset.sum_comm]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    have k4 : hopThrough b bm Λ matter τ N e v w (linkU D) =
        ∑ i, ∑ j, (𝐒).jwStringOn τ (N v) * matterAlg E b bm v ((matter v).ψdag i) *
          ((𝐒).U e i j * ((𝐒).jwStringOn τ (N w) * matterAlg E b bm w ((matter w).ψ j))) := by
      rw [k1]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [k3, k4]
    exact IsAdjoint.sum _ fun i _ ↦ IsAdjoint.sum _ fun j _ ↦
      (h.isAdjoint_string_mul (Λ := Λ) hU (hN v) i).symm.mul
        ((hS.link_adjoint e i j).mul (h.isAdjoint_string_mul (Λ := Λ) hU (hN w) j))

/-- The terms have norm at most the size of the matrices. -/
theorem isL2Bounded_stringTerm (hN : ∀ v, v ∉ N v) (p : P ⊕ E) :
    IsL2Bounded 𝐁 (stringTerm b bm Λ matter τ N plaq p) (Fintype.card n) ∧
      IsL2Bounded 𝐁 (stringTermAdjoint b bm Λ matter τ N plaq p) (Fintype.card n) ∧
      IsAdjoint 𝐁 (stringTerm b bm Λ matter τ N plaq p)
        (stringTermAdjoint b bm Λ matter τ N plaq p) := by
  have hS := h.isUnitary (Λ := Λ) hU
  rcases p with p | e
  · exact ⟨hS.isL2Bounded_wilsonLoop _, hS.isL2Bounded_wilsonLoop _, hS.isAdjoint_wilsonLoop _⟩
  · exact h.isL2Bounded_hopThrough hU hN e _ _

theorem isL2Bounded_smul_stringTerm (hN : ∀ v, v ∉ N v) (z : ℂ) (p : P ⊕ E) :
    IsL2Bounded 𝐁 (z • stringTerm b bm Λ matter τ N plaq p +
      star z • stringTermAdjoint b bm Λ matter τ N plaq p) (2 * ‖z‖ * Fintype.card n) := by
  obtain ⟨h1, h2, -⟩ := h.isL2Bounded_stringTerm (Λ := Λ) (plaq := plaq) hU hN p
  exact ((h1.smul z).add (h2.smul (star z))).mono (by rw [norm_star]; linarith)

theorem isSelfAdjoint_stringCoupling (hN : ∀ v, v ∉ N v) (p : P ⊕ E) :
    IsSelfAdjoint (stringCoupling b bm Λ matter τ N plaq β t p) := by
  have h1 := (h.isL2Bounded_stringTerm (Λ := Λ) (plaq := plaq) hU hN p).2.2
  have h2 := (h1.smul (Sum.elim β t p)).add (h1.symm.smul (star (Sum.elim β t p)))
  rw [star_star, add_comm (star (Sum.elim β t p) • stringTermAdjoint b bm Λ matter τ N plaq p)]
    at h2
  exact adjoint_extendL2 (by positivity) (h.isL2Bounded_smul_stringTerm hU hN _ p) h2

theorem norm_stringCoupling_le (hN : ∀ v, v ∉ N v) (hβ : ∀ p, ‖β p‖ ≤ B) (ht : ∀ e, ‖t e‖ ≤ B)
    (p : P ⊕ E) : ‖stringCoupling b bm Λ matter τ N plaq β t p‖ ≤ 2 * B * Fintype.card n := by
  refine (norm_extendL2_le (by positivity) (h.isL2Bounded_smul_stringTerm hU hN _ p)).trans ?_
  have hB : ‖(Sum.elim β t p : ℂ)‖ ≤ B := by
    rcases p with p | e
    exacts [hβ p, ht e]
  gcongr

end IsFermionMatter

end MatterSites

end YangMills

end LGT

end
