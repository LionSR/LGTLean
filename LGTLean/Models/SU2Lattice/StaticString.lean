/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.LinkSupport
import LGTLean.Models.SU2Lattice.ChargeSupport

/-!
# The string between two static charges of spin `½`

With static charges of spin `½` at two vertices `x ≠ y` joined by a path, the `SU(2)` theory has a
gauge-invariant state: the string `Σ_{abc} ε_{bc} |a⟩_x |c⟩_y W(p)_{ab} |0⟩` along a path `p` from
`x` to `y`. So the sector of these charges is not empty
(`LGT.SU2Lattice.Untruncated.physical_staticSystem_pair_ne_bot`).

Source: arXiv:1503.02312v2, lines 1131–1157 (the flux tube between static charges). The source
does not write out the contraction of the string with the charges.

## Main definitions

* `LGT.SU2Lattice.Untruncated.pairCharge` — the charges `½` at `x` and `y`.
* `LGT.SU2Lattice.Untruncated.stringState` — the string.

## Main results

* `LGT.SU2Lattice.Untruncated.stringState_mem_physical`,
  `LGT.SU2Lattice.Untruncated.stringState_ne_zero` — it is gauge invariant and nonzero.
-/

open ManyBody
open scoped TensorProduct Matrix

noncomputable section

namespace LGT

namespace SU2Lattice

namespace Untruncated

open SU2Irreps

variable {G : Type*} [Group G] (D : G →* Matrix (Fin 2) (Fin 2) ℂ) (hD : ∀ g, (D g).det = 1)
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] (Λ : Lattice V E)
  (x y : V)

/-- **The charges `½` at `x` and `y`**, as doubled spins, and no charge elsewhere. -/
def pairCharge (v : V) : ℕ :=
  if v = x ∨ v = y then 1 else 0

omit [Fintype V] in
variable {x y} in
theorem odd_pairCharge : Odd (pairCharge x y x) := by simp [pairCharge]

omit [Fintype V] in
variable {x y} in
theorem even_pairCharge {v : V} (hx : v ≠ x) (hy : v ≠ y) : Even (pairCharge x y v) := by
  simp [pairCharge, hx, hy]

/-- The vector `u ∈ ℂ²` as a state of a charge of spin `q/2`, for `q = 1`; for `q = 0` its
component `u₀`. -/
def chargeVec (q : ℕ) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin (q + 1) → ℂ) where
  toFun u i := if h : (i : ℕ) < 2 then u ⟨i, h⟩ else 0
  map_add' u u' := by ext i; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c u := by ext i; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

theorem irrep_one_mulVec_chargeVec (g : G) (u : Fin 2 → ℂ) :
    irrep D 1 g *ᵥ chargeVec 1 u = chargeVec 1 (D g *ᵥ u) := by
  have h : ∀ u : Fin 2 → ℂ, chargeVec 1 u = u := fun u ↦ by
    ext i
    simp only [chargeVec, LinearMap.coe_mk, AddHom.coe_mk]
    exact dite_eq_left i.isLt
  rw [h, h, irrep_apply, rep_spinHalf]

theorem irrep_zero_mulVec (g : G) (w : Fin (0 + 1) → ℂ) : irrep D 0 g *ᵥ w = w := by
  rw [irrep_apply, rep_zero, Matrix.one_mulVec]

/-- The states of the charges: `u` at `x`, `w` at `y`, and the state `1` of the trivial
representation elsewhere. -/
def pairVec (u w : Fin 2 → ℂ) : ∀ v, Fin (pairCharge x y v + 1) → ℂ :=
  Function.update (Function.update (fun _ ↦ chargeVec _ (Pi.single 0 1)) x (chargeVec _ u)) y
    (chargeVec _ w)

variable {x y} in
/-- **The product state of the charges** `u` at `x` and `w` at `y`, without flux, as a bilinear
map. -/
def pairState (hxy : x ≠ y) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) →ₗ[ℂ]
    (⨂[ℂ] v, (Fin (pairCharge x y v + 1) → ℂ)) ⊗[ℂ]
      (⨂[ℂ] _ : E, RepBasis.Space fun k : ℕ ↦ Fin (k + 1)) :=
  LinearMap.mk₂ ℂ
    (fun u w ↦ PiTensorProduct.tprod ℂ (pairVec x y u w) ⊗ₜ[ℂ]
      PiTensorProduct.tprod ℂ fun _ : E ↦ linkVacuum)
    (fun u u' w ↦ by
      simp only [pairVec, map_add, Function.update_comm hxy, MultilinearMap.map_update_add,
        TensorProduct.add_tmul])
    (fun c u w ↦ by
      simp only [pairVec, map_smul, Function.update_comm hxy, MultilinearMap.map_update_smul,
        RingHom.id_apply, TensorProduct.smul_tmul'])
    (fun u w w' ↦ by
      simp only [pairVec, map_add, MultilinearMap.map_update_add, TensorProduct.add_tmul])
    (fun c u w ↦ by
      simp only [pairVec, map_smul, MultilinearMap.map_update_smul, RingHom.id_apply,
        TensorProduct.smul_tmul'])

/-- **A gauge transformation on the product state** acts on the two charges. -/
theorem gauge_pairState (hxy : x ≠ y) (g : V → G) (u w : Fin 2 → ℂ) :
    ((staticSystem D (normCoupling D hD) Λ (pairCharge x y)).gauge g : Module.End ℂ _)
        (pairState (E := E) hxy u w) = pairState hxy (D (g x) *ᵥ u) (D (g y) *ᵥ w) := by
  have hq : ∀ v, v = x ∨ v = y → ∀ (h : G) (u : Fin 2 → ℂ),
      irrep D (pairCharge x y v) h *ᵥ chargeVec _ u = chargeVec _ (D h *ᵥ u) := by
    intro v hv h u
    have h1 : pairCharge x y v = 1 := by simp [pairCharge, hv]
    rw [h1]
    exact irrep_one_mulVec_chargeVec D h u
  refine (GaugeSystem.tensor_gauge_tprod _ _ _ g _ _).trans ?_
  change _ = PiTensorProduct.tprod ℂ (pairVec x y _ _) ⊗ₜ[ℂ]
    PiTensorProduct.tprod ℂ fun _ : E ↦ linkVacuum
  congr 2
  · funext v
    rw [Matter.static_charge_apply]
    by_cases hvy : v = y
    · subst hvy
      simp [pairVec, hq v (.inr rfl)]
    by_cases hvx : v = x
    · subst hvx
      simp [pairVec, Function.update_of_ne hxy, hq v (.inl rfl)]
    · simp only [pairVec, Function.update_of_ne hvy, Function.update_of_ne hvx]
      have h1 : pairCharge x y v = 0 := by simp [pairCharge, hvx, hvy]
      rw [h1]
      exact irrep_zero_mulVec D _ _
  · funext e
    simp only [GaugeLink.leftRight_apply, Units.val_mul]
    change RepBasis.leftHom (irrep D) (g (Λ.src e))
      (RepBasis.rightHom (irrep D) (g (Λ.dst e)) linkVacuum) = linkVacuum
    rw [linkVacuum, RepBasis.linkVacuum, RepBasis.rightHom_single, RepBasis.leftHom_single]
    simp [irrep_apply, rep_zero]

/-- **The string** along `p` between static charges of spin `½` at `x` and `y`:
`Σ_{abc} ε_{bc} W(p)_{ab} |a⟩_x |c⟩_y |0⟩`. Source: arXiv:1503.02312v2, lines 1131–1157. -/
def stringState (hxy : x ≠ y) (p : Λ.Path x y) : (⨂[ℂ] v, (Fin (pairCharge x y v + 1) → ℂ)) ⊗[ℂ]
    (⨂[ℂ] _ : E, RepBasis.Space fun k : ℕ ↦ Fin (k + 1)) :=
  ∑ a, ∑ b, (staticSystem D (normCoupling D hD) Λ (pairCharge x y)).wilsonLine p a b
    (pairState hxy (Pi.single a 1) (eps b))

/-- **The string is gauge invariant.** -/
theorem stringState_mem_physical (hxy : x ≠ y) (p : Λ.Path x y) :
    stringState D hD Λ x y hxy p ∈
      (staticSystem D (normCoupling D hD) Λ (pairCharge x y)).physical := by
  rw [GaugeSystem.mem_physical_iff]
  intro g
  rw [stringState]
  have hG := gauge_pairState D hD Λ x y hxy g
  set 𝒮 := staticSystem D (normCoupling D hD) Λ (pairCharge x y)
  have hW : ∀ a b Ψ, (𝒮.gauge g : Module.End ℂ _) (𝒮.wilsonLine p a b Ψ) =
      ∑ a', ∑ b', (D (g x)⁻¹ a a' * D (g y) b' b) •
        𝒮.wilsonLine p a' b' ((𝒮.gauge g : Module.End ℂ _) Ψ) := by
    intro a b Ψ
    have h := congrFun (congrFun (𝒮.conj_gauge_wilsonLine g p) a) b
    rw [AlgEquiv.mapMatrix_apply, Matrix.map_apply, conjAlgEquiv_apply,
      Units.mul_inv_eq_iff_eq_mul] at h
    have h' := LinearMap.congr_fun h Ψ
    rw [mul_apply_eq_comp, mul_apply_eq_comp] at h'
    rw [h', Finset.sum_comm]
    simp only [Matrix.mul_apply, liftMatrix_apply, Finset.sum_mul, LinearMap.sum_apply,
      mul_apply_eq_comp, Module.algebraMap_end_apply, map_smul, smul_smul]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [mul_comm]
  have hx : D (g x) * D (g x)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hy : D (g y) * eps * (D (g y))ᵀ = eps := by rw [mul_eps_mul_transpose, hD, one_smul]
  -- the vectors of the charges absorb the matrices of the Wilson line
  have key : ∀ a' b', ∑ a, ∑ b, (D (g x)⁻¹ a a' * D (g y) b' b) •
      pairState (E := E) hxy (D (g x) *ᵥ Pi.single a 1) (D (g y) *ᵥ eps b) =
        pairState hxy (Pi.single a' 1) (eps b') := by
    intro a' b'
    have h1 : ∑ a, D (g x)⁻¹ a a' • (D (g x) *ᵥ Pi.single a 1) = Pi.single a' 1 := by
      ext c
      have h := congrFun (congrFun hx c) a'
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.mulVec_single_one, Matrix.col_apply,
        smul_eq_mul, Pi.single_apply]
      rw [← h]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have h2 : ∑ b, D (g y) b' b • (D (g y) *ᵥ eps b) = eps b' := by
      ext c
      have h := congrFun (congrFun hy b') c
      rw [← h]
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, smul_eq_mul,
        Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
      ring
    conv_rhs => rw [← h1, ← h2]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  simp only [map_sum, hW, hG]
  calc _ = ∑ a', ∑ b', 𝒮.wilsonLine p a' b' (∑ a, ∑ b, (D (g x)⁻¹ a a' * D (g y) b' b) •
        pairState (E := E) hxy (D (g x) *ᵥ Pi.single a 1) (D (g y) *ᵥ eps b)) := by
        simp only [map_add, map_smul, Fin.sum_univ_two]
        abel
    _ = _ := by simp only [key]

omit [Fintype V] [Fintype E] in
/-- **The string is nonzero** for a path that follows no link twice. -/
theorem stringState_ne_zero [Finite V] [Finite E] (hxy : x ≠ y) (p : Λ.Path x y)
    (hp : p.links.card = p.length) : stringState D hD Λ x y hxy p ≠ 0 := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite E
  have hlen : p.length ≠ 0 := by
    cases p with
    | nil => exact absurd rfl hxy
    | forward => simp [Lattice.Path.length]
    | backward => simp [Lattice.Path.length]
  obtain ⟨e₀, he₀⟩ : p.links.Nonempty := Finset.card_ne_zero.mp (hp ▸ hlen)
  let g : ∀ v, Module.Dual ℂ (Fin (pairCharge x y v + 1) → ℂ) := fun _ ↦ LinearMap.proj 0
  let f : E → Module.Dual ℂ (RepBasis.Space fun k : ℕ ↦ Fin (k + 1)) :=
    fun e ↦ linkFunctional (if e = e₀ then allOnes else 1)
  have hg : ∀ u w, ∏ v, g v (pairVec x y u w v) = u 0 * w 0 := by
    intro u w
    have h1 : ∀ v (u : Fin 2 → ℂ), g v (chargeVec _ u) = u 0 := fun v u ↦ by simp [g, chargeVec]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩),
      Finset.prod_eq_one, mul_one]
    · simp [pairVec, Function.update_of_ne hxy, h1]
    · intro v hv
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hv
      simp [pairVec, Function.update_of_ne hv.1, Function.update_of_ne hv.2, h1]
  have hline := fun a b u w ↦ (GaugeSystem.tensorFunctional_wilsonLine Λ
    (fun _ ↦ (normCoupling D hD).gaugeLink)
    (fun v ↦ Matter.static D (irrep D (pairCharge x y v))) g (pairVec x y u w)
    (fun _ ↦ linkVacuum) p hp f a b).trans (by rw [hg])
  intro h
  have h' := congrArg (tensorFunctional g f) h
  simp only [stringState, map_sum, map_zero] at h'
  simp only [Fin.sum_univ_two] at h'
  erw [hline, hline, hline, hline] at h'
  simp only [eps_apply_zero_zero, eps_apply_one_zero, Pi.single_eq_same,
    Pi.single_eq_of_ne (zero_ne_one' (Fin 2)), zero_mul, mul_zero, zero_add, add_zero, one_mul]
    at h'
  refine mul_ne_zero (mul_ne_zero (by norm_num)
    (Finset.prod_ne_zero_iff.mpr fun e _ ↦ by simp [f, linkFunctional_linkVacuum]))
    (Lattice.Path.transport_apply_ne_zero pairWeight_zero_ne_zero (e₀ := e₀) (fun e he ↦ ?_)
      (fun a b ↦ ?_) (fun a b ↦ ?_) p hp he₀ 0 1) h'
  · simp only [f, ite_eq_right he, RepBasis.Coupling.gaugeLink, Matrix.of_apply]
    exact ⟨by rw [of_linkFunctional_U, Matrix.transpose_one],
      by rw [of_linkFunctional_Urev, eps_mul_one_mul_transpose]⟩
  · have hU := congrFun (congrFun (of_linkFunctional_U D hD allOnes) a) b
    simp only [f, ite_true, RepBasis.Coupling.gaugeLink, Matrix.of_apply] at hU ⊢
    rw [hU, Matrix.smul_apply, smul_eq_mul]
    exact mul_ne_zero pairWeight_zero_ne_zero (allOnes_transpose_apply_ne_zero a b)
  · have hU := congrFun (congrFun (of_linkFunctional_Urev D hD allOnes) a) b
    simp only [f, ite_true, RepBasis.Coupling.gaugeLink, Matrix.of_apply] at hU ⊢
    rw [hU, Matrix.smul_apply, smul_eq_mul]
    exact mul_ne_zero pairWeight_zero_ne_zero (eps_mul_allOnes_mul_transpose_apply_ne_zero a b)

variable {Λ x y} in
/-- **The sector of two static charges of spin `½` joined by a path is not empty.** -/
theorem physical_staticSystem_pair_ne_bot (hxy : x ≠ y) (h : Nonempty (Λ.Path x y)) :
    (staticSystem D (normCoupling D hD) Λ (pairCharge x y)).physical ≠ ⊥ := by
  obtain ⟨p, hp⟩ := h.some.exists_card_links_eq
  exact (Submodule.ne_bot_iff _).mpr
    ⟨_, stringState_mem_physical D hD Λ x y hxy p, stringState_ne_zero D hD Λ x y hxy p hp⟩

end Untruncated

end SU2Lattice

end LGT

end
