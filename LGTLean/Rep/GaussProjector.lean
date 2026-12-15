/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.SystemMap
import LGTLean.Rep.Basic
import Mathlib.Algebra.Group.Submonoid.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Projection

/-!
# The Gauss-law projectors of a finite gauge group

For a gauge system with a finite gauge group `G` whose order is invertible in the scalars, the
**local projector** at a vertex `v` is the average over `G` of the gauge transformations acting
at `v` alone,

`P_v = |G|⁻¹ Σ_g Θ_{g at v}`.

These are commuting idempotents, and their product over all vertices, `P = ∏_v P_v`, is the
average `|G|^{-|V|} Σ_k Θ_k` over the whole gauge group `V → G`. On a module of states, `P` is the
projection onto the gauge-invariant subspace, and `P_v ψ = ψ` is the Gauss law at `v`. Everything
holds for every lattice and every gauge system: only finiteness of `G` and of the vertex set is
used.

Source: Haegeman, Van Acoleyen, Schuch, Cirac and Verstraete, arXiv:1407.1025v2, lines 105–109:
`P_v = ∫ dg_v U_v(g_v) ⊗_{e ∈ E_v^+} R_e(g_v) ⊗_{e' ∈ E_v^-} L_{e'}(g_v)`, "`[P_v, P_{v'}] = 0`",
`P_Γ = ∏_{v ∈ Γ} P_v`, and "`P = P_Λ` is the projector onto the gauge-invariant subspace". For a
finite group the normalized Haar measure is the normalized counting measure. The transformation
at a vertex is the library's (arXiv:1409.3085v2, `gaugetr`, lines 356–358: left translations on
outgoing links, right translations on incoming ones), the source's with every link reversed;
the projectors do not depend on this choice.

**Scope restriction (finite gauge group):** the source allows a finite or compact group; only a
finite group, with the normalized counting measure as Haar measure, is treated here. Recorded in
`docs/paper-gaps/hvscv15_gauging_normalization.tex`.

## Main definitions

* `LGT.GaugeSystem.gaussProjector` — the local projector `P_v`.
* `LGT.GaugeSystem.gaugeProjector` — the product `P = ∏_v P_v`.

## Main results

* `LGT.GaugeSystem.isIdempotentElem_gaussProjector`, `LGT.GaugeSystem.commute_gaussProjector` —
  the local projectors are commuting idempotents.
* `LGT.GaugeSystem.gaugeProjector_eq_sum` — `∏_v P_v = |G|^{-|V|} Σ_k Θ_k`.
* `LGT.GaugeSystem.isProj_gaugeProjector` — `P` is a projection onto the gauge-invariant
  subspace.
* `LGT.GaugeSystem.mem_physical_iff_forall_gaussProjector` — a state is gauge invariant exactly
  when it satisfies the Gauss law `P_v ψ = ψ` at every vertex.
* `LGT.GaugeSystem.map_gaussProjector`, `LGT.GaugeSystem.map_gaugeProjector` — the projectors of
  a transported system are the images of the original ones.
-/

namespace LGT

namespace GaugeSystem

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] [Fintype G]
  [Invertible (Fintype.card G : 𝕜)] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  [Fintype V] [DecidableEq V] [Fintype E] {Λ : Lattice V E} {D : G →* Matrix n n 𝕜}
  {AL : E → Type*} {AM : V → Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)]
  [∀ v, Ring (AM v)] [∀ v, Algebra 𝕜 (AM v)]

section Algebra

variable {𝒜 : Type*} [Ring 𝒜] [Algebra 𝕜 𝒜] (S : GaugeSystem Λ D AL AM 𝒜)

/-- **The local projector at a vertex**, `P_v = |G|⁻¹ Σ_g Θ_{g at v}`: the average over `G` of
the gauge transformations equal to `g` at `v` and to the identity elsewhere.
Source: arXiv:1407.1025v2, lines 105–107. -/
noncomputable def gaussProjector (v : V) : 𝒜 :=
  ⅟(Fintype.card G : 𝕜) • ∑ g : G, (S.gauge (Pi.mulSingle v g) : 𝒜)

/-- An average over `G` of the transformations at `v` fixes every element they fix. -/
theorem gaussProjector_mul_of_forall {v : V} {x : 𝒜}
    (hx : ∀ g, (S.gauge (Pi.mulSingle v g) : 𝒜) * x = x) : S.gaussProjector v * x = x := by
  rw [gaussProjector, smul_mul_assoc, Finset.sum_mul, Finset.sum_congr rfl fun g _ ↦ hx g,
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul, invOf_mul_self,
    one_smul]

theorem mul_gaussProjector_of_forall {v : V} {x : 𝒜}
    (hx : ∀ g, x * (S.gauge (Pi.mulSingle v g) : 𝒜) = x) : x * S.gaussProjector v = x := by
  rw [gaussProjector, mul_smul_comm, Finset.mul_sum, Finset.sum_congr rfl fun g _ ↦ hx g,
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul, invOf_mul_self,
    one_smul]

/-- A transformation at `v` leaves `P_v` unchanged when multiplied on the left. -/
theorem gauge_mulSingle_mul_gaussProjector (v : V) (h : G) :
    (S.gauge (Pi.mulSingle v h) : 𝒜) * S.gaussProjector v = S.gaussProjector v := by
  rw [gaussProjector, mul_smul_comm, Finset.mul_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g ↦ ?_
  rw [← Units.val_mul, ← map_mul, ← Pi.mulSingle_mul]
  rfl

/-- A transformation at `v` leaves `P_v` unchanged when multiplied on the right. -/
theorem gaussProjector_mul_gauge_mulSingle (v : V) (h : G) :
    S.gaussProjector v * (S.gauge (Pi.mulSingle v h) : 𝒜) = S.gaussProjector v := by
  rw [gaussProjector, smul_mul_assoc, Finset.sum_mul]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g ↦ ?_
  rw [← Units.val_mul, ← map_mul, ← Pi.mulSingle_mul]
  rfl

/-- **The local projector is idempotent.** Source: arXiv:1407.1025v2, lines 105–107. -/
theorem isIdempotentElem_gaussProjector (v : V) : IsIdempotentElem (S.gaussProjector v) :=
  S.gaussProjector_mul_of_forall (S.gauge_mulSingle_mul_gaussProjector v)

/-- **The local projectors commute**, `[P_v, P_{v'}] = 0`, since transformations at distinct
vertices commute. Source: arXiv:1407.1025v2, line 109. -/
theorem commute_gaussProjector (v w : V) : Commute (S.gaussProjector v) (S.gaussProjector w) := by
  rcases eq_or_ne v w with rfl | h
  · exact Commute.refl _
  · refine ((Commute.sum_left _ _ _ fun g _ ↦ Commute.sum_right _ _ _ fun g' _ ↦
      ((Pi.mulSingle_commute h g g').map S.gauge).units_val).smul_left _).smul_right _

theorem pairwise_commute_gaussProjector (s : Set V) :
    s.Pairwise (Function.onFun Commute S.gaussProjector) :=
  fun v _ w _ _ ↦ S.commute_gaussProjector v w

/-- **The projector onto the gauge-invariant subspace**, the product `P = ∏_v P_v` of the
commuting local projectors. Source: arXiv:1407.1025v2, line 109. -/
noncomputable def gaugeProjector : 𝒜 :=
  Finset.univ.noncommProd S.gaussProjector (S.pairwise_commute_gaussProjector _)

/-- The average over the whole gauge group `V → G`. -/
private theorem gauge_mul_average (k : V → G) :
    (S.gauge k : 𝒜) * (⅟(Fintype.card G : 𝕜) ^ Fintype.card V • ∑ k, (S.gauge k : 𝒜)) =
      ⅟(Fintype.card G : 𝕜) ^ Fintype.card V • ∑ k, (S.gauge k : 𝒜) := by
  rw [mul_smul_comm, Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft k) _ _ fun k' ↦ by
    rw [← Units.val_mul, ← map_mul]
    rfl

private theorem average_mul_gauge (k : V → G) :
    (⅟(Fintype.card G : 𝕜) ^ Fintype.card V • ∑ k, (S.gauge k : 𝒜)) * (S.gauge k : 𝒜) =
      ⅟(Fintype.card G : 𝕜) ^ Fintype.card V • ∑ k, (S.gauge k : 𝒜) := by
  rw [smul_mul_assoc, Finset.sum_mul]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight k) _ _ fun k' ↦ by
    rw [← Units.val_mul, ← map_mul]
    rfl

/-- An element fixed on the right by every gauge transformation is fixed by the average. -/
private theorem mul_average_of_forall {x : 𝒜} (hx : ∀ k, x * (S.gauge k : 𝒜) = x) :
    x * (⅟(Fintype.card G : 𝕜) ^ Fintype.card V • ∑ k, (S.gauge k : 𝒜)) = x := by
  rw [mul_smul_comm, Finset.mul_sum, Finset.sum_congr rfl fun k _ ↦ hx k, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul, Nat.cast_pow,
    ← mul_pow, invOf_mul_self, one_pow, one_smul]

/-- **The product of the local projectors is the average over the gauge group**,
`∏_v P_v = |G|^{-|V|} Σ_{k : V → G} Θ_k`. -/
theorem gaugeProjector_eq_sum :
    S.gaugeProjector = ⅟(Fintype.card G : 𝕜) ^ Fintype.card V • ∑ k, (S.gauge k : 𝒜) := by
  set A := ⅟(Fintype.card G : 𝕜) ^ Fintype.card V • ∑ k, (S.gauge k : 𝒜)
  -- `P_v A = A` for every `v`, hence `P A = A`.
  have hPA : ∀ v, S.gaussProjector v * A = A := fun v ↦
    S.gaussProjector_mul_of_forall fun g ↦ S.gauge_mul_average _
  have hXA : ∀ s : Finset V,
      (s.noncommProd S.gaussProjector (S.pairwise_commute_gaussProjector _)) * A = A := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, mul_assoc, ih, hPA]
  -- `P Θ_k = P` for every `k`, hence `P A = P`.
  have hXg : ∀ k, S.gaugeProjector * (S.gauge k : 𝒜) = S.gaugeProjector := by
    let H : Submonoid (V → G) :=
      { carrier := {k | S.gaugeProjector * (S.gauge k : 𝒜) = S.gaugeProjector}
        mul_mem' := fun {k k'} hk hk' ↦ by
          simp only [Set.mem_ofPred_eq, map_mul, Units.val_mul, ← mul_assoc] at hk hk' ⊢
          rw [hk, hk']
        one_mem' := by simp }
    intro k
    refine Submonoid.pi_mem_of_mulSingle_mem (H := H) k fun v ↦ ?_
    change S.gaugeProjector * _ = _
    rw [gaugeProjector, ← Finset.noncommProd_erase_mul _ (Finset.mem_univ v), mul_assoc,
      gaussProjector_mul_gauge_mulSingle]
  rw [← S.mul_average_of_forall hXg]
  exact hXA _

/-- A gauge transformation leaves `P` unchanged when multiplied on the left. -/
theorem gauge_mul_gaugeProjector (k : V → G) :
    (S.gauge k : 𝒜) * S.gaugeProjector = S.gaugeProjector := by
  rw [gaugeProjector_eq_sum]
  exact S.gauge_mul_average k

/-- A gauge transformation leaves `P` unchanged when multiplied on the right. -/
theorem gaugeProjector_mul_gauge (k : V → G) :
    S.gaugeProjector * (S.gauge k : 𝒜) = S.gaugeProjector := by
  rw [gaugeProjector_eq_sum]
  exact S.average_mul_gauge k

/-- **`P` is idempotent.** Source: arXiv:1407.1025v2, line 109. -/
theorem isIdempotentElem_gaugeProjector : IsIdempotentElem S.gaugeProjector := by
  change S.gaugeProjector * S.gaugeProjector = S.gaugeProjector
  nth_rewrite 2 [gaugeProjector_eq_sum S]
  exact S.mul_average_of_forall (S.gaugeProjector_mul_gauge)

/-- `P` commutes with every gauge transformation. -/
theorem commute_gauge_gaugeProjector (k : V → G) :
    Commute (S.gauge k : 𝒜) S.gaugeProjector :=
  (S.gauge_mul_gaugeProjector k).trans (S.gaugeProjector_mul_gauge k).symm

/-- `P` commutes with every gauge-invariant operator. -/
theorem commute_gaugeProjector_of_forall {x : 𝒜} (hx : ∀ k, Commute (S.gauge k : 𝒜) x) :
    Commute S.gaugeProjector x := by
  rw [gaugeProjector_eq_sum]
  exact (Commute.sum_left _ _ _ fun k _ ↦ hx k).smul_left _

/-- The local projectors of a system transported along an algebra homomorphism are the images of
the original ones. -/
theorem map_gaussProjector {𝒜' : Type*} [Ring 𝒜'] [Algebra 𝕜 𝒜'] (φ : 𝒜 →ₐ[𝕜] 𝒜') (v : V) :
    (S.map φ).gaussProjector v = φ (S.gaussProjector v) := by
  simp only [gaussProjector, map_smul, map_sum, coe_map_gauge]

/-- The projector onto the gauge-invariant subspace of a system transported along an algebra
homomorphism is the image of the original one. -/
theorem map_gaugeProjector {𝒜' : Type*} [Ring 𝒜'] [Algebra 𝕜 𝒜'] (φ : 𝒜 →ₐ[𝕜] 𝒜') :
    (S.map φ).gaugeProjector = φ S.gaugeProjector := by
  simp only [gaugeProjector_eq_sum, map_smul, map_sum, coe_map_gauge]

end Algebra

section Module

variable {M : Type*} [AddCommGroup M] [Module 𝕜 M]
  (S : GaugeSystem Λ D AL AM (Module.End 𝕜 M))

/-- **The Gauss law at a vertex**: `P_v ψ = ψ` exactly when `ψ` is invariant under the
transformations at `v`. Source: arXiv:1407.1025v2, lines 105–107. -/
theorem gaussProjector_apply_eq_self_iff (v : V) (ψ : M) :
    S.gaussProjector v ψ = ψ ↔ ∀ g, (S.gauge (Pi.mulSingle v g) : Module.End 𝕜 M) ψ = ψ := by
  constructor
  · intro h g
    rw [← h, ← Module.End.mul_apply, gauge_mulSingle_mul_gaussProjector]
  · intro h
    rw [gaussProjector, LinearMap.smul_apply, LinearMap.sum_apply,
      Finset.sum_congr rfl fun g _ ↦ h g, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul, invOf_mul_self, one_smul]

/-- The image of `P` is gauge invariant. -/
theorem gaugeProjector_apply_mem_physical (ψ : M) : S.gaugeProjector ψ ∈ S.physical :=
  (S.mem_physical_iff _).mpr fun k ↦ by
    rw [← Module.End.mul_apply, gauge_mul_gaugeProjector]

/-- `P` fixes every gauge-invariant state. -/
theorem gaugeProjector_apply_of_mem_physical {ψ : M} (hψ : ψ ∈ S.physical) :
    S.gaugeProjector ψ = ψ := by
  rw [gaugeProjector_eq_sum, LinearMap.smul_apply, LinearMap.sum_apply,
    Finset.sum_congr rfl fun k _ ↦ (S.mem_physical_iff ψ).mp hψ k, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul, Nat.cast_pow,
    ← mul_pow, invOf_mul_self, one_pow, one_smul]

/-- **`P` is a projection onto the gauge-invariant subspace.**
Source: arXiv:1407.1025v2, line 109. -/
theorem isProj_gaugeProjector : LinearMap.IsProj S.physical S.gaugeProjector where
  map_mem := S.gaugeProjector_apply_mem_physical
  map_id _ := S.gaugeProjector_apply_of_mem_physical

theorem gaugeProjector_apply_eq_self_iff (ψ : M) : S.gaugeProjector ψ = ψ ↔ ψ ∈ S.physical :=
  ⟨fun h ↦ h ▸ S.gaugeProjector_apply_mem_physical ψ, S.gaugeProjector_apply_of_mem_physical⟩

/-- **The gauge-invariant states are those satisfying the Gauss law at every vertex.** -/
theorem mem_physical_iff_forall_gaussProjector (ψ : M) :
    ψ ∈ S.physical ↔ ∀ v, S.gaussProjector v ψ = ψ := by
  constructor
  · intro h v
    exact (S.gaussProjector_apply_eq_self_iff v ψ).mpr fun g ↦ (S.mem_physical_iff ψ).mp h _
  · intro h
    rw [← gaugeProjector_apply_eq_self_iff, gaugeProjector]
    suffices ∀ s : Finset V,
        (s.noncommProd S.gaussProjector (S.pairwise_commute_gaussProjector _)) ψ = ψ from this _
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Module.End.mul_apply, ih, h]

end Module

end GaugeSystem

end LGT
