/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FermionElimination.Z2Equivalence

/-!
# The range of `W` and the gauge transformations of `G`

The enlarged physical space of arXiv:1805.05347, Sec. 4, is cut out by three Gauss laws: the one
of the original gauge group `G` (`Gauss`), the `ℤ₂` law `A_x e^{iπ n_x} = 1` (`Gauss2`) and the
dual law on the plaquettes (`Gauss3`), lines 389–404. The map
`W = (Σ_s Θ_{(1, s)})(1 ⊗ ω)` of `LGTLean.Reduction.FermionElimination.Z2Equivalence` obeys the
last two. This file shows that it respects the first: the gauge transformation `(g, 1)` of the
enlarged system is `Θ_g ⊗ 1` (`LGT.GaugeSystem.z2Extension_gauge_one`), it commutes with every
`ℤ₂` transformation and with `1 ⊗ ω`, and so `Θ_{(g, 1)} W (Ψ ⊗ ω) = W (Θ_g Ψ ⊗ ω)`. In
particular `W` maps the states obeying the Gauss law of `G` to states obeying the Gauss laws of
`G × ℤ₂` at the vertices outside `S` (`LGT.GaugeSystem.z2Extension_gauge_mul_z2Average_mul_tmul`),
as the source asserts at line 425 ("the state `|Ψ'⟩` trivially fulfills the Gauss laws (`Gauss`)
and (`Gauss3`)").

## Main results

* `LGT.GaugeSystem.z2Extension_gauge_one` — `Θ_{(g, 1)} = Θ_g ⊗ 1`.
* `LGT.GaugeSystem.commute_z2Extension_gauge_one_z2Average` — `Θ_{(g, 1)}` commutes with the sum
  of the `ℤ₂` transformations.
* `LGT.GaugeSystem.z2Extension_gauge_one_mul_z2Average_mul_tmul` —
  `Θ_{(g, 1)} W (a ⊗ ω) = W (Θ_g a ⊗ ω)`.
* `LGT.GaugeSystem.z2Extension_gauge_mul_z2Average_mul_tmul` — `W` maps a `G`-invariant `a` to a
  state invariant under every transformation of `G × ℤ₂` trivial in `ℤ₂` on `S`.
-/

open scoped TensorProduct

noncomputable section

namespace LGT

open Z2Extension

namespace GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*}
  {AM : V → Type*} [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra ℂ (AM v)] {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] (GS : GaugeSystem Λ D AL AM 𝒜)
  {τ : ∀ v, AM v} (hJW : ∀ v, (GS.matter v).IsJWString (τ v)) {Q : Type*} [Ring Q]
  [Algebra ℂ Q] (q : E → Qubit →ₐ[ℂ] Q) (hq : Pairwise fun e e' ↦ ∀ a b, Commute (q e a) (q e' b))
  [Fintype V] [Fintype E]

omit [Fintype V] in
/-- The link part of the transformation `(g, 1)` of the enlarged system is that of `g`,
tensored with the identity on the qubits. -/
theorem z2Extension_gaugeLinks_one (g : V → G) :
    (GS.z2Extension hJW q hq).gaugeLinks (fun v ↦ (g v, (1 : ℤˣ))) = GS.gaugeLinks g ⊗ₜ 1 := by
  change _ = Algebra.TensorProduct.includeLeft (S := ℂ) (GS.gaugeLinks g)
  rw [gaugeLinks, gaugeLinks, MonoidHom.comp_apply, MonoidHom.comp_apply,
    MonoidHom.noncommPiCoprod_apply, MonoidHom.noncommPiCoprod_apply, Finset.map_noncommProd]
  refine Finset.noncommProd_congr rfl (fun e _ ↦ ?_) _
  simp only [MonoidHom.pi_apply, linkUnitHom_apply, linkAct_apply, GaugeLink.leftRight_apply,
    Units.val_mul, Algebra.TensorProduct.includeLeft_apply]
  change (GS.z2Extension hJW q hq).linkEmb e
    ((translation (GS.link e).left (g (Λ.src e), 1) : AL e ⊗[ℂ] Qubit) *
      translation (GS.link e).right (g (Λ.dst e), 1)) = _
  rw [coe_translation, coe_translation, map_one, Units.val_one,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, z2Extension_linkEmb_tmul, map_one]

omit [Fintype E] in
/-- The matter part of the transformation `(g, 1)` of the enlarged system is that of `g`,
tensored with the identity on the qubits. -/
theorem z2Extension_gaugeMatter_one (g : V → G) :
    (GS.z2Extension hJW q hq).gaugeMatter (fun v ↦ (g v, (1 : ℤˣ))) = GS.gaugeMatter g ⊗ₜ 1 := by
  change _ = Algebra.TensorProduct.includeLeft (S := ℂ) (GS.gaugeMatter g)
  rw [gaugeMatter, gaugeMatter, MonoidHom.comp_apply, MonoidHom.comp_apply,
    MonoidHom.noncommPiCoprod_apply, MonoidHom.noncommPiCoprod_apply, Finset.map_noncommProd]
  refine Finset.noncommProd_congr rfl (fun v _ ↦ ?_) _
  simp only [MonoidHom.pi_apply, matterUnitHom_apply, matterAct_apply,
    Algebra.TensorProduct.includeLeft_apply]
  change (GS.z2Extension hJW q hq).matterEmb v
    (((GS.matter v).z2Extension (hJW v)).charge (g v, 1)) = _
  rw [Matter.coe_z2Extension_charge, map_one, Units.val_one, mul_one, z2Extension_matterEmb]

/-- **The gauge transformations of `G` in the enlarged system**: the transformation by `(g, 1)`
is `Θ_g ⊗ 1`; its Gauss law is that of the original system (arXiv:1805.05347, line 389, Gauss law
(i)). -/
theorem z2Extension_gauge_one (g : V → G) :
    ((GS.z2Extension hJW q hq).gauge (fun v ↦ (g v, (1 : ℤˣ))) : 𝒜 ⊗[ℂ] Q) =
      (GS.gauge g : 𝒜) ⊗ₜ 1 := by
  rw [coe_gauge, coe_gauge, z2Extension_gaugeLinks_one, z2Extension_gaugeMatter_one,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one]

/-- The gauge transformations of `G` commute with those of `ℤ₂`: `(g, 1)` and `(1, s)` commute in
`G × ℤ₂`. -/
theorem commute_z2Extension_gauge_one_z2Gauge (g : V → G) (s : V → ℤˣ) :
    Commute ((GS.z2Extension hJW q hq).gauge (fun v ↦ (g v, (1 : ℤˣ))) : 𝒜 ⊗[ℂ] Q)
      (GS.z2Gauge hJW q hq s) := by
  have h : Commute (fun v ↦ (g v, (1 : ℤˣ))) (fun v ↦ ((1 : G), s v)) := by
    change _ * _ = _ * _
    funext v
    ext <;> simp
  exact (h.map (GS.z2Extension hJW q hq).gauge).units_val

variable [DecidableEq V]

/-- **The gauge transformations of `G` commute with the sum of the `ℤ₂` transformations.** -/
theorem commute_z2Extension_gauge_one_z2Average (g : V → G) (S : Finset V) :
    Commute ((GS.z2Extension hJW q hq).gauge (fun v ↦ (g v, (1 : ℤˣ))) : 𝒜 ⊗[ℂ] Q)
      (GS.z2Average hJW q hq S) :=
  Commute.sum_right _ _ _ fun s _ ↦ GS.commute_z2Extension_gauge_one_z2Gauge hJW q hq g s

/-- **`Θ_{(g, 1)} W (a ⊗ ω) = W (Θ_g a ⊗ ω)`**: the map `W` intertwines the gauge transformations
of `G` of the original and of the enlarged system. Source: arXiv:1805.05347, lines 425 and 437. -/
theorem z2Extension_gauge_one_mul_z2Average_mul_tmul (g : V → G) (S : Finset V) (a : 𝒜)
    (ω : Q) :
    ((GS.z2Extension hJW q hq).gauge (fun v ↦ (g v, (1 : ℤˣ))) : 𝒜 ⊗[ℂ] Q) *
        (GS.z2Average hJW q hq S * (a ⊗ₜ ω)) =
      GS.z2Average hJW q hq S * (((GS.gauge g : 𝒜) * a) ⊗ₜ ω) := by
  rw [← mul_assoc, (GS.commute_z2Extension_gauge_one_z2Average hJW q hq g S).eq, mul_assoc,
    z2Extension_gauge_one, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- **`W` maps `G`-invariant states into the enlarged physical space**: if `Θ_g a = a` for every
gauge transformation `g` of `G`, then `W (a ⊗ ω)` is invariant under every gauge transformation
`x` of `G × ℤ₂` whose `ℤ₂` part is trivial on the set `S` of outside vertices, the Gauss laws (i)
and (ii) of arXiv:1805.05347, lines 389–398. With
`LGT.GaugeSystem.tmul_zString_mul_z2Average_mul_tmul` (the dual law, (iii)) this places the range
of `W` on the `G`-invariant states in `𝓗'_phys`, as the source states at line 425. -/
theorem z2Extension_gauge_mul_z2Average_mul_tmul {S : Finset V} {a : 𝒜}
    (ha : ∀ g, (GS.gauge g : 𝒜) * a = a) (ω : Q) {x : V → G × ℤˣ}
    (hx : ∀ v ∈ S, (x v).2 = 1) :
    ((GS.z2Extension hJW q hq).gauge x : 𝒜 ⊗[ℂ] Q) * (GS.z2Average hJW q hq S * (a ⊗ₜ ω)) =
      GS.z2Average hJW q hq S * (a ⊗ₜ ω) := by
  have hsplit : x = (fun v ↦ ((x v).1, (1 : ℤˣ))) * fun v ↦ ((1 : G), (x v).2) := by
    funext v
    ext <;> simp
  have hs : (fun v ↦ (x v).2) ∈ fixingSet S := mem_fixingSet.2 hx
  rw [hsplit, map_mul, Units.val_mul, mul_assoc]
  change _ * ((GS.z2Gauge hJW q hq fun v ↦ (x v).2 : 𝒜 ⊗[ℂ] Q) * _) = _
  rw [← mul_assoc (GS.z2Gauge hJW q hq _ : 𝒜 ⊗[ℂ] Q), GS.z2Gauge_mul_z2Average hJW q hq hs,
    z2Extension_gauge_one_mul_z2Average_mul_tmul, ha]

end GaugeSystem

end LGT

end
