/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Divergence
import LGTLean.Reduction.ControlledPermutation

/-!
# Removal of complex scalar matter: the unitary gauge

For a complex scalar field with frozen radius, `Φ(x) = R₀ e^{-iθ(x)}`, every vertex carries an
integer charge `Q(x)`, raised by `e^{iθ(x)}`, and every link an integer flux. The matter is
removed by `𝒰 = Π_x u(x)^{D(x)}` with `u(x) = e^{-iθ(x)}`, which lowers the charge
(Fradkin–Shenker's unitary gauge): on the product basis of charges and fluxes,
`𝒰 |q⟩ ⊗ |l⟩ = |q - D(l)⟩ ⊗ |l⟩`, with `D` the divergence of the fluxes on any lattice.

* A configuration satisfying the Gauss law `D(x) = Q(x)` goes to zero charge (`Utrans`).
* The charge goes to `Q(x) + D(x)` (`Qtrans`), so the Gauss law `D - Q` goes to `-Q`: on the
  transformed states the charge vanishes and no constraint is left.
* The hopping term `Φ†(x) U(x, i) Φ(x + e_i) = R₀² e^{iθ(x)} U(x, i) e^{-iθ(x + e_i)}` moves the
  configuration by one unit of charge from `x + e_i` to `x` and one unit of flux on the link;
  `𝒰` turns it into the link variable `U(x, i)` alone. With its adjoint, the interaction becomes
  `2 R₀² Σ ε cos φ(x, i)`: the matter decouples and the gauge field is massive.

Everything is a permutation of the configurations, stated in the group `(V → ℤ) × (E → ℤ)` of
charges and fluxes; the operators are the permutations of the product basis
(`LGT.tensorPerm`).

Source: Zohar and Cirac, arXiv:1905.00652v2, Section "Complex Scalar Matter", lines 264–292,
and the general scheme `Uxdef`, `Udef`, `udef`, `Qtrans`, lines 236–257.

**Local fix (typo in the transformation of `φ`):** line 285 prints
`𝒰 φ(x, i) 𝒰† = φ(x, i) + θ(x + e_i) - θ(x + e_i)`. With `𝒰 = e^{i Σ E(x, i)(θ(x + e_i) - θ(x))}`
and `[φ, E] = i` the identity is `𝒰 φ(x, i) 𝒰† = φ(x, i) + θ(x + e_i) - θ(x)`, so that the
argument `φ(x, i) + θ(x) - θ(x + e_i)` of the interaction goes to `φ(x, i)` (line 289). The
corresponding exact statement here is `LGT.ScalarMatter.unitaryGauge_mul_hop_mul_inv`. See
`docs/paper-gaps/zc19_gauge_removal_direction.tex`.

## Main definitions

* `LGT.ScalarMatter.unitaryGauge` — the permutation of configurations of `𝒰`.
* `LGT.ScalarMatter.hop` — the configuration change of the hopping term `Φ† U Φ` of a link.

## Main results

* `LGT.ScalarMatter.unitaryGauge_apply_of_gaussLaw` — `Utrans`.
* `LGT.ScalarMatter.conj_unitaryGauge_charge` — `Qtrans`.
* `LGT.ScalarMatter.unitaryGauge_mul_hop_mul_inv`,
  `LGT.ScalarMatter.conj_tensorPerm_unitaryGauge_hop` — the hopping term becomes the link
  variable alone.
-/

open scoped TensorProduct

noncomputable section

namespace LGT

namespace ScalarMatter

variable {V E : Type*} [DecidableEq V] [Fintype E] (Λ : Lattice V E)

/-- The configurations: an integer charge at every vertex and an integer flux on every link. -/
abbrev Config (V E : Type*) : Type _ :=
  TensorConfig (fun _ : V ↦ ℤ) (fun _ : E ↦ ℤ)

/-- The charge lowering `u = e^{-iθ}` on the charge basis of one vertex: `|q⟩ ↦ |q - 1⟩`. -/
abbrev lowerCharge : Equiv.Perm ℤ :=
  Equiv.addRight (-1)

theorem lowerCharge_zpow_apply (k q : ℤ) : (lowerCharge ^ k) q = q - k :=
  charge_zpow_apply lowerCharge id (fun x ↦ by simp [sub_eq_add_neg]) k q

/-- **The unitary gauge** `𝒰 = Π_x e^{-iθ(x) D(x)}` as a permutation of the configurations:
`(q, l) ↦ (q - D(l), l)`. Source: arXiv:1905.00652v2, lines 273–276. -/
def unitaryGauge : Equiv.Perm (Config V E) :=
  controlledMatterPerm (fun _ : E ↦ ℤ) (fun _ : V ↦ lowerCharge) fun v l ↦ Λ.divergence l v

theorem unitaryGauge_apply (p : Config V E) :
    unitaryGauge Λ p = (fun v ↦ p.1 v - Λ.divergence p.2 v, p.2) := by
  simp [unitaryGauge, sub_eq_add_neg]

theorem unitaryGauge_symm_apply (p : Config V E) :
    (unitaryGauge Λ).symm p = (fun v ↦ p.1 v + Λ.divergence p.2 v, p.2) := by
  simp [unitaryGauge]

/-- **The matter is removed from the Gauss-law configurations** (`Utrans`): a configuration with
`D(l) = q` goes to zero charge. Source: arXiv:1905.00652v2, lines 202–247 and 273–276. -/
theorem unitaryGauge_apply_of_gaussLaw (q : V → ℤ) (l : E → ℤ)
    (hG : ∀ v, Λ.divergence l v = q v) : unitaryGauge Λ (q, l) = (0, l) := by
  rw [unitaryGauge_apply]
  ext v
  · simp [hG]
  · rfl

/-- **`Qtrans`**: the charge `Q(x)` goes to `Q(x) + D(x)`, so the Gauss law `D(x) - Q(x)` goes
to `-Q(x)`. Source: arXiv:1905.00652v2, `Qtrans`, lines 251–257. -/
theorem conj_unitaryGauge_charge [Finite V] {𝕜 : Type*} [CommRing 𝕜] (x : V) :
    (tensorPerm 𝕜 (unitaryGauge Λ)).conj
        (tensorDiag 𝕜 fun p : Config V E ↦ (p.1 x : 𝕜)) =
      tensorDiag 𝕜 fun p : Config V E ↦ ((p.1 x + Λ.divergence p.2 x : ℤ) : 𝕜) :=
  conj_controlledMatter_charge _ _ (fun _ q ↦ q) (fun _ q ↦ by simp [sub_eq_add_neg]) x

variable [DecidableEq E]

/-- **The hopping term of the link `e`**, `Φ†(src e) U(e) Φ(dst e)` up to the factor `R₀²`: one
unit of charge moves from the target of `e` to its source and the flux on `e` rises by one.
Source: arXiv:1905.00652v2, lines 278–283. -/
def hop (e : E) : Equiv.Perm (Config V E) :=
  Equiv.addRight (Pi.single (Λ.src e) 1 - Pi.single (Λ.dst e) 1, Pi.single e 1)

/-- The divergence of the flux of one link. -/
theorem divergence_single (e : E) (v : V) :
    Λ.divergence (Pi.single e (1 : ℤ)) v =
      (Pi.single (Λ.src e) 1 - Pi.single (Λ.dst e) 1 : V → ℤ) v := by
  simp only [Lattice.divergence, Pi.sub_apply]
  rw [Finset.sum_eq_single e (fun b _ hb ↦ by simp [Pi.single_eq_of_ne hb]) (by simp),
    Finset.sum_eq_single e (fun b _ hb ↦ by simp [Pi.single_eq_of_ne hb]) (by simp)]
  by_cases h1 : Λ.src e = v <;> by_cases h2 : Λ.dst e = v <;>
    simp [h1, h2]

/-- **The unitary gauge decouples the matter from the hopping term**: `𝒰 Φ† U Φ 𝒰†` is the
link variable `U(e)` alone, which raises the flux on `e` and leaves the charges unchanged.
Source: arXiv:1905.00652v2, lines 284–292. -/
theorem unitaryGauge_mul_hop_mul_inv (e : E) :
    unitaryGauge Λ * hop Λ e * (unitaryGauge Λ)⁻¹ = Equiv.addRight (0, Pi.single e 1) := by
  ext p v
  · simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, unitaryGauge_symm_apply, hop,
      Equiv.coe_addRight, Prod.fst_add, Prod.snd_add, unitaryGauge_apply, Pi.add_apply,
      Lattice.divergence_add, divergence_single, Pi.sub_apply]
    simp only [Pi.zero_apply]
    ring
  · simp [hop, unitaryGauge_apply, unitaryGauge_symm_apply]

/-- **The interaction after the unitary gauge**, on the product basis: conjugation by `𝒰` turns
the permutation of the hopping term into the shift of the flux on `e` alone. -/
theorem conj_tensorPerm_unitaryGauge_hop [Finite V] {𝕜 : Type*} [CommRing 𝕜] (e : E) :
    (tensorPerm 𝕜 (unitaryGauge Λ)).conj (tensorPerm 𝕜 (hop Λ e)).toLinearMap =
      (tensorPerm 𝕜 (Equiv.addRight ((0 : V → ℤ), (Pi.single e 1 : E → ℤ)))).toLinearMap := by
  rw [← unitaryGauge_mul_hop_mul_inv, tensorPerm_mul, tensorPerm_mul, ← tensorPerm_symm,
    LinearEquiv.conj_apply]
  rfl

end ScalarMatter

end LGT

end
