/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.JordanWigner
import LGTLean.Realization.HardCoreBoson

/-!
# A fermionic mode on a site

A site with one fermionic mode, the staggered fermion of an abelian lattice gauge theory, is the
two-state site of `LGT.HardCoreBoson` together with its parity `(-1)^n` as the Jordan–Wigner
string element. On the site the creation and annihilation operators satisfy the canonical
anticommutation relations, and the parity anticommutes with both and commutes with the gauge
transformations. With the Jordan–Wigner construction of `LGT.GaugeSystem.jwCreation` on any
ordering of the vertices, the global operators are fermions on the whole lattice.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 450–530 (fermionic matter of
compact QED, staggered on one component); Bañuls, Cichy, Cirac and Jansen, arXiv:1305.3765v2,
lines 243–261 (the lattice Schwinger model with staggered fermions).

## Main definitions

* `LGT.HardCoreBoson.parity` — `(-1)^n`.

## Main results

* `LGT.HardCoreBoson.isCAR` — the canonical anticommutation relations of the site.
* `LGT.HardCoreBoson.isJWString_parity` — the parity is a Jordan–Wigner string element.
* `LGT.HardCoreBoson.commute_parity_number` — the parity commutes with the number operator.
-/

namespace LGT

namespace HardCoreBoson

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] (c : G →* 𝕜ˣ) (s : ℤ)

variable (𝕜) in
/-- The parity `(-1)^n` of a two-state site. -/
noncomputable def parity : Module.End 𝕜 (Bool →₀ 𝕜) :=
  diagEnd fun o ↦ if o then -1 else 1

/-- Entrywise verification on the two basis states of a site. -/
theorem ext_site {X Y : Module.End 𝕜 (Bool →₀ 𝕜)}
    (h : ∀ o, X (Finsupp.single o 1) = Y (Finsupp.single o 1)) : X = Y :=
  Finsupp.lhom_ext fun o a ↦ by
    rw [show (Finsupp.single o a : Bool →₀ 𝕜) = a • Finsupp.single o 1 by simp, map_smul,
      map_smul, h]

theorem parity_single (o : Bool) (x : 𝕜) :
    parity 𝕜 (Finsupp.single o x) = Finsupp.single o (if o then -x else x) := by
  cases o <;> simp [parity, diagEnd_single]

theorem parity_mul_self : parity 𝕜 * parity 𝕜 = 1 :=
  ext_site fun o ↦ by cases o <;> simp [parity_single]

theorem parity_anticomm_create : parity 𝕜 * create 𝕜 = -(create 𝕜 * parity 𝕜) :=
  ext_site fun o ↦ by cases o <;> simp [parity_single, Finsupp.single_neg]

theorem parity_anticomm_annihilate :
    parity 𝕜 * annihilate 𝕜 = -(annihilate 𝕜 * parity 𝕜) :=
  ext_site fun o ↦ by cases o <;> simp [parity_single, Finsupp.single_neg]

/-- The parity commutes with the number operator: both are diagonal. -/
theorem commute_parity_number : Commute (parity 𝕜) (number 𝕜) := by
  change diagEnd _ * diagEnd _ = diagEnd _ * diagEnd _
  rw [diagEnd_mul, diagEnd_mul, mul_comm]

/-- The parity commutes with the gauge transformations: it is diagonal like the charge. -/
theorem parity_mem_invariants : parity 𝕜 ∈ (matter c s).invariants := by
  refine (Matter.mem_invariants_iff _).mpr fun g ↦ ?_
  change diagEnd (chargeChar c s g) * diagEnd _ = diagEnd _ * diagEnd (chargeChar c s g)
  rw [diagEnd_mul, diagEnd_mul, mul_comm]

/-- **The canonical anticommutation relations of a site.** -/
theorem isCAR : (matter (𝕜 := 𝕜) c s).IsCAR where
  ψ_ψ _ _ := ext_site fun o ↦ by cases o <;> simp [matter]
  ψdag_ψdag _ _ := ext_site fun o ↦ by cases o <;> simp [matter]
  ψ_ψdag _ _ := ext_site fun o ↦ by cases o <;> simp [matter]

/-- **The parity is a Jordan–Wigner string element.** -/
theorem isJWString_parity : (matter (𝕜 := 𝕜) c s).IsJWString (parity 𝕜) where
  mul_self := parity_mul_self
  mem_invariants := parity_mem_invariants c s
  anticomm_ψ _ := parity_anticomm_annihilate
  anticomm_ψdag _ := parity_anticomm_create

end HardCoreBoson

end LGT
