/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GaugeRemoval
import LGTLean.Models.YangMills.WilsonInsertion
import LGTLean.Realization.GroupElementGauge

/-!
# Wilson polynomials with the charges of a static pair

The colour indices of a Wilson polynomial need not be joined by a path.
It suffices that they transform under the gauge group as the two indices
of an open Wilson line. We give a criterion on the functions of the
configuration. Nonvanishing is tested after all holonomies have been
evaluated on the lattice.

For the question in arXiv:1701.06941, §4.2, lines 1757–1768, this allows
two separate screening loops instead of one string.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct

noncomputable section

namespace LGT.YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
variable {x y : V} {d : E → ℕ}

variable (D Λ) in
/-- A nonzero family of Wilson polynomials of prescribed link degrees carrying
one colour index at `x` and a dual index at `y`. -/
def HasPairPolynomial (x y : V) (d : E → ℕ) : Prop :=
  ∃ A : n → n → Module.End ℂ ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)),
    (∀ i j, (system Λ (noMatter V D)).WilsonDegree d (A i j)) ∧
    (∃ i j, A i j (pureVacuum D V E) ≠ 0) ∧
    ∀ φ ∈ (system Λ (noMatter V D)).physical, ∀ (g : V → G) i j,
        ((system Λ (noMatter V D)).gauge g).val (A i j φ) =
          ∑ a, ∑ b, (D (g x)⁻¹ i a * D (g y) b j) • A a b φ

theorem wave_gauge (g : V → G) (φ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))
    (u : E → G) :
    wave (((system Λ (noMatter V D)).gauge g).val φ) u =
      wave φ (GroupElement.gaugeAct (Λ := Λ) g⁻¹ u) := by
  have h : GroupElement.gaugeAct (Λ := Λ) g⁻¹ u =
      fun e ↦ (g (Λ.src e))⁻¹ * u e * g (Λ.dst e) := by
    funext e
    rw [GroupElement.gaugeAct, Pi.inv_apply, Pi.inv_apply, inv_inv]
  rw [h, wave_eq, wave_eq, value_gauge, coe_gauge_matterSystem]
  congr 1
  exact LinearMap.congr_fun (PiTensorProduct.map_id (R := ℂ) (s := fun _ : V ↦ ℂ)) _

/-- It suffices to check covariance and nonvanishing of the multipliers. -/
theorem hasPairPolynomial_of_wave [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
    (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    {F : n → n → (E → G) → ℂ}
    (hF : ∀ i j, ∃ A, (system Λ (noMatter V D)).WilsonDegree d A ∧
      ∀ φ u, wave (A φ) u = F i j u * wave φ u)
    (hne : ∃ i j u, F i j u ≠ 0)
    (hc : ∀ (g : V → G) i j u, F i j (GroupElement.gaugeAct (Λ := Λ) g⁻¹ u) =
      ∑ a, ∑ b, (D (g x)⁻¹ i a * D (g y) b j) * F a b u) :
    HasPairPolynomial D Λ x y d := by
  choose A hA hA' using hF
  obtain ⟨i, j, u, hu⟩ := hne
  refine ⟨A, hA, ⟨i, j, apply_pureVacuum_ne_zero_of_mul (hA' i j) hu⟩, ?_⟩
  intro φ hφ g k l
  refine eq_of_evalConfig_eq hU hD fun v ↦ ?_
  have h := (wave_gauge (Λ := Λ) g φ v).symm
  rw [GaugeSystem.mem_physical_iff] at hφ
  rw [hφ g] at h
  change wave _ v = wave _ v
  rw [wave_gauge, hA', h, hc, Finset.sum_mul]
  have hw (a b : n) : evalConfig (fun _ ↦ LinearMap.id) v (A a b φ) =
      F a b v * wave φ v := hA' a b φ v
  unfold wave at *
  simp only [map_sum, map_smul, smul_eq_mul, hw, Finset.sum_mul, mul_assoc]

end LGT.YangMills
