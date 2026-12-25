/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Schwinger.GaussLaw

/-!
# The Gauss-law states as the states fixed by the gauge transformations

On the open chain the flux to the right of the last site is not a degree of freedom, so the
elimination of the gauge field imposes the Gauss law at every site but the last. This file
proves that, for the untruncated `U(1)` theory, the range of `W` is exactly the subspace of the
states fixed by every gauge transformation that is trivial at the last site, provided the
character `c` has an element of infinite order (as for `U(1)`, `c` the inclusion of the
circle). A gauge transformation multiplies the product basis state `|occ, l⟩` by
`Π_v c(k_v)^{n_v}`, where `n_v = q_v - l_{out} + l_{in}` is the violation of the Gauss law at `v`.

Source: Bañuls, Cichy, Cirac and Jansen, arXiv:1305.3765v2, lines 257–296 (the Gauss law and
the elimination of the gauge field); Zohar and Burrello, arXiv:1409.3085v2, lines 367–370
(gauge-invariant states are those fixed by the gauge transformations).

## Main definitions

* `LGT.Schwinger.gaussViolation` — `n_v = q_v - l_{out} + l_{in}`.

## Main results

* `LGT.Schwinger.gauge_tensorBasis` — the action of a gauge transformation on product basis
  states.
* `LGT.Schwinger.mem_range_embed_iff_gauge` — the range of `W` is the subspace fixed by the
  gauge transformations trivial at the last site.
-/

open scoped TensorProduct

noncomputable section

namespace LGT

namespace Schwinger

open AbelianFlux HardCoreBoson ManyBody

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] (c : G →* 𝕜ˣ) {L : ℕ}
  (bg : Fin (L + 1) → ℤ)

/-- The violation `n_v = q_v - l_{out} + l_{in}` of the Gauss law at the site `v`. -/
def gaussViolation (occ : Fin (L + 1) → Bool) (l : Fin L → ℤ) (v : Fin (L + 1)) : ℤ :=
  charge bg occ v - ∑ e with Fin.castSucc e = v, l e + ∑ e with Fin.succ e = v, l e

theorem zpow_sum_eq_prod {M : Type*} [CommGroup M] {ι : Type*} (s : Finset ι) (x : M)
    (a : ι → ℤ) : x ^ (∑ i ∈ s, a i) = ∏ i ∈ s, x ^ a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add, ih]

theorem prod_zpow_comp {M : Type*} [CommGroup M] (φ : Fin L → Fin (L + 1))
    (x : Fin (L + 1) → M) (a : Fin L → ℤ) :
    ∏ e, x (φ e) ^ a e = ∏ v, x v ^ (∑ e with φ e = v, a e) := by
  rw [← Finset.prod_fiberwise Finset.univ φ (fun e ↦ x (φ e) ^ a e)]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [zpow_sum_eq_prod, Finset.prod_congr rfl]
  intro e he
  rw [(Finset.mem_filter.mp he).2]

/-- **A gauge transformation multiplies a product basis state by `Π_v c(k_v)^{n_v}`.** -/
theorem gauge_tensorBasis (k : Fin (L + 1) → G) (occ : Fin (L + 1) → Bool) (l : Fin L → ℤ) :
    ((system (integerPairing c) 1 (integerPairing_one c) bg).gauge k :
        Module.End 𝕜 (StateSpace 𝕜 ℤ L)) (tensorBasis 𝕜 occ l) =
      ((∏ v, c (k v) ^ gaussViolation bg occ l v : 𝕜ˣ) : 𝕜) • tensorBasis 𝕜 occ l := by
  unfold tensorBasis basisVec
  erw [GaugeSystem.tensor_gauge_tprod]
  have hm : ∀ v, ((HardCoreBoson.matter c (bg v)).charge (k v) : Module.End 𝕜 (Bool →₀ 𝕜))
      (Finsupp.single (occ v) 1) =
      ((c (k v) ^ charge bg occ v : 𝕜ˣ) : 𝕜) • Finsupp.single (occ v) 1 := by
    intro v
    simp [HardCoreBoson.matter, chargeChar, charge, diagEnd_single, Finsupp.smul_single]
  have hl : ∀ e : Fin L,
      ((gaugeLink (integerPairing c) 1 (integerPairing_one c)).leftRight
          (k (Fin.castSucc e), k (Fin.succ e)) : Module.End 𝕜 (ℤ →₀ 𝕜))
        (Finsupp.single (l e) 1) =
      ((c (k (Fin.castSucc e)) ^ (-l e) * c (k (Fin.succ e)) ^ l e : 𝕜ˣ) : 𝕜) •
        Finsupp.single (l e) 1 := by
    intro e
    rw [GaugeLink.leftRight_apply, Units.val_mul, mul_apply_eq_comp]
    change diagEnd (fluxChar (integerPairing c) (k (Fin.castSucc e))⁻¹)
      (diagEnd (fluxChar (integerPairing c) (k (Fin.succ e))) (Finsupp.single (l e) 1)) = _
    simp [diagEnd_single, fluxChar, integerPairing, Finsupp.smul_single, mul_comm]
  have hl' : ∀ e : Fin L,
      ((gaugeLink (integerPairing c) 1 (integerPairing_one c)).leftRight
          (k ((chain L).src e), k ((chain L).dst e)) : Module.End 𝕜 (ℤ →₀ 𝕜))
        (Finsupp.single (l e) 1) =
      ((c (k (Fin.castSucc e)) ^ (-l e) * c (k (Fin.succ e)) ^ l e : 𝕜ˣ) : 𝕜) •
        Finsupp.single (l e) 1 := hl
  simp only [hm, hl', MultilinearMap.map_smul_univ, RingHom.id_apply,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
  congr 1
  rw [← Units.coe_prod, ← Units.coe_prod, ← Units.val_mul]
  congr 1
  simp only [gaussViolation, zpow_add, zpow_sub, Finset.prod_mul_distrib]
  rw [prod_zpow_comp Fin.castSucc (fun v ↦ c (k v)) (fun e ↦ -l e),
    prod_zpow_comp Fin.succ (fun v ↦ c (k v)) l]
  simp only [Finset.sum_neg_distrib, zpow_neg, Finset.prod_inv_distrib]
  congr 1
  rw [mul_comm, ← mul_assoc]

theorem sum_castSucc_eq (l : Fin L → ℤ) (e : Fin L) :
    ∑ e' with Fin.castSucc e' = Fin.castSucc e, l e' = l e := by
  rw [Finset.sum_eq_single_of_mem e (by simp) fun e' he' hne ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he'
    exact absurd (Fin.castSucc_injective _ he') hne]

theorem sum_succ_eq_of_val_eq_zero (l : Fin L → ℤ) (e : Fin L) (h : (e : ℕ) = 0) :
    ∑ e' with Fin.succ e' = Fin.castSucc e, l e' = 0 := by
  refine Finset.sum_eq_zero fun e' he' ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, Fin.val_succ,
    Fin.val_castSucc] at he'
  omega

theorem sum_succ_eq_of_val_eq_succ (l : Fin L → ℤ) (e e' : Fin L) (h : (e : ℕ) = (e' : ℕ) + 1) :
    ∑ e'' with Fin.succ e'' = Fin.castSucc e, l e'' = l e' := by
  rw [Finset.sum_eq_single_of_mem e' (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, Fin.val_succ,
        Fin.val_castSucc]
      omega) fun e'' he'' hne ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, Fin.val_succ,
      Fin.val_castSucc] at he''
    exact absurd (Fin.ext (by omega)) hne]

/-- The violation of the Gauss law at the first site. -/
theorem gaussViolation_of_val_eq_zero (occ : Fin (L + 1) → Bool) (l : Fin L → ℤ) (e : Fin L)
    (h : (e : ℕ) = 0) :
    gaussViolation bg occ l (Fin.castSucc e) = -(l e - charge bg occ (Fin.castSucc e)) := by
  rw [gaussViolation, sum_castSucc_eq, sum_succ_eq_of_val_eq_zero l e h]
  ring

/-- The violation of the Gauss law at an interior site. -/
theorem gaussViolation_of_val_eq_succ (occ : Fin (L + 1) → Bool) (l : Fin L → ℤ) (e e' : Fin L)
    (h : (e : ℕ) = (e' : ℕ) + 1) :
    gaussViolation bg occ l (Fin.castSucc e) =
      -(l e - l e' - charge bg occ (Fin.castSucc e)) := by
  rw [gaussViolation, sum_castSucc_eq, sum_succ_eq_of_val_eq_succ l e e' h]
  ring

/-- The flux of the Gauss law satisfies it at every site but the last. -/
theorem gaussViolation_flux (occ : Fin (L + 1) → Bool) (e : Fin L) :
    gaussViolation bg occ (flux bg occ) (Fin.castSucc e) = 0 := by
  rcases Nat.eq_zero_or_pos (e : ℕ) with h | h
  · rw [gaussViolation_of_val_eq_zero bg occ _ e h, flux_of_val_eq_zero bg occ e h, sub_self,
      neg_zero]
  · have h' : (e : ℕ) = ((⟨(e : ℕ) - 1, by omega⟩ : Fin L) : ℕ) + 1 := by simp; omega
    rw [gaussViolation_of_val_eq_succ bg occ _ e _ h', flux_of_val_eq_succ bg occ e _ h']
    ring

theorem prod_mulSingle_zpow (w : Fin (L + 1)) (g : G) (n : Fin (L + 1) → ℤ) :
    ∏ v, c ((Pi.mulSingle w g : Fin (L + 1) → G) v) ^ n v = c g ^ n w := by
  rw [Finset.prod_eq_single w (fun v _ hv ↦ by simp [Pi.mulSingle_eq_of_ne hv]) (by simp),
    Pi.mulSingle_eq_same]

/-- A state fixed by the gauge transformation by `g` at the site `castSucc e` has, on the product
basis states in its support, no violation of the Gauss law at that site, when `c(g)` has
infinite order. -/
theorem gaussViolation_eq_zero_of_gauge [IsDomain 𝕜] (g : G) (hg : ∀ n : ℤ, c g ^ n = 1 → n = 0)
    (ψ : StateSpace 𝕜 ℤ L) (e : Fin L)
    (hψ : ((system (integerPairing c) 1 (integerPairing_one c) bg).gauge
      (Pi.mulSingle (Fin.castSucc e) g) : Module.End 𝕜 (StateSpace 𝕜 ℤ L)) ψ = ψ)
    (p : (Fin (L + 1) → Bool) × (Fin L → ℤ))
    (hp : (tensorBasisBasis 𝕜 (fun _ : Fin (L + 1) ↦ Bool) (fun _ : Fin L ↦ ℤ)).repr ψ p ≠ 0) :
    gaussViolation bg p.1 p.2 (Fin.castSucc e) = 0 := by
  set b := tensorBasisBasis 𝕜 (fun _ : Fin (L + 1) ↦ Bool) (fun _ : Fin L ↦ ℤ)
  have h := b.repr_apply_eq_mul_of_apply_eq_smul
    ((system (integerPairing c) 1 (integerPairing_one c) bg).gauge
      (Pi.mulSingle (Fin.castSucc e) g) : Module.End 𝕜 (StateSpace 𝕜 ℤ L))
    (fun q ↦ ((∏ v, c ((Pi.mulSingle (Fin.castSucc e) g : Fin (L + 1) → G) v) ^
      gaussViolation bg q.1 q.2 v : 𝕜ˣ) : 𝕜))
    (fun q ↦ by rw [tensorBasisBasis_apply]; exact gauge_tensorBasis c bg _ q.1 q.2) ψ p
  rw [hψ, prod_mulSingle_zpow] at h
  have h1 : ((c g ^ gaussViolation bg p.1 p.2 (Fin.castSucc e) : 𝕜ˣ) : 𝕜) = 1 := by
    have := mul_right_cancel₀ hp (h.symm.trans (one_mul _).symm)
    exact this
  exact hg _ (Units.val_eq_one.mp h1)

/-- **The Gauss-law states are the states fixed by the gauge transformations that are trivial at
the last site.** Over a field of characteristic zero, for a character `c` with an element of
infinite order, a state of the lattice Schwinger model with integer flux is fixed by every gauge
transformation trivial at the last site exactly when it is in the range of `W`. -/
theorem mem_range_embed_iff_gauge [IsDomain 𝕜] [CharZero 𝕜] (g : G)
    (hg : ∀ n : ℤ, c g ^ n = 1 → n = 0) (ψ : StateSpace 𝕜 ℤ L) :
    ψ ∈ LinearMap.range (embed 𝕜 (1 : ℤ) bg) ↔
      ∀ k : Fin (L + 1) → G, k (Fin.last L) = 1 →
        ((system (integerPairing c) 1 (integerPairing_one c) bg).gauge k :
          Module.End 𝕜 (StateSpace 𝕜 ℤ L)) ψ = ψ := by
  set b := tensorBasisBasis 𝕜 (fun _ : Fin (L + 1) ↦ Bool) (fun _ : Fin L ↦ ℤ)
  constructor
  · rintro ⟨φ, rfl⟩ k hk
    rw [← LinearMap.comp_apply]
    congr 1
    refine Finsupp.lhom_ext fun occ a ↦ ?_
    simp only [LinearMap.comp_apply, embed_single, map_smul]
    have hfl : fluxIn (1 : ℤ) bg occ = flux bg occ := funext (fluxIn_one bg occ)
    rw [hfl, gauge_tensorBasis]
    congr 1
    rw [Finset.prod_eq_one, Units.val_one, one_smul]
    intro v _
    rcases Fin.eq_castSucc_or_eq_last v with ⟨e, rfl⟩ | rfl
    · rw [gaussViolation_flux, zpow_zero]
    · rw [hk, map_one, one_zpow]
  · intro H
    have hinv : ∀ e : Fin L, ((system (integerPairing c) 1 (integerPairing_one c) bg).gauge
        (Pi.mulSingle (Fin.castSucc e) g) : Module.End 𝕜 (StateSpace 𝕜 ℤ L)) ψ = ψ :=
      fun e ↦ H _ (by rw [Pi.mulSingle_eq_of_ne (Fin.castSucc_lt_last e).ne'])
    refine mem_range_embed_of_gaussLaw c bg ψ (fun e he ↦ ?_) (fun e e' he ↦ ?_)
    · refine b.repr.injective (Finsupp.ext fun p ↦ ?_)
      rw [b.repr_apply_eq_mul_of_apply_eq_smul _ _
        (fun q ↦ by rw [tensorBasisBasis_apply]; exact gaussFirstOp_tensorBasis c bg e q.1 q.2)
        ψ p, map_zero, Finsupp.zero_apply]
      by_cases hp : b.repr ψ p = 0
      · rw [hp, mul_zero]
      · have := gaussViolation_eq_zero_of_gauge c bg g hg ψ e (hinv e) p hp
        rw [gaussViolation_of_val_eq_zero bg _ _ e he, neg_eq_zero] at this
        rw [this, Int.cast_zero, zero_mul]
    · refine b.repr.injective (Finsupp.ext fun p ↦ ?_)
      rw [b.repr_apply_eq_mul_of_apply_eq_smul _ _
        (fun q ↦ by rw [tensorBasisBasis_apply]; exact gaussOp_tensorBasis c bg e e' q.1 q.2)
        ψ p, map_zero, Finsupp.zero_apply]
      by_cases hp : b.repr ψ p = 0
      · rw [hp, mul_zero]
      · have := gaussViolation_eq_zero_of_gauge c bg g hg ψ e (hinv e) p hp
        rw [gaussViolation_of_val_eq_succ bg _ _ e e' he, neg_eq_zero] at this
        rw [this, Int.cast_zero, zero_mul]

end Schwinger

end LGT

end
