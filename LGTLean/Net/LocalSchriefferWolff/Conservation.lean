/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalSchriefferWolff.Theorem
import LGTLean.Net.PeriodicAverage

/-!
# Quantities conserved for exponentially long times

Let `G = λ N + H` be as in `LGTLean.Net.LocalSchriefferWolff.Theorem`, with the transformation
`Y G Y* = λ N + D̂ + V̂` for `λ ≥ n λ₀`, and `τ_t(X) = e^{itG} X e^{-itG}`. Everything that commutes
with `λ N + D̂` is conserved in the rotated frame up to `V̂`. This gives, with constants
independent of the finite set `Λ` in which the operators live. The set of sites may be infinite:

* the dressed charge `Y* N Y` and the effective Hamiltonian `Y* D̂ Y` change per site by at most
  `2 |t| 2^{-n}` times a product of two norms;
* the charge `N` itself, and every other extensive charge `F` that commutes with `N` and `D̂`,
  changes per site by at most `2 (λ₀ / λ) ‖F‖_{κ₀} + 2 |t| 2^{-n} ‖F‖_0 ‖V‖_{κ₀}`;
* an extensive charge `F` that commutes with `N` and with the operators kept by `𝒟` on the regions
  with at most `R` sites changes per site by at most
  `2 (λ₀ / λ) ‖F‖_{κ₀} + 2 |t| ‖F‖_0 (2^{-n} ‖V‖_{κ₀} + e^{-κ' (R + 1)} (‖D‖_{κ₀} + ‖V‖_{κ₀}))`;
* **a local charge** `K` in a region `S₀` that commutes with `N` and with the operators kept by `𝒟`
  on the regions with at most `R` sites changes by at most
  ```
  2 (λ₀ / λ) e^{(κ₀ - κ') |S₀|} ‖K‖
    + 2 |t| |S₀| ‖K‖ (2^{-n} ‖V‖_{κ₀} + e^{-κ' (R + 1)} (‖D‖_{κ₀} + ‖V‖_{κ₀})),
  ```
  in the operator norm and not only on average over the sites.

The last statement needs no bound on the speed of propagation: `K` commutes with all terms of the
effective Hamiltonian on at most `R` sites, and there is nothing to propagate.

**Comparison with the source** (arXiv:1509.05386, `thm: conservation d`, lines 823–830). The first
item is that theorem, with `2 · 2^{-n}` and explicit products in place of `C (2 / 3)^{n_*}`. As
the source notes (line 831), `N` differs from the conserved quantity `G / λ` by `H / λ`, so that
`‖τ_t(N) - N‖ ≤ 2 ‖H‖ / λ` holds at all times (`norm_flow_sub_le_of_norm`), which for `F = N`
is stronger than the second item.
The theorem on local observables of the source (lines 838–842) is not used; see
`docs/paper-gaps/adhh15_local_observables.tex`.

This file mentions no gauge theory and belongs in QICLean.

## Main results

* `ManyBody.norm_flow_dressed_sub_le`, `ManyBody.norm_flow_sub_le_of_conj` — the general bounds.
* `ManyBody.CommutatorSolution.norm_flow_dressed_charge_sub_le`,
  `ManyBody.CommutatorSolution.norm_flow_dressed_effective_sub_le`,
  `ManyBody.LocalBlockSplitting.norm_flow_charge_sub_le`,
  `ManyBody.LocalBlockSplitting.norm_flow_separated_charge_sub_le` — per site.
* `ManyBody.CommutatorSolution.norm_dressed_charge_sub_le`,
  `ManyBody.CommutatorSolution.norm_flow_dressed_charge_sub_le_of_effective` — the dressed charge,
  with bounds that do not contain the norms of the terms of `N`.
* `ManyBody.LocalSplitting.norm_conj_rotation_sub_le` — `Y K Y* - K` for one local `K`.
* `ManyBody.LocalBlockSplitting.norm_flow_local_charge_sub_le` — the local charge.
-/

open Finset LGT.PeriodicAverage

namespace ManyBody

open Potential

section General

variable {A : Type*} [CStarAlgebra A]

/-- **Conservation in a rotated frame**: if `Y G Y* = B + W` and `X` commutes with `B`, then
`‖τ_t(Y* X Y) - Y* X Y‖ ≤ |t| ‖[W, X]‖`. -/
theorem norm_flow_dressed_sub_le {G B W X Y : A} (hG : IsSelfAdjoint G) (hY : Y ∈ unitary A)
    (h : Y * G * star Y = B + W) (hX : Commute B X) (t : ℝ) :
    ‖flow G t (star Y * X * Y) - star Y * X * Y‖ ≤ |t| * ‖⁅W, X⁆‖ := by
  have h1 : Y * star Y = 1 := (Unitary.mem_iff.mp hY).2
  have hG' : IsSelfAdjoint (B + W) := by
    rw [← h]
    exact hG.conjugate Y
  have h2 : Y * (star Y * X * Y) * star Y = X := by
    calc _ = Y * star Y * X * (Y * star Y) := by noncomm_ring
      _ = X := by rw [h1, one_mul, mul_one]
  have h3 : ⁅B + W, X⁆ = ⁅W, X⁆ := by
    rw [Ring.lie_def, Ring.lie_def, add_mul, mul_add, hX.eq]
    abel
  have h4 : Y * (flow G t (star Y * X * Y) - star Y * X * Y) * star Y =
      flow (B + W) t X - X := by
    rw [mul_sub, sub_mul, conj_flow _ _ hY, h, h2]
  rw [← h3, ← CStarRing.norm_mem_unitary_mul _ hY,
    ← CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hY), h4]
  exact norm_flow_sub_le _ _ hG'

/-- **Conservation in the original frame**: if `Y G Y* = B + W` and `X` commutes with `B`, then
`‖τ_t(X) - X‖ ≤ 2 ‖Y X Y* - X‖ + |t| ‖[W, X]‖`. -/
theorem norm_flow_sub_le_of_conj {G B W X Y : A} (hG : IsSelfAdjoint G) (hY : Y ∈ unitary A)
    (h : Y * G * star Y = B + W) (hX : Commute B X) (t : ℝ) :
    ‖flow G t X - X‖ ≤ 2 * ‖Y * X * star Y - X‖ + |t| * ‖⁅W, X⁆‖ := by
  have h1 : Y * star Y = 1 := (Unitary.mem_iff.mp hY).2
  have h2 : ‖X - star Y * X * Y‖ = ‖Y * X * star Y - X‖ := by
    have h3 : Y * (X - star Y * X * Y) * star Y = Y * X * star Y - X := by
      calc _ = Y * X * star Y - Y * star Y * X * (Y * star Y) := by noncomm_ring
        _ = _ := by rw [h1, one_mul, mul_one]
    rw [← h3, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hY),
      CStarRing.norm_mem_unitary_mul _ hY]
  have h4 : flow G t X - X = flow G t (X - star Y * X * Y) +
      (flow G t (star Y * X * Y) - star Y * X * Y) - (X - star Y * X * Y) := by
    have h5 : flow G t X = flow G t (X - star Y * X * Y) + flow G t (star Y * X * Y) := by
      rw [← flow_add, sub_add_cancel]
    rw [h5]
    abel
  rw [h4]
  refine (norm_sub_le _ _).trans ?_
  have h6 := norm_add_le (flow G t (X - star Y * X * Y))
    (flow G t (star Y * X * Y) - star Y * X * Y)
  have h7 := norm_flow_le (X - star Y * X * Y) t hG
  have h8 := norm_flow_dressed_sub_le hG hY h hX t
  linarith

/-- **Conservation of the leading term by the energy**: for `G = λ N + H` and every `t`,
`‖τ_t(N) - N‖ ≤ 2 ‖H‖ / λ`. Source: arXiv:1509.05386, `eq: n dominates h`, line 832. -/
theorem norm_flow_sub_le_of_norm {N H : A} {lam : ℝ} (hl : 0 < lam)
    (hG : IsSelfAdjoint (lam • N + H)) (t : ℝ) :
    ‖flow (lam • N + H) t N - N‖ ≤ 2 * ‖H‖ / lam := by
  set G := lam • N + H with hGdef
  have h1 : lam • (flow G t N - N) = H - flow G t H := by
    have h2 : flow G t G = G := flow_of_commute G G t (Commute.refl G)
    have h3 : flow G t G = lam • flow G t N + flow G t H := by
      conv_lhs => rw [hGdef]
      rw [← hGdef, flow_add, ← Complex.coe_smul, flow_smul, Complex.coe_smul]
    rw [h2, hGdef] at h3
    rw [smul_sub, sub_eq_sub_iff_add_eq_add, ← h3, add_comm]
  have h4 : lam * ‖flow G t N - N‖ ≤ 2 * ‖H‖ := by
    calc _ = ‖H - flow G t H‖ := by rw [← h1, norm_smul, Real.norm_of_nonneg hl.le]
      _ ≤ ‖H‖ + ‖flow G t H‖ := norm_sub_le _ _
      _ ≤ 2 * ‖H‖ := by linarith [norm_flow_le H t hG]
  rw [le_div_iff₀ hl]
  linarith

end General

variable {V : Type*} [DecidableEq V] {A : Type*}

/-! ### Potentials concentrated near one region -/

namespace Potential

section NormedRing

variable [NormedRing A] {κ C : ℝ} {Φ : Finset V → A} {Λ S₀ : Finset V}

/-- If all terms of `Φ` live on regions containing `S₀ ≠ ∅`, then
`Σ_{Z ⊆ Λ} ‖Φ_Z‖ ≤ e^{-κ |S₀|} ‖Φ‖_κ`, for every finite `Λ`. -/
theorem NormLE.sum_norm_le_of_supportedOn (h : NormLE κ Φ C) (hκ : 0 ≤ κ) (hS : S₀.Nonempty)
    (hΦ : SupportedOn (fun Z ↦ S₀ ⊆ Z) Φ) (Λ : Finset V) :
    ∑ Z ∈ Λ.powerset, ‖Φ Z‖ ≤ Real.exp (-(κ * #S₀)) * C := by
  obtain ⟨x, hx⟩ := hS
  have h1 : ∑ Z ∈ Λ.powerset, ‖Φ Z‖ = ∑ Z ∈ Λ.powerset with x ∈ Z, ‖Φ Z‖ := by
    refine (sum_subset (filter_subset _ _) fun Z hZ hx' ↦ ?_).symm
    rw [hΦ Z fun h' ↦ hx' (mem_filter.mpr ⟨hZ, h' hx⟩), norm_zero]
  rw [h1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h x Λ) (Real.exp_pos _).le)
  rw [mul_sum]
  refine sum_le_sum fun Z _ ↦ ?_
  by_cases h : S₀ ⊆ Z
  · rw [Pi.one_apply, one_mul, ← mul_assoc, ← Real.exp_add]
    refine le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp ?_)
    have h2 : (#S₀ : ℝ) ≤ #Z := by exact_mod_cast card_le_card h
    nlinarith
  · simp [hΦ Z h]

/-- `‖Φ_Λ‖ ≤ |Λ| ‖Φ‖_0` if `Φ` has no term on the empty region. -/
theorem NormLE.norm_totalOn_le (h : NormLE 0 Φ C) (h0 : Φ ∅ = 0) (Λ : Finset V) :
    ‖totalOn Λ Φ‖ ≤ #Λ * C := by
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum fun Z _ ↦ ?_) (h.sum_card_mul_norm_le Λ))
  rcases Z.eq_empty_or_nonempty with rfl | hZ
  · simp [h0]
  · refine le_mul_of_one_le_left (norm_nonneg _) ?_
    exact_mod_cast hZ.card_pos

omit [DecidableEq V] in
/-- `‖Σ_Z Φ_Z‖ ≤ |Λ| ‖Φ‖_0` on a finite set of sites, if `Φ` has no term on the empty region. -/
theorem norm_total_le [Fintype V] (h : Φ ∅ = 0) :
    ‖total Φ‖ ≤ Fintype.card V * localNorm 0 Φ := by
  classical
  simpa only [totalOn_univ, card_univ] using
    (HasFiniteNorm.of_finite 0 Φ 1).normLE.norm_totalOn_le h univ

/-- **The commutator of a potential with an operator in one region**: if `K ∈ 𝔄(S₀)` commutes
with all terms of `Φ` on at most `R` sites that meet `S₀`, then
`‖[Φ_Λ, K]‖ ≤ 2 |S₀| ‖K‖ e^{-κ (R + 1)} ‖Φ‖_κ`, for every finite `Λ`. -/
theorem NormLE.norm_lie_totalOn_local_le [Algebra ℂ A] {𝔄 : LocalNet ℂ V A} (hC : NormLE κ Φ C)
    (hκ : 0 ≤ κ) (hΦ : IsLocal 𝔄 Φ) {K : A} (hK : K ∈ 𝔄.region S₀) {m : ℕ}
    (h : ∀ Z ⊆ Λ, ¬Disjoint Z S₀ → #Z < m → Commute (Φ Z) K) :
    ‖⁅totalOn Λ Φ, K⁆‖ ≤ 2 * #S₀ * ‖K‖ * (Real.exp (-(κ * m)) * C) := by
  have h1 : ⁅totalOn Λ Φ, K⁆ = ∑ Z ∈ Λ.powerset with ¬Disjoint Z S₀, ⁅Φ Z, K⁆ := by
    rw [totalOn, Ring.lie_def, sum_mul, mul_sum, ← sum_sub_distrib, sum_filter]
    refine sum_congr rfl fun Z _ ↦ ?_
    by_cases hZ : Disjoint Z S₀
    · simp [hZ, (𝔄.commute_of_disjoint hZ (hΦ Z) hK).eq]
    · simp [hZ, Ring.lie_def]
  have h2 : ∀ Z ⊆ Λ, ¬Disjoint Z S₀ → ‖⁅Φ Z, K⁆‖ ≤
      2 * ‖K‖ * (Real.exp (-(κ * m)) * (Real.exp (κ * #Z) * ‖Φ Z‖)) := fun Z hZΛ hZ ↦ by
    rcases lt_or_ge (#Z) m with hm | hm
    · rw [Ring.lie_def, (h Z hZΛ hZ hm).eq, sub_self, norm_zero]
      positivity
    · have h3 : ‖⁅Φ Z, K⁆‖ ≤ 2 * ‖K‖ * ‖Φ Z‖ := by
        rw [Ring.lie_def]
        linarith [norm_sub_le (Φ Z * K) (K * Φ Z), norm_mul_le (Φ Z) K, norm_mul_le K (Φ Z),
          mul_comm ‖K‖ ‖Φ Z‖]
      refine h3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← mul_assoc, ← Real.exp_add]
      refine le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp ?_)
      have h4 : (m : ℝ) ≤ #Z := by exact_mod_cast hm
      nlinarith
  rw [h1]
  calc _ ≤ ∑ Z ∈ Λ.powerset with ¬Disjoint Z S₀,
        2 * ‖K‖ * (Real.exp (-(κ * m)) * (Real.exp (κ * #Z) * ‖Φ Z‖)) :=
        norm_sum_le_of_le _ fun Z hZ ↦ h2 Z (mem_powerset.mp (mem_filter.mp hZ).1)
          (mem_filter.mp hZ).2
    _ = 2 * ‖K‖ * (Real.exp (-(κ * m)) *
          ∑ Z ∈ Λ.powerset with ¬Disjoint Z S₀, Real.exp (κ * #Z) * ‖Φ Z‖) := by
        simp only [mul_sum]
    _ ≤ 2 * ‖K‖ * (Real.exp (-(κ * m)) * (#S₀ * C)) := by
        gcongr
        refine (sum_not_disjoint_le_sum (fun Z ↦ by positivity) S₀).trans ?_
        rw [← nsmul_eq_mul]
        refine sum_le_card_nsmul _ _ _ fun y _ ↦ ?_
        simpa using hC y Λ
    _ = _ := by ring

end NormedRing

end Potential

/-! ### The conserved quantities of the local Schrieffer–Wolff transformation -/

namespace LocalSplitting

variable [CStarAlgebra A] {𝔄 : LocalNet ℂ V A} {c M : ℝ} {C : LocalSplitting 𝔄 c M}
  (hC : C.IsStar) (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A))
  {H : Finset V → A} (hH : IsLocal 𝔄 H) (hHs : star H = H) {κ₀ κ' lam : ℝ} {n : ℕ}
  (hl : 0 < lam) (hκ' : 0 ≤ κ') (h : κ' < κ₀) (hn : 0 < n)
  (hlam : n * C.scale H κ₀ κ' ≤ lam) (hHf : HasFiniteNorm κ₀ H) {Λ : Finset V}

include hC hcl hH hHs hl hκ' h hn hlam hHf

/-- **The transformation of a sum of local terms**: `‖Y F_Λ Y* - F_Λ‖ ≤ |Λ| (λ₀ / λ) ‖F‖_{κ₀}`
in the operator norm. -/
theorem norm_conj_rotation_totalOn_sub_le {F : Finset V → A} (hF : IsLocal 𝔄 F)
    (hFf : HasFiniteNorm κ₀ F) :
    ‖C.rotationOn lam H Λ n * totalOn Λ F * star (C.rotationOn lam H Λ n) - totalOn Λ F‖ ≤
      #Λ * (C.scale H κ₀ κ' / lam * localNorm κ₀ F) := by
  rw [hC.star_rotationOn hHs, ← C.totalOn_conjRotation hcl hH hF, ← totalOn_sub]
  refine ((((C.normLE_conjRotation_sub_scale hl hκ' h hn hlam .one hHf hFf.normLE).mono_rate .one
    hκ').norm_totalOn_le ?_ Λ))
  rw [Pi.sub_apply, C.conjRotation_empty, sub_self]

/-- **The transformation of one local operator**: `‖Y K Y* - K‖ ≤ (λ₀ / λ) e^{(κ₀ - κ') |S₀|} ‖K‖`
for `K ∈ 𝔄(S₀)` and `S₀ ⊆ Λ`, in the operator norm. -/
theorem norm_conj_rotation_sub_le {S₀ : Finset V} (hS : S₀.Nonempty) (hSΛ : S₀ ⊆ Λ)
    {K : A} (hK : K ∈ 𝔄.region S₀) :
    ‖C.rotationOn lam H Λ n * K * star (C.rotationOn lam H Λ n) - K‖ ≤
      C.scale H κ₀ κ' / lam * (Real.exp ((κ₀ - κ') * #S₀) * ‖K‖) := by
  set F : Finset V → A := Pi.single S₀ K with hF
  have hFl : IsLocal 𝔄 F := fun Z ↦ by
    by_cases hZ : Z = S₀
    · subst hZ
      rwa [hF, Pi.single_eq_same]
    · rw [hF, Pi.single_eq_of_ne hZ]
      exact zero_mem _
  have hFt : totalOn Λ F = K := by
    rw [totalOn, sum_eq_single S₀ (fun Z _ hZ ↦ by rw [hF, Pi.single_eq_of_ne hZ])
      (fun h ↦ absurd (mem_powerset.mpr hSΛ) h), hF, Pi.single_eq_same]
  have hFs : SupportedOn (fun Z ↦ S₀ ⊆ Z) F := fun Z hZ ↦ by
    rw [hF, Pi.single_eq_of_ne]
    rintro rfl
    exact hZ (Subset.refl _)
  have h1 : SupportedOn (fun Z ↦ S₀ ⊆ Z) (C.conjRotation lam H F n - F) := fun Z hZ ↦ by
    rw [Pi.sub_apply, hFs Z hZ, sub_zero]
    exact C.supportedOn_conjRotation hFs
      (fun Z₁ Z₂ hZ' _ ↦ hZ'.trans subset_union_right) n Z hZ
  have hs : NormLE κ₀ F (Real.exp (κ₀ * #S₀) * ‖K‖) := by
    simpa using normLE_single κ₀ S₀ K .one
  have h2 := (C.normLE_conjRotation_sub_scale hl hκ' h hn hlam .one hHf
    hs).sum_norm_le_of_supportedOn hκ' hS h1 Λ
  have h3 := (norm_sum_le _ _).trans h2
  rw [← totalOn, totalOn_sub, C.totalOn_conjRotation hcl hH hFl, hFt, ← hC.star_rotationOn hHs]
    at h3
  calc _ ≤ _ := h3
    _ = C.scale H κ₀ κ' / lam * (Real.exp (-(κ' * #S₀)) * Real.exp (κ₀ * #S₀) * ‖K‖) := by ring
    _ = _ := by
        rw [← Real.exp_add]
        congr 4
        ring

omit hC hcl hH hHs in
/-- `‖D̂_Λ‖ ≤ |Λ| (‖D‖_{κ₀} + ‖V‖_{κ₀})` and `‖V̂_Λ‖ ≤ |Λ| 2^{-n} ‖V‖_{κ₀}`, if `H` has no term on
the empty region. -/
theorem norm_totalOn_pairPot_le (hH0 : H ∅ = 0) :
    ‖totalOn Λ (C.diagPot lam H n)‖ ≤ #Λ * (localNorm κ₀ (fun Z ↦ C.diag Z (H Z)) +
        localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z))) ∧
      ‖totalOn Λ (C.offDiagPot lam H n)‖ ≤
        #Λ * ((1 / 2) ^ n * localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z))) := by
  have hf := C.hasFiniteNorm_pairPot hl hκ' h hn hlam .one hHf
  have h1 : C.diagPot lam H n ∅ = 0 := by rw [C.diagPot_empty, hH0, map_zero]
  have h2 : C.offDiagPot lam H n ∅ = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have h3 : C.newTerms lam (C.diagPot lam H m) (C.offDiagPot lam H m) ∅ = 0 := by
      rw [newTerms, Pi.add_apply, Pi.sub_apply, conjPot_empty, sub_self,
        adSeries_empty abs_gapCoeff_le, gapCoeff_zero, zero_smul, add_zero]
    simp only [Nat.succ_eq_add_one, offDiagPot_succ, h3, map_zero, sub_zero]
  constructor
  · refine ((hf.1.mono_rate hκ').normLE.norm_totalOn_le h1 Λ).trans ?_
    gcongr
    exact (localNorm_mono hκ' _ .one hf.1).trans (C.localNorm_diagPot_le_add hl hκ' h hn hlam)
  · refine ((hf.2.mono_rate hκ').normLE.norm_totalOn_le h2 Λ).trans ?_
    gcongr
    exact (localNorm_mono hκ' _ .one hf.2).trans
      (C.localNorm_offDiagPot_le_half_pow hl hκ' h hn hlam)

end LocalSplitting

namespace LocalBlockSplitting

open LocalSplitting

variable [CStarAlgebra A] {𝔄 : LocalNet ℂ V A} {N : Finset V → A} {c M : ℝ}
  {C : LocalBlockSplitting 𝔄 N c M} {Λ : Finset V}
  (hC : C.IsStar) (hN : IsSelfAdjoint (N Λ)) (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A))
  {H : Finset V → A} (hH : IsLocal 𝔄 H) (hHs : star H = H) {κ₀ κ' lam : ℝ} {n : ℕ}
  (hl : 0 < lam) (hκ' : 0 ≤ κ') (h : κ' < κ₀) (hn : 0 < n)
  (hlam : n * C.scale H κ₀ κ' ≤ lam) (hHf : HasFiniteNorm κ₀ H)

omit [DecidableEq V] in
include hN hHs in
/-- `λ N + H` is self-adjoint. -/
theorem isSelfAdjoint_hamiltonian (lam : ℝ) : IsSelfAdjoint (lam • N Λ + totalOn Λ H) := by
  refine ((IsSelfAdjoint.all lam).smul hN).add ?_
  rw [IsSelfAdjoint, ← totalOn_star, hHs]

include hC hcl hH hHs hl in
/-- `Y (λ N + H) Y* = λ N + D̂ + V̂` in a finite region. -/
theorem conj_eq (n : ℕ) :
    C.rotationOn lam H Λ n * (lam • N Λ + totalOn Λ H) * star (C.rotationOn lam H Λ n) =
      lam • N Λ + totalOn Λ (C.diagPot lam H n) + totalOn Λ (C.offDiagPot lam H n) := by
  rw [hC.star_rotationOn hHs, C.rotationOn_conj hcl hH hl.ne']

include hC hN hcl hH hHs hl hκ' h hn hlam hHf

/-- **A charge commuting with `N` and `D̂` changes per site by `O(λ₀ / λ)`** up to times of the
order `2^n`: for the sum `X` of a local potential `F` that commutes with `N` and with `D̂`,
`‖τ_t(X) - X‖ ≤ |Λ| (2 (λ₀ / λ) ‖F‖_{κ₀} + 2 |t| 2^{-n} ‖F‖_0 ‖V‖_{κ₀})`. -/
theorem norm_flow_charge_sub_le {F : Finset V → A} (hF : IsLocal 𝔄 F)
    (hFf : HasFiniteNorm κ₀ F) (hFN : Commute (N Λ) (totalOn Λ F))
    (hFD : Commute (totalOn Λ (C.diagPot lam H n)) (totalOn Λ F)) (t : ℝ) :
    ‖flow (lam • N Λ + totalOn Λ H) t (totalOn Λ F) - totalOn Λ F‖ ≤
      #Λ * (2 * (C.scale H κ₀ κ' / lam) * localNorm κ₀ F +
        2 * |t| * (1 / 2) ^ n * localNorm 0 F *
          localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z))) := by
  have hY := hC.rotationOn_mem_unitary (lam := lam) hHs Λ n
  refine (norm_flow_sub_le_of_conj (isSelfAdjoint_hamiltonian hN hHs lam) hY
    (conj_eq hC hcl hH hHs hl n) ((hFN.smul_left lam).add_left hFD) t).trans ?_
  have hf := C.hasFiniteNorm_pairPot hl hκ' h hn hlam .one hHf
  have h1 := (hf.2.mono_rate hκ').normLE.norm_lie_totalOn_le
    (hFf.mono_rate (hκ'.trans h.le)).normLE
    (C.isLocal_offDiagPot (lam := lam) hcl hH n) hF Λ
  have h2 := (localNorm_mono hκ' _ .one hf.2).trans
    (C.localNorm_offDiagPot_le_half_pow hl hκ' h hn hlam)
  have h3 := localNorm_nonneg 0 F
  have h4 := norm_conj_rotation_totalOn_sub_le hC hcl hH hHs hl hκ' h hn hlam hHf (Λ := Λ) hF hFf
  calc _ ≤ 2 * (#Λ * (C.scale H κ₀ κ' / lam * localNorm κ₀ F)) +
        |t| * (2 * #Λ * ((1 / 2) ^ n *
          localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) * localNorm 0 F)) := by
        refine add_le_add (by linarith) (mul_le_mul_of_nonneg_left (h1.trans ?_) (abs_nonneg t))
        gcongr
    _ = _ := by ring

/-- **An extensive charge that is separated on small regions** changes per site by `O(λ₀ / λ)` up to
times of the order `min (2^n, e^{κ' R})`. Let `X` be the sum of a local potential `F`, let `X`
commute with `N`, and let every operator that is kept by `𝒟` on a region with at most `R` sites
commute with `X`; it suffices to consider the regions in a class `P` that contains the supports of
`H` and the union of any two of its members that meet. Then `‖τ_t(X) - X‖` is at most
`|Λ| (2 (λ₀ / λ) ‖F‖_{κ₀}
  + 2 |t| ‖F‖_0 (2^{-n} ‖V‖_{κ₀} + e^{-κ' (R + 1)} (‖D‖_{κ₀} + ‖V‖_{κ₀})))`. -/
theorem norm_flow_separated_charge_sub_le {P : Finset V → Prop} (hP : SupportedOn P H)
    (hPu : ∀ Z₁ Z₂, P Z₁ → P Z₂ → ¬Disjoint Z₁ Z₂ → P (Z₁ ∪ Z₂)) {F : Finset V → A}
    (hF : IsLocal 𝔄 F) (hFf : HasFiniteNorm κ₀ F) (hFN : Commute (N Λ) (totalOn Λ F)) {R : ℕ}
    (hsep : ∀ Z ⊆ Λ, P Z → #Z ≤ R →
      ∀ X ∈ 𝔄.region Z, C.diag Z X = X → Commute X (totalOn Λ F)) (t : ℝ) :
    ‖flow (lam • N Λ + totalOn Λ H) t (totalOn Λ F) - totalOn Λ F‖ ≤
      #Λ * (2 * (C.scale H κ₀ κ' / lam) * localNorm κ₀ F +
        2 * |t| * localNorm 0 F * ((1 / 2) ^ n * localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) +
          Real.exp (-(κ' * (R + 1))) * (localNorm κ₀ (fun Z ↦ C.diag Z (H Z)) +
            localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z))))) := by
  have hY := hC.rotationOn_mem_unitary (lam := lam) hHs Λ n
  have hG := conj_eq hC hcl hH hHs hl n (Λ := Λ)
  rw [add_assoc] at hG
  refine (norm_flow_sub_le_of_conj (isSelfAdjoint_hamiltonian hN hHs lam) hY
    hG (hFN.smul_left lam) t).trans ?_
  have hDl := C.isLocal_diagPot (lam := lam) hcl hH n
  have hf := C.hasFiniteNorm_pairPot hl hκ' h hn hlam .one hHf
  have hF0 := (hFf.mono_rate (hκ'.trans h.le)).normLE
  -- the terms of `D̂` on the regions with more than `R` sites
  set Ψ : Finset V → A := fun Z ↦ if #Z ≤ R then 0 else C.diagPot lam H n Z with hΨ
  have hΨl : IsLocal 𝔄 Ψ := fun Z ↦ by
    rw [hΨ]
    dsimp only
    split_ifs
    exacts [zero_mem _, hDl Z]
  have hΨn : NormLE 0 Ψ (Real.exp (-(κ' * (R + 1))) *
      (localNorm κ₀ (fun Z ↦ C.diag Z (H Z)) +
        localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z)))) := by
    have h1 : NormLE κ' Ψ (localNorm κ₀ (fun Z ↦ C.diag Z (H Z)) +
        localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z))) :=
      (hf.1.normLE.mono (C.localNorm_diagPot_le_add hl hκ' h hn hlam)).of_norm_le .one fun Z ↦ by
        rw [hΨ]
        dsimp only
        split_ifs
        exacts [by simp, le_rfl]
    have h2 := h1.exp_mul .one hκ' (m := R + 1) fun Z hZ ↦ by simp [hΨ, Nat.lt_succ_iff.mp hZ]
    simpa using h2
  have hΨt : ⁅totalOn Λ (C.diagPot lam H n), totalOn Λ F⁆ = ⁅totalOn Λ Ψ, totalOn Λ F⁆ := by
    have h1 : Commute (totalOn Λ (C.diagPot lam H n - Ψ)) (totalOn Λ F) :=
      Commute.sum_left _ _ _ fun Z hZ ↦ by
        rw [Pi.sub_apply, hΨ]
        dsimp only
        split_ifs with hR
        · rw [sub_zero]
          by_cases hZP : P Z
          · exact hsep Z (mem_powerset.mp hZ) hZP hR _ (hDl Z) (C.diag_diagPot n Z)
          · rw [(C.supportedOn_pairPot hP hPu n).1 Z hZP]
            exact Commute.zero_left _
        · rw [sub_self]
          exact Commute.zero_left _
    rw [← sub_eq_zero, ← h1.lie_eq, totalOn_sub]
    simp only [Ring.lie_def]
    noncomm_ring
  have h1 := hΨn.norm_lie_totalOn_le hF0 hΨl hF Λ
  have h2 := (hf.2.mono_rate hκ').normLE.norm_lie_totalOn_le hF0
    (C.isLocal_offDiagPot (lam := lam) hcl hH n) hF Λ
  have h3 := (localNorm_mono hκ' _ .one hf.2).trans
    (C.localNorm_offDiagPot_le_half_pow hl hκ' h hn hlam)
  have h4 := localNorm_nonneg 0 F
  have h5 := norm_conj_rotation_totalOn_sub_le hC hcl hH hHs hl hκ' h hn hlam hHf (Λ := Λ) hF hFf
  have h6 : ⁅totalOn Λ (C.diagPot lam H n) + totalOn Λ (C.offDiagPot lam H n), totalOn Λ F⁆ =
      ⁅totalOn Λ Ψ, totalOn Λ F⁆ + ⁅totalOn Λ (C.offDiagPot lam H n), totalOn Λ F⁆ := by
    rw [← hΨt]
    simp only [Ring.lie_def]
    noncomm_ring
  have h7 : ‖⁅totalOn Λ (C.diagPot lam H n) + totalOn Λ (C.offDiagPot lam H n), totalOn Λ F⁆‖ ≤
      #Λ * (2 * localNorm 0 F * ((1 / 2) ^ n * localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) +
        Real.exp (-(κ' * (R + 1))) * (localNorm κ₀ (fun Z ↦ C.diag Z (H Z)) +
          localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z))))) := by
    rw [h6]
    refine (norm_add_le _ _).trans ((add_le_add h1 (h2.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h3 h4) (by positivity)))).trans_eq ?_)
    ring
  calc _ ≤ 2 * (#Λ * (C.scale H κ₀ κ' / lam * localNorm κ₀ F)) + |t| * _ :=
        add_le_add (by linarith) (mul_le_mul_of_nonneg_left h7 (abs_nonneg t))
    _ = _ := by ring

/-- **A local charge is conserved for exponentially long times, in the operator norm.** Let
`K ∈ 𝔄(S₀)` commute with `N`, and let every operator that is kept by `𝒟` on a region with at most
`R` sites that meets `S₀` commute with `K`. In a `CommutatorSolution` the operators that are kept
are those that commute with `N`. As above, it suffices to consider the regions
in a class `P` that contains the supports of `H` and the union of any two of its members that
meet, such as the connected regions. Then `‖τ_t(K) - K‖` is at most
`2 (λ₀ / λ) e^{(κ₀ - κ') |S₀|} ‖K‖
  + 2 |t| |S₀| ‖K‖ (2^{-n} ‖V‖_{κ₀} + e^{-κ' (R + 1)} (‖D‖_{κ₀} + ‖V‖_{κ₀}))`,
independent of the finite set `Λ ⊇ S₀`. -/
theorem norm_flow_local_charge_sub_le {P : Finset V → Prop} (hP : SupportedOn P H)
    (hPu : ∀ Z₁ Z₂, P Z₁ → P Z₂ → ¬Disjoint Z₁ Z₂ → P (Z₁ ∪ Z₂)) {S₀ : Finset V}
    (hS : S₀.Nonempty) (hSΛ : S₀ ⊆ Λ) {K : A} (hK : K ∈ 𝔄.region S₀) (hKN : Commute (N Λ) K)
    {R : ℕ}
    (hsep : ∀ Z ⊆ Λ, P Z → ¬Disjoint Z S₀ → #Z ≤ R →
      ∀ X ∈ 𝔄.region Z, C.diag Z X = X → Commute X K)
    (t : ℝ) :
    ‖flow (lam • N Λ + totalOn Λ H) t K - K‖ ≤
      2 * (C.scale H κ₀ κ' / lam) * Real.exp ((κ₀ - κ') * #S₀) * ‖K‖ +
      2 * |t| * #S₀ * ‖K‖ * ((1 / 2) ^ n * localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) +
        Real.exp (-(κ' * (R + 1))) * (localNorm κ₀ (fun Z ↦ C.diag Z (H Z)) +
          localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z)))) := by
  have hY := hC.rotationOn_mem_unitary (lam := lam) hHs Λ n
  have hG := conj_eq hC hcl hH hHs hl n (Λ := Λ)
  rw [add_assoc] at hG
  refine (norm_flow_sub_le_of_conj (isSelfAdjoint_hamiltonian hN hHs lam) hY
    hG (hKN.smul_left lam) t).trans ?_
  have h1 := norm_conj_rotation_sub_le hC hcl hH hHs hl hκ' h hn hlam hHf hS hSΛ hK
  have hDl := C.isLocal_diagPot (lam := lam) hcl hH n
  have hVl := C.isLocal_offDiagPot (lam := lam) hcl hH n
  have hf := C.hasFiniteNorm_pairPot hl hκ' h hn hlam .one hHf
  have h2 := hf.1.normLE.norm_lie_totalOn_local_le hκ' hDl hK (Λ := Λ) (m := R + 1)
    fun Z hZΛ hZ hZR ↦ by
    by_cases hZP : P Z
    · exact hsep Z hZΛ hZP hZ (Nat.lt_succ_iff.mp hZR) _ (hDl Z)
        (C.diag_diagPot n Z)
    · rw [(C.supportedOn_pairPot hP hPu n).1 Z hZP]
      exact Commute.zero_left _
  have h3 := hf.2.normLE.norm_lie_totalOn_local_le hκ' hVl hK (Λ := Λ) (m := 0)
    fun Z _ _ hZ ↦ absurd hZ (Nat.not_lt_zero _)
  simp only [Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, one_mul] at h3
  push_cast at h2
  have h4 := C.localNorm_offDiagPot_le_half_pow hl hκ' h hn hlam
  have h5 := C.localNorm_diagPot_le_add hl hκ' h hn hlam
  have h6 : ⁅totalOn Λ (C.diagPot lam H n) + totalOn Λ (C.offDiagPot lam H n), K⁆ =
      ⁅totalOn Λ (C.diagPot lam H n), K⁆ + ⁅totalOn Λ (C.offDiagPot lam H n), K⁆ := by
    simp only [Ring.lie_def]
    noncomm_ring
  have h7 : ‖⁅totalOn Λ (C.diagPot lam H n) + totalOn Λ (C.offDiagPot lam H n), K⁆‖ ≤
      2 * #S₀ * ‖K‖ * ((1 / 2) ^ n * localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) +
        Real.exp (-(κ' * (R + 1))) * (localNorm κ₀ (fun Z ↦ C.diag Z (H Z)) +
          localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z)))) := by
    rw [h6]
    refine (norm_add_le _ _).trans ((add_le_add h2 h3).trans ?_)
    rw [← mul_add, add_comm (_ * _)]
    gcongr
  calc _ ≤ 2 * (C.scale H κ₀ κ' / lam * (Real.exp ((κ₀ - κ') * #S₀) * ‖K‖)) + |t| * _ :=
        add_le_add (by linarith) (mul_le_mul_of_nonneg_left h7 (abs_nonneg t))
    _ = _ := by ring

end LocalBlockSplitting

namespace CommutatorSolution

open LocalSplitting LocalBlockSplitting

variable [CStarAlgebra A] {𝔄 : LocalNet ℂ V A} {N : Finset V → A} {c M : ℝ}
  {C : CommutatorSolution 𝔄 N c M} {Λ : Finset V}
  (hC : C.IsStar) (hN : IsSelfAdjoint (N Λ)) (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A))
  {H : Finset V → A} (hH : IsLocal 𝔄 H) (hHs : star H = H) {κ₀ κ' lam : ℝ} {n : ℕ}
  (hl : 0 < lam) (hκ' : 0 ≤ κ') (h : κ' < κ₀) (hn : 0 < n)
  (hlam : n * C.scale H κ₀ κ' ≤ lam) (hHf : HasFiniteNorm κ₀ H)

include hC hN hcl hH hHs hl hκ' h hn hlam hHf

/-- **The dressed charge** `Y* N Y` is conserved per site up to
`2 |t| 2^{-n} ‖N‖_0 ‖V‖_{κ₀}`, if `N` is the sum of a local potential `F`. For `N = Σ_x N_x`,
`‖F‖_0 = sup_x ‖N_x‖`. Compare arXiv:1509.05386, `eq: slowheating2static`, line 827. -/
theorem norm_flow_dressed_charge_sub_le {F : Finset V → A} (hF : IsLocal 𝔄 F)
    (hFf : HasFiniteNorm 0 F) (hFN : totalOn Λ F = N Λ) (t : ℝ) :
    ‖flow (lam • N Λ + totalOn Λ H) t
          (star (C.rotationOn lam H Λ n) * N Λ * C.rotationOn lam H Λ n) -
        star (C.rotationOn lam H Λ n) * N Λ * C.rotationOn lam H Λ n‖ ≤
      #Λ * (2 * |t| * (1 / 2) ^ n * localNorm 0 F *
        localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z))) := by
  refine (norm_flow_dressed_sub_le (isSelfAdjoint_hamiltonian hN hHs lam)
    (hC.rotationOn_mem_unitary hHs Λ n) (conj_eq hC hcl hH hHs hl n)
    (((Commute.refl (N Λ)).smul_left lam).add_left
      (C.commute_totalOn_diagPot hcl hH n Λ).symm) t).trans ?_
  have hf := C.hasFiniteNorm_pairPot hl hκ' h hn hlam .one hHf
  have h1 := (hf.2.mono_rate hκ').normLE.norm_lie_totalOn_le hFf.normLE
    (C.isLocal_offDiagPot (lam := lam) hcl hH n) hF Λ
  rw [hFN] at h1
  have h2 := (localNorm_mono hκ' _ .one hf.2).trans
    (C.localNorm_offDiagPot_le_half_pow hl hκ' h hn hlam)
  have h3 := localNorm_nonneg 0 F
  calc _ ≤ |t| * (2 * #Λ * ((1 / 2) ^ n *
        localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) * localNorm 0 F)) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (abs_nonneg t)
        gcongr
    _ = _ := by ring

/-- **The effective Hamiltonian** `Y* D̂ Y` is conserved per site up to
`2 |t| 2^{-n} (‖D‖_{κ₀} + ‖V‖_{κ₀}) ‖V‖_{κ₀}`. Compare arXiv:1509.05386, `eq: slowheatingstatic`,
line 826. -/
theorem norm_flow_dressed_effective_sub_le (t : ℝ) :
    ‖flow (lam • N Λ + totalOn Λ H) t
          (star (C.rotationOn lam H Λ n) * totalOn Λ (C.diagPot lam H n) * C.rotationOn lam H Λ n) -
        star (C.rotationOn lam H Λ n) * totalOn Λ (C.diagPot lam H n) * C.rotationOn lam H Λ n‖ ≤
      #Λ * (2 * |t| * (1 / 2) ^ n *
        (localNorm κ₀ (fun Z ↦ C.diag Z (H Z)) + localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z))) *
        localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z))) := by
  refine (norm_flow_dressed_sub_le (isSelfAdjoint_hamiltonian hN hHs lam)
    (hC.rotationOn_mem_unitary hHs Λ n) (conj_eq hC hcl hH hHs hl n)
    (((C.commute_totalOn_diagPot hcl hH n Λ).smul_left lam).add_left (Commute.refl _)) t).trans ?_
  have hf := C.hasFiniteNorm_pairPot hl hκ' h hn hlam .one hHf
  have h1 := (hf.2.mono_rate hκ').normLE.norm_lie_totalOn_le (hf.1.mono_rate hκ').normLE
    (C.isLocal_offDiagPot (lam := lam) hcl hH n) (C.isLocal_diagPot (lam := lam) hcl hH n) Λ
  have h2 := (localNorm_mono hκ' _ .one hf.2).trans
    (C.localNorm_offDiagPot_le_half_pow hl hκ' h hn hlam)
  have h3 := (localNorm_mono hκ' _ .one hf.1).trans
    (C.localNorm_diagPot_le_add hl hκ' h hn hlam)
  have h4 := localNorm_nonneg 0 (C.offDiagPot lam H n)
  have h5 := localNorm_nonneg 0 (C.diagPot lam H n)
  calc _ ≤ |t| * (2 * #Λ * ((1 / 2) ^ n *
        localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) * (localNorm κ₀ (fun Z ↦ C.diag Z (H Z)) +
          localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z))))) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (abs_nonneg t)
        gcongr
        exact mul_nonneg (by positivity) (localNorm_nonneg _ _)
    _ = _ := by ring

variable (hH0 : H ∅ = 0)
include hH0

omit hN in
/-- **The dressed charge is close to the charge, with a bound that does not contain `N`**:
`‖Y* N Y - N‖ ≤ |Λ| (‖H‖_{κ₀} + ‖D‖_{κ₀} + 2 ‖V‖_{κ₀}) / λ`, since `λ (N - Y* N Y)` is
`Y* (D̂ + V̂) Y - H`. -/
theorem norm_dressed_charge_sub_le :
    ‖star (C.rotationOn lam H Λ n) * N Λ * C.rotationOn lam H Λ n - N Λ‖ ≤
      #Λ * ((localNorm κ₀ H + localNorm κ₀ (fun Z ↦ C.diag Z (H Z)) +
        2 * localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z))) / lam) := by
  have hY := hC.rotationOn_mem_unitary (lam := lam) hHs Λ n
  set Y := C.rotationOn lam H Λ n with hYdef
  set D' := totalOn Λ (C.diagPot lam H n) with hD'
  set V' := totalOn Λ (C.offDiagPot lam H n) with hV'
  have h1 : Y * (lam • N Λ + totalOn Λ H) * star Y = lam • N Λ + D' + V' :=
    conj_eq hC hcl hH hHs hl n
  have h0 := (Unitary.mem_iff.mp hY).1
  have h2 : lam • (star Y * N Λ * Y - N Λ) = totalOn Λ H - star Y * (D' + V') * Y := by
    have h3 : star Y * (lam • N Λ + D' + V') * Y = lam • N Λ + totalOn Λ H := by
      rw [← h1]
      calc _ = star Y * Y * (lam • N Λ + totalOn Λ H) * (star Y * Y) := by noncomm_ring
        _ = _ := by rw [h0, one_mul, mul_one]
    have h4 : star Y * (lam • N Λ + D' + V') * Y =
        lam • (star Y * N Λ * Y) + star Y * (D' + V') * Y := by
      rw [add_assoc, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    rw [smul_sub, sub_eq_sub_iff_add_eq_add, ← h4, h3, add_comm]
  obtain ⟨h5, h6⟩ := norm_totalOn_pairPot_le (C := C.toLocalSplitting) (Λ := Λ) hl hκ' h hn
    hlam hHf hH0
  have h7 : ‖totalOn Λ H‖ ≤ #Λ * localNorm κ₀ H := by
    refine ((hHf.mono_rate (hκ'.trans h.le)).normLE.norm_totalOn_le hH0 Λ).trans ?_
    gcongr
    exact localNorm_mono (hκ'.trans h.le) _ .one hHf
  have h8 : ‖star Y * (D' + V') * Y‖ ≤ ‖D'‖ + ‖V'‖ := by
    rw [CStarRing.norm_mul_mem_unitary _ hY, CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hY)]
    exact norm_add_le _ _
  have h9 : ((1 : ℝ) / 2) ^ n * localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) ≤
      localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) :=
    mul_le_of_le_one_left (localNorm_nonneg _ _) (pow_le_one₀ (by norm_num) (by norm_num))
  have h10 : lam * ‖star Y * N Λ * Y - N Λ‖ ≤ #Λ * (localNorm κ₀ H +
      localNorm κ₀ (fun Z ↦ C.diag Z (H Z)) +
        2 * localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z))) := by
    calc _ = ‖totalOn Λ H - star Y * (D' + V') * Y‖ := by
          rw [← h2, norm_smul, Real.norm_of_nonneg hl.le]
      _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h9 (Nat.cast_nonneg (α := ℝ) #Λ)]
  rw [mul_div_assoc', le_div_iff₀ hl, mul_comm]
  exact h10

/-- **The dressed charge** `Y* N Y` **is conserved with a bound that does not contain `N`**: up to
`2^{-n} (2 ‖V‖_{κ₀} + 2 |t| (‖D‖_{κ₀} + ‖V‖_{κ₀}) ‖V‖_{κ₀}) / λ` per site. In contrast to
`norm_flow_dressed_charge_sub_le` the terms of `N` may have any norm, as an electric energy with a
high cutoff. The reason is that `λ Y* N Y = G - Y* D̂ Y - Y* V̂ Y` for the conserved
`G = λ N + H`. -/
theorem norm_flow_dressed_charge_sub_le_of_effective (t : ℝ) :
    ‖flow (lam • N Λ + totalOn Λ H) t
          (star (C.rotationOn lam H Λ n) * N Λ * C.rotationOn lam H Λ n) -
        star (C.rotationOn lam H Λ n) * N Λ * C.rotationOn lam H Λ n‖ ≤
      #Λ * ((1 / 2) ^ n * (2 * localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) + 2 * |t| *
        (localNorm κ₀ (fun Z ↦ C.diag Z (H Z)) + localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z))) *
          localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z))) / lam) := by
  have hY := hC.rotationOn_mem_unitary (lam := lam) hHs Λ n
  have h1 := conj_eq hC hcl hH hHs hl n (Λ := Λ)
  have h2 := norm_flow_dressed_effective_sub_le hC hN hcl hH hHs hl hκ' h hn hlam hHf t
  have hG := isSelfAdjoint_hamiltonian (Λ := Λ) hN hHs lam
  obtain ⟨-, h6⟩ := norm_totalOn_pairPot_le (C := C.toLocalSplitting) (Λ := Λ) hl hκ' h hn
    hlam hHf hH0
  set Y := C.rotationOn lam H Λ n with hYdef
  set D' := totalOn Λ (C.diagPot lam H n) with hD'
  set V' := totalOn Λ (C.offDiagPot lam H n) with hV'
  set G := lam • N Λ + totalOn Λ H with hGdef
  have h0 := (Unitary.mem_iff.mp hY).1
  have h3 : lam • (star Y * N Λ * Y) = G - star Y * D' * Y - star Y * V' * Y := by
    have h4 : star Y * (lam • N Λ + D' + V') * Y = G := by
      rw [← h1]
      calc _ = star Y * Y * G * (star Y * Y) := by noncomm_ring
        _ = _ := by rw [h0, one_mul, mul_one]
    rw [← h4, mul_add, mul_add, add_mul, add_mul, mul_smul_comm, smul_mul_assoc]
    abel
  have h5 : lam • (flow G t (star Y * N Λ * Y) - star Y * N Λ * Y) =
      -(flow G t (star Y * D' * Y) - star Y * D' * Y) -
        (flow G t (star Y * V' * Y) - star Y * V' * Y) := by
    have h7 : flow G t (lam • (star Y * N Λ * Y)) =
        G - flow G t (star Y * D' * Y) - flow G t (star Y * V' * Y) := by
      rw [h3, sub_eq_add_neg, sub_eq_add_neg, flow_add, flow_add,
        flow_of_commute G G t (Commute.refl G)]
      simp only [flow, mul_neg, neg_mul]
      abel
    rw [← Complex.coe_smul, flow_smul, Complex.coe_smul] at h7
    rw [smul_sub, h7, h3]
    abel
  have h8 : ‖flow G t (star Y * V' * Y) - star Y * V' * Y‖ ≤ 2 * ‖V'‖ := by
    have h9 : ‖star Y * V' * Y‖ = ‖V'‖ := by
      rw [CStarRing.norm_mul_mem_unitary _ hY,
        CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hY)]
    linarith [norm_sub_le (flow G t (star Y * V' * Y)) (star Y * V' * Y),
      norm_flow_le (star Y * V' * Y) t hG]
  have h10 : lam * ‖flow G t (star Y * N Λ * Y) - star Y * N Λ * Y‖ ≤
      ‖flow G t (star Y * D' * Y) - star Y * D' * Y‖ + 2 * ‖V'‖ := by
    calc _ = ‖lam • (flow G t (star Y * N Λ * Y) - star Y * N Λ * Y)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hl.le]
      _ ≤ _ := by
          rw [h5]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_neg]
          linarith
  rw [mul_div_assoc', le_div_iff₀ hl, mul_comm]
  refine h10.trans ((add_le_add h2 (mul_le_mul_of_nonneg_left h6 zero_le_two)).trans_eq ?_)
  ring

end CommutatorSolution

end ManyBody
