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
independent of the number `|V|` of sites:

* the dressed charge `Y* N Y` and the effective Hamiltonian `Y* D̂ Y` change per site by at most
  `2 |t| 2^{-n}` times a product of two norms;
* the charge `N` itself, and every other extensive charge `F` that commutes with `N` and `D̂`,
  changes per site by at most `2 (λ₀ / λ) ‖F‖_{κ₀} + 2 |t| 2^{-n} ‖F‖_0 ‖V‖_{κ₀}`;
* **a local charge** `K` in a region `S₀`, such that every operator commuting with `N` in a region
  with at most `R` sites commutes with `K`, changes by at most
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
The theorem on local observables of the source (lines 838–846) is not used; see
`docs/paper-gaps/adhh15_local_observables.tex`.

This file mentions no gauge theory and belongs in QICLean.

## Main results

* `ManyBody.norm_flow_dressed_sub_le`, `ManyBody.norm_flow_sub_le_of_conj` — the general bounds.
* `ManyBody.CommutatorSolution.norm_flow_dressed_charge_sub_le`,
  `ManyBody.CommutatorSolution.norm_flow_dressed_effective_sub_le`,
  `ManyBody.CommutatorSolution.norm_flow_charge_sub_le` — per site.
* `ManyBody.LocalSplitting.norm_conj_rotation_sub_le` — `Y K Y* - K` for one local `K`.
* `ManyBody.CommutatorSolution.norm_flow_local_charge_sub_le` — the local charge.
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
`‖τ_t(N) - N‖ ≤ 2 ‖H‖ / λ`. Source: arXiv:1509.05386, `eq: n dominates h`, line 831. -/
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

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Type*}

/-! ### Potentials concentrated near one region -/

namespace Potential

section NormedRing

variable [NormedRing A] {κ : ℝ} {Φ : Finset V → A} {S₀ : Finset V}

/-- If all terms of `Φ` live on regions containing `S₀ ≠ ∅`, then
`‖Σ_Z Φ_Z‖ ≤ e^{-κ |S₀|} ‖Φ‖_κ`. -/
theorem norm_total_le_of_supportedOn (hκ : 0 ≤ κ) (hS : S₀.Nonempty)
    (hΦ : SupportedOn (fun Z ↦ S₀ ⊆ Z) Φ) :
    ‖total Φ‖ ≤ Real.exp (-(κ * #S₀)) * localNorm κ Φ := by
  obtain ⟨x, hx⟩ := hS
  have h1 : total Φ = ∑ Z with x ∈ Z, Φ Z := by
    rw [total, sum_filter]
    refine sum_congr rfl fun Z _ ↦ ?_
    by_cases h : x ∈ Z
    · simp [h]
    · simp [h, hΦ Z fun h' ↦ h (h' hx)]
  rw [h1]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (siteNorm_le_localNorm κ Φ x) (Real.exp_pos _).le))
  rw [siteNorm, mul_sum]
  refine sum_le_sum fun Z _ ↦ ?_
  by_cases h : S₀ ⊆ Z
  · rw [← mul_assoc, ← Real.exp_add]
    refine le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp ?_)
    have h2 : (#S₀ : ℝ) ≤ #Z := by exact_mod_cast card_le_card h
    nlinarith
  · simp [hΦ Z h]

/-- The norm of a potential with one term. -/
theorem localNorm_single_le (κ : ℝ) (S₀ : Finset V) (K : A) :
    localNorm κ (Pi.single S₀ K : Finset V → A) ≤ Real.exp (κ * #S₀) * ‖K‖ := by
  refine localNorm_le (by positivity) fun x ↦ ?_
  rw [siteNorm, sum_filter]
  refine (sum_le_sum (g := fun Z ↦ if Z = S₀ then Real.exp (κ * #S₀) * ‖K‖ else 0)
    fun Z _ ↦ ?_).trans_eq (by simp)
  by_cases h : Z = S₀
  · subst h
    rw [Pi.single_eq_same, ite_eq_left rfl]
    split_ifs
    · exact le_rfl
    · positivity
  · simp [h]

/-- `‖Σ_Z Φ_Z‖ ≤ |V| ‖Φ‖_0` if `Φ` has no term on the empty region. -/
theorem norm_total_le (h : Φ ∅ = 0) : ‖total Φ‖ ≤ Fintype.card V * localNorm 0 Φ := by
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum fun Z _ ↦ ?_) (sum_card_mul_norm_le Φ))
  rcases Z.eq_empty_or_nonempty with rfl | hZ
  · simp [h]
  · refine le_mul_of_one_le_left (norm_nonneg _) ?_
    exact_mod_cast hZ.card_pos

/-- **The commutator of a potential with an operator in one region**: if `K ∈ 𝔄(S₀)` commutes
with all terms of `Φ` on at most `R` sites that meet `S₀`, then
`‖[Σ_Z Φ_Z, K]‖ ≤ 2 |S₀| ‖K‖ e^{-κ (R + 1)} ‖Φ‖_κ`. -/
theorem norm_lie_total_local_le [Algebra ℂ A] {𝔄 : LocalNet ℂ V A} (hκ : 0 ≤ κ)
    (hΦ : IsLocal 𝔄 Φ) {K : A} (hK : K ∈ 𝔄.region S₀) {m : ℕ}
    (h : ∀ Z, ¬Disjoint Z S₀ → #Z < m → Commute (Φ Z) K) :
    ‖⁅total Φ, K⁆‖ ≤ 2 * #S₀ * ‖K‖ * (Real.exp (-(κ * m)) * localNorm κ Φ) := by
  have h1 : ⁅total Φ, K⁆ = ∑ Z with ¬Disjoint Z S₀, ⁅Φ Z, K⁆ := by
    rw [total, Ring.lie_def, sum_mul, mul_sum, ← sum_sub_distrib, sum_filter]
    refine sum_congr rfl fun Z _ ↦ ?_
    by_cases hZ : Disjoint Z S₀
    · simp [hZ, (𝔄.commute_of_disjoint hZ (hΦ Z) hK).eq]
    · simp [hZ, Ring.lie_def]
  have h2 : ∀ Z, ¬Disjoint Z S₀ → ‖⁅Φ Z, K⁆‖ ≤
      2 * ‖K‖ * (Real.exp (-(κ * m)) * (Real.exp (κ * #Z) * ‖Φ Z‖)) := fun Z hZ ↦ by
    rcases lt_or_ge (#Z) m with hm | hm
    · rw [Ring.lie_def, (h Z hZ hm).eq, sub_self, norm_zero]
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
  calc _ ≤ ∑ Z with ¬Disjoint Z S₀,
        2 * ‖K‖ * (Real.exp (-(κ * m)) * (Real.exp (κ * #Z) * ‖Φ Z‖)) :=
        norm_sum_le_of_le _ fun Z hZ ↦ h2 Z (mem_filter.mp hZ).2
    _ = 2 * ‖K‖ * (Real.exp (-(κ * m)) *
          ∑ Z with ¬Disjoint Z S₀, Real.exp (κ * #Z) * ‖Φ Z‖) := by
        simp only [mul_sum]
    _ ≤ 2 * ‖K‖ * (Real.exp (-(κ * m)) * (#S₀ * localNorm κ Φ)) := by
        gcongr
        refine (sum_not_disjoint_le_sum (fun Z ↦ by positivity) S₀).trans ?_
        rw [← nsmul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun y _ ↦ siteNorm_le_localNorm κ Φ y
    _ = _ := by ring

end NormedRing

end Potential

/-! ### The conserved quantities of the local Schrieffer–Wolff transformation -/

namespace LocalSplitting

variable [CStarAlgebra A] {𝔄 : LocalNet ℂ V A} {c : ℝ} {C : LocalSplitting 𝔄 c}
  (hC : C.IsStar) (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A))
  {H : Finset V → A} (hH : IsLocal 𝔄 H) (hHs : star H = H) {κ₀ κ' lam : ℝ} {n : ℕ}
  (hl : 0 < lam) (hκ' : 0 ≤ κ') (h : κ' < κ₀) (hn : 0 < n)
  (hlam : n * C.scale H κ₀ κ' ≤ lam)

include hl hκ' h hn hlam in
/-- `‖D̂‖_{κ'} ≤ ‖D‖_{κ₀} + ‖V‖_{κ₀}`. -/
theorem localNorm_diagPot_le : localNorm κ' (C.diagPot lam H n) ≤
    localNorm κ₀ (fun Z ↦ C.diag (H Z)) + localNorm κ₀ (fun Z ↦ H Z - C.diag (H Z)) := by
  have h1 := C.localNorm_diagPot_sub_le_scale hl hκ' h hn hlam
  have h2 := localNorm_add_le κ' (C.diagPot lam H n - fun Z ↦ C.diag (H Z))
    (fun Z ↦ C.diag (H Z))
  rw [sub_add_cancel] at h2
  have h3 := localNorm_mono h.le (fun Z ↦ C.diag (H Z))
  have h4 : C.scale H κ₀ κ' / (2 * lam) ≤ 1 := by
    have h5 := C.scale_nonneg (H := H) h
    have h6 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_one (by positivity)]
    nlinarith
  have h5 := mul_le_of_le_one_left (localNorm_nonneg κ₀ (fun Z ↦ H Z - C.diag (H Z))) h4
  linarith

include hC hcl hH hHs hl hκ' h hn hlam

/-- **The transformation of a sum of local terms**: `‖Y F Y* - F‖ ≤ |V| (λ₀ / λ) ‖F‖_{κ₀}` in
the operator norm. -/
theorem norm_conj_rotation_total_sub_le {F : Finset V → A} (hF : IsLocal 𝔄 F) :
    ‖C.rotation lam H n * total F * star (C.rotation lam H n) - total F‖ ≤
      Fintype.card V * (C.scale H κ₀ κ' / lam * localNorm κ₀ F) := by
  rw [hC.star_rotation hHs, ← C.total_conjRotation hcl hH hF, ← total_sub]
  refine (norm_total_le ?_).trans (mul_le_mul_of_nonneg_left ((localNorm_mono hκ' _).trans
    (C.localNorm_conjRotation_sub_le_scale hl hκ' h hn hlam F)) (Nat.cast_nonneg _))
  rw [Pi.sub_apply, C.conjRotation_empty, sub_self]

/-- **The transformation of one local operator**: `‖Y K Y* - K‖ ≤ (λ₀ / λ) e^{(κ₀ - κ') |S₀|} ‖K‖`
for `K ∈ 𝔄(S₀)`, in the operator norm. -/
theorem norm_conj_rotation_sub_le {S₀ : Finset V} (hS : S₀.Nonempty) {K : A}
    (hK : K ∈ 𝔄.region S₀) :
    ‖C.rotation lam H n * K * star (C.rotation lam H n) - K‖ ≤
      C.scale H κ₀ κ' / lam * (Real.exp ((κ₀ - κ') * #S₀) * ‖K‖) := by
  set F : Finset V → A := Pi.single S₀ K with hF
  have hFl : IsLocal 𝔄 F := fun Z ↦ by
    by_cases hZ : Z = S₀
    · subst hZ
      rwa [hF, Pi.single_eq_same]
    · rw [hF, Pi.single_eq_of_ne hZ]
      exact zero_mem _
  have hFt : total F = K := by
    rw [total, sum_eq_single S₀ (fun Z _ hZ ↦ by rw [hF, Pi.single_eq_of_ne hZ])
      (fun h ↦ absurd (mem_univ _) h), hF, Pi.single_eq_same]
  have hFs : SupportedOn (fun Z ↦ S₀ ⊆ Z) F := fun Z hZ ↦ by
    rw [hF, Pi.single_eq_of_ne]
    rintro rfl
    exact hZ (Subset.refl _)
  have h1 : SupportedOn (fun Z ↦ S₀ ⊆ Z) (C.conjRotation lam H F n - F) := fun Z hZ ↦ by
    rw [Pi.sub_apply, hFs Z hZ, sub_zero]
    exact C.supportedOn_conjRotation hFs
      (fun Z₁ Z₂ hZ' _ ↦ hZ'.trans subset_union_right) n Z hZ
  have h2 := norm_total_le_of_supportedOn hκ' hS h1
  rw [total_sub, C.total_conjRotation hcl hH hFl, hFt, ← hC.star_rotation hHs] at h2
  have h3 := C.localNorm_conjRotation_sub_le_scale hl hκ' h hn hlam F
  have h4 := C.scale_nonneg (H := H) h
  calc _ ≤ _ := h2
    _ ≤ Real.exp (-(κ' * #S₀)) *
        (C.scale H κ₀ κ' / lam * (Real.exp (κ₀ * #S₀) * ‖K‖)) := by
        gcongr
        exact h3.trans (mul_le_mul_of_nonneg_left (localNorm_single_le κ₀ S₀ K) (by positivity))
    _ = C.scale H κ₀ κ' / lam * (Real.exp (-(κ' * #S₀)) * Real.exp (κ₀ * #S₀) * ‖K‖) := by ring
    _ = _ := by
        rw [← Real.exp_add]
        congr 4
        ring

end LocalSplitting

namespace CommutatorSolution

open LocalSplitting

variable [CStarAlgebra A] {𝔄 : LocalNet ℂ V A} {N : A} {c : ℝ} {C : CommutatorSolution 𝔄 N c}
  (hC : C.IsStar) (hN : IsSelfAdjoint N) (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A))
  {H : Finset V → A} (hH : IsLocal 𝔄 H) (hHs : star H = H) {κ₀ κ' lam : ℝ} {n : ℕ}
  (hl : 0 < lam) (hκ' : 0 ≤ κ') (h : κ' < κ₀) (hn : 0 < n)
  (hlam : n * C.scale H κ₀ κ' ≤ lam)

omit [DecidableEq V] in
include hN hHs in
/-- `λ N + H` is self-adjoint. -/
theorem isSelfAdjoint_hamiltonian (lam : ℝ) : IsSelfAdjoint (lam • N + total H) := by
  refine ((IsSelfAdjoint.all lam).smul hN).add ?_
  rw [IsSelfAdjoint, total, star_sum]
  exact sum_congr rfl fun Z _ ↦ congrFun hHs Z

include hC hcl hH hHs hl in
private theorem conj_eq (n : ℕ) :
    C.rotation lam H n * (lam • N + total H) * star (C.rotation lam H n) =
      lam • N + total (C.diagPot lam H n) + total (C.offDiagPot lam H n) := by
  rw [hC.star_rotation hHs, C.rotation_conj hcl hH hl.ne']

include hC hN hcl hH hHs hl hκ' h hn hlam

/-- **The dressed charge** `Y* N Y` is conserved per site up to
`2 |t| 2^{-n} ‖N‖_0 ‖V‖_{κ₀}`, if `N` is the sum of a local potential `F`. For `N = Σ_x N_x`,
`‖F‖_0 = sup_x ‖N_x‖`. Compare arXiv:1509.05386, `eq: slowheating2static`, line 828. -/
theorem norm_flow_dressed_charge_sub_le {F : Finset V → A} (hF : IsLocal 𝔄 F) (hFN : total F = N)
    (t : ℝ) :
    ‖flow (lam • N + total H) t (star (C.rotation lam H n) * N * C.rotation lam H n) -
        star (C.rotation lam H n) * N * C.rotation lam H n‖ ≤
      Fintype.card V * (2 * |t| * (1 / 2) ^ n * localNorm 0 F *
        localNorm κ₀ (fun Z ↦ H Z - C.diag (H Z))) := by
  refine (norm_flow_dressed_sub_le (isSelfAdjoint_hamiltonian hN hHs lam)
    (hC.rotation_mem_unitary hHs n) (conj_eq hC hcl hH hHs hl n)
    (((Commute.refl N).smul_left lam).add_left (C.commute_total_diagPot n).symm) t).trans ?_
  have h1 := norm_lie_total_le (C.isLocal_offDiagPot (lam := lam) hcl hH n) hF
  rw [hFN] at h1
  have h2 := (localNorm_mono hκ' _).trans
    (C.localNorm_offDiagPot_le_half_pow hl hκ' h hn hlam)
  have h3 := localNorm_nonneg 0 F
  calc _ ≤ |t| * (2 * Fintype.card V * ((1 / 2) ^ n *
        localNorm κ₀ (fun Z ↦ H Z - C.diag (H Z)) * localNorm 0 F)) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (abs_nonneg t)
        gcongr
    _ = _ := by ring

/-- **The effective Hamiltonian** `Y* D̂ Y` is conserved per site up to
`2 |t| 2^{-n} (‖D‖_{κ₀} + ‖V‖_{κ₀}) ‖V‖_{κ₀}`. Compare arXiv:1509.05386, `eq: slowheatingstatic`,
line 827. -/
theorem norm_flow_dressed_effective_sub_le (t : ℝ) :
    ‖flow (lam • N + total H) t
          (star (C.rotation lam H n) * total (C.diagPot lam H n) * C.rotation lam H n) -
        star (C.rotation lam H n) * total (C.diagPot lam H n) * C.rotation lam H n‖ ≤
      Fintype.card V * (2 * |t| * (1 / 2) ^ n *
        (localNorm κ₀ (fun Z ↦ C.diag (H Z)) + localNorm κ₀ (fun Z ↦ H Z - C.diag (H Z))) *
        localNorm κ₀ (fun Z ↦ H Z - C.diag (H Z))) := by
  refine (norm_flow_dressed_sub_le (isSelfAdjoint_hamiltonian hN hHs lam)
    (hC.rotation_mem_unitary hHs n) (conj_eq hC hcl hH hHs hl n)
    (((C.commute_total_diagPot n).smul_left lam).add_left (Commute.refl _)) t).trans ?_
  have h1 := norm_lie_total_le (C.isLocal_offDiagPot (lam := lam) hcl hH n)
    (C.isLocal_diagPot (lam := lam) hcl hH n)
  have h2 := (localNorm_mono hκ' _).trans
    (C.localNorm_offDiagPot_le_half_pow hl hκ' h hn hlam)
  have h3 := (localNorm_mono hκ' _).trans
    (localNorm_diagPot_le (C := C.toLocalSplitting) hl hκ' h hn hlam)
  have h4 := localNorm_nonneg 0 (C.offDiagPot lam H n)
  have h5 := localNorm_nonneg 0 (C.diagPot lam H n)
  calc _ ≤ |t| * (2 * Fintype.card V * ((1 / 2) ^ n *
        localNorm κ₀ (fun Z ↦ H Z - C.diag (H Z)) * (localNorm κ₀ (fun Z ↦ C.diag (H Z)) +
          localNorm κ₀ (fun Z ↦ H Z - C.diag (H Z))))) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (abs_nonneg t)
        gcongr
        exact mul_nonneg (by positivity) (localNorm_nonneg _ _)
    _ = _ := by ring

/-- **A charge commuting with `N` and `D̂` changes per site by `O(λ₀ / λ)`** up to times of the
order `2^n`: for the sum `X` of a local potential `F` that commutes with `N` and with `D̂`,
`‖τ_t(X) - X‖ ≤ |V| (2 (λ₀ / λ) ‖F‖_{κ₀} + 2 |t| 2^{-n} ‖F‖_0 ‖V‖_{κ₀})`. -/
theorem norm_flow_charge_sub_le {F : Finset V → A} (hF : IsLocal 𝔄 F)
    (hFN : Commute N (total F)) (hFD : Commute (total (C.diagPot lam H n)) (total F)) (t : ℝ) :
    ‖flow (lam • N + total H) t (total F) - total F‖ ≤
      Fintype.card V * (2 * (C.scale H κ₀ κ' / lam) * localNorm κ₀ F +
        2 * |t| * (1 / 2) ^ n * localNorm 0 F *
          localNorm κ₀ (fun Z ↦ H Z - C.diag (H Z))) := by
  have hY := hC.rotation_mem_unitary (lam := lam) hHs n
  refine (norm_flow_sub_le_of_conj (isSelfAdjoint_hamiltonian hN hHs lam) hY
    (conj_eq hC hcl hH hHs hl n) ((hFN.smul_left lam).add_left hFD) t).trans ?_
  have h1 := norm_lie_total_le (C.isLocal_offDiagPot (lam := lam) hcl hH n) hF
  have h2 := (localNorm_mono hκ' _).trans
    (C.localNorm_offDiagPot_le_half_pow hl hκ' h hn hlam)
  have h3 := localNorm_nonneg 0 F
  have h4 := norm_conj_rotation_total_sub_le hC hcl hH hHs hl hκ' h hn hlam hF
  calc _ ≤ 2 * (Fintype.card V * (C.scale H κ₀ κ' / lam * localNorm κ₀ F)) +
        |t| * (2 * Fintype.card V * ((1 / 2) ^ n *
          localNorm κ₀ (fun Z ↦ H Z - C.diag (H Z)) * localNorm 0 F)) := by
        refine add_le_add (by linarith) (mul_le_mul_of_nonneg_left (h1.trans ?_) (abs_nonneg t))
        gcongr
    _ = _ := by ring

/-- **A local charge is conserved for exponentially long times, in the operator norm.** Let
`K ∈ 𝔄(S₀)` commute with `N`, and let every operator that commutes with `N` and is localized in a
region with at most `R` sites that meets `S₀` commute with `K`; it suffices to consider the regions
in a class `P` that contains the supports of `H` and the union of any two of its members that
meet, such as the connected regions. Then `‖τ_t(K) - K‖` is at most
`2 (λ₀ / λ) e^{(κ₀ - κ') |S₀|} ‖K‖
  + 2 |t| |S₀| ‖K‖ (2^{-n} ‖V‖_{κ₀} + e^{-κ' (R + 1)} (‖D‖_{κ₀} + ‖V‖_{κ₀}))`,
independent of the number of sites. -/
theorem norm_flow_local_charge_sub_le {P : Finset V → Prop} (hP : SupportedOn P H)
    (hPu : ∀ Z₁ Z₂, P Z₁ → P Z₂ → ¬Disjoint Z₁ Z₂ → P (Z₁ ∪ Z₂)) {S₀ : Finset V}
    (hS : S₀.Nonempty) {K : A} (hK : K ∈ 𝔄.region S₀) (hKN : Commute N K) {R : ℕ}
    (hsep : ∀ Z, P Z → ¬Disjoint Z S₀ → #Z ≤ R → ∀ X ∈ 𝔄.region Z, Commute N X → Commute X K)
    (t : ℝ) :
    ‖flow (lam • N + total H) t K - K‖ ≤
      2 * (C.scale H κ₀ κ' / lam) * Real.exp ((κ₀ - κ') * #S₀) * ‖K‖ +
      2 * |t| * #S₀ * ‖K‖ * ((1 / 2) ^ n * localNorm κ₀ (fun Z ↦ H Z - C.diag (H Z)) +
        Real.exp (-(κ' * (R + 1))) * (localNorm κ₀ (fun Z ↦ C.diag (H Z)) +
          localNorm κ₀ (fun Z ↦ H Z - C.diag (H Z)))) := by
  have hY := hC.rotation_mem_unitary (lam := lam) hHs n
  have hG := conj_eq hC hcl hH hHs hl n
  rw [add_assoc] at hG
  refine (norm_flow_sub_le_of_conj (isSelfAdjoint_hamiltonian hN hHs lam) hY
    hG (hKN.smul_left lam) t).trans ?_
  have h1 := norm_conj_rotation_sub_le hC hcl hH hHs hl hκ' h hn hlam hS hK
  have hDl := C.isLocal_diagPot (lam := lam) hcl hH n
  have hVl := C.isLocal_offDiagPot (lam := lam) hcl hH n
  have h2 := norm_lie_total_local_le hκ' hDl hK (m := R + 1) fun Z hZ hZR ↦ by
    by_cases hZP : P Z
    · exact hsep Z hZP hZ (Nat.lt_succ_iff.mp hZR) _ (hDl Z) (C.commute_diagPot n Z)
    · rw [(C.supportedOn_pairPot hP hPu n).1 Z hZP]
      exact Commute.zero_left _
  have h3 := norm_lie_total_local_le hκ' hVl hK (m := 0) fun Z _ hZ ↦ absurd hZ (Nat.not_lt_zero _)
  simp only [Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, one_mul] at h3
  push_cast at h2
  have h4 := C.localNorm_offDiagPot_le_half_pow hl hκ' h hn hlam
  have h5 := localNorm_diagPot_le (C := C.toLocalSplitting) hl hκ' h hn hlam
  have h6 : ⁅total (C.diagPot lam H n) + total (C.offDiagPot lam H n), K⁆ =
      ⁅total (C.diagPot lam H n), K⁆ + ⁅total (C.offDiagPot lam H n), K⁆ := by
    simp only [Ring.lie_def]
    noncomm_ring
  have h7 : ‖⁅total (C.diagPot lam H n) + total (C.offDiagPot lam H n), K⁆‖ ≤
      2 * #S₀ * ‖K‖ * ((1 / 2) ^ n * localNorm κ₀ (fun Z ↦ H Z - C.diag (H Z)) +
        Real.exp (-(κ' * (R + 1))) * (localNorm κ₀ (fun Z ↦ C.diag (H Z)) +
          localNorm κ₀ (fun Z ↦ H Z - C.diag (H Z)))) := by
    rw [h6]
    refine (norm_add_le _ _).trans ((add_le_add h2 h3).trans ?_)
    rw [← mul_add, add_comm (_ * _)]
    gcongr
  calc _ ≤ 2 * (C.scale H κ₀ κ' / lam * (Real.exp ((κ₀ - κ') * #S₀) * ‖K‖)) + |t| * _ :=
        add_le_add (by linarith) (mul_le_mul_of_nonneg_left h7 (abs_nonneg t))
    _ = _ := by ring

end CommutatorSolution

end ManyBody
