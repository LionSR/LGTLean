/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CommutingCharges
import LGTLean.Net.FermionOneBody

/-!
# Heavy fermions held at given sites

Fermions hop on any finite lattice with the bilinear `E(K) = Σ_{x, y} ψ†_x φ(K_{x y}) ψ_y`, whose
coefficients are operators `φ(K_{x y})` that commute with each other and with the fermions. A
penalty `λ` for every fermion outside a set `s` of modes, between two of which there is no hop,
holds the fermions there:
```
λ Σ_{x ∉ s} ψ†_x ψ_x + F + E(K),
```
with further local terms `F` that commute with the occupation numbers of the fermions. On the states
in which the modes of `s` are occupied and the others empty, `P`, the Hamiltonian is unitarily
equivalent to
```
F + φ(Tr(- λ⁻¹ p K² p + λ⁻² p K³ p + λ⁻³ (2 p K² p K² p - p K⁴ p)))
```
up to `(1 / 10) n² (λ₁ / λ)⁴ J₁ + (1 / 10) (λ₁ / λ)² J₀ + 2^{-n} · 2 (J₀ + J₁)` per site
(`ManyBody.IsFermionModes.exists_ancilla_effective`), where `p` is the diagonal projection onto `s`
and `J₀`, `J₁` are the strengths of `F` and of the hops at a site. The effective Hamiltonian of the
commuting variables is a sum over the closed walks of at most four hops that start in `s`; the hops
of different fermions may share modes and need not commute.

The fermions exchange nothing with `F` in the leading order; the terms in which `F` and the hops
both occur are contained in the error, which is of the second order in `λ₁ / λ` times `J₀`.

This file mentions no gauge theory and belongs in QICLean. The statements are ours; the unitary is
the one of arXiv:1509.05386, `thm: mainstatic`, lines 785–811.

## Main definitions

* `ManyBody.occupation c x = ψ†_x ψ_x`.
* `ManyBody.filledProj c s` — the projection onto the states in which exactly `s` is occupied.

## Main results

* `ManyBody.IsFermionModes.isFilled_filledProj`, `ManyBody.IsFermionModes.commute_filledProj`.
* `ManyBody.IsFermionModes.exists_ancilla_effective` — the effective Hamiltonian.
-/

open Finset NormedSpace LGT LGT.PeriodicAverage ManyBody.Potential

namespace ManyBody

variable {X A : Type*} [CStarAlgebra A] [DecidableEq X] [Fintype X]

omit [DecidableEq X] [Fintype X] in
/-- The occupation number `ψ†_x ψ_x`. -/
def occupation (c : X → A) (x : X) : A := star (c x) * c x

/-- The number of deviations from the filling `s`: empty modes in `s` and occupied modes outside. -/
def deviation (c : X → A) (s : Finset X) : A :=
  ∑ x, if x ∈ s then 1 - occupation c x else occupation c x

/-- **The projection onto the states in which exactly the modes of `s` are occupied.** -/
noncomputable def filledProj (c : X → A) (s : Finset X) : A := kernelProj (deviation c s)

/-- The number of fermions outside `s` as a bilinear. -/
theorem oneBody_one_sub_setProj {𝒞 : Type*} [CommRing 𝒞] [Algebra ℂ 𝒞] (φ : 𝒞 →ₐ[ℂ] A) (c : X → A)
    (s : Finset X) : oneBody φ (fun x ↦ star (c x)) c (1 - setProj 𝒞 s) =
      ∑ x ∈ sᶜ, occupation c x := by
  have h1 : ∀ x y, star (c x) * φ ((1 - setProj 𝒞 s) x y) * c y =
      if x = y then (if x ∈ sᶜ then occupation c x else 0) else 0 := fun x y ↦ by
    rw [setProj, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy
      by_cases hx : x ∈ s <;> simp [hx, occupation]
    · simp [hxy]
  simp only [oneBody, h1, sum_ite_eq, mem_univ, ite_true]
  rw [sum_ite_mem, univ_inter]

namespace IsFermionModes

variable {𝒞 : Type*} [CommRing 𝒞] [Algebra ℂ 𝒞] {φ : 𝒞 →ₐ[ℂ] A} {c : X → A}
  (h : IsFermionModes φ (fun x ↦ star (c x)) c)
include h

omit [Fintype X] in
private theorem c_mul_self (x : X) : c x * c x = 0 := by
  have h1 := h.c_c x x
  rw [← two_smul ℂ] at h1
  exact (smul_eq_zero.mp h1).resolve_left two_ne_zero

omit [Fintype X] in
/-- `ψ_x n_x = ψ_x`. -/
theorem c_mul_occupation (x : X) : c x * occupation c x = c x := by
  have h1 : c x * star (c x) = 1 - star (c x) * c x := by
    simpa using eq_sub_of_add_eq (h.c_cd x x)
  rw [occupation, ← mul_assoc, h1, sub_mul, one_mul, mul_assoc, h.c_mul_self, mul_zero, sub_zero]

omit [Fintype X] in
private theorem occupation_mul_c (x : X) : occupation c x * c x = 0 := by
  rw [occupation, mul_assoc, h.c_mul_self, mul_zero]

omit [Fintype X] h [DecidableEq X] in
theorem _root_.ManyBody.isSelfAdjoint_occupation (x : X) : IsSelfAdjoint (occupation c x) :=
  .star_mul_self _

omit [Fintype X] in
theorem isIdempotentElem_occupation (x : X) : IsIdempotentElem (occupation c x) := by
  rw [IsIdempotentElem]
  nth_rw 1 [occupation]
  rw [mul_assoc, h.c_mul_occupation, occupation]

omit [Fintype X] in
/-- The occupation numbers commute. -/
theorem commute_occupation (x y : X) : Commute (occupation c x) (occupation c y) := by
  by_cases hxy : x = y
  · rw [hxy]
  have h1 : Commute (occupation c x) (c y) := by
    have e1 : c x * c y = -(c y * c x) := eq_neg_of_add_eq_zero_left (h.c_c x y)
    have e2 : c y * star (c x) = -(star (c x) * c y) := by
      have := h.c_cd y x
      rw [ite_eq_right (Ne.symm hxy)] at this
      exact eq_neg_of_add_eq_zero_left this
    rw [Commute, SemiconjBy, occupation, mul_assoc, e1, ← mul_assoc, e2, mul_neg, neg_mul,
      mul_assoc]
  have h2 : Commute (occupation c x) (star (c y)) := by
    simpa only [(isSelfAdjoint_occupation x).star_eq] using h1.star_star
  exact h2.mul_right h1

omit [Fintype X] in
/-- The number of fermions in `s` has integer values, so that its evolution has the period `2π`. -/
theorem exp_two_pi_sum_occupation (s : Finset X) :
    exp ((2 * Real.pi) • (Complex.I • ∑ x ∈ s, occupation c x)) = 1 := by
  have h1 := exp_two_pi_sum_eq_one s (occupation c) (fun _ ↦ 1) h.commute_occupation fun x ↦
    (h.isIdempotentElem_occupation x).hasIntegerSpectrum.exp_eq_one (isSelfAdjoint_occupation x)
  simpa only [Int.cast_one, one_smul] using h1

omit [Fintype X] [DecidableEq X] h in
/-- The number of fermions in `s` is locally generated if every occupation number is localized at a
site. -/
theorem _root_.ManyBody.isLocallyGenerated_sum_occupation {V : Type*} [Finite V]
    {𝔄 : LocalNet ℂ V A} {loc : X → V} (hocc : ∀ x, occupation c x ∈ 𝔄.region {loc x})
    (s : Finset X) : IsLocallyGenerated 𝔄.closure (∑ x ∈ s, occupation c x) := by
  classical
  let _ := Fintype.ofFinite V
  rw [← sum_fiberwise s loc]
  refine isLocallyGenerated_sum fun v ↦ 𝔄.region_le_closure _ (sum_mem fun x hx ↦ ?_)
  rw [← (mem_filter.mp hx).2]
  exact hocc x

section Filling

variable (s : Finset X)

private theorem deviation_props : IsSelfAdjoint (deviation c s) ∧
    exp ((2 * Real.pi) • (Complex.I • deviation c s)) = 1 ∧
      ∀ x, (if x ∈ s then 1 - occupation c x else occupation c x) * filledProj c s = 0 := by
  set G : X → A := fun x ↦ if x ∈ s then 1 - occupation c x else occupation c x with hG
  have hsa : ∀ x, IsSelfAdjoint (G x) := fun x ↦ by
    simp only [hG]
    split_ifs
    exacts [(IsSelfAdjoint.one A).sub (isSelfAdjoint_occupation x), isSelfAdjoint_occupation x]
  have hid : ∀ x, IsIdempotentElem (G x) := fun x ↦ by
    simp only [hG]
    split_ifs
    exacts [(h.isIdempotentElem_occupation x).one_sub, h.isIdempotentElem_occupation x]
  have hcomm : ∀ x y, Commute (G x) (G y) := fun x y ↦ by
    have h1 := h.commute_occupation x y
    simp only [hG]
    split_ifs
    exacts [((Commute.one_left _).sub_left ((Commute.one_right _).sub_right h1)),
      (Commute.one_left _).sub_left h1, (Commute.one_right _).sub_right h1, h1]
  have hper : exp ((2 * Real.pi) • (Complex.I • deviation c s)) = 1 := by
    have h1 := exp_two_pi_sum_eq_one univ G (fun _ ↦ 1) hcomm fun x ↦
      (hid x).hasIntegerSpectrum.exp_eq_one (hsa x)
    rw [deviation]
    simpa only [Int.cast_one, one_smul] using h1
  refine ⟨isSelfAdjoint_sum _ fun x _ ↦ hsa x, hper, fun x ↦ ?_⟩
  refine mul_eq_zero_of_sum_mul_self hsa ?_ x
  have h1 := (isReducedResolvent_kernel hper).mul_proj
  rw [zero_smul] at h1
  calc _ = deviation c s * filledProj c s := by
        rw [deviation]
        exact congrArg (· * _) (sum_congr rfl fun x _ ↦ (hid x).eq)
    _ = 0 := h1

/-- **`filledProj c s` is a projection.** -/
theorem isStarProjection_filledProj : IsStarProjection (filledProj c s) := by
  obtain ⟨h1, h2, -⟩ := h.deviation_props s
  exact ⟨(isReducedResolvent_kernel h2).isIdempotentElem,
    (isReducedResolvent_kernel h2).isSelfAdjoint_proj h1 (.zero ℂ)⟩

/-- **`filledProj c s` commutes with everything that commutes with the numbers** of fermions in `s`
and outside `s`. -/
theorem commute_filledProj {Y : A} (h1 : Commute (∑ x ∈ s, occupation c x) Y)
    (h2 : Commute (∑ x ∈ sᶜ, occupation c x) Y) : Commute (filledProj c s) Y := by
  refine (isReducedResolvent_kernel (h.deviation_props s).2.1).commute_proj ?_
  have h3 : deviation c s = (#s : A) - ∑ x ∈ s, occupation c x + ∑ x ∈ sᶜ, occupation c x := by
    rw [deviation, ← sum_add_sum_compl s, sum_congr rfl fun x hx ↦ ite_eq_left hx,
      sum_congr rfl fun x hx ↦ ite_eq_right (mem_compl.mp hx), sum_sub_distrib, sum_const,
      nsmul_eq_mul, mul_one]
  rw [h3]
  exact ((Nat.cast_commute _ _).sub_left h1).add_left h2

/-- **In the states of `filledProj c s` exactly the modes of `s` are occupied.** -/
theorem isFilled_filledProj : IsFilled (fun x ↦ star (c x)) c s (filledProj c s) := by
  have hP := h.isStarProjection_filledProj s
  have h0 := (h.deviation_props s).2.2
  have h1 : ∀ x ∈ s, star (c x) * filledProj c s = 0 := fun x hx ↦ by
    have h2 := h0 x
    rw [ite_eq_left hx] at h2
    have h3 : star (c x) * (1 - occupation c x) = star (c x) := by
      have h4 := congrArg star (h.occupation_mul_c x)
      rw [star_mul, (isSelfAdjoint_occupation x).star_eq, star_zero] at h4
      rw [mul_sub, mul_one, h4, sub_zero]
    rw [← h3, mul_assoc, h2, mul_zero]
  have h2 : ∀ x ∉ s, c x * filledProj c s = 0 := fun x hx ↦ by
    have h2 := h0 x
    rw [ite_eq_right hx] at h2
    rw [← h.c_mul_occupation, mul_assoc, h2, mul_zero]
  have hs := hP.isSelfAdjoint.star_eq
  refine ⟨hP.isIdempotentElem, h1, fun x hx ↦ ?_, h2, fun x hx ↦ ?_⟩
  · simpa [hs] using congrArg star (h1 x hx)
  · simpa [hs] using congrArg star (h2 x hx)

/-- `filledProj c s` commutes with the image of `φ`. -/
theorem commute_map_filledProj (z : 𝒞) : Commute (φ z) (filledProj c s) := by
  have h1 : ∀ x, Commute (occupation c x) (φ z) := fun x ↦
    ((h.commute_cd z x).mul_right (h.commute_c z x)).symm
  exact (h.commute_filledProj s (Commute.sum_left _ _ _ fun x _ ↦ h1 x)
    (Commute.sum_left _ _ _ fun x _ ↦ h1 x)).symm

end Filling

/-- **The effective Hamiltonian of heavy fermions to fourth order, with an error per site**, on any
finite lattice. The fermions with the modes `c` at the sites `loc x` hop with the bilinear
`E(K) = Σ_j g_j`, where `K` has no hop between two modes of `s`, and `Σ_i f_i` is a sum of local
terms which commute with the occupation numbers. For the penalty `λ Σ_{x ∉ s} ψ†_x ψ_x` with
`λ ≥ n λ₁`, `n ≥ 2`, the Hamiltonian is unitarily equivalent on the states of `filledProj c s` to
`Σ_i f_i + φ(Tr(hopFourth lam p K))`, a function of closed walks of at most four hops, up to
`2^{-n} · 2 (J₀ + J₁) + (1 / 10) n² (λ₁ / λ)⁴ J₁ + (1 / 10) (λ₁ / λ)² J₀` per site. -/
theorem exists_ancilla_effective {V : Type*} [Fintype V] [DecidableEq V] {𝔄 : LocalNet ℂ V A}
    {ι ι' : Type*} [Fintype ι] [Fintype ι'] {T : ι → Finset V} {T' : ι' → Finset V} {f : ι → A}
    {g : ι' → A} {κ₀ κ' lam J₀ J₁ : ℝ} {n : ℕ} {loc : X → V} {s : Finset X} {K : Matrix X X 𝒞}
    (hocc : ∀ x, occupation c x ∈ 𝔄.region {loc x}) (hK : ∀ x ∈ s, ∀ y ∈ s, K x y = 0)
    (hsum : ∑ j, g j = oneBody φ (fun x ↦ star (c x)) c K)
    (hfc : ∀ i x, Commute (occupation c x) (f i))
    (hgc : ∀ j, Commute (∑ x, occupation c x) (g j))
    (hs : star (gather (Sum.elim T T') (Sum.elim f g)) = gather (Sum.elim T T') (Sum.elim f g))
    (hl : 0 < lam) (hf : ∀ i, f i ∈ 𝔄.region (T i)) (hg : ∀ j, g j ∈ 𝔄.region (T' j))
    (hT : ∀ i, (T i).Nonempty) (hT' : ∀ j, (T' j).Nonempty) (hκ' : 0 ≤ κ') (hκ : κ' < κ₀)
    (hn : 2 ≤ n) (hJ₀ : 0 ≤ J₀) (hJ₁ : 0 ≤ J₁)
    (hfJ : ∀ x, ∑ i with x ∈ T i, Real.exp (κ₀ * #(T i)) * ‖f i‖ ≤ J₀)
    (hgJ : ∀ x, ∑ j with x ∈ T' j, Real.exp (κ₀ * #(T' j)) * ‖g j‖ ≤ J₁)
    (hlam : n * energyScale (J₀ + J₁) κ₀ κ' ≤ lam) :
    ∃ Y D' V' K₄, IsFourthOrderEffectiveHamiltonian 𝔄 (∑ x ∈ sᶜ, occupation c x) T T' f g lam κ₀ κ'
        J₀ J₁ n Y D' V' K₄ ∧
      ‖Y * (lam • ∑ x ∈ sᶜ, occupation c x + (∑ i, f i + ∑ j, g j)) * star Y * filledProj c s -
        (∑ i, f i + φ (hopFourth lam (setProj 𝒞 s) K).trace) * filledProj c s‖ ≤
      Fintype.card V * ((1 / 2) ^ n * (2 * (J₀ + J₁)) +
        (1 / 10 * n ^ 2 * (energyScale (J₀ + J₁) κ₀ κ' / lam) ^ 4 * J₁ +
          1 / 10 * (energyScale (J₀ + J₁) κ₀ κ' / lam) ^ 2 * J₀)) := by
  set N := ∑ x ∈ sᶜ, occupation c x with hNdef
  set P := filledProj c s with hPdef
  have hNs : IsSelfAdjoint N := isSelfAdjoint_sum _ fun x _ ↦ isSelfAdjoint_occupation x
  have hper := h.exp_two_pi_sum_occupation sᶜ
  have hlg := isLocallyGenerated_sum_occupation hocc sᶜ
  have hNf : ∀ i, Commute N (f i) := fun i ↦ Commute.sum_left _ _ _ fun x _ ↦ hfc i x
  obtain ⟨Y, D', V', K₄, hE⟩ := exists_isFourthOrderEffectiveHamiltonian hNs hs hl hper hlg hf hg
    hNf hT hT' hκ' hκ hn hJ₀ hJ₁ hfJ hgJ hlam
  refine ⟨Y, D', V', K₄, hE, ?_⟩
  -- The parts of the hop.
  set p := setProj 𝒞 s with hp
  set E := oneBody φ (fun x ↦ star (c x)) c with hEdef
  have h0 : p * K * p = 0 := by
    ext x y
    rw [hp, mul_setProj_apply, setProj_mul_apply, Matrix.zero_apply]
    split_ifs with hy hx
    exacts [hK x hx y hy, rfl, rfl]
  have hpp : p * p = p := isIdempotentElem_setProj s
  obtain ⟨q0, q1, q2⟩ := hasCharge_parts hpp h0
  have hNE : E (1 - p) = N := oneBody_one_sub_setProj φ c s
  have hP := h.isFilled_filledProj s
  have hsplit : ∑ j, g j = E (K - p * K - K * p) + E (K * p) + E (p * K) := by
    rw [hsum, hEdef, ← oneBody_add, ← oneBody_add]
    congr 1
    abel
  have hDP : E (K - p * K - K * p) * P = 0 := hP.oneBody_mul_eq_zero (by
    rw [sub_mul, sub_mul, h0, sub_zero, mul_assoc K, hpp, sub_self])
  have hPD : P * E (K - p * K - K * p) = 0 := hP.mul_oneBody_eq_zero (by
    rw [mul_sub, mul_sub, ← mul_assoc, ← mul_assoc, hpp, sub_self, h0, sub_zero])
  have hNP : N * P = ((0 : ℝ) : ℂ) • P := by
    rw [Complex.ofReal_zero, zero_smul, ← hNE]
    exact hP.oneBody_mul_eq_zero (by rw [← hp, sub_mul, one_mul, hpp, sub_self])
  have hPf : Commute P (∑ i, f i) := h.commute_filledProj s
    (Commute.sum_right _ _ _ fun i _ ↦ Commute.sum_left _ _ _ fun x _ ↦ hfc i x)
    (Commute.sum_right _ _ _ fun i _ ↦ hNf i)
  have hPc : ∀ Z, Commute N Z → (∀ w, Commute w N → (∀ i, Commute w (f i)) →
      (∀ j, Commute w (g j)) → Commute w Z) → Commute P Z := fun Z hZ hw ↦ by
    refine h.commute_filledProj s ?_ hZ
    have h1 := hw (∑ x, occupation c x)
      (Commute.sum_left _ _ _ fun x _ ↦ Commute.sum_right _ _ _ fun y _ ↦ h.commute_occupation x y)
      (fun i ↦ Commute.sum_left _ _ _ fun x _ ↦ hfc i x) hgc
    rw [← sum_add_sum_compl s, ← hNdef] at h1
    simpa only [add_sub_cancel_right] using h1.sub_left hZ
  have key := hE.norm_conj_mul_proj_sub_le hsplit
    (hNE ▸ (h.hasCharge_oneBody q0).commute) (hNE ▸ h.hasCharge_oneBody q1)
    (hNE ▸ h.hasCharge_oneBody q2) (h.isStarProjection_filledProj s) hNP
    (by rw [Commute, SemiconjBy, hDP, hPD]) hPf hPc (hP.oneBody_mul_eq_zero h0)
    (hP.mul_oneBody_eq_zero (by rw [← mul_assoc]; exact h0))
  rwa [h.proj_mul_ladderFourth_mul_proj hP (h.commute_map_filledProj s) lam h0, hDP, mul_zero,
    zero_smul, zero_add, add_zero, ← add_mul] at key

end IsFermionModes

end ManyBody
