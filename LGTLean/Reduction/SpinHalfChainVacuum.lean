/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BasisAdjoint
import LGTLean.Reduction.SpinHalfChainPairs

/-!
# The number of fermions in the ground state of a chain of spin one half

The Hamiltonian `A + Σ_k (t_k T_k + h.c.)` of `LGT.SpinHalfChain.exists_unique_groundState` has a
unique ground state in every sector of the number `K` of fermions. If the diagonal part `A` commutes
with the pairs, for instance a function of the charges without masses, and the number `N` of the
vertices is even, the ground state among all states without total charge is unique as well, and has
`N` fermions, half filling (`LGT.SpinHalfChain.exists_unique_vacuum`).

**The proof.** The pseudospin `P` commutes with the Hamiltonian. The ground state `Φ` with `N`
fermions has a positive overlap with the product of the pairs, which is a singlet of the pseudospin.
So `Φ` is a singlet. An eigenvector with another number of fermions has a nonzero image with `N`
fermions under a power of `P` or `P†`, with the same eigenvalue. The image is orthogonal to `Φ`, and
therefore its eigenvalue is above the gap.

The statements mention no gauge theory; the file moves to QICLean.
-/

open ManyBody
open scoped ComplexConjugate ComplexOrder

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}

/-- The adjoints of commuting operators commute. -/
theorem IsAdjoint.mul_comm {A A' B B' : Module.End ℂ M} (h : IsAdjoint b A A')
    (h' : IsAdjoint b B B') (hAB : A * B = B * A) : A' * B' = B' * A' :=
  (h'.mul h).unique (hAB ▸ h.mul h')

end ManyBody

namespace LGT

namespace SpinHalfChain

noncomputable section

variable {F V κ : Type*} [AddCommGroup F] [Module ℂ F] {cd c : V → Fin 2 → Module.End ℂ F} {Ω : F}
  {e : ℕ → V} {N : ℕ} {b : Module.Basis κ ℂ F}

/-- The states without total charge and with `K` fermions. -/
def numberSector (cd c : V → Fin 2 → Module.End ℂ F) (e : ℕ → V) (N K : ℕ) : Submodule ℂ F :=
  chargeSector cd c e N 0 (N - 1) K 0

theorem mem_numberSector {K : ℕ} {χ : F} : χ ∈ numberSector cd c e N K ↔
    partialSum e (raise (fun v ↦ cd v 0) fun v ↦ c v 1) N χ = 0 ∧
    partialSum e (lower (fun v ↦ cd v 1) fun v ↦ c v 0) N χ = 0 ∧
    partialSum e (weight (fun v ↦ cd v 0) (fun v ↦ cd v 1) (fun v ↦ c v 0) fun v ↦ c v 1) N χ = 0 ∧
    (∑ k ∈ Finset.range N, siteNumber cd c (e k)) χ = (K : ℂ) • χ := by
  rw [LinearMap.sum_apply]
  exact ⟨fun ⟨h1, h2, h3, h4, _⟩ ↦ ⟨h1, h2, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4, fun k hk hk' ↦ by omega⟩⟩

/-- The number of fermions of a path from zero to zero is even. -/
theorem IsPath.even_total {s : ℕ → Site} (hs : IsPath N s) : Even (total N s) := by
  have h1 : ∀ n, ((total n s : ℤ) - spin s n) % 2 = 0 := fun n ↦ by
    induction n with
    | zero => simp [total, spin]
    | succ n ih =>
      have h2 : (((s n).number : ℤ) - (s n).step) % 2 = 0 := by
        cases s n <;> simp [Site.number, Site.step]
      rw [total, Finset.sum_range_succ, spin_succ, ← total]
      push_cast
      omega
  have h3 := h1 N
  rw [hs.last] at h3
  rw [Nat.even_iff]
  omega

section

variable (hb : ∀ v a, IsAdjoint b (c v a) (cd v a)) (h : IsFermion cd c Ω)
  (he : Set.InjOn e (Set.Iio N))
include hb h he

theorem even_of_mem_numberSector (hV : ∀ v, ∃ k < N, e k = v) {K : ℕ} {χ : F}
    (hχ : χ ∈ numberSector cd c e N K) (h0 : χ ≠ 0) : Even K := by
  by_contra hK
  rw [numberSector, ← span_pathState_eq_sector hb h he hV] at hχ
  have h1 : sectorPaths N 0 (N - 1) K 0 = ∅ := Set.eq_empty_of_forall_notMem fun s hs ↦
    hK (hs.2.1 ▸ hs.1.even_total)
  rw [h1, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hχ
  exact h0 hχ

omit hb in
theorem pairSum_mem (s : ℕ → ℂ) {K : ℕ} {χ : F} (hχ : χ ∈ numberSector cd c e N K) :
    pairSum cd e N s χ ∈ numberSector cd c e N (K + 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_numberSector.1 hχ
  have key : ∀ {r : V → Module.End ℂ F}, (∀ v w, r v * pairAdd cd w = pairAdd cd w * r v) →
      partialSum e r N χ = 0 → partialSum e r N (pairSum cd e N s χ) = 0 := fun hr h0 ↦ by
    rw [← mul_apply_eq_comp, mul_pairSum (fun w ↦ partialSum_mul_comm (fun v ↦ hr v w) N),
      mul_apply_eq_comp, h0, map_zero]
  refine mem_numberSector.2 ⟨key (raise_mul_pairAdd h) h1, key (lower_mul_pairAdd h) h2,
    key (weight_mul_pairAdd h) h3, ?_⟩
  rw [← mul_apply_eq_comp, sum_siteNumber_mul_pairSum h he, LinearMap.add_apply, mul_apply_eq_comp,
    h4, map_smul, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℂ, ← add_smul]
  push_cast
  rfl

theorem pairRemoval_mem (s : ℕ → ℂ) {K : ℕ} {χ : F} (hχ : χ ∈ numberSector cd c e N (K + 2)) :
    pairRemoval c e N s χ ∈ numberSector cd c e N K := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_numberSector.1 hχ
  have hP := isAdjoint_pairSum (e := e) (N := N) hb s
  have key : ∀ {r r' : V → Module.End ℂ F}, (∀ v w, r v * pairAdd cd w = pairAdd cd w * r v) →
      (∀ v, IsAdjoint b (r v) (r' v)) →
      partialSum e r' N χ = 0 → partialSum e r' N (pairRemoval c e N s χ) = 0 :=
    fun {r r'} hr hr' h0 ↦ by
      have h5 : IsAdjoint b (partialSum e r N) (partialSum e r' N) :=
        IsAdjoint.sum _ fun k _ ↦ hr' (e k)
      rw [← mul_apply_eq_comp, h5.mul_comm hP
        (mul_pairSum (fun w ↦ partialSum_mul_comm (fun v ↦ hr v w) N) s), mul_apply_eq_comp, h0,
        map_zero]
  refine mem_numberSector.2 ⟨key (lower_mul_pairAdd h) (fun v ↦ (hb v 1).symm.mul (hb v 0)) h1,
    key (raise_mul_pairAdd h) (fun v ↦ (hb v 0).symm.mul (hb v 1)) h2,
    key (weight_mul_pairAdd h) (fun v ↦ ?_) h3, ?_⟩
  · intro x y
    have g1 := ((hb v 0).symm.mul (hb v 0)) x y
    have g2 := ((hb v 1).symm.mul (hb v 1)) x y
    simp only [weight, LinearMap.sub_apply, map_sub]
    rw [g1, g2]
  · have h5 : IsAdjoint b (∑ k ∈ Finset.range N, siteNumber cd c (e k))
        (∑ k ∈ Finset.range N, siteNumber cd c (e k)) :=
      IsAdjoint.sum _ fun k _ ↦ isAdjoint_siteNumber hb (e k)
    have h6 : pairRemoval c e N s * (∑ k ∈ Finset.range N, siteNumber cd c (e k)) =
        (∑ k ∈ Finset.range N, siteNumber cd c (e k)) * pairRemoval c e N s +
          (2 : ℂ) • pairRemoval c e N s := by
      have h7 := (hP.mul h5).add (hP.smul 2)
      rw [Complex.star_def, Complex.conj_ofNat] at h7
      refine (h5.mul hP).unique ?_
      rw [sum_siteNumber_mul_pairSum h he, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat]
      exact h7
    have h8 := LinearMap.congr_fun h6 χ
    rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, h4, map_smul,
      LinearMap.smul_apply, ← sub_eq_iff_eq_add, ← sub_smul] at h8
    rw [← h8]
    push_cast
    rw [add_sub_cancel_right]

/-- **The norms of the images under the pseudospin**:
`‖P χ‖² = ‖P† χ‖² + (N - K) ‖χ‖²` for a state with `K` fermions. -/
theorem basisInner_pairSum_self {s : ℕ → ℂ} (hs : ∀ k, ‖s k‖ = 1) {K : ℕ} {χ : F}
    (hχ : χ ∈ numberSector cd c e N K) :
    basisInner b (pairSum cd e N s χ) (pairSum cd e N s χ) =
      basisInner b (pairRemoval c e N s χ) (pairRemoval c e N s χ) +
        ((N : ℂ) - K) * basisInner b χ χ := by
  have hP := isAdjoint_pairSum (e := e) (N := N) hb s
  have h1 := LinearMap.congr_fun (pairRemoval_mul_pairSum h he hs) χ
  rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, Finset.sum_sub_distrib,
    LinearMap.sub_apply, (mem_numberSector.1 hχ).2.2.2, Finset.sum_const, Finset.card_range,
    LinearMap.smul_apply, one_apply_eq_self, ← Nat.cast_smul_eq_nsmul ℂ, ← sub_smul] at h1
  rw [hP, h1, map_add, map_smul, smul_eq_mul, hP.symm]

/-- The pseudospin annihilates no state with less than half filling. -/
theorem pairSum_ne_zero {s : ℕ → ℂ} (hs : ∀ k, ‖s k‖ = 1) {K : ℕ} (hK : K < N) {χ : F}
    (hχ : χ ∈ numberSector cd c e N K) (h0 : χ ≠ 0) : pairSum cd e N s χ ≠ 0 := fun h1 ↦ by
  have h2 := basisInner_pairSum_self hb h he hs hχ
  rw [h1, map_zero] at h2
  have h3 := basisInner_self_nonneg b (pairRemoval c e N s χ)
  have h4 : 0 < basisInner b χ χ := lt_of_le_of_ne (basisInner_self_nonneg b χ)
    (Ne.symm ((basisInner_self_eq_zero_iff b).not.2 h0))
  have h5 : (0 : ℂ) < (N : ℂ) - K := sub_pos.2 (by exact_mod_cast hK)
  exact (add_pos_of_nonneg_of_pos h3 (mul_pos h5 h4)).ne h2

/-- The adjoint of the pseudospin annihilates no state with more than half filling. -/
theorem pairRemoval_ne_zero {s : ℕ → ℂ} (hs : ∀ k, ‖s k‖ = 1) {K : ℕ} (hK : N < K) {χ : F}
    (hχ : χ ∈ numberSector cd c e N K) (h0 : χ ≠ 0) : pairRemoval c e N s χ ≠ 0 := fun h1 ↦ by
  have h2 := basisInner_pairSum_self hb h he hs hχ
  rw [h1, map_zero, zero_add] at h2
  have h3 := basisInner_self_nonneg b (pairSum cd e N s χ)
  have h4 : 0 < basisInner b χ χ := lt_of_le_of_ne (basisInner_self_nonneg b χ)
    (Ne.symm ((basisInner_self_eq_zero_iff b).not.2 h0))
  have h5 : (0 : ℂ) < (K : ℂ) - N := sub_pos.2 (by exact_mod_cast hK)
  have h6 := mul_pos h5 h4
  rw [show ((K : ℂ) - N) * basisInner b χ χ = -(((N : ℂ) - K) * basisInner b χ χ) by ring,
    ← h2] at h6
  exact (neg_pos.1 h6).not_ge h3

/-- The theorem of `LGT.SpinHalfChain.exists_unique_vacuum` for the eigenvectors with a definite
number of fermions. -/
private theorem exists_unique_vacuum_of_number (hV : ∀ v, ∃ k < N, e k = v) {m : ℕ}
    (hm : 0 < m) (hN : N = 2 * m) {t : ℕ → ℂ} (ht : ∀ k, k + 1 < N → t k ≠ 0)
    (ht0 : ∀ k, N ≤ k + 1 → t k = 0)
    {A : Module.End ℂ F} (hA : IsAdjoint b A A)
    (hA' : ∀ s, ∃ a : ℂ, A (pathState cd Ω e N s) = a • pathState cd Ω e N s)
    (hAP : ∀ v, A * pairAdd cd v = pairAdd cd v * A) :
    ∃ (E Δ : ℝ) (Φ : F), 0 < Δ ∧ Φ ∈ numberSector cd c e N N ∧ Φ ≠ 0 ∧
      (A + hopping cd c e N t) Φ = (E : ℂ) • Φ ∧
      ∀ K, ∀ Ψ ∈ numberSector cd c e N K, ∀ μ : ℂ, Ψ ≠ 0 →
        (A + hopping cd c e N t) Ψ = μ • Ψ →
          (μ = E ∧ Ψ ∈ Submodule.span ℂ {Φ}) ∨ ((E + Δ : ℝ) : ℂ) ≤ μ := by
  set H := A + hopping cd c e N t with hH
  set s := pseudoPhase t with hsdef
  set P := pairSum cd e N s with hPdef
  set R := pairRemoval c e N s with hRdef
  have hs : ∀ k, ‖s k‖ = 1 := norm_pseudoPhase t
  have hPR : IsAdjoint b P R := isAdjoint_pairSum hb s
  have hHP : H * P = P * H := by
    rw [hH, add_mul, mul_add, mul_pairSum hAP, pairSum_mul_hopping h he fun k _ ↦
      pseudoPhase_succ t k]
  have hHH : IsAdjoint b H H := hA.add (isAdjoint_hopping hb t)
  have hHR : H * R = R * H := hHH.mul_comm hPR hHP
  have hpaired : ∀ u, IsPaired u → (∀ k, N ≤ k → u k = .empty) → total N u = N →
      u ∈ sectorPaths N 0 (N - 1) N 0 := fun u hu hu' hut ↦
    ⟨⟨hu', fun k _ ↦ (hu.spin k).ge, hu.spin N⟩, hut, fun k hk hk' ↦ by omega⟩
  have hne : chargeSector cd c e N 0 (N - 1) N 0 ≠ ⊥ := fun h0 ↦ by
    refine lt_irrefl (0 : ℂ) (pos_dimers (e := e) (N := N) h t (m := m) (by omega) (f := 0)
      fun u hu hu' hut ↦ ?_)
    have g1 := hpaired u hu (fun k hk ↦ hu' k (by omega)) (by omega)
    have g2 := pathState_mem_sector h he g1
    rw [h0, Submodule.mem_bot] at g2
    exact absurd g2 (pathState_ne_zero h he g1.1.last g1.1.nonneg)
  obtain ⟨E, Δ, Φ, hΔ, h1, h2, h3, h4, h5⟩ := exists_unique_groundState hb h he hV (l := 0)
    (r := N - 1) (by omega) (by omega) (by omega) (fun k _ hk ↦ ht k (by omega))
    (fun k hk ↦ ht0 k (by omega)) hA (fun u _ ↦ hA' u) hne
  rw [← numberSector] at h1 h5
  rw [← hH] at h3 h5
  -- the overlap with the product of the pairs
  have hD : 0 < basisInner b Φ (dimers cd Ω e t m) := by
    refine pos_dimers (N := N) h t (by omega) (f := basisInner b Φ) fun u hu hu' hut ↦ ?_
    have g1 := h4 u (hpaired u hu (fun k hk ↦ hu' k (by omega)) (by omega))
    have g2 : basisInner b Φ (conj (pathPhase t N u) • pathState cd Ω e N u) =
        star (pathPhase t N u * basisInner b (pathState cd Ω e N u) Φ) := by
      rw [map_smul, smul_eq_mul, star_mul', star_basisInner, Complex.star_def]
    rw [g2]
    exact star_pos_iff.2 g1
  have hRD : R (dimers cd Ω e t m) = 0 := pairRemoval_dimers h he t (by omega)
  -- the ground state is a singlet
  have hRΦ : R Φ = 0 := by
    have g1 : P (R Φ) ∈ numberSector cd c e N N := by
      obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
      exact pairSum_mem h he s (pairRemoval_mem hb h he s h1)
    have g2 : H (P (R Φ)) = (E : ℂ) • P (R Φ) := by
      rw [← mul_apply_eq_comp, hHP, mul_apply_eq_comp, ← mul_apply_eq_comp H, hHR,
        mul_apply_eq_comp, h3, map_smul, map_smul]
    have g3 : P (R Φ) = 0 := by
      by_contra g4
      rcases h5 _ g1 _ g4 g2 with ⟨-, g5⟩ | g5
      · obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1 g5
        have g6 : basisInner b (P (R Φ)) (dimers cd Ω e t m) = 0 := by
          rw [hPR, hRD, map_zero]
        rw [← hz, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul] at g6
        have g7 := (mul_eq_zero.1 g6).resolve_right hD.ne'
        rw [map_eq_zero] at g7
        exact g4 (by rw [← hz, g7, zero_smul])
      · have g6 := Complex.real_le_real.1 g5
        linarith
    refine (basisInner_self_eq_zero_iff b).1 ?_
    rw [hPR.symm, g3, map_zero]
  have hPΦ : P Φ = 0 := by
    refine (basisInner_self_eq_zero_iff b).1 ?_
    rw [basisInner_pairSum_self hb h he hs h1, ← hRdef, hRΦ, map_zero, sub_self, zero_mul,
      add_zero]
  -- the images of eigenvectors under the pseudospin are above the gap
  have hup : ∀ (j K : ℕ), K + 2 * (j + 1) = N → ∀ Ψ ∈ numberSector cd c e N K, ∀ μ : ℂ, Ψ ≠ 0 →
      H Ψ = μ • Ψ → ((E + Δ : ℝ) : ℂ) ≤ μ := fun j ↦ by
    induction j with
    | zero =>
      intro K hK Ψ hΨ μ h0 hμ
      have g1 := pairSum_mem h he s hΨ
      rw [show K + 2 = N by omega] at g1
      have g2 : H (P Ψ) = μ • P Ψ := by
        rw [← mul_apply_eq_comp, hHP, mul_apply_eq_comp, hμ, map_smul]
      have g3 : P Ψ ≠ 0 := pairSum_ne_zero hb h he hs (by omega) hΨ h0
      refine (h5 _ g1 _ g3 g2).resolve_left fun ⟨_, g4⟩ ↦ g3 ?_
      obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1 g4
      refine (basisInner_self_eq_zero_iff b).1 ?_
      rw [hPR, ← hz, map_smul, hRΦ, smul_zero, map_zero]
    | succ j ih =>
      intro K hK Ψ hΨ μ h0 hμ
      exact ih (K + 2) (by omega) (P Ψ) (pairSum_mem h he s hΨ) μ
        (pairSum_ne_zero hb h he hs (by omega) hΨ h0)
        (by rw [← mul_apply_eq_comp, hHP, mul_apply_eq_comp, hμ, map_smul])
  have hdown : ∀ (j K : ℕ), K = N + 2 * (j + 1) → ∀ Ψ ∈ numberSector cd c e N K, ∀ μ : ℂ, Ψ ≠ 0 →
      H Ψ = μ • Ψ → ((E + Δ : ℝ) : ℂ) ≤ μ := fun j ↦ by
    induction j with
    | zero =>
      rintro K rfl Ψ hΨ μ h0 hμ
      have g1 : R Ψ ∈ numberSector cd c e N N := pairRemoval_mem hb h he s hΨ
      have g2 : H (R Ψ) = μ • R Ψ := by
        rw [← mul_apply_eq_comp, hHR, mul_apply_eq_comp, hμ, map_smul]
      have g3 : R Ψ ≠ 0 := pairRemoval_ne_zero hb h he hs (by omega) hΨ h0
      refine (h5 _ g1 _ g3 g2).resolve_left fun ⟨_, g4⟩ ↦ g3 ?_
      obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1 g4
      refine (basisInner_self_eq_zero_iff b).1 ?_
      rw [hPR.symm, ← hz, map_smul, hPΦ, smul_zero, map_zero]
    | succ j ih =>
      rintro K rfl Ψ hΨ μ h0 hμ
      exact ih _ rfl (R Ψ) (pairRemoval_mem hb h he s hΨ) μ
        (pairRemoval_ne_zero hb h he hs (by omega) hΨ h0)
        (by rw [← mul_apply_eq_comp, hHR, mul_apply_eq_comp, hμ, map_smul])
  refine ⟨E, Δ, Φ, hΔ, h1, h2, h3, fun K Ψ hΨ μ h0 hμ ↦ ?_⟩
  obtain ⟨j, hj⟩ := even_of_mem_numberSector hb h he hV hΨ h0
  rcases lt_trichotomy K N with hK | rfl | hK
  · exact .inr (hup (m - j - 1) K (by omega) Ψ hΨ μ h0 hμ)
  · exact h5 Ψ hΨ μ h0 hμ
  · exact .inr (hdown (j - m - 1) K (by omega) Ψ hΨ μ h0 hμ)

omit hb in
/-- **A state without total charge is a sum of states with definite numbers of fermions**, and if it
is an eigenvector of an operator that preserves the numbers, so are they. -/
theorem exists_components (hV : ∀ v, ∃ k < N, e k = v) {H : Module.End ℂ F}
    (hH : ∀ K, ∀ χ ∈ numberSector cd c e N K, H χ ∈ numberSector cd c e N K) {χ : F}
    (h1 : partialSum e (raise (fun v ↦ cd v 0) fun v ↦ c v 1) N χ = 0)
    (h2 : partialSum e (lower (fun v ↦ cd v 1) fun v ↦ c v 0) N χ = 0)
    (h3 : partialSum e (weight (fun v ↦ cd v 0) (fun v ↦ cd v 1) (fun v ↦ c v 0) fun v ↦ c v 1) N
      χ = 0) {μ : ℂ} (hμ : H χ = μ • χ) :
    ∃ (S : Finset ℕ) (g : ℕ → F), (∀ K, g K ∈ numberSector cd c e N K ∧ H (g K) = μ • g K) ∧
      ∑ K ∈ S, g K = χ := by
  have h4 : χ ∈ ⨆ K, numberSector cd c e N K := by
    refine Submodule.span_le.2 ?_ (mem_span_isPath h he hV h1 h2 h3)
    rintro _ ⟨s, hs, rfl⟩
    exact Submodule.mem_iSup_of_mem (total N s) (pathState_mem_sector h he
      ⟨hs, rfl, fun k hk hk' ↦ by omega⟩)
  obtain ⟨g, hg, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 h4
  refine ⟨g.support, g, fun K ↦ ⟨hg K, ?_⟩, hsum⟩
  set 𝒩 := ∑ k ∈ Finset.range N, siteNumber cd c (e k) with h𝒩
  have h5 : ∀ K, ∀ ψ ∈ numberSector cd c e N K, ψ ∈ 𝒩.eigenspace (K : ℂ) := fun K ψ hψ ↦
    Module.End.mem_eigenspace_iff.2 (mem_numberSector.1 hψ).2.2.2
  have h6 : iSupIndep fun K : ℕ ↦ 𝒩.eigenspace (K : ℂ) :=
    𝒩.eigenspaces_iSupIndep.comp Nat.cast_injective
  have h7 : ∀ K, H (g K) - μ • g K ∈ numberSector cd c e N K := fun K ↦
    sub_mem (hH K _ (hg K)) (Submodule.smul_mem _ _ (hg K))
  have h8 : ∑ K ∈ g.support, (H (g K) - μ • g K) = 0 := by
    rw [Finset.sum_sub_distrib, ← map_sum, ← Finset.smul_sum]
    exact sub_eq_zero.2 (by rw [show ∑ K ∈ g.support, g K = χ from hsum, hμ])
  by_cases hK : K ∈ g.support
  · exact sub_eq_zero.1 (((iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 h6) _ _
      (fun K _ ↦ h5 K _ (h7 K)) h8 K hK)
  · rw [Finsupp.notMem_support_iff.1 hK, map_zero, smul_zero]

/-- **The ground state among all states without total charge is unique and has half filling.** The
number `N = 2 m` of the vertices is even, all hops between neighbours have nonzero amplitudes, and
the rest `A` of the Hamiltonian is self-adjoint, diagonal in the states of the paths, and commutes
with the pairs. Then there are a state `Φ` with `N` fermions, its energy `E`, and `Δ > 0` such that
every eigenvector without total charge, with or without a definite number of fermions, is a multiple
of `Φ` or has an eigenvalue of at least `E + Δ`. -/
theorem exists_unique_vacuum (hV : ∀ v, ∃ k < N, e k = v) {m : ℕ} (hm : 0 < m) (hN : N = 2 * m)
    {t : ℕ → ℂ} (ht : ∀ k, k + 1 < N → t k ≠ 0) (ht0 : ∀ k, N ≤ k + 1 → t k = 0)
    {A : Module.End ℂ F} (hA : IsAdjoint b A A)
    (hA' : ∀ s, ∃ a : ℂ, A (pathState cd Ω e N s) = a • pathState cd Ω e N s)
    (hAP : ∀ v, A * pairAdd cd v = pairAdd cd v * A) :
    ∃ (E Δ : ℝ) (Φ : F), 0 < Δ ∧ Φ ∈ numberSector cd c e N N ∧ Φ ≠ 0 ∧
      (A + hopping cd c e N t) Φ = (E : ℂ) • Φ ∧
      ∀ Ψ, partialSum e (raise (fun v ↦ cd v 0) fun v ↦ c v 1) N Ψ = 0 →
        partialSum e (lower (fun v ↦ cd v 1) fun v ↦ c v 0) N Ψ = 0 →
        partialSum e (weight (fun v ↦ cd v 0) (fun v ↦ cd v 1) (fun v ↦ c v 0) fun v ↦ c v 1) N
          Ψ = 0 →
        ∀ μ : ℂ, Ψ ≠ 0 → (A + hopping cd c e N t) Ψ = μ • Ψ →
          (μ = E ∧ Ψ ∈ Submodule.span ℂ {Φ}) ∨ ((E + Δ : ℝ) : ℂ) ≤ μ := by
  obtain ⟨E, Δ, Φ, hΔ, h1, h2, h3, h4⟩ :=
    exists_unique_vacuum_of_number hb h he hV hm hN ht ht0 hA hA' hAP
  refine ⟨E, Δ, Φ, hΔ, h1, h2, h3, fun Ψ g1 g2 g3 μ h0 hμ ↦ ?_⟩
  have hH : ∀ K, ∀ χ ∈ numberSector cd c e N K,
      (A + hopping cd c e N t) χ ∈ numberSector cd c e N K := fun K χ hχ ↦ by
    rw [LinearMap.add_apply]
    refine add_mem ?_ ?_
    · rw [numberSector, ← span_pathState_eq_sector hb h he hV] at hχ ⊢
      refine Submodule.span_induction (p := fun x _ ↦ A x ∈ _) ?_ ?_ ?_ ?_ hχ
      · rintro _ ⟨s, hs, rfl⟩
        obtain ⟨a, ha⟩ := hA' s
        rw [ha]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hs, rfl⟩)
      · rw [map_zero]
        exact zero_mem _
      · intro x y _ _ hx hy
        rw [map_add]
        exact add_mem hx hy
      · intro z x _ hx
        rw [map_smul]
        exact Submodule.smul_mem _ _ hx
    · rw [hopping, LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun k hk ↦ ?_
      have hk := Finset.mem_range.1 hk
      exact add_mem
        (Submodule.smul_mem _ _ (hop_mem_sector h he (by omega) (by omega) (by omega) (by omega)
          hχ))
        (Submodule.smul_mem _ _ (hop_mem_sector h he (by omega) (by omega) (by omega) (by omega)
          hχ))
  obtain ⟨S, g, hg, rfl⟩ := exists_components h he hV hH g1 g2 g3 hμ
  by_cases h5 : ((E + Δ : ℝ) : ℂ) ≤ μ
  · exact .inr h5
  have h6 : ∀ K, g K ≠ 0 → μ = E ∧ g K ∈ Submodule.span ℂ {Φ} := fun K hK ↦
    (h4 K _ (hg K).1 μ hK (hg K).2).resolve_right h5
  obtain ⟨K, -, hK⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  refine .inl ⟨(h6 K hK).1, Submodule.sum_mem _ fun K _ ↦ ?_⟩
  by_cases hK : g K = 0
  · rw [hK]
    exact zero_mem _
  · exact (h6 K hK).2

end

end

end SpinHalfChain

end LGT
