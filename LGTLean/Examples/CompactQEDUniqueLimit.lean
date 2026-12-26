/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDDecayOfCorrelations
import LGTLean.Reduction.InfiniteVolumeLimit
import LGTLean.Reduction.LinkRelabelling

/-!
# Compact QED at strong coupling: the limit of infinite volume

For a finite set `F` of plaquettes let `ψ_F` be a normalized ground state of

`H_F = (g²/2) Σ_e l_e² - (1/(2g²)) Σ_{p ∈ F} (U_p + U_p†)`

on the infinite lattice, with no truncation of the fluxes. The functional `ω` on the local
observables is *the limit of infinite volume* if `⟨ψ_F, A ψ_F⟩ → ω(A)` for every local observable
`A` along the directed set of all finite sets `F`, whatever the choice of the ground states `ψ_F`
(`LGT.CompactQED.IsInfiniteVolumeLimit`). There is
at most one. The limit exists for `g⁴ > 4 (q + 2) e n`, for a lattice with every link in at most `n`
plaquettes and at most `q` links in every plaquette, if the number of plaquettes at a given distance
grows slowly (`LGT.CompactQED.exists_isInfiniteVolumeLimit`); the lattice `ℤ^d` is treated in
`LGTLean/Examples/CompactQEDHypercubicLimit.lean`. So at strong coupling the state in infinite
volume does not depend on the choice of the volumes, and no subsequence is needed.

* Every symmetry of the lattice of plaquettes leaves `ω` invariant
  (`LGT.CompactQED.IsInfiniteVolumeLimit.relabelLinks`), at any coupling at which the limit exists.
* `ω` is a ground state for the dynamics in infinite volume, with the gap `g²/2 - 2 e n/g²`, and
  obeys Gauss' law without static charges (`LGT.CompactQED.IsInfiniteVolumeLimit.isGroundState`).
* The error of a finite volume is bounded by a sum over the missing plaquettes
  (`LGT.CompactQED.IsInfiniteVolumeLimit.norm_sub_vectorState_le_tsum`).

*The argument.* A plaquette term has the norm `1/g²`, less than a quarter of the gap, so that the
ground states of `F` and of `F ∪ {p}` overlap. By the gap and the Lieb–Robinson bound a distant
plaquette changes the mean value of a local observable by an exponentially small amount
(`LGT.norm_vectorFunctional_insert_sub_le`), and the plaquettes are added one by one.

What is not proved: that there are no other ground states in infinite volume, for example with other
boundary conditions, and anything at weaker coupling. For the Euclidean theory at strong coupling
the existence and the uniqueness of the limit of infinite volume are known from the cluster
expansion, K. Osterwalder and E. Seiler, Ann. Phys. 110 (1978) 440. The statements for the
Hamiltonian, their proof and the constants are the library's own.

## Main definitions

* `LGT.CompactQED.IsInfiniteVolumeLimit` — **the limit along all finite volumes**.
* `LGT.CompactQED.IsLatticeSymmetry` — a symmetry of the lattice of plaquettes.
* `LGT.CompactQED.relabelLinks` — a permutation of the links acting on the local observables.

## Main results

* `LGT.CompactQED.IsInfiniteVolumeLimit.tendsto`, `LGT.CompactQED.IsInfiniteVolumeLimit.unique` —
  every exhausting family of volumes has the same limit.
* `LGT.CompactQED.exists_isInfiniteVolumeLimit` — **existence at strong coupling**.
* `LGT.CompactQED.IsInfiniteVolumeLimit.relabelLinks` — **the symmetries are not broken**.
* `LGT.CompactQED.IsInfiniteVolumeLimit.isGroundState` — the limit is a ground state with a gap.
-/

open Filter Finset ManyBody Topology
open scoped lp

noncomputable section

namespace LGT

namespace CompactQED

open FluxTail ManyBody.LocalNet UniformTrotter

variable {V E P : Type*} {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {g : ℝ} {n q : ℕ}

/-! ### The limit along all finite volumes -/

variable (plaq g) in
/-- **The limit of infinite volume.** The mean values of every local observable in the ground states
`ψ_F` of the finite sets `F` of plaquettes converge to `ω` along the directed set of all finite sets
of plaquettes, for every choice of the normalized ground states `ψ_F`. For `g ≠ 0` every `H_F` has a
ground state (`LGT.CompactQED.exists_isVolumeGroundState`). -/
def IsInfiniteVolumeLimit (ω : observables E →L[ℂ] ℂ) : Prop :=
  ∀ ψ : Finset P → ℓ²(E →₀ ℤ, ℂ), (∀ F, IsVolumeGroundState plaq g F (ψ F)) →
    ∀ A, Tendsto (fun F ↦ vectorState (observables E) (ψ F) A) atTop (𝓝 (ω A))

/-- At strong coupling the plaquette terms are small compared with the gap. -/
theorem four_mul_le_volumeGap (hn0 : 0 < n) (hg : 4 * (q + 2) * Real.exp 1 * n < g ^ 4) :
    4 * (1 / g ^ 2) ≤ volumeGap g n := by
  have hg0 := ne_zero_of_strong hg
  have h0 : 0 < g ^ 2 := by positivity
  have h1 : 0 ≤ (q : ℝ) * Real.exp 1 * n := by positivity
  have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have h3 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h4 : 2 ≤ Real.exp 1 * n := by nlinarith
  rw [volumeGap, le_sub_iff_add_le, mul_one_div, ← add_div, div_le_div_iff₀ h0 two_pos]
  nlinarith

section Strong

variable (hn : ∀ e, {p | e ∈ (plaq p).2.finsuppFlow.support}.encard ≤ n)
  (hq : ∀ p, (plaq p).2.length ≤ q) (hq0 : 0 < q) (hg : 4 * (q + 2) * Real.exp 1 * n < g ^ 4)

include hn hq hq0 hg

/-- At strong coupling the state of a finite volume does not depend on the choice of the ground
state. -/
theorem IsVolumeGroundState.vectorState_eq {F : Finset P} {ψ φ : ℓ²(E →₀ ℤ, ℂ)}
    (hψ : IsVolumeGroundState plaq g F ψ) (hφ : IsVolumeGroundState plaq g F φ)
    (A : observables E) : vectorState (observables E) φ A = vectorState (observables E) ψ A := by
  have h1 := hψ.eq_smul hn hq hq0 hg hφ
  have h2 : ‖inner ℂ ψ φ‖ = 1 := by
    have h3 := congrArg norm h1
    rw [norm_smul, hψ.norm_eq_one, hφ.norm_eq_one, mul_one] at h3
    exact h3.symm
  rw [vectorState_apply, vectorState_apply, h1, map_smul, inner_smul_left, inner_smul_right,
    ← mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, h2]
  simp

/-- **Every exhausting family of volumes has the same limit.** -/
theorem IsInfiniteVolumeLimit.tendsto {ω : observables E →L[ℂ] ℂ}
    (hω : IsInfiniteVolumeLimit plaq g ω) {ι : Type*} {l : Filter ι} {F : ι → Finset P}
    (hF : Tendsto F l atTop) {ψ : ι → ℓ²(E →₀ ℤ, ℂ)}
    (hψ : ∀ i, IsVolumeGroundState plaq g (F i) (ψ i)) (A : observables E) :
    Tendsto (fun i ↦ vectorState (observables E) (ψ i) A) l (𝓝 (ω A)) := by
  choose ψ₀ hψ₀ _ using fun F ↦ exists_isVolumeGroundState (Λ := Λ) (plaq := plaq)
    (ne_zero_of_strong hg) F
  exact ((hω ψ₀ hψ₀ A).comp hF).congr fun i ↦
    ((hψ₀ (F i)).vectorState_eq hn hq hq0 hg (hψ i) A).symm

end Strong

/-- **The limit of infinite volume is unique.** -/
theorem IsInfiniteVolumeLimit.unique (hg : g ≠ 0) {ω ω' : observables E →L[ℂ] ℂ}
    (hω : IsInfiniteVolumeLimit plaq g ω) (hω' : IsInfiniteVolumeLimit plaq g ω') : ω = ω' := by
  classical
  choose ψ hψ _ using fun F ↦ exists_isVolumeGroundState (Λ := Λ) (plaq := plaq) hg F
  exact ContinuousLinearMap.ext fun A ↦ tendsto_nhds_unique (hω ψ hψ A) (hω' ψ hψ A)

/-- **The limit of infinite volume exists at strong coupling** if the number of plaquettes at a
given distance grows slowly: for every finite set `Y` of links let there be numbers `r(p)` such that
the plaquette `p` is not reached from `Y` in fewer than `r(p)` steps through common links, and
`Σ_p e^{-μ r(p)} < ∞`, with the rate `μ` of `LGT.CompactQED.decayRate`. -/
theorem exists_isInfiniteVolumeLimit [Countable E] [DecidableEq P]
    [IsLocallyFinite fun p ↦ (plaq p).2.finsuppFlow.support]
    (hn : ∀ e, {p | e ∈ (plaq p).2.finsuppFlow.support}.encard ≤ n) (hn0 : 0 < n)
    (hq : ∀ p, (plaq p).2.length ≤ q) (hq0 : 0 < q) (hg : 4 * (q + 2) * Real.exp 1 * n < g ^ 4)
    (hsum : ∀ Y : Finset E, ∃ r : P → ℕ,
      (∀ p, p ∉ ball (fun p ↦ (plaq p).2.finsuppFlow.support) Y (r p)) ∧
        Summable fun p ↦ Real.exp (-(r p * decayRate g n q))) :
    ∃ ω : observables E →L[ℂ] ℂ, IsInfiniteVolumeLimit plaq g ω := by
  choose ψ₀ hψ₀ _ using fun F ↦ exists_isVolumeGroundState (Λ := Λ) (plaq := plaq)
    (ne_zero_of_strong hg) F
  obtain ⟨ω, hω⟩ := exists_tendsto_vectorState (isCommutantNet (FluxConfig.finsupp E ℤ))
    (fun F ↦ (hψ₀ F).exists_isGappedGroundState hn hq hq0 hg) (volumeGap_pos hg)
      (isUniform_plaquetteInteraction hn hq) (four_mul_le_volumeGap hn0 hg) hn0 hq0
        (isOnSite_hopDataFinsupp Λ plaq g) hsum
  exact ⟨ω, fun ψ hψ A ↦ (hω A).congr fun F ↦
    ((hψ₀ F).vectorState_eq hn hq hq0 hg (hψ F) A).symm⟩

/-- **The error of a finite volume.** Let `ω` be the limit of infinite volume, `F` a finite set of
plaquettes with the ground state `ψ`, and `A` a local observable on the links in `Y`. With numbers
`r(p)` as in `LGT.CompactQED.exists_isInfiniteVolumeLimit`,
`|ω(A) - ⟨ψ, A ψ⟩| ≤ 8 ‖A‖ Σ_{p ∉ F} e^{-μ r(p)}`. -/
theorem IsInfiniteVolumeLimit.norm_sub_vectorState_le_tsum [Countable E] [DecidableEq P]
    [IsLocallyFinite fun p ↦ (plaq p).2.finsuppFlow.support] {ω : observables E →L[ℂ] ℂ}
    (hω : IsInfiniteVolumeLimit plaq g ω)
    (hn : ∀ e, {p | e ∈ (plaq p).2.finsuppFlow.support}.encard ≤ n) (hn0 : 0 < n)
    (hq : ∀ p, (plaq p).2.length ≤ q) (hq0 : 0 < q) (hg : 4 * (q + 2) * Real.exp 1 * n < g ^ 4)
    {Y : Finset E} {r : P → ℕ}
    (hr : ∀ p, p ∉ ball (fun p ↦ (plaq p).2.finsuppFlow.support) Y (r p))
    (hs : Summable fun p ↦ Real.exp (-(r p * decayRate g n q))) {F : Finset P}
    {ψ : ℓ²(E →₀ ℤ, ℂ)} (hψ : IsVolumeGroundState plaq g F ψ) {A : observables E}
    (hA : (A : ℓ²(E →₀ ℤ, ℂ) →L[ℂ] ℓ²(E →₀ ℤ, ℂ)) ∈ (fluxNet (FluxConfig.finsupp E ℤ)).region Y) :
    ‖ω A - vectorState (observables E) ψ A‖ ≤
      8 * ‖A‖ * ∑' p : ((F : Set P)ᶜ : Set P), Real.exp (-(r p * decayRate g n q)) := by
  choose ψ₀ hψ₀ _ using fun F ↦ exists_isVolumeGroundState (Λ := Λ) (plaq := plaq)
    (ne_zero_of_strong hg) F
  rw [(hψ₀ F).vectorState_eq hn hq hq0 hg hψ A]
  exact LGT.norm_sub_vectorState_le_tsum (isCommutantNet (FluxConfig.finsupp E ℤ))
    (fun F ↦ (hψ₀ F).exists_isGappedGroundState hn hq hq0 hg) (volumeGap_pos hg)
      (isUniform_plaquetteInteraction hn hq) (four_mul_le_volumeGap hn0 hg) hn0 hq0
        (isOnSite_hopDataFinsupp Λ plaq g) (hω ψ₀ hψ₀) hr hs hA F

/-! ### Symmetries -/

variable (plaq) in
/-- **A symmetry of the lattice of plaquettes**: a permutation `σ` of the links and a permutation
`π` of the plaquettes such that `π(p)` consists of the links `σ(e)`, `e ∈ p`, up to the orientation
of the whole loop. Examples are the translations of `ℤ^d`. -/
def IsLatticeSymmetry (σ : Equiv.Perm E) (π : Equiv.Perm P) : Prop :=
  ∀ p, (plaq (π p)).2.finsuppFlow = linkPerm σ (plaq p).2.finsuppFlow ∨
    (plaq (π p)).2.finsuppFlow = -linkPerm σ (plaq p).2.finsuppFlow

/-- **The action of a permutation of the links on the local observables**, an automorphism of the
C*-algebra. -/
def relabelLinks (σ : Equiv.Perm E) : observables E ≃⋆ₐ[ℂ] observables E :=
  FluxTail.relabel σ (isCommutantNet (FluxConfig.finsupp E ℤ))

theorem vectorState_relabelLinks (σ : Equiv.Perm E) (ψ : ℓ²(E →₀ ℤ, ℂ)) (A : observables E) :
    vectorState (observables E) ψ (relabelLinks σ A) =
      vectorState (observables E) ((permute (linkPerm σ)).symm ψ) A :=
  vectorState_relabel σ (isCommutantNet (FluxConfig.finsupp E ℤ)) ψ A

/-- The electric energy is invariant under the permutations of the links. -/
theorem diag_linkPerm (σ : Equiv.Perm E) (l : E →₀ ℤ) :
    (hopDataFinsupp Λ plaq g).diag (linkPerm σ l) = (hopDataFinsupp Λ plaq g).diag l :=
  Finsupp.sum_equivMapDomain σ l fun _ z ↦ g ^ 2 / 2 * (z : ℝ) ^ 2

/-- A symmetry of the lattice permutes the plaquette terms. -/
theorem IsLatticeSymmetry.conj_term {σ : Equiv.Perm E} {π : Equiv.Perm P}
    (h : IsLatticeSymmetry plaq σ π) (p : P) :
    (permute (linkPerm σ)).conjStarAlgEquiv ((plaquetteInteraction Λ plaq g).term p) =
      (plaquetteInteraction Λ plaq g).term (π p) :=
  ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun l ↦ by
    have h1 : ∀ w : E →₀ ℤ, linkPerm σ ((linkPerm σ).symm l - w) = l - linkPerm σ w := fun w ↦ by
      rw [eq_sub_iff_add_eq, ← linkPerm_add, sub_add_cancel, Equiv.apply_symm_apply]
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, permute_apply,
      plaquetteInteraction_term_apply, plaquetteInteraction_term_apply, permute_symm_apply,
      permute_symm_apply, linkPerm_add, h1, Equiv.apply_symm_apply]
    rcases h p with h | h <;> rw [h]
    rw [sub_neg_eq_add, ← sub_eq_add_neg, add_comm (ψ (l - _))]

/-- **A symmetry of the lattice maps ground states to ground states**, with the volume `π⁻¹(F)`. -/
theorem IsVolumeGroundState.relabelLinks {σ : Equiv.Perm E} {π : Equiv.Perm P}
    (h : IsLatticeSymmetry plaq σ π) {F : Finset P} {ψ : ℓ²(E →₀ ℤ, ℂ)}
    (hψ : IsVolumeGroundState plaq g F ψ) :
    IsVolumeGroundState plaq g (F.map π.symm.toEmbedding) ((permute (linkPerm σ)).symm ψ) := by
  rw [permute_symm]
  refine hψ.permute _ (fun l ↦ diag_linkPerm σ.symm l) ?_
  have h2 : (permute (linkPerm σ)).conjStarAlgEquiv
      ((plaquetteInteraction Λ plaq g).hamiltonianOn (F.map π.symm.toEmbedding)) =
        (plaquetteInteraction Λ plaq g).hamiltonianOn F := by
    rw [LocalNet.Interaction.hamiltonianOn, LocalNet.Interaction.hamiltonianOn, map_sum, sum_map]
    refine sum_congr rfl fun p _ ↦ (h.conj_term _).trans ?_
    rw [Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
  rw [← h2, conj_permute_symm_conj]

/-- **Symmetries of the lattice are not broken**: the limit of infinite volume is invariant under
every symmetry of the lattice of plaquettes. -/
theorem IsInfiniteVolumeLimit.relabelLinks (hg : g ≠ 0) {ω : observables E →L[ℂ] ℂ}
    (hω : IsInfiniteVolumeLimit plaq g ω) {σ : Equiv.Perm E} {π : Equiv.Perm P}
    (h : IsLatticeSymmetry plaq σ π) (A : observables E) :
    ω (CompactQED.relabelLinks σ A) = ω A := by
  classical
  choose ψ hψ _ using fun F ↦ exists_isVolumeGroundState (Λ := Λ) (plaq := plaq) hg F
  -- the ground states of the transformed volumes
  have h1 : ∀ F : Finset P, IsVolumeGroundState plaq g F
      ((permute (linkPerm σ)).symm (ψ (F.map π.toEmbedding))) := fun F ↦ by
    have h2 := (hψ (F.map π.toEmbedding)).relabelLinks h
    rwa [show (F.map π.toEmbedding).map π.symm.toEmbedding = F by ext p; simp] at h2
  have h3 : Tendsto (fun F : Finset P ↦ F.map π.toEmbedding) atTop atTop :=
    tendsto_atTop_atTop.2 fun G ↦ ⟨G.map π.symm.toEmbedding, fun F hF p hp ↦ mem_map_equiv.2
      (hF (mem_map_equiv.2 (by simpa using hp)))⟩
  refine tendsto_nhds_unique ((hω ψ hψ (CompactQED.relabelLinks σ A)).comp h3)
    ((hω _ h1 A).congr fun F ↦ ?_)
  exact (vectorState_relabelLinks σ _ A).symm

/-! ### The limit is a ground state with a gap -/

/-- **The state of infinite volume at strong coupling.** Let `g⁴ > 4 (q + 2) e n` and let `ω` be the
limit of infinite volume. It is a ground state for the dynamics of the local observables with the
gap `g²/2 - 2 e n/g²`, in terms of the dynamics and of commutators, obeys Gauss' law without static
charges and has the flux tails of `LGT.CompactQED.HasSmallFluxes`. -/
theorem IsInfiniteVolumeLimit.isGroundState [Countable E] [Countable P]
    {ω : observables E →L[ℂ] ℂ} (hω : IsInfiniteVolumeLimit plaq g ω)
    (hn : ∀ e, {p | e ∈ (plaq p).2.finsuppFlow.support}.encard ≤ n) (hn0 : 0 < n)
    (hq : ∀ p, (plaq p).2.length ≤ q) (hq0 : 0 < q)
    (hflow : ∀ p e, |(plaq p).2.finsuppFlow e| ≤ 1)
    (hg : 4 * (q + 2) * Real.exp 1 * n < g ^ 4) :
    IsGroundState (fun t A ↦ dynamics g hn hq t A) ω ∧
      HasGap (fun t A ↦ dynamics g hn hq t A) ω (volumeGap g n) ∧
        IsLocallyGapped Λ plaq g (volumeGap g n) ω ∧ ObeysGaussLaw Λ ω ∧ HasSmallFluxes g n ω := by
  have hg0 := ne_zero_of_strong hg
  obtain ⟨F, ψ, ω', hF, hψ, hG, hlim, hω'⟩ :=
    exists_seq_tendsto_isGroundState (Λ := Λ) (plaq := plaq) hn hq hg0 hflow hn0
  obtain rfl : ω = ω' := ContinuousLinearMap.ext fun A ↦
    tendsto_nhds_unique (hω.tendsto hn hq hq0 hg hF hψ A) (hlim A)
  exact ⟨hω', hasGap_of_tendsto hF hlim hψ hn hq hq0 hg,
    isLocallyGapped_of_tendsto hF hlim hψ hn hq hq0 hg, obeysGaussLaw_of_tendsto hlim hG,
    hasSmallFluxes_of_tendsto hlim hψ hg0 hflow hn hn0⟩

end CompactQED

end LGT
