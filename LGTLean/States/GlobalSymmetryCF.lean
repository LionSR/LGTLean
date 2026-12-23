/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.GlobalSymmetry
import TNLean.MPS.FundamentalTheorem.Sectors.Presentation
import TNLean.MPS.ParentHamiltonian.ParentInteraction.PhysicalDeformation
import TNLean.MPS.Transfer.Irreducible.PeriodicRotation
import TNLean.MPS.Tensor.Words.ScaledNormality

/-!
# Matrix product states of matter with a global symmetry: the canonical form

Theorem `thm:GlobalSymmVirtTrans` of Kull, Molnár, Zohar and Cirac for a tensor in canonical
form, `A = ⊕_j ⊕_q μ_{j,q} A_j` with a basis of normal tensors `A_j`, presented as TNLean's
`IsBNTSectorPresentation A P`.

* **One unitary.** If a unitary `U` on the physical space fixes the matrix product vectors of
  `A`, `U^{⊗N} ψ^N_A = ψ^N_A` for every `N > 0`, then the presentation of `U · A` by the basis
  tensors `U · A_j` is again a presentation by a basis of normal tensors, and the fundamental
  theorem for such presentations (TNLean's `ft_sector_data_of_isBNTSectorPresentation`) gives a
  permutation `β` of the basis tensors with `U · A_k = ζ X A_{β k} X⁻¹`, `β` preserving the
  multiplicities, and the weights of `A_k` those of `A_{β k}` up to a phase and a permutation of
  the copies (`exists_perm_gaugePhaseEquiv_of_rotatePhysical`). This is the corrected form of
  Corollary `thm:GlobalSymmUnitary` (lines 1486–1520): the permutation acts on the `q` blocks as
  well, and phases remain (`docs/paper-gaps/kmzc17_global_symmetry_q_blocks.tex`).
* **A connected group.** If `G` is a preconnected topological group (the source: a connected
  Lie group, line 1247) acting continuously by unitaries `Θ(g)`, both the permutation and the
  phases are trivial: each is locally constant in `g`, since the basis tensors have linearly
  independent vectors at large lengths, and equals its value at `g = 1`. Then
  `Θ(g) · A_k = X_k(g)⁻¹ A_k X_k(g)` with `X_k` a projective representation, and
  `Θ(g) · A = X(g)⁻¹ A X(g)` with `X(g) = ⊕_j ⊕_q X_j(g)` (`eq:XStruct2`):
  `exists_projectiveRepresentation_of_global_invariant_of_connected`.

The source proves that the permutation is a representation of `G` (`lem:PiIsRep`, lines
1551–1590) and uses smoothness of `g ↦ Π(g)` (line 1588) to conclude that it is trivial. Here
continuity of `Θ` suffices; the permutation is shown constant directly, without first showing that
it is a homomorphism. The source does not remove the phases `e^{iφ_j(g)}` of
`prop:similarBNTs` (line 1450); they are shown here to be `N₁`-th roots of unity for a length
`N₁` with nonvanishing coefficient `Σ_q μ_{j,q}^{N₁}`, hence constant, hence one.

The different blocks `X_j` may have different multipliers, so `X = ⊕_j ⊕_q X_j` is not itself a
projective representation; the source states the projective property for each `X_j` (line 1257).

Source: Kull, Molnár, Zohar and Cirac, arXiv:1708.00362v2, Theorem `thm:GlobalSymmVirtTrans`
(lines 1246–1263, proof at lines 1530–1607), Corollary `thm:GlobalSymmUnitary` (lines
1486–1520), `prop:similarBNTs` (line 1450), `eq:XStruct2` (line 1259).

## Main results

* `LGT.MPS.isBNTSectorPresentation_rotatePhysical` — a unitary rotation of a presentation by a
  basis of normal tensors is a presentation by a basis of normal tensors.
* `LGT.MPS.exists_perm_gaugePhaseEquiv_of_rotatePhysical` — the corrected
  `thm:GlobalSymmUnitary`, block by block, for one unitary.
* `LGT.MPS.exists_projectiveRepresentation_of_global_invariant_of_connected` — Theorem
  `thm:GlobalSymmVirtTrans` for a preconnected group.
-/

open Matrix MPTensor MPSTensor

namespace LGT

namespace MPS

section Rotation

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- A unitary rotation of the physical index preserves normality: irreducibility is preserved
(`MPSTensor.isIrreducibleFamily_rotatePhysical`) and the transfer map is unchanged
(`MPSTensor.transferMap_rotatePhysical`). Source: arXiv:1708.00362v2, `prop:KrusMix` (line 498);
used in the proof of `thm:GlobalSymmUnitary` (line 1513). -/
theorem isNormalTensor_rotatePhysical {A : MPTensor α (Fin D)} (hA : IsNormalTensor A)
    {U : Matrix α α ℂ} (hU : U ∈ unitaryGroup α ℂ) : IsNormalTensor (rotatePhysical U A) := by
  have hU' : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hU
  refine ⟨isIrreducibleFamily_rotatePhysical A U hU' hA.no_invariant_proj, ?_, ?_⟩
  · rw [transferMap_rotatePhysical A U hU']
    exact hA.spectral_radius_one
  · rw [transferMap_rotatePhysical A U hU']
    exact hA.primitive_transfer

/-- A unitary rotation of the physical index preserves linear independence of the matrix product
vectors of a family of tensors at a length `N`: the rotation acts on them by the invertible
`U^{⊗N}`. -/
theorem linearIndependent_mpv_rotatePhysical {ι : Type*} {Dk : ι → ℕ}
    (B : (k : ι) → MPTensor α (Fin (Dk k))) {U : Matrix α α ℂ} (hU : U ∈ unitaryGroup α ℂ)
    {N : ℕ} (hB : LinearIndependent ℂ fun k ↦ (mpv (B k) : (Fin N → α) → ℂ)) :
    LinearIndependent ℂ fun k ↦ (mpv (rotatePhysical U (B k)) : (Fin N → α) → ℂ) := by
  have hU' : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  refine LinearIndependent.of_comp (Matrix.toLin' (piKronecker fun _ : Fin N ↦ Uᴴ)) ?_
  convert hB using 1
  funext k
  rw [Function.comp_apply, ← mpv_rotatePhysical_eq_toLin', rotatePhysical_rotatePhysical, hU',
    rotatePhysical_one]

omit [DecidableEq α] in
/-- The matrix product vectors of `U · A` expanded in those of the rotated basis tensors, with
the coefficients `Σ_q μ_{j,q}^N` of the presentation of `A`. -/
theorem mpv_rotatePhysical_eq_sum_coeff {A : MPTensor α (Fin D)} {P : SectorDecomposition α}
    (hP : SameMPV₂Pos A P.toTensor) (U : Matrix α α ℂ) {N : ℕ} (hN : 0 < N)
    (σ : Fin N → α) :
    mpv (rotatePhysical U A) σ = ∑ j, P.coeff N j * mpv (rotatePhysical U (P.basis j)) σ := by
  simp_rw [mpv_rotatePhysical, hP N hN, SectorDecomposition.mpv_toTensor_eq_sum_coeff,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  ring

omit [Fintype α] [DecidableEq α] in
/-- Linear independence of vectors of `EuclideanSpace` is that of the underlying functions. -/
theorem linearIndependent_euclideanSpace_symm_iff {ι : Type*} {N : ℕ}
    (v : ι → (Fin N → α) → ℂ) :
    LinearIndependent ℂ (fun k ↦ (EuclideanSpace.equiv (ι := Fin N → α) (𝕜 := ℂ)).symm (v k)) ↔
      LinearIndependent ℂ v :=
  LinearMap.linearIndependent_iff
    (EuclideanSpace.equiv (ι := Fin N → α) (𝕜 := ℂ)).symm.toLinearEquiv.toLinearMap
    (LinearEquiv.ker _)

omit [Fintype α] [DecidableEq α] in
/-- The matrix product vectors of `ζ X A X⁻¹` are those of `A` times `ζ^N`. -/
theorem mpv_eq_pow_mul_of_forall_eq_smul_conj {A B : MPTensor α (Fin D)}
    (X : GL (Fin D) ℂ) (ζ : ℂ)
    (h : ∀ i, B i = ζ • ((X : Matrix (Fin D) (Fin D) ℂ) * A i *
      ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)))
    {N : ℕ} (σ : Fin N → α) : mpv B σ = ζ ^ N * mpv A σ := by
  have hB : B = fun i ↦ ζ • ((X : Matrix (Fin D) (Fin D) ℂ) * A i *
      ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) := funext h
  have hA := GaugeEquiv.sameMPV (A := A) (B := fun i ↦ (X : Matrix (Fin D) (Fin D) ℂ) * A i *
      ((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) ⟨X, fun _ ↦ rfl⟩ N σ
  rw [hB, mpv_smul, ← hA]

omit [Fintype α] [DecidableEq α] in
/-- Identifying the bond dimensions does not change the matrix product vectors. -/
theorem mpv_cast {n m : ℕ} (h : n = m) (e : MPTensor α (Fin n) = MPTensor α (Fin m))
    (A : MPTensor α (Fin n)) {N : ℕ} (σ : Fin N → α) : mpv (cast e A) σ = mpv A σ := by
  subst h
  rfl

end Rotation

section Presentation

variable {d D : ℕ}

/-- **The rotated presentation.** If `A` is presented by a basis of normal tensors `A_j` and `U`
is unitary, then `U · A` is presented by the basis tensors `U · A_j`, with the same
multiplicities and weights. Source: arXiv:1708.00362v2, proof of `thm:GlobalSymmUnitary`
(lines 1513–1515), via `prop:KrusMix` (line 498). -/
theorem isBNTSectorPresentation_rotatePhysical {A : MPSTensor d D}
    {P : SectorDecomposition (Fin d)} (hP : IsBNTSectorPresentation A P)
    {U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ unitaryGroup (Fin d) ℂ) :
    IsBNTSectorPresentation (rotatePhysical U A)
      (P.withBasis fun j ↦ rotatePhysical U (P.basis j)) where
  basisCount_pos := hP.basisCount_pos
  sameMPV₂Pos N hN σ := by
    rw [mpv_rotatePhysical_eq_sum_coeff hP.sameMPV₂Pos U hN σ,
      SectorDecomposition.mpv_toTensor_eq_sum_coeff]
    rfl
  basis_normal j := isNormalTensor_rotatePhysical (hP.basis_normal j) hU
  eventually_li := by
    obtain ⟨N₀, hN₀⟩ := hP.eventually_li
    refine ⟨N₀, fun N hN ↦ ?_⟩
    refine (linearIndependent_euclideanSpace_symm_iff _).mpr ?_
    exact linearIndependent_mpv_rotatePhysical P.basis hU
      ((linearIndependent_euclideanSpace_symm_iff _).mp (hN₀ N hN))

/-- **Corollary `thm:GlobalSymmUnitary`, corrected, block by block.** If a unitary `U` fixes the
matrix product vectors of `A` at every positive length, `U^{⊗N} ψ^N_A = ψ^N_A`, and `A` is
presented by a basis of normal tensors `A_j` with weights `μ_{j,q}`, then there is a permutation
`β` of the basis tensors with

* `U · A_k = ζ_k X_k A_{β k} X_k⁻¹` for an invertible `X_k` and a nonzero `ζ_k`,
* the same number of copies of `A_k` and `A_{β k}`,
* `μ_{k,q} = ζ'_k⁻¹ μ_{β k, τ_k q}` for a phase `ζ'_k` and a bijection `τ_k` of the copies.

The source's statement (lines 1486–1511), with no phases and `Π` permuting only the `j` blocks,
fails (`docs/paper-gaps/kmzc17_global_symmetry_q_blocks.tex`); this is the statement its proof
(lines 1513–1515) gives. Source: arXiv:1708.00362v2, `thm:GlobalSymmUnitary` and
`prop:similarBNTs` (line 1450). -/
theorem exists_perm_gaugePhaseEquiv_of_rotatePhysical {A : MPSTensor d D}
    {P : SectorDecomposition (Fin d)} (hP : IsBNTSectorPresentation A P)
    {U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ unitaryGroup (Fin d) ℂ)
    (hsym : SameMPV₂Pos A (rotatePhysical U A)) :
    ∃ β : Equiv.Perm (Fin P.basisCount),
      (∀ k, ∃ h : P.basisDim (β k) = P.basisDim k,
        GaugePhaseEquiv (cast (congr_arg (MPSTensor d) h) (P.basis (β k)))
          (rotatePhysical U (P.basis k))) ∧
      (∀ k, P.copies (β k) = P.copies k) ∧
      ∃ ζ : Fin P.basisCount → ℂ, (∀ k, ‖ζ k‖ = 1) ∧
        ∀ k, ∃ τ : Fin (P.copies k) ≃ Fin (P.copies (β k)),
          ∀ q, P.weight k q = (ζ k)⁻¹ * P.weight (β k) (τ q) := by
  obtain ⟨β, hDim, τ, ζ, Y, hζ, hY, hw⟩ := ft_sector_data_of_isBNTSectorPresentation hP
    (isBNTSectorPresentation_rotatePhysical hP hU) hsym
  exact ⟨β, fun k ↦ ⟨hDim k, Y k, ζ k, norm_ne_zero_iff.1 (by simp [hζ k]), hY k⟩,
    fun k ↦ (Fin.equiv_iff_eq.1 ⟨τ k⟩).symm, ζ, hζ, fun k ↦ ⟨τ k, hw k⟩⟩

end Presentation

section Topology

/-- In a preconnected space, a finite cover by pairwise disjoint closed sets has one member
only: the member containing one point contains every point. -/
theorem forall_mem_of_isClosed_cover {X ι : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [Finite ι] (S : ι → Set X) (hS : ∀ k, IsClosed (S k)) (hcov : ∀ x, ∃ k, x ∈ S k)
    (hdisj : ∀ k k' x, x ∈ S k → x ∈ S k' → k = k') {k₀ : ι} {x₀ : X} (hx₀ : x₀ ∈ S k₀)
    (x : X) : x ∈ S k₀ := by
  have hcompl : (S k₀)ᶜ = ⋃ k : {k // k ≠ k₀}, S k := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_iUnion]
    constructor
    · intro hy
      obtain ⟨k, hk⟩ := hcov y
      exact ⟨⟨k, fun h ↦ hy (h ▸ hk)⟩, hk⟩
    · rintro ⟨⟨k, hk⟩, hy⟩ hy₀
      exact hk (hdisj k k₀ y hy hy₀)
  have hopen : IsOpen (S k₀) := by
    rw [← isClosed_compl_iff, hcompl]
    exact isClosed_iUnion_of_finite fun k ↦ hS k
  rw [IsClopen.eq_univ ⟨hS k₀, hopen⟩ ⟨x₀, hx₀⟩]
  trivial

variable {α : Type*} [Fintype α] {D : ℕ}

/-- The matrix product vectors of `Θ(g) · B` depend continuously on `g` when `Θ` does. -/
theorem continuous_mpv_rotatePhysical {G : Type*} [TopologicalSpace G]
    {Θ : G → Matrix α α ℂ} (hΘ : Continuous Θ) (B : MPTensor α (Fin D)) {N : ℕ} :
    Continuous fun g ↦ (mpv (rotatePhysical (Θ g) B) : (Fin N → α) → ℂ) := by
  refine continuous_pi fun σ ↦ ?_
  simp_rw [mpv_rotatePhysical]
  exact continuous_finsetSum _ fun t _ ↦
    (continuous_finsetProd _ fun n _ ↦ hΘ.matrix_elem _ _).mul continuous_const

end Topology

section Connected

variable {d D : ℕ} {G : Type} [Group G] [TopologicalSpace G] [PreconnectedSpace G]

/-- **No permutation for a connected group.** For a preconnected group acting continuously by
unitaries and fixing the matrix product vectors of `A`, every `Θ(g) · A_k` is a phase times a
gauge of `A_k` itself: the permutation of the basis tensors is trivial. Source:
arXiv:1708.00362v2, `lem:PiIsRep` and its use (lines 1551–1590), where connectedness of the Lie
group forces `Π(g) = 1`. -/
theorem gaugePhaseEquiv_rotatePhysical_basis_of_connected {A : MPSTensor d D}
    {P : SectorDecomposition (Fin d)} (hP : IsBNTSectorPresentation A P)
    (Θ : G →* Matrix (Fin d) (Fin d) ℂ) (hΘu : ∀ g, Θ g ∈ unitaryGroup (Fin d) ℂ)
    (hΘc : Continuous Θ) (hsym : IsOnSiteSymmetric A Θ) (g : G) (k : Fin P.basisCount) :
    GaugePhaseEquiv (P.basis k) (rotatePhysical (Θ g) (P.basis k)) := by
  choose β hMatch using fun g ↦
    (exists_perm_gaugePhaseEquiv_of_rotatePhysical hP (hΘu g) fun N _ σ ↦ hsym g N σ).imp
      fun _ h ↦ h.1
  obtain ⟨N₀, hN₀⟩ := hP.eventually_li
  have hli : LinearIndependent ℂ fun j ↦ (mpv (P.basis j) : (Fin (N₀ + 1) → Fin d) → ℂ) :=
    (linearIndependent_euclideanSpace_symm_iff _).mp (hN₀ (N₀ + 1) (Nat.lt_succ_self N₀))
  have hphase : ∀ g j, ∃ c : ℂ, c ≠ 0 ∧
      (mpv (rotatePhysical (Θ g) (P.basis j)) : (Fin (N₀ + 1) → Fin d) → ℂ) =
        c • mpv (P.basis (β g j)) := by
    intro g j
    obtain ⟨h, X, ζ, hζ, hX⟩ := hMatch g j
    refine ⟨ζ ^ (N₀ + 1), pow_ne_zero _ hζ, funext fun σ ↦ ?_⟩
    rw [mpv_eq_pow_mul_of_forall_eq_smul_conj X ζ hX σ, mpv_cast h]
    rfl
  let S : Fin P.basisCount → Set G := fun j ↦
    (fun g ↦ (mpv (rotatePhysical (Θ g) (P.basis k)) : (Fin (N₀ + 1) → Fin d) → ℂ)) ⁻¹'
      (Submodule.span ℂ {(mpv (P.basis j) : (Fin (N₀ + 1) → Fin d) → ℂ)} : Set _)
  have hmem : ∀ g j, g ∈ S j ↔ β g k = j := by
    intro g j
    obtain ⟨c, hc, hcv⟩ := hphase g k
    simp only [S, Set.mem_preimage, SetLike.mem_coe, Submodule.mem_span_singleton, hcv]
    constructor
    · rintro ⟨a, ha⟩
      exact hli.eq_of_smul_apply_eq_smul_apply c a _ _ hc ha.symm
    · rintro rfl
      exact ⟨c, rfl⟩
  have hS1 : (1 : G) ∈ S k := by
    simp only [S, Set.mem_preimage, map_one, rotatePhysical_one]
    exact Submodule.mem_span_singleton_self _
  have hβ : β g k = k := (hmem g k).mp (forall_mem_of_isClosed_cover S
    (fun j ↦ (Submodule.isClosed_of_finiteDimensional _).preimage
      (continuous_mpv_rotatePhysical hΘc _))
    (fun g ↦ ⟨β g k, (hmem g _).mpr rfl⟩)
    (fun j j' g hj hj' ↦ ((hmem g j).mp hj).symm.trans ((hmem g j').mp hj')) hS1 g)
  have key : ∀ (k' : Fin P.basisCount), k' = k → ∀ h : P.basisDim k' = P.basisDim k,
      GaugePhaseEquiv (cast (congr_arg (MPSTensor d) h) (P.basis k'))
        (rotatePhysical (Θ g) (P.basis k)) →
      GaugePhaseEquiv (P.basis k) (rotatePhysical (Θ g) (P.basis k)) := by
    rintro _ rfl h hT
    rwa [cast_eq] at hT
  obtain ⟨h, hg⟩ := hMatch g k
  exact key _ hβ h hg

/-- **No phase for a connected group.** Under the hypotheses of
`gaugePhaseEquiv_rotatePhysical_basis_of_connected`, `Θ(g) · A_k = X⁻¹ A_k X` for an invertible
`X`: the phase `e^{iφ_k(g)}` of `prop:similarBNTs` is one. Comparing the expansions of
`Θ(g)^{⊗N} ψ^N_A = ψ^N_A` in the linearly independent vectors of the basis tensors gives
`(Σ_q μ_{k,q}^N) e^{iNφ_k(g)} = Σ_q μ_{k,q}^N`; at a length `N₁` with nonzero coefficient the
phase is an `N₁`-th root of unity, so constant in `g`, and one at `g = 1`. Source:
arXiv:1708.00362v2, proof of `thm:GlobalSymmVirtTrans` (lines 1530–1607); the source does not
treat the phase. -/
theorem exists_gl_rotatePhysical_basis_of_connected {A : MPSTensor d D}
    {P : SectorDecomposition (Fin d)} (hP : IsBNTSectorPresentation A P)
    (Θ : G →* Matrix (Fin d) (Fin d) ℂ) (hΘu : ∀ g, Θ g ∈ unitaryGroup (Fin d) ℂ)
    (hΘc : Continuous Θ) (hsym : IsOnSiteSymmetric A Θ) (g : G) (k : Fin P.basisCount) :
    ∃ X : GL (Fin (P.basisDim k)) ℂ, ∀ i, rotatePhysical (Θ g) (P.basis k) i =
      (↑X⁻¹ : Matrix (Fin (P.basisDim k)) (Fin (P.basisDim k)) ℂ) * P.basis k i *
        (X : Matrix (Fin (P.basisDim k)) (Fin (P.basisDim k)) ℂ) := by
  choose X ζ hζ hX using fun g j ↦
    gaugePhaseEquiv_rotatePhysical_basis_of_connected hP Θ hΘu hΘc hsym g j
  obtain ⟨N₀, hN₀⟩ := hP.eventually_li
  have hli : ∀ N > N₀, LinearIndependent ℂ fun j ↦ (mpv (P.basis j) : (Fin N → Fin d) → ℂ) :=
    fun N hN ↦ (linearIndependent_euclideanSpace_symm_iff _).mp (hN₀ N hN)
  have hmpv : ∀ g j N (σ : Fin N → Fin d),
      mpv (rotatePhysical (Θ g) (P.basis j)) σ = ζ g j ^ N * mpv (P.basis j) σ :=
    fun g j _ σ ↦ mpv_eq_pow_mul_of_forall_eq_smul_conj (X g j) (ζ g j) (hX g j) σ
  have hcoeff : ∀ g, ∀ N > N₀, ∀ j, P.coeff N j * ζ g j ^ N = P.coeff N j := by
    intro g N hN
    have hN0 : 0 < N := by omega
    have h0 := (Fintype.linearIndependent_iff.mp (hli N hN))
      (fun j ↦ P.coeff N j * ζ g j ^ N - P.coeff N j) ?_
    · exact fun j ↦ sub_eq_zero.mp (h0 j)
    funext σ
    have h1 := mpv_rotatePhysical_eq_sum_coeff hP.sameMPV₂Pos (Θ g) hN0 σ
    have h2 : mpv A σ = mpv (rotatePhysical (Θ g) A) σ := hsym g N σ
    have h3 := (hP.sameMPV₂Pos N hN0 σ).trans (P.mpv_toTensor_eq_sum_coeff σ)
    simp only [hmpv] at h1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
      Finset.sum_sub_distrib, sub_eq_zero]
    rw [← h3, h2, h1]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  obtain ⟨N₁, hN₁, hc⟩ : ∃ N₁ > N₀, P.coeff N₁ k ≠ 0 := by
    have h := P.coeff_not_eventually_zero k
    rw [Filter.eventually_atTop] at h
    push Not at h
    obtain ⟨N₁, hN₁, hc⟩ := h (N₀ + 1)
    exact ⟨N₁, by omega, hc⟩
  have hroot : ∀ g, ζ g k ^ N₁ = 1 := fun g ↦
    mul_left_cancel₀ hc ((hcoeff g N₁ hN₁ k).trans (mul_one _).symm)
  have hN₁pos : 0 < N₁ := by omega
  set M := N₁ * (N₀ + 1) + 1 with hMdef
  have hM : M > N₀ := by nlinarith
  have hpowM : ∀ g, ζ g k ^ M = ζ g k := fun g ↦ by
    rw [hMdef, pow_succ, pow_mul, hroot, one_pow, one_mul]
  have hw : (mpv (P.basis k) : (Fin M → Fin d) → ℂ) ≠ 0 := (hli M hM).ne_zero k
  have hf : ∀ g, (mpv (rotatePhysical (Θ g) (P.basis k)) : (Fin M → Fin d) → ℂ) =
      ζ g k • mpv (P.basis k) := fun g ↦ funext fun σ ↦ by
    rw [hmpv, hpowM]
    rfl
  let T : Polynomial.nthRootsFinset N₁ (1 : ℂ) → Set G := fun c ↦
    (fun g ↦ (mpv (rotatePhysical (Θ g) (P.basis k)) : (Fin M → Fin d) → ℂ)) ⁻¹'
      {(c : ℂ) • (mpv (P.basis k) : (Fin M → Fin d) → ℂ)}
  have hmemT : ∀ g c, g ∈ T c ↔ ζ g k = c := by
    intro g c
    simp only [T, Set.mem_preimage, Set.mem_singleton_iff, hf]
    exact (smul_left_injective ℂ hw).eq_iff
  have hroot' : ∀ g, ζ g k ∈ Polynomial.nthRootsFinset N₁ (1 : ℂ) := fun g ↦
    (Polynomial.mem_nthRootsFinset hN₁pos 1).mpr (hroot g)
  have h1 : ζ 1 k = 1 := by
    have h := hf 1
    simp only [map_one, rotatePhysical_one] at h
    exact (smul_left_injective ℂ hw) ((one_smul ℂ _).trans h).symm
  have hT : g ∈ T ⟨1, h1 ▸ hroot' 1⟩ := forall_mem_of_isClosed_cover T
    (fun c ↦ isClosed_singleton.preimage (continuous_mpv_rotatePhysical hΘc _))
    (fun g ↦ ⟨⟨ζ g k, hroot' g⟩, (hmemT g _).mpr rfl⟩)
    (fun c c' g hc hc' ↦ Subtype.ext (((hmemT g c).mp hc).symm.trans ((hmemT g c').mp hc')))
    ((hmemT 1 _).mpr h1) g
  have hζ1 : ζ g k = 1 := (hmemT g _).mp hT
  refine ⟨(X g k)⁻¹, fun i ↦ ?_⟩
  rw [hX g k i, hζ1, one_smul, inv_inv]

/-- **Assembling `X = ⊕_j ⊕_q X_j`.** If `U · A_j = X_j⁻¹ A_j X_j` for every basis tensor, then
`U · A = X⁻¹ A X` for `A = ⊕_j ⊕_q μ_{j,q} A_j` and `X = ⊕_j ⊕_q X_j`. Source:
arXiv:1708.00362v2, `eq:XStruct2` (line 1259). -/
theorem rotatePhysical_toTensor_eq_conj {P : SectorDecomposition (Fin d)}
    (U : Matrix (Fin d) (Fin d) ℂ) (X : (k : Fin P.basisCount) → GL (Fin (P.basisDim k)) ℂ)
    (h : ∀ k i, rotatePhysical U (P.basis k) i =
      (↑(X k)⁻¹ : Matrix _ _ ℂ) * P.basis k i * (X k : Matrix _ _ ℂ)) (i : Fin d) :
    rotatePhysical U P.toTensor i =
      (↑(copyBlockDiagonalGL P X)⁻¹ : Matrix _ _ ℂ) * P.toTensor i *
        (copyBlockDiagonalGL P X : Matrix _ _ ℂ) := by
  have hsum : rotatePhysical U P.toTensor i =
      copySum P (fun p i ↦ (↑(X p.1)⁻¹ : Matrix _ _ ℂ) * P.basis p.1 i * (X p.1 : Matrix _ _ ℂ))
        i := by
    simp only [← h]
    conv_lhs => rw [← copySum_copyTensor P]
    simp only [rotatePhysical_apply, copySum, sum_smul_copyDiagonal]
    congr 1
    funext p
    rw [Finset.smul_sum]
    simp only [smul_comm (U i _) (P.weight p.1 p.2)]
  rw [hsum, copySum_conj P (fun p ↦ P.basis p.1) (fun p ↦ X p.1) i]
  rfl

/-- **Theorem `thm:GlobalSymmVirtTrans`.** Let `G` be a preconnected topological group (the
source: a connected Lie group) and `Θ` a continuous unitary representation of `G` on the
physical space whose action `Θ(g)^{⊗N}` fixes the matrix product vectors of `A` for every `g`
and `N` (`def:OneDofGlobalSymm`), and let `A` be presented by a basis of normal tensors `A_j`
with weights `μ_{j,q}`. Then there are projective representations `X_j` of `G` with
`Θ(g) · A_j = X_j(g)⁻¹ A_j X_j(g)`, and `Θ(g) · A = X(g)⁻¹ A X(g)` for the canonical form
`A = ⊕_j ⊕_q μ_{j,q} A_j` and `X(g) = ⊕_j ⊕_q X_j(g)` (`eq:AGlobalSymm`, `eq:XStruct2`). No
permutation of blocks and no phase arise. Source: arXiv:1708.00362v2,
`thm:GlobalSymmVirtTrans`, lines 1246–1263. -/
theorem exists_projectiveRepresentation_of_global_invariant_of_connected {A : MPSTensor d D}
    {P : SectorDecomposition (Fin d)} (hP : IsBNTSectorPresentation A P)
    (Θ : G →* Matrix (Fin d) (Fin d) ℂ) (hΘu : ∀ g, Θ g ∈ unitaryGroup (Fin d) ℂ)
    (hΘc : Continuous Θ) (hsym : IsOnSiteSymmetric A Θ) :
    ∃ (ω : Fin P.basisCount → ScalarCocycle G)
      (X : (k : Fin P.basisCount) → ProjectiveRepresentation (D := P.basisDim k) (ω k)),
      (∀ k g i, twistedTensor (P.basis k) Θ g i =
        (↑((X k).X g)⁻¹ : Matrix _ _ ℂ) * P.basis k i * ((X k).X g : Matrix _ _ ℂ)) ∧
      ∀ g i, twistedTensor P.toTensor Θ g i =
        (↑(copyBlockDiagonalGL P fun k ↦ (X k).X g)⁻¹ : Matrix _ _ ℂ) * P.toTensor i *
          (copyBlockDiagonalGL P fun k ↦ (X k).X g : Matrix _ _ ℂ) := by
  choose Y hY using fun k g ↦ exists_gl_rotatePhysical_basis_of_connected hP Θ hΘu hΘc hsym g k
  choose ω hω using fun k (p : G × G) ↦
    exists_unit_mul_eq_smul_of_twisted_eq (hP.basis_normal k).isNormal Θ (Y k) (hY k) p.1 p.2
  exact ⟨ω, fun k ↦ ⟨Y k, fun g h ↦ hω k (g, h)⟩, hY,
    fun g ↦ rotatePhysical_toTensor_eq_conj (Θ g) (fun k ↦ Y k g) fun k ↦ hY k g⟩

end Connected

end MPS

end LGT
