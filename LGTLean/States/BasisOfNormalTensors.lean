/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import TNLean.MPS.CanonicalForm.BNTPresentation.LeftCanonical
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorDichotomy
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge

/-!
# The basis of normal tensors of arXiv:1708.00362 and eventual linear independence

Definition `def:BNT` of arXiv:1708.00362v2 (line 424) calls a family of normal tensors `Â_j` a
basis of normal tensors (BNT) of a tensor `A = ⊕_k ν_k A_k` in canonical form if every normal
tensor `A_k` of the expansion is `A_k = e^{iφ} V⁻¹ Â_j V` for a **unique** `j`, some invertible
`V` and some phase. TNLean's presentations (`MPSTensor.IsBNTSectorPresentation`,
`MPSTensor.IsLeftCanonicalBNTPresentation`, after arXiv:1606.00608) ask instead that the vectors
`|ψ^N_{Â_j}⟩` be linearly independent for all large `N` (`MPSTensor.HasBNTSectorData`), which
the source obtains from the uniqueness through the cited `prop:OrthogBNT` (line 1349). This file
proves that the two agree.

* `LGT.MPS.IsPhaseGaugeOf A B`: `A = e^{iφ} V⁻¹ B V`, the relation of `def:BNT`.
* `LGT.MPS.IsBNT A B`: the family `B` is a basis of normal tensors of the normal tensors `A` of a
  canonical form, Definition `def:BNT` verbatim.
* `LGT.MPS.IsBNT.blocksNotGaugePhaseEquiv`,
  `LGT.MPS.IsBNT.exists_eventually_linearIndependent`: when every basis tensor occurs in the
  expansion, the uniqueness makes distinct basis tensors inequivalent up to a gauge and a
  nonzero scalar (a scalar relating two normal tensors has modulus one,
  `MPSTensor.norm_eq_one_of_gaugePhase_cast_of_isNormalTensor`), and TNLean's
  `MPSTensor.exists_eventually_linearIndependent_of_isNormal`
  gives the eventual linear independence.
* `LGT.MPS.isBNT_of_eventually_linearIndependent`: conversely, eventually linearly independent
  normal basis tensors are a BNT of any family of which each member is a phase and gauge
  transform of one of them.
* `LGT.MPS.hasBNTSectorData_iff_isBNT`, `LGT.MPS.isLeftCanonicalBNTPresentation_iff`: for a
  sector decomposition `B = ⊕_j ⊕_q μ_{j,q} B_j` with normal basis tensors, TNLean's eventual
  linear independence is the uniqueness of `def:BNT` for the normal tensors `B_j` of the copies,
  and TNLean's left-canonical presentation is a left-canonical BNT in the sense of the source.

Every basis tensor occurring in the expansion (`eq:BNTexpansion`, lines 430–432, with `r_j ≥ 1`) is
the reading of `def:BNT` in which the basis is that of the expansion; a basis tensor that occurs
nowhere is constrained by nothing in the definition. In a sector decomposition every basis tensor
has a positive number of copies, so the hypothesis holds there.

Source: Kull, Molnár, Zohar and Cirac, arXiv:1708.00362v2, `def:CF` (line 396), `def:BNT`
(line 424), `eq:BNTexpansion` (line 430), `prop:OrthogBNT` (line 1349); Cirac, Pérez-García,
Schuch and Verstraete, arXiv:1606.00608, lines 271–280 and Proposition 2.7 (lines 1136–1147).

## Main results

* `LGT.MPS.IsBNT.exists_eventually_linearIndependent` — uniqueness gives eventual linear
  independence.
* `LGT.MPS.isBNT_of_eventually_linearIndependent` — the converse.
* `LGT.MPS.hasBNTSectorData_iff_isBNT`, `LGT.MPS.isLeftCanonicalBNTPresentation_iff` — the
  comparison with TNLean's presentations.
-/

open MPTensor MPSTensor

namespace LGT

namespace MPS

variable {α : Type*}

/-- `A = e^{iφ} V⁻¹ B V` for an invertible `V` and a phase `e^{iφ}`, after identifying the bond
dimensions: the relation between a normal tensor of a canonical form and its basis tensor in
`def:BNT` of arXiv:1708.00362v2 (line 424). -/
def IsPhaseGaugeOf {D₁ D₂ : ℕ} (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂)) : Prop :=
  ∃ h : D₂ = D₁, UnitGaugePhaseEquiv (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) h) B) A

/-- **Basis of normal tensors**, Definition `def:BNT` of arXiv:1708.00362v2 (line 424). The
family `B` is a BNT of a tensor in canonical form whose normal tensors are the `A k` (`def:CF`,
line 396): every `B j` is normal, and for every `A k` there is a unique `j` with
`A_k = e^{iφ} V⁻¹ B_j V` for some invertible `V` and phase `e^{iφ}`. -/
structure IsBNT [Fintype α] {K J : Type*} {dA : K → ℕ} {dB : J → ℕ}
    (A : (k : K) → MPTensor α (Fin (dA k))) (B : (j : J) → MPTensor α (Fin (dB j))) : Prop where
  /-- The basis tensors are normal (`def:BNT`, line 425). -/
  basis_normal : ∀ j, IsNormalTensor (B j)
  /-- Every normal tensor of the canonical form is a phase and gauge transform of a unique basis
  tensor (`def:BNT`, lines 425–426). -/
  existsUnique : ∀ k, ∃! j, IsPhaseGaugeOf (A k) (B j)

/-- The relation `UnitGaugePhaseEquiv` is symmetric. -/
theorem unitGaugePhaseEquiv_symm {D : ℕ} {A B : MPTensor α (Fin D)}
    (h : UnitGaugePhaseEquiv A B) : UnitGaugePhaseEquiv B A := by
  obtain ⟨X, ζ, hζ, hX⟩ := h
  refine ⟨X⁻¹, star ζ, by rw [star_star, mul_comm, hζ], fun i ↦ ?_⟩
  rw [hX i, inv_inv, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm, hζ, one_smul]
  simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

/-- The relation `UnitGaugePhaseEquiv` is transitive. -/
theorem unitGaugePhaseEquiv_trans {D : ℕ} {A B C : MPTensor α (Fin D)}
    (h₁ : UnitGaugePhaseEquiv A B) (h₂ : UnitGaugePhaseEquiv B C) : UnitGaugePhaseEquiv A C := by
  obtain ⟨X, ζ, hζ, hX⟩ := h₁
  obtain ⟨Y, η, hη, hY⟩ := h₂
  refine ⟨Y * X, η * ζ, ?_, fun i ↦ ?_⟩
  · rw [star_mul', mul_mul_mul_comm, hη, hζ, one_mul]
  · rw [hY i, hX i, Matrix.mul_smul, Matrix.smul_mul, smul_smul, _root_.mul_inv_rev,
      Units.val_mul, Units.val_mul]
    simp only [Matrix.mul_assoc]

/-- Every tensor is a phase and gauge transform of itself. -/
theorem isPhaseGaugeOf_self {D : ℕ} (A : MPTensor α (Fin D)) : IsPhaseGaugeOf A A :=
  ⟨rfl, 1, 1, by simp, fun i ↦ by simp⟩

/-- Two basis tensors related to one normal tensor are gauge-phase equivalent. -/
theorem IsPhaseGaugeOf.gaugePhaseEquiv {D D₁ D₂ : ℕ} {A : MPTensor α (Fin D)}
    {B₁ : MPTensor α (Fin D₁)} {B₂ : MPTensor α (Fin D₂)} (h₁ : IsPhaseGaugeOf A B₁)
    (h₂ : IsPhaseGaugeOf A B₂) :
    ∃ h : D₁ = D₂, GaugePhaseEquiv (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) h) B₁) B₂ := by
  obtain ⟨rfl, h₁⟩ := h₁
  obtain ⟨rfl, h₂⟩ := h₂
  exact ⟨rfl, (unitGaugePhaseEquiv_trans h₁ (unitGaugePhaseEquiv_symm h₂)).toGaugePhaseEquiv⟩

/-- A normal tensor related to `B₁` is related to every `B₂` that is a phase and gauge
transform of `B₁`. -/
theorem IsPhaseGaugeOf.trans {D D₁ D₂ : ℕ} {A : MPTensor α (Fin D)} {B₁ : MPTensor α (Fin D₁)}
    {B₂ : MPTensor α (Fin D₂)} (h₁ : IsPhaseGaugeOf A B₁) (hdim : D₁ = D₂)
    (h₂ : UnitGaugePhaseEquiv (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) hdim) B₁) B₂) :
    IsPhaseGaugeOf A B₂ := by
  obtain ⟨rfl, h₁⟩ := h₁
  subst hdim
  exact ⟨rfl, unitGaugePhaseEquiv_trans (unitGaugePhaseEquiv_symm h₂) h₁⟩

/-- **A gauge and scalar relating two normal tensors carry a phase.** For normal tensors,
`GaugePhaseEquiv` (a nonzero scalar) is `UnitGaugePhaseEquiv` (a scalar of modulus one, the
phase `e^{iφ}` of `def:BNT`): `MPSTensor.norm_eq_one_of_gaugePhase_cast_of_isNormalTensor`.
Source: arXiv:1606.00608, lines 1081–1092. -/
theorem unitGaugePhaseEquiv_of_isNormalTensor [Fintype α] {D : ℕ} {A B : MPTensor α (Fin D)}
    (hA : IsNormalTensor A) (hB : IsNormalTensor B) (h : GaugePhaseEquiv A B) :
    UnitGaugePhaseEquiv A B := by
  obtain ⟨X, ζ, -, hX⟩ := h
  have hn : ‖ζ‖ = 1 := norm_eq_one_of_gaugePhase_cast_of_isNormalTensor hA hB rfl hX
  refine ⟨X, ζ, ?_, hX⟩
  rw [Complex.star_def, Complex.mul_conj', hn]
  simp

/-- Eventually linearly independent matrix product vectors of a family exclude gauge-phase
equivalent distinct members. Source: arXiv:1606.00608, Proposition 2.7 (lines 1138–1143). -/
theorem blocksNotGaugePhaseEquiv_of_eventually_linearIndependent {r : ℕ} {dB : Fin r → ℕ}
    {B : (j : Fin r) → MPTensor α (Fin (dB j))}
    (hli : ∃ N₀ : ℕ, ∀ N > N₀, LinearIndependent ℂ fun j ↦ mpvState (B j) N) :
    BlocksNotGaugePhaseEquiv B := by
  rintro j k hjk hdim ⟨X, ζ, -, hConj⟩
  obtain ⟨N₀, hLI⟩ := hli
  have hN := hLI (N₀ + 1) (by omega)
  refine (linearIndepOn_pair_iff _ hjk (hN.ne_zero j)).mp (hN.linearIndepOn {j, k})
    (ζ ^ (N₀ + 1)) ?_
  rw [mpvState, mpvState, ← map_smul]
  congr 1
  funext σ
  rw [Pi.smul_apply, smul_eq_mul, mpv_eq_pow_mul_of_gaugePhase _ _ X ζ hConj, mpv_cast_dim hdim]

variable [Fintype α] {K : Type*} {r : ℕ} {dA : K → ℕ} {dB : Fin r → ℕ}
  {A : (k : K) → MPTensor α (Fin (dA k))} {B : (j : Fin r) → MPTensor α (Fin (dB j))}

/-- **The uniqueness in `def:BNT` separates the basis.** If `B` is a BNT of the normal tensors
`A` and every basis tensor occurs in the expansion, distinct basis tensors are not related by a
gauge and a nonzero scalar. Source: arXiv:1708.00362v2, `def:BNT` (line 424) and
`eq:BNTexpansion` (line 430). -/
theorem IsBNT.blocksNotGaugePhaseEquiv (h : IsBNT A B)
    (hocc : ∀ j, ∃ k, IsPhaseGaugeOf (A k) (B j)) : BlocksNotGaugePhaseEquiv B := by
  intro j j' hne hdim hG
  obtain ⟨k, hk⟩ := hocc j
  have hU := unitGaugePhaseEquiv_of_isNormalTensor
    ((isNormalTensor_cast_iff hdim _).2 (h.basis_normal j)) (h.basis_normal j') hG
  exact hne ((h.existsUnique k).unique hk (hk.trans hdim hU))

/-- **Uniqueness in `def:BNT` gives eventual linear independence.** If `B` is a BNT of the
normal tensors `A` in the sense of arXiv:1708.00362v2 and every basis tensor occurs in the
expansion, the vectors `|ψ^N_{B_j}⟩` are linearly independent for all large `N`: TNLean's
`MPSTensor.HasBNTSectorData`. Source: arXiv:1708.00362v2, `def:BNT` (line 424), and the
linear independence it obtains from it by `prop:OrthogBNT` (line 1349); arXiv:1606.00608,
lines 1131–1134. -/
theorem IsBNT.exists_eventually_linearIndependent (h : IsBNT A B)
    (hocc : ∀ j, ∃ k, IsPhaseGaugeOf (A k) (B j)) :
    ∃ N₀ : ℕ, ∀ N > N₀, LinearIndependent ℂ fun j ↦ mpvState (B j) N :=
  have : ∀ j, NeZero (dB j) := fun j ↦ ⟨(h.basis_normal j).bondDim_ne_zero⟩
  exists_eventually_linearIndependent_of_isNormal B
    (fun j ↦ (h.basis_normal j).isNormal) (h.blocksNotGaugePhaseEquiv hocc)

/-- **Eventual linear independence gives the uniqueness in `def:BNT`.** Normal tensors `B` with
eventually linearly independent vectors `|ψ^N_{B_j}⟩` are a BNT of every family `A` each member
of which is a phase and gauge transform of some `B_j`. Source: arXiv:1708.00362v2, `def:BNT`
(line 424); arXiv:1606.00608, Proposition 2.7 (lines 1136–1147). -/
theorem isBNT_of_eventually_linearIndependent (hB : ∀ j, IsNormalTensor (B j))
    (hli : ∃ N₀ : ℕ, ∀ N > N₀, LinearIndependent ℂ fun j ↦ mpvState (B j) N)
    (hex : ∀ k, ∃ j, IsPhaseGaugeOf (A k) (B j)) : IsBNT A B where
  basis_normal := hB
  existsUnique k := by
    obtain ⟨j, hj⟩ := hex k
    refine ⟨j, hj, fun j' hj' ↦ ?_⟩
    by_contra hne
    obtain ⟨hdim, hG⟩ := hj'.gaugePhaseEquiv hj
    exact blocksNotGaugePhaseEquiv_of_eventually_linearIndependent hli j' j hne hdim hG

/-! ### Sector decompositions -/

/-- The normal tensors of the canonical form `⊕_j ⊕_q μ_{j,q} B_j` of a sector decomposition:
the copy `(j, q)` is `B_j`. Source: arXiv:1708.00362v2, `def:CF` (line 396) and
`eq:BNTexpansion` (line 430), with `V_{j,q} = 1`. -/
abbrev copyTensor (P : SectorDecomposition α) (p : Σ j, Fin (P.copies j)) :
    MPTensor α (Fin (P.basisDim p.1)) :=
  P.basis p.1

/-- **TNLean's eventual linear independence is the uniqueness of `def:BNT`.** For a sector
decomposition `⊕_j ⊕_q μ_{j,q} B_j` with normal basis tensors, the vectors `|ψ^N_{B_j}⟩` are
eventually linearly independent (`MPSTensor.HasBNTSectorData`) if and only if the `B_j` are a
BNT of the normal tensors of the copies in the sense of arXiv:1708.00362v2. Source:
arXiv:1708.00362v2, `def:BNT` (line 424) and `eq:BNTexpansion` (line 430); arXiv:1606.00608,
lines 271–280. -/
theorem hasBNTSectorData_iff_isBNT (P : SectorDecomposition α)
    (hP : ∀ j, IsNormalTensor (P.basis j)) :
    HasBNTSectorData P ↔ IsBNT (copyTensor P) P.basis :=
  ⟨fun h ↦ isBNT_of_eventually_linearIndependent hP h fun p ↦ ⟨p.1, isPhaseGaugeOf_self _⟩,
    fun h ↦ h.exists_eventually_linearIndependent fun j ↦
      ⟨⟨j, ⟨0, P.copies_pos j⟩⟩, isPhaseGaugeOf_self _⟩⟩

/-- **TNLean's left-canonical presentation is a left-canonical BNT of the source.** A sector
decomposition is a presentation of its tensor in left-canonical gauge
(`MPSTensor.IsLeftCanonicalBNTPresentation`, the hypothesis of the canonical-form theorems of
this library) if and only if it has a basis tensor, its basis tensors are left-canonical, and
they are a BNT of the normal tensors of the copies in the sense of `def:BNT` of
arXiv:1708.00362v2 (line 424). Source: arXiv:1708.00362v2, `def:CFII` (lines 404–406) and `def:BNT`
(line 424); arXiv:2011.12127, lines 1815–1837. -/
theorem isLeftCanonicalBNTPresentation_iff (P : SectorDecomposition α) :
    IsLeftCanonicalBNTPresentation P ↔
      0 < P.basisCount ∧ (∀ j, IsLeftCanonical (P.basis j)) ∧ IsBNT (copyTensor P) P.basis := by
  constructor
  · intro h
    exact ⟨h.basisCount_pos, h.basis_left_canonical,
      (hasBNTSectorData_iff_isBNT P h.basis_normal).1 h.eventually_li⟩
  · rintro ⟨hpos, hleft, hBNT⟩
    exact
      { basisCount_pos := hpos
        sameMPV₂Pos := fun _ _ _ ↦ rfl
        basis_normal := hBNT.basis_normal
        eventually_li := (hasBNTSectorData_iff_isBNT P hBNT.basis_normal).2 hBNT
        basis_left_canonical := hleft }

end MPS

end LGT
