/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.NormalComponents
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import LGTLean.States.PureGaugeSymmetry

/-!
# Matrix product states of a gauge field in canonical form with a local symmetry

Theorem 2 of Kull, Molnár, Zohar and Cirac, `thm:OnlyFieldGaugeGroup`, for a tensor in canonical
form with several blocks, `A = ⊕_j ⊕_q μ_{j,q} A_{j,q}` with copies
`A_{j,q} = e^{iφ_{j,q}} V_{j,q}⁻¹ B_j V_{j,q}` of a basis of normal tensors `B_j`
(`eq:BNTexpansion`, line 430). If `𝓡(g)` on one site and `𝓛(g)` on the next fix the matrix product
vectors of `A`, then every basis tensor transforms by its own virtual matrix,

* `𝓡(g) · B_j = B_j X_j(g)` and `𝓛(g) · B_j = X_j(g)⁻¹ B_j`,

and hence `𝓡(g) · A = A X(g)` and `𝓛(g) · A = X(g)⁻¹ A` with
`X(g) = ⊕_j ⊕_q V_{j,q}⁻¹ X_j(g) V_{j,q}` (`eq:XStruct1`, `copyVirtual`). Each `X_j` is a projective
representation with the multiplier of `𝓡`, so `X` is one too. The `X_j` are unitary when `𝓡(g)` is
unitary and the `B_j` are left-canonical, the trace preservation of canonical form II in which
`eq:BsBlockStructure` takes them; `X` is then similar to the unitary `⊕_j ⊕_q X_j`, and unitary
when the copies are left-canonical too (`LGTLean/States/BNTExpansionUnitary.lean`). For TNLean's
presentation `P.toTensor`, all `V_{j,q} = 1` and `X = ⊕_j ⊕_q X_j`.

The proof has two steps. First, the two-site identity `eq:RLB` holds block by block:
`(𝓡 · B_j)^i (𝓛 · B_j)^k = B_j^i B_j^k` for every `j`, by the separation of the basis tensors with
the pair of sites as the marked slot (`LGT.MPS.IsBNTExpansion.basis_sum_smul_evalWord_eq`). Second,
the normal case (`LGT.MPS.exists_gl_of_mul_eq_mul`) splits each two-site identity.

The source's proof of `thm:InvFieldTensor` instead applies Theorem 1 to the blocked tensor `BB`
("`BB` is in CF if `B` is in CF", line 1697), passes to the reversed pair `𝓛 ⊗ 𝓡` and invokes
`thm:GlobalSymmUnitary`, which is false as printed
(`docs/paper-gaps/kmzc17_global_symmetry_q_blocks.tex`), and then removes a block permutation
`Π` (line 1761). Here no permutation arises, also when some blocks have equal weights: the
source's claim that `Π` is trivial is correct for the local symmetry.

The weights are nonzero and there is a basis tensor, the library's conventions. See
`docs/paper-gaps/kmzc17_gauge_symmetry_normal.tex`. The hypotheses are otherwise weaker than the
source's: the invariance is required with `𝓡` on the first site and `𝓛` on the second only; the
representation property and unitarity are used only for the multiplier and the unitarity of `X`.

Source: Kull, Molnár, Zohar and Cirac, arXiv:1708.00362v2, `eq:BsBlockStructure`
(lines 840–845), Lemma `thm:InvFieldTensor` (line 1665, proof at lines 1696–1834), Theorem
`thm:OnlyFieldGaugeGroup` (line 848, `eq:XStruct1` at line 870, proof at lines 1838–1892) and
Lemma `lem:BAAAA_CFequ` (line 1367, proof at lines 1400–1443).

## Main results

* `LGT.MPS.IsBNTExpansion.basis_twist_mul_twist_eq_of_pair_invariant` — `eq:RLB` for every block.
* `LGT.MPS.IsBNTExpansion.copySum_exists_gl_of_pair_invariant` — Lemma `thm:InvFieldTensor`.
* `LGT.MPS.IsBNTExpansion.copySum_exists_projective_of_gauge_invariant` — Theorem
  `thm:OnlyFieldGaugeGroup`.
* `copySum_exists_unitary_projectiveRepresentation_of_gauge_invariant`, in the namespace
  `LGT.MPS.IsLeftCanonicalBNTExpansion` — the same with unitary `𝓡` and `X_j`.
* `LGT.MPS.toTensor_exists_unitary_projectiveRepresentation_of_gauge_invariant` — the same for
  TNLean's presentation, with `X = ⊕_j ⊕_q X_j` unitary.
-/

open Matrix

namespace LGT

namespace MPS

open MPTensor MPSTensor

variable {α : Type*} {P : SectorDecomposition α}

section Virtual

/-- **The virtual matrix `⊕_j ⊕_q V_{j,q}⁻¹ X_j V_{j,q}`** of a tensor in canonical form with gauges
`V_{j,q}`, when the basis tensor `B_j` has the virtual matrix `X_j`. Source: arXiv:1708.00362v2,
`eq:XStruct1` (line 870) in the gauge of `eq:BNTexpansion` (line 430). -/
noncomputable def copyVirtual (P : SectorDecomposition α)
    (V : (p : Σ j, Fin (P.copies j)) → GL (Fin (P.basisDim p.1)) ℂ)
    (X : (b : Fin P.basisCount) → GL (Fin (P.basisDim b)) ℂ) : GL (Fin P.totalDim) ℂ :=
  copyDiagonalGL P fun p ↦ (V p)⁻¹ * X p.1 * V p

/-- Without gauges the virtual matrix is `⊕_j ⊕_q X_j` (`eq:XStruct1`). -/
theorem copyVirtual_one (X : (b : Fin P.basisCount) → GL (Fin (P.basisDim b)) ℂ) :
    copyVirtual P (fun _ ↦ 1) X = copyDiagonalGL P fun p ↦ X p.1 := by
  simp only [copyVirtual, inv_one, one_mul, mul_one]

/-- The virtual matrix of a canonical form has the multipliers of its blocks. -/
theorem copyVirtual_mul (V : (p : Σ j, Fin (P.copies j)) → GL (Fin (P.basisDim p.1)) ℂ)
    {X X' X'' : (b : Fin P.basisCount) → GL (Fin (P.basisDim b)) ℂ} {c : ℂ}
    (h : ∀ b, (X b : Matrix (Fin (P.basisDim b)) (Fin (P.basisDim b)) ℂ) * X' b =
      c • (X'' b : Matrix (Fin (P.basisDim b)) (Fin (P.basisDim b)) ℂ)) :
    (copyVirtual P V X : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ) * copyVirtual P V X' =
      c • (copyVirtual P V X'' : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ) := by
  simp only [copyVirtual, coe_copyDiagonalGL, copyDiagonal_mul, ← copyDiagonal_smul]
  congr 1
  funext p
  simp only [Units.val_mul, Matrix.mul_assoc, Units.mul_inv_cancel_left]
  rw [← Matrix.mul_smul, ← Matrix.smul_mul, ← h p.1]
  simp only [Matrix.mul_assoc]

/-- **The virtual representation `X(g) = ⊕_j ⊕_q V_{j,q}⁻¹ X_j(g) V_{j,q}`** of a canonical form,
for projective representations `X_j` with one multiplier. Source: arXiv:1708.00362v2,
`eq:XStruct1` (line 870) and `eq:BNTexpansion` (line 430). -/
noncomputable def copyRepresentation (P : SectorDecomposition α) {G : Type} [Group G]
    {γ : ScalarCocycle G}
    (V : (p : Σ j, Fin (P.copies j)) → GL (Fin (P.basisDim p.1)) ℂ)
    (X : (b : Fin P.basisCount) → ProjectiveRepresentation (D := P.basisDim b) γ) :
    ProjectiveRepresentation (D := P.totalDim) γ :=
  ⟨fun g ↦ copyVirtual P V fun b ↦ (X b).X g,
    fun g h ↦ copyVirtual_mul V fun b ↦ (X b).map_mul g h⟩

/-- **`⊕_j ⊕_q Y_{j,q}` is unitary when every `Y_{j,q}` is.** Source: arXiv:1708.00362v2,
`eq:XStruct1` (line 870) in the gauge of `eq:BNTexpansion` (line 430). -/
theorem copyDiagonal_mem_unitaryGroup
    (Y : (p : Σ j, Fin (P.copies j)) → Matrix (Fin (P.basisDim p.1)) (Fin (P.basisDim p.1)) ℂ)
    (hY : ∀ p, Y p ∈ unitaryGroup (Fin (P.basisDim p.1)) ℂ) :
    copyDiagonal P Y ∈ unitaryGroup (Fin P.totalDim) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, copyDiagonal_conjTranspose, copyDiagonal_mul]
  have hu : ∀ p, (Y p)ᴴ * Y p = 1 := fun p ↦ by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp (hY p)
  simp only [hu, copyDiagonal_one]

end Virtual

variable [Fintype α]

/-- **The virtual form is covariant under a phase and a change of basis of the bond space**: if `B`
transforms by `X = T' Z T` with `T T' = 1` and `T' T = 1`, then `ζ T B T'` transforms by `Z`. The
two bond spaces may have different index types. Source: arXiv:1708.00362v2, `eq:BNTexpansion`
(line 430) and `rem:Xfreedom` (lines 962–968). -/
theorem TransformsBy.similar {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {R L : Matrix α α ℂ} {A : α → Matrix m m ℂ} {B : α → Matrix n n ℂ} {X : GL n ℂ} {Z : GL m ℂ}
    (h : TransformsBy R L B X X) {T : Matrix m n ℂ} {T' : Matrix n m ℂ} (hTT' : T * T' = 1)
    (hT'T : T' * T = 1) (hX : (X : Matrix n n ℂ) = T' * (Z : Matrix m m ℂ) * T) (ζ : ℂ)
    (hA : ∀ i, A i = ζ • (T * B i * T')) : TransformsBy R L A Z Z := by
  have hs : ∀ (M : Matrix α α ℂ) i, ∑ j, M i j • A j = ζ • (T * (∑ j, M i j • B j) * T') :=
    fun M i ↦ by simp only [hA, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum, Matrix.mul_smul,
      Matrix.smul_mul, smul_comm (M i _) ζ]
  have hX' : (↑X⁻¹ : Matrix n n ℂ) = T' * (↑Z⁻¹ : Matrix m m ℂ) * T := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    calc (X : Matrix n n ℂ) * (T' * (↑Z⁻¹ : Matrix m m ℂ) * T)
        = T' * (Z : Matrix m m ℂ) * (T * T') * (↑Z⁻¹ : Matrix m m ℂ) * T := by
          rw [hX]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hTT', Matrix.mul_one, Matrix.mul_assoc T', Units.mul_inv, Matrix.mul_one, hT'T]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [hs, h.right, hX, hA, Matrix.smul_mul]
    simp only [Matrix.mul_assoc, hTT', Matrix.mul_one]
  · rw [hs, h.left, hX', hA, Matrix.mul_smul]
    simp only [← Matrix.mul_assoc, hTT', Matrix.one_mul]

/-- **The virtual form is covariant under a phase and a gauge** (`eq:BNTexpansion`): if `B`
transforms by `X`, then `ζ V⁻¹ B V` transforms by `V⁻¹ X V`. -/
theorem TransformsBy.phase_conj {D : ℕ} {R L : Matrix α α ℂ} {A B : MPTensor α (Fin D)}
    {X : GL (Fin D) ℂ} (h : TransformsBy R L B X X) (V : GL (Fin D) ℂ) (ζ : ℂ)
    (hA : ∀ i, A i = ζ • ((↑V⁻¹ : Matrix _ _ ℂ) * B i * (V : Matrix _ _ ℂ))) :
    TransformsBy R L A (V⁻¹ * X * V) (V⁻¹ * X * V : GL (Fin D) ℂ) :=
  h.similar V.inv_mul V.mul_inv (by simp [Matrix.mul_assoc]) ζ hA

variable {A : (p : Σ j, Fin (P.copies j)) → MPTensor α (Fin (P.basisDim p.1))}
  {V : (p : Σ j, Fin (P.copies j)) → GL (Fin (P.basisDim p.1)) ℂ}
  {ζ : (Σ j, Fin (P.copies j)) → ℂ}

/-- **Assembling the virtual matrix of a canonical form from its blocks**: if every basis tensor
transforms by `X_j`, then `A = ⊕_j ⊕_q μ_{j,q} ζ_{j,q} V_{j,q}⁻¹ B_j V_{j,q}` transforms by
`⊕_j ⊕_q V_{j,q}⁻¹ X_j V_{j,q}`. Source: arXiv:1708.00362v2, `eq:XStruct1` (line 870) and
`eq:BNTexpansion` (line 430). -/
theorem IsCopyGauge.transformsBy (hA : IsCopyGauge P A V ζ) {R L : Matrix α α ℂ}
    {X : (b : Fin P.basisCount) → GL (Fin (P.basisDim b)) ℂ}
    (h : ∀ b, TransformsBy R L (P.basis b) (X b) (X b)) :
    TransformsBy R L (copySum P A) (copyVirtual P V X) (copyVirtual P V X) where
  right i := sum_smul_copySum_eq_mul_copyDiagonal R _
    (fun p ↦ ((h p.1).phase_conj (V p) (ζ p) (hA.eq p)).right) i
  left i := sum_smul_copySum_eq_copyDiagonal_mul L _
    (fun p ↦ ((h p.1).phase_conj (V p) (ζ p) (hA.eq p)).left) i

namespace IsBNTExpansion

/-- **The two-site identity `eq:RLB` for every block.** If `𝓡` on the first site and `𝓛` on the
second fix the matrix product vector of a tensor in canonical form on the chain of `n + 2` sites
for every `n`, then `(𝓡 · B_j)^i (𝓛 · B_j)^k = B_j^i B_j^k` for every basis tensor `B_j`. Source:
arXiv:1708.00362v2, `eq:RLB` (line 1698), `lem:BAAAA_CFequ` (lines 1400–1443) and
`eq:BNTexpansion` (line 430). -/
theorem basis_twist_mul_twist_eq_of_pair_invariant (hE : IsBNTExpansion P A)
    {R L : Matrix α α ℂ} (h : ∀ n, PairInvariant R L (copySum P A) n)
    (b : Fin P.basisCount) (i k : α) :
    (∑ j, R i j • P.basis b j) * (∑ l, L k l • P.basis b l) = P.basis b i * P.basis b k := by
  have key := hE.basis_sum_smul_evalWord_eq (fun p : α × α ↦ R i p.1 * L k p.2)
    (fun p ↦ [p.1, p.2]) (fun _ ↦ rfl) [i, k] rfl (fun n w ↦ by
      simpa only [mpv_eq, coeff_eq, List.ofFn_cons, List.cons_append, List.nil_append,
        Fintype.sum_prod_type] using h n i k w) b
  simp only [Kraus.evalWord, Matrix.mul_one, Fintype.sum_prod_type] at key
  rw [← key, Finset.sum_mul]
  simp only [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]

/-- The words of one positive length of every basis tensor span all matrices. -/
theorem exists_basis_isNBlkInjective (hE : IsBNTExpansion P A) (b : Fin P.basisCount) :
    ∃ N, Kraus.IsNBlkInjective (P.basis b) (N + 1) := by
  have hn := hE.isBNT.basis_normal b
  letI : NeZero (P.basisDim b) := ⟨hn.bondDim_ne_zero⟩
  have hp : P.basisDim b ^ 4 ≠ 0 := pow_ne_zero _ hn.bondDim_ne_zero
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero hp
  refine ⟨N, ?_⟩
  rw [← Nat.succ_eq_add_one, ← hN]
  exact isNBlkInjective_pow_four_of_isNormal _ hn.isNormal

/-- **Lemma `thm:InvFieldTensor` for a canonical form.** If `𝓡 ⊗ 𝓛` on two neighbouring sites
fixes the matrix product vectors of `A = ⊕_j ⊕_q μ_{j,q} ζ_{j,q} V_{j,q}⁻¹ B_j V_{j,q}`, then
`𝓡 · B_j = B_j X_j`, `𝓛 · B_j = X_j⁻¹ B_j`, and `𝓡 · A = A X`, `𝓛 · A = X⁻¹ A` with
`X = ⊕_j ⊕_q V_{j,q}⁻¹ X_j V_{j,q}`. No unitarity is used. The source writes `X = ⊕_j ⊕_q x_j X_j`
with phases `x_j`; here they are absorbed into `X_j`. Source: arXiv:1708.00362v2,
`thm:InvFieldTensor` (line 1665), `eq:BLRTransformation` and `eq:BNTexpansion` (line 430). -/
theorem copySum_exists_gl_of_pair_invariant (hE : IsBNTExpansion P A) (hA : IsCopyGauge P A V ζ)
    {R L : Matrix α α ℂ} (h : ∀ n, PairInvariant R L (copySum P A) n) :
    ∃ X : (b : Fin P.basisCount) → GL (Fin (P.basisDim b)) ℂ,
      (∀ b, TransformsBy R L (P.basis b) (X b) (X b)) ∧
        TransformsBy R L (copySum P A) (copyVirtual P V X) (copyVirtual P V X) := by
  choose N hN using hE.exists_basis_isNBlkInjective
  choose X hXR hXL using fun b ↦ exists_gl_of_mul_eq_mul (hN b)
    (hE.basis_twist_mul_twist_eq_of_pair_invariant h b)
  have hX : ∀ b, TransformsBy R L (P.basis b) (X b) (X b) := fun b ↦ ⟨hXR b, hXL b⟩
  exact ⟨X, hX, hA.transformsBy hX⟩

/-- **Theorem `thm:OnlyFieldGaugeGroup` for a canonical form.** Let `𝓡` have multiplier `γ` and
let `𝓡(g) ⊗ 𝓛(g)` on two neighbouring sites fix the matrix product vectors of
`A = ⊕_j ⊕_q μ_{j,q} ζ_{j,q} V_{j,q}⁻¹ B_j V_{j,q}` for every `g`. Then every basis tensor
transforms by a projective representation `X_j` with multiplier `γ`, and `𝓡(g) · A = A X(g)`,
`𝓛(g) · A = X(g)⁻¹ A` (`eq:BLRTGroupransformation`) with `X(g) = ⊕_j ⊕_q V_{j,q}⁻¹ X_j(g) V_{j,q}`
(`eq:XStruct1`), which has the multiplier `γ`. Source: arXiv:1708.00362v2,
`thm:OnlyFieldGaugeGroup` (line 848), the multiplier computation at lines 1859–1891, and
`eq:BNTexpansion` (line 430). -/
theorem copySum_exists_projective_of_gauge_invariant (hE : IsBNTExpansion P A)
    (hA : IsCopyGauge P A V ζ) {G : Type*} [Group G] (γ : G × G → ℂ) {R L : G → Matrix α α ℂ}
    (hR : ∀ g h, R g * R h = γ (g, h) • R (g * h))
    (hsym : ∀ g n, PairInvariant (R g) (L g) (copySum P A) n) :
    ∃ X : G → (b : Fin P.basisCount) → GL (Fin (P.basisDim b)) ℂ,
      (∀ g b, TransformsBy (R g) (L g) (P.basis b) (X g b) (X g b)) ∧
      (∀ g h b, (X g b : Matrix (Fin (P.basisDim b)) (Fin (P.basisDim b)) ℂ) * X h b =
        γ (g, h) • (X (g * h) b : Matrix (Fin (P.basisDim b)) (Fin (P.basisDim b)) ℂ)) ∧
      (∀ g, TransformsBy (R g) (L g) (copySum P A) (copyVirtual P V (X g))
        (copyVirtual P V (X g))) ∧
      ∀ g h, (copyVirtual P V (X g) : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ) *
          copyVirtual P V (X h) =
        γ (g, h) • (copyVirtual P V (X (g * h)) : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ) := by
  choose N hN using hE.exists_basis_isNBlkInjective
  choose X hX hXA using fun g ↦ hE.copySum_exists_gl_of_pair_invariant hA (hsym g)
  have hmul : ∀ g h b, (X g b : Matrix (Fin (P.basisDim b)) (Fin (P.basisDim b)) ℂ) * X h b =
      γ (g, h) • (X (g * h) b : Matrix (Fin (P.basisDim b)) (Fin (P.basisDim b)) ℂ) :=
    fun g h b ↦ eq_of_forall_letter_mul_eq (hN b)
      (mul_mul_eq_of_twist_mul (hR g h) (hX g b).right (hX h b).right (hX _ b).right)
  exact ⟨X, hX, hmul, hXA, fun g h ↦ copyVirtual_mul V (hmul g h)⟩

end IsBNTExpansion

variable [DecidableEq α] {G : Type} [Group G]

/-- The virtual matrix of a left-canonical tensor is unitary when `𝓡` is. Source:
arXiv:1708.00362v2, `thm:InvFieldTensor` ("`X` is a unitary matrix", line 1693), `def:CFII` (line
404). -/
theorem TransformsBy.mem_unitaryGroup {D : ℕ} {R L : Matrix α α ℂ} {B : MPTensor α (Fin D)}
    {X : GL (Fin D) ℂ} (h : TransformsBy R L B X X) (hB : IsLeftCanonical B)
    (hR : R ∈ unitaryGroup α ℂ) : (X : Matrix (Fin D) (Fin D) ℂ) ∈ unitaryGroup (Fin D) ℂ := by
  have hTP : ∑ i, (B i)ᴴ * B i = 1 := hB
  exact mem_unitaryGroup_of_twist_eq (S := 1) hR one_ne_zero
    (by rw [one_smul]; simpa only [Matrix.mul_one] using hTP) h.right

namespace IsLeftCanonicalBNTExpansion

/-- **Theorem `thm:OnlyFieldGaugeGroup` for a canonical form, with unitarity.** For a unitary
projective representation `𝓡` with multiplier `γ` and any `𝓛` such that `𝓡(g) ⊗ 𝓛(g)` on two
neighbouring sites fixes the matrix product vectors of
`A = ⊕_j ⊕_q μ_{j,q} ζ_{j,q} V_{j,q}⁻¹ B_j V_{j,q}`, with left-canonical `B_j`, every basis tensor
transforms by a unitary projective representation `X_j` with multiplier `γ`, and `A` by the
projective representation `X(g) = ⊕_j ⊕_q V_{j,q}⁻¹ X_j(g) V_{j,q}`. `X(g)` is similar to the
unitary `⊕_j ⊕_q X_j(g)`; it is unitary when the gauges are. Source: arXiv:1708.00362v2,
`thm:OnlyFieldGaugeGroup` (line 848; the projective representations of the source are unitary,
lines 459–463), `def:CFII` (line 404) and `eq:BNTexpansion` (line 430). -/
theorem copySum_exists_unitary_projectiveRepresentation_of_gauge_invariant
    (hE : IsLeftCanonicalBNTExpansion P A) (hA : IsCopyGauge P A V ζ) (γ : ScalarCocycle G)
    {R L : G → Matrix α α ℂ} (hR : ∀ g h, R g * R h = (γ (g, h) : ℂ) • R (g * h))
    (hRu : ∀ g, R g ∈ Matrix.unitaryGroup α ℂ)
    (hsym : ∀ g n, PairInvariant (R g) (L g) (copySum P A) n) :
    ∃ X : (b : Fin P.basisCount) → ProjectiveRepresentation (D := P.basisDim b) γ,
      (∀ b g, TransformsBy (R g) (L g) (P.basis b) ((X b).X g) ((X b).X g)) ∧
      (∀ b g, ((X b).X g : Matrix _ _ ℂ) ∈ Matrix.unitaryGroup (Fin (P.basisDim b)) ℂ) ∧
      ∀ g, TransformsBy (R g) (L g) (copySum P A) ((copyRepresentation P V X).X g)
        ((copyRepresentation P V X).X g) := by
  obtain ⟨X, hX, hmul, hXA, -⟩ :=
    hE.copySum_exists_projective_of_gauge_invariant hA (fun p ↦ (γ p : ℂ)) hR hsym
  exact ⟨fun b ↦ ⟨fun g ↦ X g b, fun g h ↦ hmul g h b⟩, fun b g ↦ hX g b,
    fun b g ↦ (hX g b).mem_unitaryGroup (hE.basis_left_canonical b) (hRu g), hXA⟩

end IsLeftCanonicalBNTExpansion

/-- **Theorem `thm:OnlyFieldGaugeGroup` for `B = ⊕_j ⊕_q μ_{j,q} B_j`** (`eq:BsBlockStructure`),
TNLean's left-canonical presentation. For a unitary projective representation `𝓡` with multiplier
`γ` and any `𝓛` such that `𝓡(g) ⊗ 𝓛(g)` on two neighbouring sites fixes the matrix product vectors,
every block transforms by a unitary projective representation `X_j` with multiplier `γ`, and
`X(g) = ⊕_j ⊕_q X_j(g)` is a unitary projective representation with multiplier `γ` with
`𝓡(g) · B = B X(g)` and `𝓛(g) · B = X(g)⁻¹ B`. Source: arXiv:1708.00362v2,
`thm:OnlyFieldGaugeGroup`, line 848, `eq:XStruct1`, line 870. -/
theorem toTensor_exists_unitary_projectiveRepresentation_of_gauge_invariant
    (hCF : IsLeftCanonicalBNTPresentation P) (γ : ScalarCocycle G)
    {R L : G → Matrix α α ℂ} (hR : ∀ g h, R g * R h = (γ (g, h) : ℂ) • R (g * h))
    (hRu : ∀ g, R g ∈ Matrix.unitaryGroup α ℂ)
    (hsym : ∀ g n, PairInvariant (R g) (L g) P.toTensor n) :
    ∃ (X : (b : Fin P.basisCount) → ProjectiveRepresentation (D := P.basisDim b) γ)
      (Y : ProjectiveRepresentation (D := P.totalDim) γ),
      (∀ b g, TransformsBy (R g) (L g) (P.basis b) ((X b).X g) ((X b).X g)) ∧
      (∀ b g, ((X b).X g : Matrix _ _ ℂ) ∈ Matrix.unitaryGroup (Fin (P.basisDim b)) ℂ) ∧
      (∀ g, Y.X g = copyDiagonalGL P fun p ↦ (X p.1).X g) ∧
      (∀ g, TransformsBy (R g) (L g) P.toTensor (Y.X g) (Y.X g)) ∧
      ∀ g, (Y.X g : Matrix _ _ ℂ) ∈ Matrix.unitaryGroup (Fin P.totalDim) ℂ := by
  obtain ⟨X, hX, hXu, hY⟩ := (isLeftCanonicalBNTExpansion_copyTensor hCF)
    |>.copySum_exists_unitary_projectiveRepresentation_of_gauge_invariant
      (isCopyGauge_copyTensor P) γ hR hRu hsym
  have hYX : ∀ g, (copyRepresentation P (fun _ ↦ 1) X).X g =
      copyDiagonalGL P fun p ↦ (X p.1).X g :=
    fun g ↦ copyVirtual_one (P := P) fun b ↦ (X b).X g
  refine ⟨X, copyRepresentation P (fun _ ↦ 1) X, hX, hXu, hYX, hY, fun g ↦ ?_⟩
  rw [hYX, coe_copyDiagonalGL]
  exact copyDiagonal_mem_unitaryGroup _ fun p ↦ hXu p.1 g

end MPS

end LGT
