/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PureGaugeSymmetryCF
import QICLean.Channel.Irreducible.AdjointFamily
import QICLean.Channel.Peripheral.Irreducible.AbstractEigenvectors

/-!
# Canonical form II fixes the gauges up to unitaries, and the virtual action is unitary

Kull, Molnár, Zohar and Cirac write a tensor in canonical form in a basis of normal tensors with a
gauge on every copy (`eq:BNTexpansion`, line 433),

  `A^i = ⊕_j ⊕_q μ_{j,q} A_{j,q}^i`,  `A_{j,q} = e^{iφ_{j,q}} V_{j,q}⁻¹ A_j V_{j,q}`,

and take the gauge-field tensor of Theorem `thm:OnlyFieldGaugeGroup` in canonical form II
(`def:CFII`, line 404): the transfer map `E_{A_k}(·) = Σ_i A_k^i · (A_k^i)†` of every normal tensor
`A_k` of the expansion `eq:NTexpansion` (line 399) is trace preserving, `Σ_i (A_k^i)† A_k^i = 1`.
In `eq:BsBlockStructure` (lines 840–845) the source writes this tensor with all `V_{j,q} = 1`.

`LGTLean/States/BNTExpansion.lean` reduces the expansion to TNLean's left-canonical presentation
by the block-diagonal gauge `⊕_j ⊕_q V_{j,q}`, and `LGTLean/States/PureGaugeSymmetryCF.lean`
derives Theorem 2 for it with the virtual action `X = ⊕_j ⊕_q V_{j,q}⁻¹ X_j V_{j,q}`: there only the
basis tensors are left-canonical, the gauges are arbitrary, and `X` is only similar to the unitary
`⊕_j ⊕_q X_j`. This file adds the trace preservation of canonical form II for the copies
`A_{j,q}` and proves:

* the gauges are unitary up to a positive scalar: if `B` is normal and left-canonical and
  `A = ζ V⁻¹ B V` with `|ζ| = 1` is left-canonical, then `(V⁻¹)† V⁻¹` is a fixed point of the
  unital adjoint map `M ↦ Σ_i (B^i)† M B^i`, which is irreducible, so it is scalar (Wolf
  Theorem 6.6) and `V† V = c · 1` with `c > 0`;
* hence the gauges can be chosen unitary (`V_{j,q} / √c`), the copies are unitary conjugates of
  the basis tensors, and the source's `V_{j,q} = 1` is reached by a unitary block-diagonal gauge;
* the whole virtual action `X(g) = ⊕_j ⊕_q V_{j,q}⁻¹ X_j(g) V_{j,q}` is unitary, in every gauge
  of the expansion and not only after the choice of unitary gauges: each block is the virtual
  action of the left-canonical copy `A_{j,q}` under the unitary `𝓡(g)`.

So, with the source's hypotheses, `X` is unitary as `thm:InvFieldTensor` (line 1665) and
`thm:OnlyFieldGaugeGroup` (line 848, projective representations unitary by lines 457–463) state.
The positive diagonal fixed point of canonical form II is not used. Without the trace preservation
of the copies the conclusion fails: for one block and one copy, `A = V⁻¹ B V` with `B` normal and
left-canonical and `V` not proportional to a unitary is in canonical form but not in canonical
form II, and its virtual action `V⁻¹ X_1 V` need not be unitary when `X_1` is not scalar.
`LGT.MPS.NonUnitaryGauge.not_forall_exists_unitary_of_gauge_invariant` and
`LGT.MPS.NonUnitaryGauge.not_forall_exists_unitary_of_pair_invariant`
(`LGTLean/Examples/MPS/NonUnitaryGauge.lean`) refute the two theorems below without `hA`, with
`B = ½ (1, σˣ, σᶻ, σᶻσˣ)`, `V = diag(1, 2)` and `X_1 = σˣ`: no virtual action of the copy is
unitary.

`copyDiagonal_mem_unitaryGroup` mentions no gauge theory; it belongs in TNLean with
`LGT.MPS.copyDiagonal`. `eq_smul_one_of_sum_conjTranspose_mul_mul_eq` belongs in QICLean, next to
`SchwarzMap.fixed_eq_scalar_of_irreducible_unital`.

Source: Kull, Molnár, Zohar and Cirac, arXiv:1708.00362v2, `def:CF` (line 396), `def:CFII`
(lines 404–406), `def:BNT` (line 424), `eq:BNTexpansion` (line 433), `eq:BsBlockStructure`
(lines 840–845), Theorem `thm:OnlyFieldGaugeGroup` (line 848, `eq:XStruct1` at line 870) and
Lemma `thm:InvFieldTensor` (lines 1665–1693).

## Main results

* `LGT.MPS.eq_smul_one_of_sum_conjTranspose_mul_mul_eq` — a fixed point of the adjoint transfer
  map of a normal left-canonical tensor is scalar.
* `LGT.MPS.exists_conjTranspose_mul_self_eq_smul_one_of_isLeftCanonical` — a gauge between two
  left-canonical tensors, one of them normal, is a positive multiple of a unitary.
* `LGT.MPS.IsLeftCanonicalBNTExpansion.exists_unitary_gauge_phase` — in canonical form II the
  gauges `V_{j,q}` of `eq:BNTexpansion` can be chosen unitary.
* `LGT.MPS.IsLeftCanonicalBNTExpansion.copySum_exists_unitary_of_pair_invariant` — Lemma
  `thm:InvFieldTensor` for a canonical form II with gauges, with `X = ⊕_j ⊕_q V_{j,q}⁻¹ X_j V_{j,q}`
  unitary and the `V_{j,q}` unitary.
* `LGT.MPS.IsLeftCanonicalBNTExpansion.copySum_exists_unitary_of_gauge_invariant` —
  Theorem `thm:OnlyFieldGaugeGroup` for a canonical form II with gauges: `X(g)` a unitary
  projective representation, with unitary gauges.
-/

open Matrix MPTensor MPSTensor

open scoped ComplexOrder

namespace LGT

namespace MPS

section Gauge

variable {α : Type*} [Fintype α] {D : ℕ}

/-- **The adjoint transfer map of a normal left-canonical tensor has only scalar fixed points.**
If `B` is normal and `Σ_i (B^i)† B^i = 1`, the map `M ↦ Σ_i (B^i)† M B^i` is unital and
irreducible, so `Σ_i (B^i)† M B^i = M` forces `M = c · 1` (Wolf Theorem 6.6). This is the input
that makes canonical form II (arXiv:1708.00362v2, `def:CFII`, lines 404–406) determine the gauge
of a normal block up to a unitary. -/
theorem eq_smul_one_of_sum_conjTranspose_mul_mul_eq {B : MPTensor α (Fin D)}
    (hB : IsNormalTensor B) (hLC : IsLeftCanonical B) {M : Matrix (Fin D) (Fin D) ℂ}
    (hM : ∑ i, (B i)ᴴ * M * B i = M) : ∃ c : ℂ, M = c • 1 := by
  have : NeZero D := ⟨hB.bondDim_ne_zero⟩
  refine SchwarzMap.fixed_eq_scalar_of_irreducible_unital (Kraus.mapLM fun i ↦ (B i)ᴴ)
    (Kraus.isPositiveMap_mapLM _) ?_ ?_ ?_
  · have h : ∑ i, (B i)ᴴ * B i = 1 := hLC
    simpa only [Kraus.mapLM_apply, Kraus.map, conjTranspose_conjTranspose, Matrix.mul_one] using h
  · exact Kraus.isIrreducibleMap_mapLM_conjTranspose B
      (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily B hB.no_invariant_proj)
  · simpa only [Kraus.mapLM_apply, Kraus.map, conjTranspose_conjTranspose] using hM

/-- **Canonical form II fixes a gauge up to a unitary.** Let `B` be normal with
`Σ_i (B^i)† B^i = 1`, and let `A = ζ V⁻¹ B V` with `|ζ| = 1` (a copy of `B` in the sense of
`def:BNT`) also satisfy `Σ_i (A^i)† A^i = 1`. Then `V† V = c · 1` with `c > 0`: `V` is `√c` times
a unitary. Source: arXiv:1708.00362v2, `def:CFII` (lines 404–406), `def:BNT` (line 424) and
`eq:BNTexpansion` (line 433). -/
theorem exists_conjTranspose_mul_self_eq_smul_one_of_isLeftCanonical {A B : MPTensor α (Fin D)}
    (hB : IsNormalTensor B) (hBLC : IsLeftCanonical B) (hALC : IsLeftCanonical A)
    (V : GL (Fin D) ℂ) (ζ : ℂ) (hζ : ζ * star ζ = 1)
    (hA : ∀ i, A i = ζ • ((↑V⁻¹ : Matrix _ _ ℂ) * B i * (V : Matrix _ _ ℂ))) :
    ∃ c : ℝ, 0 < c ∧ (V : Matrix (Fin D) (Fin D) ℂ)ᴴ * V = (c : ℂ) • 1 := by
  have : NeZero D := ⟨hB.bondDim_ne_zero⟩
  set W : Matrix (Fin D) (Fin D) ℂ := ↑V⁻¹ with hWdef
  set U : Matrix (Fin D) (Fin D) ℂ := ↑V with hUdef
  have hWU : W * U = 1 := Units.inv_mul V
  have hUW : U * W = 1 := Units.mul_inv V
  have hsum : Uᴴ * (∑ i, (B i)ᴴ * (Wᴴ * W) * B i) * U = 1 := by
    have h1 : ∑ i, (A i)ᴴ * A i = 1 := hALC
    rw [← h1, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hA i]
    simp only [conjTranspose_smul, conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hζ, one_smul, Matrix.mul_assoc]
  have hfix : ∑ i, (B i)ᴴ * (Wᴴ * W) * B i = Wᴴ * W := by
    have hWU' : Wᴴ * Uᴴ = 1 := by rw [← conjTranspose_mul, hUW, conjTranspose_one]
    calc ∑ i, (B i)ᴴ * (Wᴴ * W) * B i
        = (Wᴴ * Uᴴ) * (∑ i, (B i)ᴴ * (Wᴴ * W) * B i) * (U * W) := by
          rw [hWU', hUW, Matrix.one_mul, Matrix.mul_one]
      _ = Wᴴ * (Uᴴ * (∑ i, (B i)ᴴ * (Wᴴ * W) * B i) * U) * W := by
          simp only [Matrix.mul_assoc]
      _ = Wᴴ * W := by rw [hsum, Matrix.mul_one]
  obtain ⟨c, hc⟩ := eq_smul_one_of_sum_conjTranspose_mul_mul_eq hB hBLC hfix
  have hcU : c • (Uᴴ * U) = 1 := by
    have h2 : Uᴴ * (Wᴴ * W) * U = 1 := by
      calc Uᴴ * (Wᴴ * W) * U = (W * U)ᴴ * (W * U) := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hWU, conjTranspose_one, Matrix.one_mul]
    rwa [hc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at h2
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hcU
    exact zero_ne_one hcU
  have hUU : Uᴴ * U = c⁻¹ • 1 := by
    rw [← hcU, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have hnn : 0 ≤ c⁻¹ := by
    have h0 := (posSemidef_conjTranspose_mul_self U).diag_nonneg (i := 0)
    rwa [hUU, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at h0
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp hnn
  have hreal : ((c⁻¹.re : ℝ) : ℂ) = c⁻¹ := Complex.ext rfl (by simpa using him)
  refine ⟨c⁻¹.re, lt_of_le_of_ne hre fun h ↦ ?_, by rw [hreal, hUU]⟩
  exact inv_ne_zero hc0 (by rw [← hreal, ← h, Complex.ofReal_zero])

/-- **A positive multiple of a unitary can be rescaled to a unitary with the same conjugation.**
If `V† V = c · 1` with `c > 0`, then `U = V / √c` is unitary and `U⁻¹ M U = V⁻¹ M V` for every
`M`: the gauge of a copy in `eq:BNTexpansion` (arXiv:1708.00362v2, line 433) can be taken
unitary. -/
theorem exists_unitary_conj_eq_of_conjTranspose_mul_self_eq_smul_one (V : GL (Fin D) ℂ) {c : ℝ}
    (hc : 0 < c) (hV : (V : Matrix (Fin D) (Fin D) ℂ)ᴴ * V = (c : ℂ) • 1) :
    ∃ U : GL (Fin D) ℂ, (U : Matrix (Fin D) (Fin D) ℂ) ∈ unitaryGroup (Fin D) ℂ ∧
      ∀ M : Matrix (Fin D) (Fin D) ℂ,
        (↑U⁻¹ : Matrix _ _ ℂ) * M * (U : Matrix _ _ ℂ) =
          (↑V⁻¹ : Matrix (Fin D) (Fin D) ℂ) * M * (V : Matrix (Fin D) (Fin D) ℂ) := by
  set t : ℂ := (((Real.sqrt c)⁻¹ : ℝ) : ℂ) with htdef
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have ht : t ≠ 0 := by
    rw [htdef, Complex.ofReal_ne_zero]
    exact inv_ne_zero hs.ne'
  have htt : star t * t * (c : ℂ) = 1 := by
    have hr : (Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹ * c = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt hc.le, inv_mul_cancel₀ hc.ne']
    rw [htdef, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, hr, Complex.ofReal_one]
  refine ⟨⟨t • (V : Matrix (Fin D) (Fin D) ℂ), t⁻¹ • (↑V⁻¹ : Matrix (Fin D) (Fin D) ℂ), ?_, ?_⟩,
    ?_, fun M ↦ ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ht, one_smul, Units.mul_inv]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ht, one_smul, Units.inv_mul]
  · rw [mem_unitaryGroup_iff']
    change star (t • (V : Matrix (Fin D) (Fin D) ℂ)) * (t • (V : Matrix (Fin D) (Fin D) ℂ)) = 1
    rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_eq_conjTranspose, hV,
      smul_smul, htt, one_smul]
  · change t⁻¹ • (↑V⁻¹ : Matrix (Fin D) (Fin D) ℂ) * M * (t • (V : Matrix (Fin D) (Fin D) ℂ)) = _
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ht,
      one_smul]

end Gauge

section CopyDiagonal

variable {α : Type*} {P : SectorDecomposition α}

/-- **`⊕_j ⊕_q Y_{j,q}` is unitary when every `Y_{j,q}` is.** Source: arXiv:1708.00362v2,
`eq:XStruct1` (line 870) in the gauge of `eq:BNTexpansion` (line 433). -/
theorem copyDiagonal_mem_unitaryGroup
    (Y : (p : Σ j, Fin (P.copies j)) → Matrix (Fin (P.basisDim p.1)) (Fin (P.basisDim p.1)) ℂ)
    (hY : ∀ p, Y p ∈ unitaryGroup (Fin (P.basisDim p.1)) ℂ) :
    copyDiagonal P Y ∈ unitaryGroup (Fin P.totalDim) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, copyDiagonal_conjTranspose, copyDiagonal_mul]
  have hu : ∀ p, (Y p)ᴴ * Y p = 1 := fun p ↦ by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp (hY p)
  simp only [hu, copyDiagonal_one]

end CopyDiagonal

section Expansion

variable {α : Type*} [Fintype α] {P : SectorDecomposition α}
  {A : (p : Σ j, Fin (P.copies j)) → MPTensor α (Fin (P.basisDim p.1))}

/-- **The virtual action of a canonical form II with gauges is unitary, copy by copy.** If every
copy `A_{j,q} = ζ_{j,q} V_{j,q}⁻¹ B_j V_{j,q}` is left-canonical (`def:CFII`), `𝓡` is unitary and
`𝓡 · B_j = B_j X_j`, then `⊕_j ⊕_q V_{j,q}⁻¹ X_j V_{j,q}` is unitary: each block is the virtual
action of the left-canonical copy `A_{j,q}`. No unitarity of `X_j` or of `V_{j,q}` is used.
Source: arXiv:1708.00362v2, `def:CFII` (lines 404–406), `eq:BNTexpansion` (line 433) and
`eq:XStruct1` (line 870). -/
theorem copyDiagonal_conj_mem_unitaryGroup [DecidableEq α]
    (hA : ∀ p, IsLeftCanonical (A p)) {R : Matrix α α ℂ} (hRu : R ∈ unitaryGroup α ℂ)
    (V : (p : Σ j, Fin (P.copies j)) → GL (Fin (P.basisDim p.1)) ℂ)
    (ζ : (Σ j, Fin (P.copies j)) → ℂ)
    (hAeq : ∀ p i, A p i =
      ζ p • ((↑(V p)⁻¹ : Matrix _ _ ℂ) * P.basis p.1 i * (V p : Matrix _ _ ℂ)))
    (X : (b : Fin P.basisCount) → Matrix (Fin (P.basisDim b)) (Fin (P.basisDim b)) ℂ)
    (hX : ∀ b i, ∑ j, R i j • P.basis b j = P.basis b i * X b) :
    copyDiagonal P (fun p ↦ (↑(V p)⁻¹ : Matrix _ _ ℂ) * X p.1 * (V p : Matrix _ _ ℂ)) ∈
      unitaryGroup (Fin P.totalDim) ℂ := by
  refine copyDiagonal_mem_unitaryGroup _ fun p ↦ ?_
  have hTP : ∑ i, (A p i)ᴴ * (1 : Matrix _ _ ℂ) * A p i = (1 : ℂ) • 1 := by
    have h : ∑ i, (A p i)ᴴ * A p i = 1 := hA p
    simpa only [Matrix.mul_one, one_smul] using h
  refine mem_unitaryGroup_of_twist_eq hRu one_ne_zero hTP fun i ↦ ?_
  simp only [hAeq p]
  exact sum_smul_phase_conj_eq_mul R _ _ (V p) (ζ p) (hX p.1) i

namespace IsLeftCanonicalBNTExpansion

/-- **In canonical form II every gauge of `eq:BNTexpansion` is a positive multiple of a
unitary.** If the copies `A_{j,q} = ζ_{j,q} V_{j,q}⁻¹ B_j V_{j,q}` of a canonical form are
left-canonical, as canonical form II requires of every normal tensor of the expansion, then
`V_{j,q}† V_{j,q} = c_{j,q} · 1` with `c_{j,q} > 0`, for any choice of the gauges. Source:
arXiv:1708.00362v2, `def:CFII` (lines 404–406), `def:BNT` (line 424) and `eq:BNTexpansion`
(line 433). -/
theorem gauge_conjTranspose_mul_self_eq_smul_one (hE : IsLeftCanonicalBNTExpansion P A)
    (hA : ∀ p, IsLeftCanonical (A p))
    (V : (p : Σ j, Fin (P.copies j)) → GL (Fin (P.basisDim p.1)) ℂ)
    (ζ : (Σ j, Fin (P.copies j)) → ℂ) (hζ : ∀ p, ζ p * star (ζ p) = 1)
    (hAeq : ∀ p i, A p i =
      ζ p • ((↑(V p)⁻¹ : Matrix _ _ ℂ) * P.basis p.1 i * (V p : Matrix _ _ ℂ))) (p) :
    ∃ c : ℝ, 0 < c ∧ (V p : Matrix (Fin (P.basisDim p.1)) (Fin (P.basisDim p.1)) ℂ)ᴴ * V p =
      (c : ℂ) • 1 :=
  exists_conjTranspose_mul_self_eq_smul_one_of_isLeftCanonical (hE.isBNT.basis_normal p.1)
    (hE.basis_left_canonical p.1) (hA p) (V p) (ζ p) (hζ p) (hAeq p)

/-- **In canonical form II the gauges of `eq:BNTexpansion` can be chosen unitary.** If the copies
of a canonical form written in a left-canonical basis of normal tensors are left-canonical, every
copy is `A_{j,q} = ζ_{j,q} V_{j,q}⁻¹ B_j V_{j,q}` with `V_{j,q}` unitary and `|ζ_{j,q}| = 1`; the
gauge `⊕_j ⊕_q V_{j,q}` taking the presentation `eq:BsBlockStructure` (lines 840–845) to the
tensor is then unitary. Source: arXiv:1708.00362v2, `def:CFII` (lines 404–406), `def:BNT`
(line 424) and `eq:BNTexpansion` (line 433). -/
theorem exists_unitary_gauge_phase (hE : IsLeftCanonicalBNTExpansion P A)
    (hA : ∀ p, IsLeftCanonical (A p)) :
    ∃ (V : (p : Σ j, Fin (P.copies j)) → GL (Fin (P.basisDim p.1)) ℂ)
      (ζ : (Σ j, Fin (P.copies j)) → ℂ),
      (∀ p, (V p : Matrix _ _ ℂ) ∈ unitaryGroup (Fin (P.basisDim p.1)) ℂ) ∧
      (∀ p, ζ p * star (ζ p) = 1) ∧
      ∀ p i, A p i =
        ζ p • ((↑(V p)⁻¹ : Matrix _ _ ℂ) * P.basis p.1 i * (V p : Matrix _ _ ℂ)) := by
  obtain ⟨V, ζ, hζ, hAeq⟩ := hE.exists_gauge_phase
  choose c hc hV using hE.gauge_conjTranspose_mul_self_eq_smul_one hA V ζ hζ hAeq
  choose U hU hUV using fun p ↦
    exists_unitary_conj_eq_of_conjTranspose_mul_self_eq_smul_one (V p) (hc p) (hV p)
  exact ⟨U, ζ, hU, hζ, fun p i ↦ by rw [hUV, hAeq]⟩

/-- **Lemma `thm:InvFieldTensor` for a canonical form II with gauges, with unitarity.** Let the
canonical form `A = ⊕_j ⊕_q μ_{j,q} A_{j,q}`, `A_{j,q} = ζ_{j,q} V_{j,q}⁻¹ B_j V_{j,q}`, have
left-canonical basis tensors and left-canonical copies (`def:CFII`), and let `𝓡 ⊗ 𝓛` on two
neighbouring sites fix its matrix product vectors, with `𝓡` unitary. Then the gauges can be
chosen unitary, `𝓡 · B_j = B_j X_j` and `𝓛 · B_j = X_j⁻¹ B_j` with `X_j` unitary, and
`𝓡 · A = A X`, `𝓛 · A = X⁻¹ A` with `X = ⊕_j ⊕_q V_{j,q}⁻¹ X_j V_{j,q}` unitary. Source:
arXiv:1708.00362v2, `thm:InvFieldTensor` (lines 1665–1693, "`X` is a unitary matrix with the
same block structure as `B^i`"), `def:CFII` (lines 404–406) and `eq:BNTexpansion` (line 433). -/
theorem copySum_exists_unitary_of_pair_invariant [DecidableEq α]
    (hE : IsLeftCanonicalBNTExpansion P A) (hA : ∀ p, IsLeftCanonical (A p))
    (R L : Matrix α α ℂ) (hRu : R ∈ unitaryGroup α ℂ)
    (h : ∀ (n : ℕ) (i k : α) (w : Fin n → α),
      ∑ j, ∑ l, R i j * L k l * mpv (copySum P A) (Fin.cons j (Fin.cons l w)) =
        mpv (copySum P A) (Fin.cons i (Fin.cons k w))) :
    ∃ (X : (b : Fin P.basisCount) → GL (Fin (P.basisDim b)) ℂ)
      (V : (p : Σ j, Fin (P.copies j)) → GL (Fin (P.basisDim p.1)) ℂ)
      (ζ : (Σ j, Fin (P.copies j)) → ℂ),
      (∀ p, (V p : Matrix _ _ ℂ) ∈ unitaryGroup (Fin (P.basisDim p.1)) ℂ) ∧
      (∀ p, ζ p * star (ζ p) = 1) ∧
      (∀ p i, A p i =
        ζ p • ((↑(V p)⁻¹ : Matrix _ _ ℂ) * P.basis p.1 i * (V p : Matrix _ _ ℂ))) ∧
      (∀ b i, ∑ j, R i j • P.basis b j = P.basis b i * X b) ∧
      (∀ b i, ∑ j, L i j • P.basis b j = (↑(X b)⁻¹ : Matrix _ _ ℂ) * P.basis b i) ∧
      (∀ b, (X b : Matrix _ _ ℂ) ∈ unitaryGroup (Fin (P.basisDim b)) ℂ) ∧
      (∀ i, ∑ j, R i j • copySum P A j =
        copySum P A i * copyDiagonalGL P fun p ↦ (V p)⁻¹ * X p.1 * V p) ∧
      (∀ i, ∑ j, L i j • copySum P A j =
        (↑(copyDiagonalGL P fun p ↦ (V p)⁻¹ * X p.1 * V p)⁻¹ : Matrix _ _ ℂ) *
          copySum P A i) ∧
      copyDiagonal P (fun p ↦ (↑(V p)⁻¹ : Matrix _ _ ℂ) * (X p.1 : Matrix _ _ ℂ) *
        (V p : Matrix _ _ ℂ)) ∈ unitaryGroup (Fin P.totalDim) ℂ := by
  obtain ⟨V, ζ, hVu, hζ, hAeq⟩ := hE.exists_unitary_gauge_phase hA
  choose X hXR hXL using hE.basis_exists_gl_of_pair_invariant R L h
  have hXu : ∀ b, (X b : Matrix _ _ ℂ) ∈ unitaryGroup (Fin (P.basisDim b)) ℂ := fun b ↦ by
    have hTP : ∑ i, (P.basis b i)ᴴ * (1 : Matrix _ _ ℂ) * P.basis b i = (1 : ℂ) • 1 := by
      have h : ∑ i, (P.basis b i)ᴴ * P.basis b i = 1 := hE.basis_left_canonical b
      simpa only [Matrix.mul_one, one_smul] using h
    exact mem_unitaryGroup_of_twist_eq hRu one_ne_zero hTP (hXR b)
  refine ⟨X, V, ζ, hVu, hζ, hAeq, hXR, hXL, hXu, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · rw [coe_copyDiagonalGL]
    refine sum_smul_copySum_eq_mul_copyDiagonal R _ (fun p i ↦ ?_) i
    simp only [hAeq, Units.val_mul]
    exact sum_smul_phase_conj_eq_mul R _ _ (V p) (ζ p) (hXR p.1) i
  · rw [coe_copyDiagonalGL_inv]
    refine sum_smul_copySum_eq_copyDiagonal_mul L _ (fun p i ↦ ?_) i
    simp only [hAeq, conj_inv, Units.val_mul]
    exact sum_smul_phase_conj_eq_mul_left L _ _ (V p) (ζ p) (hXL p.1) i
  · have key := copyDiagonal_conj_mem_unitaryGroup (P := P) (A := A)
      (X := fun b ↦ (X b : Matrix (Fin (P.basisDim b)) (Fin (P.basisDim b)) ℂ)) hA hRu V ζ hAeq hXR
    exact key

/-- **Theorem `thm:OnlyFieldGaugeGroup` for a canonical form II with gauges, with unitarity.**
Let the canonical form `A = ⊕_j ⊕_q μ_{j,q} A_{j,q}`, `A_{j,q} = ζ_{j,q} V_{j,q}⁻¹ B_j V_{j,q}`,
have left-canonical basis tensors and left-canonical copies (`def:CFII`), let `𝓡` be a unitary
projective representation with multiplier `γ`, and let `𝓡(g) ⊗ 𝓛(g)` on two neighbouring sites
fix its matrix product vectors for every `g`. Then the gauges can be chosen unitary, every basis
tensor transforms by a unitary projective representation `X_j` with multiplier `γ`, and
`X(g) = ⊕_j ⊕_q V_{j,q}⁻¹ X_j(g) V_{j,q}` is a unitary projective representation with multiplier
`γ` with `𝓡(g) · A = A X(g)` and `𝓛(g) · A = X(g)⁻¹ A`. Source: arXiv:1708.00362v2,
`thm:OnlyFieldGaugeGroup` (line 848, `eq:XStruct1` at line 870; the projective representations
are unitary, lines 457–463), `def:CFII` (lines 404–406) and `eq:BNTexpansion` (line 433). -/
theorem copySum_exists_unitary_of_gauge_invariant [DecidableEq α]
    (hE : IsLeftCanonicalBNTExpansion P A) (hA : ∀ p, IsLeftCanonical (A p))
    {G : Type} [Group G] (γ : ScalarCocycle G)
    (R L : G → Matrix α α ℂ) (hR : ∀ g h, R g * R h = (γ (g, h) : ℂ) • R (g * h))
    (hRu : ∀ g, R g ∈ unitaryGroup α ℂ)
    (hsym : ∀ (g : G) (n : ℕ) (i k : α) (w : Fin n → α),
      ∑ j, ∑ l, R g i j * L g k l * mpv (copySum P A) (Fin.cons j (Fin.cons l w)) =
        mpv (copySum P A) (Fin.cons i (Fin.cons k w))) :
    ∃ (X : (b : Fin P.basisCount) → ProjectiveRepresentation (D := P.basisDim b) γ)
      (V : (p : Σ j, Fin (P.copies j)) → GL (Fin (P.basisDim p.1)) ℂ)
      (ζ : (Σ j, Fin (P.copies j)) → ℂ) (Y : ProjectiveRepresentation (D := P.totalDim) γ),
      (∀ p, (V p : Matrix _ _ ℂ) ∈ unitaryGroup (Fin (P.basisDim p.1)) ℂ) ∧
      (∀ p, ζ p * star (ζ p) = 1) ∧
      (∀ p i, A p i =
        ζ p • ((↑(V p)⁻¹ : Matrix _ _ ℂ) * P.basis p.1 i * (V p : Matrix _ _ ℂ))) ∧
      (∀ b g i, ∑ j, R g i j • P.basis b j = P.basis b i * ((X b).X g : Matrix _ _ ℂ)) ∧
      (∀ b g i, ∑ j, L g i j • P.basis b j = (↑((X b).X g)⁻¹ : Matrix _ _ ℂ) * P.basis b i) ∧
      (∀ b g, ((X b).X g : Matrix _ _ ℂ) ∈ unitaryGroup (Fin (P.basisDim b)) ℂ) ∧
      (∀ g, Y.X g = copyDiagonalGL P fun p ↦ (V p)⁻¹ * (X p.1).X g * V p) ∧
      (∀ g i, ∑ j, R g i j • copySum P A j = copySum P A i * (Y.X g : Matrix _ _ ℂ)) ∧
      (∀ g i, ∑ j, L g i j • copySum P A j = (↑(Y.X g)⁻¹ : Matrix _ _ ℂ) * copySum P A i) ∧
      ∀ g, (Y.X g : Matrix _ _ ℂ) ∈ unitaryGroup (Fin P.totalDim) ℂ := by
  obtain ⟨X, V, ζ, Y, hζ, hAeq, hXR, hXL, hXu, hY, hYR, hYL⟩ :=
    hE.copySum_exists_unitary_projectiveRepresentation_of_gauge_invariant γ R L hR hRu hsym
  choose c hc hV using hE.gauge_conjTranspose_mul_self_eq_smul_one hA V ζ hζ hAeq
  choose U hU hUV using fun p ↦
    exists_unitary_conj_eq_of_conjTranspose_mul_self_eq_smul_one (V p) (hc p) (hV p)
  have hconj : ∀ g, (fun p ↦ (U p)⁻¹ * (X p.1).X g * U p) =
      fun p ↦ (V p)⁻¹ * (X p.1).X g * V p := fun g ↦ funext fun p ↦ Units.ext (by
    simp only [Units.val_mul]
    exact hUV p _)
  have hYu : ∀ g, (Y.X g : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ) ∈
      unitaryGroup (Fin P.totalDim) ℂ := fun g ↦ by
    have key := copyDiagonal_conj_mem_unitaryGroup (P := P) (A := A)
      (X := fun b ↦ ((X b).X g : Matrix (Fin (P.basisDim b)) (Fin (P.basisDim b)) ℂ)) hA (hRu g)
      V ζ hAeq fun b i ↦ hXR b g i
    rw [hY g, coe_copyDiagonalGL]
    simpa only [Units.val_mul] using key
  refine ⟨X, U, ζ, Y, hU, hζ, fun p i ↦ by rw [hUV, hAeq], hXR, hXL, hXu,
    fun g ↦ by rw [hconj, hY], hYR, hYL, hYu⟩

end IsLeftCanonicalBNTExpansion

end Expansion

end MPS

end LGT
