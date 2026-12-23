/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.ReductionToNormal
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import QICLean.Kraus.Wielandt.KrausRectangularComposition
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalityChain
import TNLean.MPS.CanonicalForm.Periodic.SectorNormalization
import TNLean.MPS.Tensor.Words.ScaledNormality

/-!
# Blocking two alternating tensors into normal pairs

Proposition `prop:RedToNormal` of Kull, Molnár, Zohar and Cirac: for arbitrary tensors `A` and
`B` there are a blocking length `b` and pairs of tensors `A_χ`, `B_χ` with `A_χB_χ` and `B_χA_χ`
normal, such that `ψ^N_{AB_{×b}} = Σ_χ μ_χ^N ψ^N_{A_χB_χ}` for every `N ≥ 1`.

The source's proof (lines 2229–2269) reduces to pairs with `A_χB_χ` and `B_χA_χ` irreducible
(`LGT.MPS.exists_irreducible_pairs`), blocks to remove the periodicity of the transfer maps,
repeats the reduction, and rescales. Here the blocking length is fixed once, at the start, by a
spectral condition that every later step inherits. Call an endomorphism *spectrally aperiodic*
(`LGT.MPS.IsSpectrallyAperiodic`) if no two distinct eigenvalues `ν ≠ 0` and `μ` satisfy
`μ^k = ν^k` for some `k ≥ 1`. Then:

* for every endomorphism `f` of a finite-dimensional space some power `f^b`, `b ≥ 1`, is
  spectrally aperiodic: `b` is a common multiple of the orders of the roots of unity among the
  ratios of eigenvalues of `f`, and the eigenvalues of `f^b` are the `b`-th powers of those of `f`
  (`LGT.MPS.exists_isSpectrallyAperiodic_pow`);
* the transfer map of the blocked tensor `AB_{×b}` is `E_{AB}^b`;
* the transfer maps of the compressions onto an invariant subspace and onto the corresponding
  quotient have their eigenvalues among those of `E_{AB}`, so the condition passes to the pairs of
  the reduction, and from `E_{AB}` to `E_{BA}`, which have the same nonzero eigenvalues;
* an irreducible nonzero family with spectrally aperiodic transfer map is normal
  (`LGT.MPS.isNormal_of_isSpectrallyAperiodic`): after rescaling and a gauge it is a periodic
  left-canonical tensor whose peripheral eigenvalues are the `m`-th roots of unity, and spectral
  aperiodicity forces `m = 1`, which is primitivity.

So the reduction to irreducible pairs, run once on the blocked pair, already ends at normal pairs,
and no second blocking is needed. The constants `μ_χ` rescale `A_χ` so that `E_{A_χB_χ}` has
spectral radius `1`; then `E_{B_χA_χ}` has spectral radius `1` by the lemma of the source's proof
(`Kraus.spectralRadius_mapLM_mul_comm`).

**Local fix (positive lengths):** the source states `ψ^N_{AB_{×b}} = Σ_χ μ_χ^N ψ^N_{A_χB_χ}` for
every `N ∈ ℕ`. At `N = 0` both sides are traces of identity matrices, `D₁` against `Σ_χ d_χ`, and
the reduction lowers the bond dimension. The identity is stated for `N ≥ 1`, as for
`LGT.MPS.exists_irreducible_pairs`. See `docs/paper-gaps/kmzc17_gauge_tensor_blocks.tex`.

**Local fix (blocking scheme):** the source blocks `Ã = ABA`, `B̃ = BAB` and repeats; here
`A_χ` keeps the physical index of `A` and `B_χ` carries the remaining `2b - 1` indices of a block
of `AB_{×b}`, the letters of `B (AB)^{b - 1}`. Each `A_χB_χ` has the physical index of
`AB_{×b}`. In `LGT.MPS.exists_normal_pairs` the blocking length is written
`b + 1`. See `docs/paper-gaps/kmzc17_gauge_tensor_blocks.tex`.

**Local fix (nonzero spectrum):** the source says that `E_{AB}` and `E_{BA}` have the same spectrum.
For `D₁ ≠ D₂` one of them can have the eigenvalue `0` where the other has not; the nonzero
eigenvalues and the spectral radius agree (`LinearMap.hasEigenvalue_comp_comm`,
`LinearMap.spectralRadius_comp_comm`). See `docs/paper-gaps/kmzc17_gauge_tensor_blocks.tex`.

The sections on the spectra of `fg` and `gf`, on spectral aperiodicity and on the Kraus maps of
compressions, and `LGT.MPS.isNormal_of_isSpectrallyAperiodic`, mention no gauge theory; they
belong in QICLean and TNLean and move with the next pins.

Source: Kull, Molnár, Zohar and Cirac, arXiv:1708.00362v2, Proposition `prop:RedToNormal`
(line 1161, proof at lines 2229–2269); normality and primitivity, `def:NormalTensor` and
`prop:NormalIFFPrimitive` (lines 377–393).

## Main results

* `LinearMap.hasEigenvalue_comp_comm`, `LinearMap.spectralRadius_comp_comm`,
  `Kraus.spectralRadius_mapLM_mul_comm` — `fg` and `gf`, and so `E_{AB}` and `E_{BA}`, have the
  same nonzero eigenvalues and spectral radius.
* `LGT.MPS.exists_isSpectrallyAperiodic_pow` — a power of an endomorphism without
  root-of-unity ratios of distinct eigenvalues.
* `LGT.MPS.isNormal_of_isSpectrallyAperiodic` — irreducible and spectrally aperiodic implies
  normal.
* `LGT.MPS.exists_normal_pairs_of_isSpectrallyAperiodic` — the reduction ends at normal pairs.
* `LGT.MPS.exists_normal_pairs` — Proposition `prop:RedToNormal`.
-/

open Matrix
open scoped ComplexOrder NNReal ENNReal

/-! ### The nonzero spectra of `fg` and `gf` -/

namespace LinearMap

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- **A nonzero eigenvalue of `f ∘ g` is an eigenvalue of `g ∘ f`.** For an eigenvector `x` of
`f ∘ g` with eigenvalue `μ ≠ 0`, `g x` is nonzero and an eigenvector of `g ∘ f`. Source:
arXiv:1708.00362v2, the lemma in the proof of `prop:RedToNormal` (lines 2262–2268). -/
theorem hasEigenvalue_comp_swap (f : V →ₗ[K] W) (g : W →ₗ[K] V) {μ : K} (hμ : μ ≠ 0)
    (h : Module.End.HasEigenvalue (f ∘ₗ g) μ) : Module.End.HasEigenvalue (g ∘ₗ f) μ := by
  obtain ⟨x, hx⟩ := h.exists_hasEigenvector
  have hfx : f (g x) = μ • x := hx.apply_eq_smul
  have hgx : g x ≠ 0 := fun h0 ↦ hx.2 (by
    rw [h0, map_zero, eq_comm, smul_eq_zero] at hfx
    exact hfx.resolve_left hμ)
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := g x)
    ⟨Module.End.mem_eigenspace_iff.2 ?_, hgx⟩
  rw [comp_apply, hfx, map_smul]

/-- `f ∘ g` and `g ∘ f` have the same nonzero eigenvalues. -/
theorem hasEigenvalue_comp_comm (f : V →ₗ[K] W) (g : W →ₗ[K] V) {μ : K} (hμ : μ ≠ 0) :
    Module.End.HasEigenvalue (f ∘ₗ g) μ ↔ Module.End.HasEigenvalue (g ∘ₗ f) μ :=
  ⟨hasEigenvalue_comp_swap f g hμ, hasEigenvalue_comp_swap g f hμ⟩

private theorem spectralRadius_comp_le {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (f : V →ₗ[ℂ] W) (g : W →ₗ[ℂ] V) :
    spectralRadius ℂ (f ∘ₗ g) ≤ spectralRadius ℂ (g ∘ₗ f) := by
  refine iSup₂_le fun k hk ↦ ?_
  by_cases hk0 : k = 0
  · simp [hk0]
  rw [mem_quasispectrum_iff, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hk
  exact le_iSup₂ (f := fun k (_ : k ∈ quasispectrum ℂ (g ∘ₗ f)) ↦ (‖k‖₊ : ℝ≥0∞)) k
    (spectrum_subset_quasispectrum ℂ _ (Module.End.hasEigenvalue_iff_mem_spectrum.1
      (hasEigenvalue_comp_swap f g hk0 (hk.resolve_left hk0))))

/-- **`f ∘ g` and `g ∘ f` have the same spectral radius** on finite-dimensional complex spaces:
their spectra differ at most in the eigenvalue `0`. Source: arXiv:1708.00362v2, the lemma in the
proof of `prop:RedToNormal` (lines 2262–2268). -/
theorem spectralRadius_comp_comm {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (f : V →ₗ[ℂ] W) (g : W →ₗ[ℂ] V) :
    spectralRadius ℂ (f ∘ₗ g) = spectralRadius ℂ (g ∘ₗ f) :=
  le_antisymm (spectralRadius_comp_le f g) (spectralRadius_comp_le g f)

end LinearMap

/-- **The transfer maps of `AB` and `BA` have the same spectral radius.** With
`E_{AB}(X) = Σ_{i,j} A^iB^j X (A^iB^j)†`, `E_{AB} = E_A ∘ E_B` and `E_{BA} = E_B ∘ E_A`. Source:
arXiv:1708.00362v2, the lemma in the proof of `prop:RedToNormal` (lines 2262–2268). -/
theorem Kraus.spectralRadius_mapLM_mul_comm {α κ β₁ β₂ : Type*} [Fintype α]
    [Fintype κ] [Fintype β₁] [Fintype β₂] (A : α → Matrix β₁ β₂ ℂ) (B : κ → Matrix β₂ β₁ ℂ) :
    spectralRadius ℂ (Kraus.mapLM fun q : α × κ ↦ A q.1 * B q.2) =
      spectralRadius ℂ (Kraus.mapLM fun q : κ × α ↦ B q.1 * A q.2) := by
  rw [← Kraus.mapLM_comp, ← Kraus.mapLM_comp]
  exact LinearMap.spectralRadius_comp_comm _ _

namespace LGT.MPS

/-! ### Spectral aperiodicity -/

section Aperiodic

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- An endomorphism is **spectrally aperiodic** if no two distinct eigenvalues `ν ≠ 0` and `μ`
have a ratio that is a root of unity: `μ^k = ν^k` with `k ≥ 1` forces `μ = ν`. For the transfer
map of an irreducible tensor this is the absence of periodicity. -/
def IsSpectrallyAperiodic (f : Module.End ℂ V) : Prop :=
  ∀ ν μ : ℂ, ν ≠ 0 → f.HasEigenvalue ν → f.HasEigenvalue μ → ∀ k : ℕ, 0 < k → μ ^ k = ν ^ k →
    μ = ν

/-- Spectral aperiodicity passes to an endomorphism whose nonzero eigenvalues are, up to a common
nonzero factor `c`, eigenvalues of a spectrally aperiodic one. -/
theorem IsSpectrallyAperiodic.of_hasEigenvalue {f : Module.End ℂ V} {g : Module.End ℂ W}
    {c : ℂ} (hc : c ≠ 0) (h : ∀ ν, ν ≠ 0 → g.HasEigenvalue ν → f.HasEigenvalue (c * ν))
    (hf : IsSpectrallyAperiodic f) : IsSpectrallyAperiodic g := by
  intro ν μ hν hgν hgμ k hk hμν
  have hμ : μ ≠ 0 := by
    rintro rfl
    rw [zero_pow hk.ne'] at hμν
    exact hν ((pow_eq_zero_iff hk.ne').1 hμν.symm)
  exact mul_left_cancel₀ hc (hf _ _ (mul_ne_zero hc hν) (h ν hν hgν) (h μ hμ hgμ) k hk
    (by rw [mul_pow, mul_pow, hμν]))

/-- **A power without root-of-unity ratios.** Every endomorphism `f` of a finite-dimensional
complex space has a spectrally aperiodic power `f^b`, `b ≥ 1`: take for `b` a common multiple of
the orders of the ratios of eigenvalues of `f` that are roots of unity. This fixes the blocking
length in the proof of `prop:RedToNormal` (arXiv:1708.00362v2, lines 2259–2261). -/
theorem exists_isSpectrallyAperiodic_pow [FiniteDimensional ℂ V] (f : Module.End ℂ V) :
    ∃ b : ℕ, 0 < b ∧ IsSpectrallyAperiodic (f ^ b) := by
  classical
  set S := (Module.End.finite_hasEigenvalue f).toFinset
  set b := ∏ p ∈ S ×ˢ S, max 1 (orderOf (p.2 / p.1)) with hb_def
  have hb : 0 < b := Finset.prod_pos fun _ _ ↦ lt_max_of_lt_left zero_lt_one
  refine ⟨b, hb, ?_⟩
  have hpow : ∀ x, (f ^ b).HasEigenvalue x → ∃ y, f.HasEigenvalue y ∧ y ^ b = x := by
    intro x hx
    rw [Module.End.hasEigenvalue_iff_mem_spectrum, spectrum.map_pow_of_pos f hb] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, Module.End.hasEigenvalue_iff_mem_spectrum.2 hy, rfl⟩
  intro ν μ hν hfν hfμ k hk hμν
  obtain ⟨y, hy, rfl⟩ := hpow ν hfν
  obtain ⟨z, hz, rfl⟩ := hpow μ hfμ
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hν (zero_pow hb.ne')
  have hfin : IsOfFinOrder (z / y) := by
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨b * k, Nat.mul_pos hb hk, ?_⟩
    rw [div_pow, pow_mul, pow_mul, hμν, div_self (pow_ne_zero _ (pow_ne_zero _ hy0))]
  have hdvd : orderOf (z / y) ∣ b := by
    have hmem : (y, z) ∈ S ×ˢ S := Finset.mem_product.2
      ⟨(Set.Finite.mem_toFinset _).2 hy, (Set.Finite.mem_toFinset _).2 hz⟩
    have := Finset.dvd_prod_of_mem (fun p : ℂ × ℂ ↦ max 1 (orderOf (p.2 / p.1))) hmem
    rwa [max_eq_right (Nat.one_le_iff_ne_zero.2 hfin.orderOf_pos.ne')] at this
  have h1 : (z / y) ^ b = 1 := orderOf_dvd_iff_pow_eq_one.1 hdvd
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hy0)] at h1
  exact h1

/-- An injective intertwiner `c f Φ = Φ g` carries an eigenvector of `g` with eigenvalue `ν` to
one of `f` with eigenvalue `c⁻¹ ν`. -/
theorem hasEigenvalue_of_injective {f : Module.End ℂ V} {g : Module.End ℂ W} (Φ : W →ₗ[ℂ] V)
    (hΦ : Function.Injective Φ) {c : ℂ} (hc : c ≠ 0) (h : ∀ w, c • f (Φ w) = Φ (g w)) {ν : ℂ}
    (hν : g.HasEigenvalue ν) : f.HasEigenvalue (c⁻¹ * ν) := by
  obtain ⟨w, hw⟩ := hν.exists_hasEigenvector
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := Φ w)
    ⟨Module.End.mem_eigenspace_iff.2 ?_, fun h0 ↦ hw.2 (hΦ (by rw [h0, map_zero]))⟩
  rw [mul_smul]
  calc f (Φ w) = c⁻¹ • (c • f (Φ w)) := (inv_smul_smul₀ hc _).symm
    _ = c⁻¹ • ν • Φ w := by rw [h, hw.apply_eq_smul, map_smul]

/-- A surjective intertwiner `Φ f = g Φ` between finite-dimensional spaces: every eigenvalue
of `g` is one of `f`, since `g` is a quotient of `f`. -/
theorem hasEigenvalue_of_surjective [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {f : Module.End ℂ V} {g : Module.End ℂ W} (Φ : V →ₗ[ℂ] W) (hΦ : Function.Surjective Φ)
    (h : ∀ v, Φ (f v) = g (Φ v)) {ν : ℂ} (hν : g.HasEigenvalue ν) : f.HasEigenvalue ν := by
  rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def, ne_eq, LinearMap.ker_eq_bot]
    at hν ⊢
  intro hinj
  apply hν
  rw [LinearMap.injective_iff_surjective] at hinj ⊢
  intro w
  obtain ⟨v, rfl⟩ := hΦ w
  obtain ⟨u, rfl⟩ := hinj v
  exact ⟨Φ u, by simp [h]⟩

end Aperiodic

/-! ### Eigenvalues of the Kraus maps of compressions -/

section Compression

variable {ι : Type*} [Fintype ι]

/-- The sandwich `X ↦ F X Fᴴ` by a rectangular matrix, as a linear map. -/
private def sandwich {a b : ℕ} (F : Matrix (Fin a) (Fin b) ℂ) :
    Matrix (Fin b) (Fin b) ℂ →ₗ[ℂ] Matrix (Fin a) (Fin a) ℂ where
  toFun X := F * X * Fᴴ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp

private theorem sandwich_apply {a b : ℕ} (F : Matrix (Fin a) (Fin b) ℂ)
    (X : Matrix (Fin b) (Fin b) ℂ) : sandwich F X = F * X * Fᴴ := rfl

private theorem sandwich_sandwich {a b : ℕ} {E : Matrix (Fin b) (Fin a) ℂ}
    {F : Matrix (Fin a) (Fin b) ℂ} (hEF : E * F = 1) (X : Matrix (Fin b) (Fin b) ℂ) :
    sandwich E (sandwich F X) = X := by
  rw [sandwich_apply, sandwich_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hEF,
    Matrix.one_mul, Matrix.mul_assoc, ← conjTranspose_mul, hEF, conjTranspose_one,
    Matrix.mul_one]

variable {d k : ℕ}

/-- **Compression onto an invariant range.** If `E F = 1` and the range of `F` is invariant under
every `M^i`, every eigenvalue of the Kraus map of the compressions `E M^i F` is an eigenvalue of
the Kraus map of `M`. -/
theorem hasEigenvalue_mapLM_of_range (M : ι → Matrix (Fin d) (Fin d) ℂ)
    {E : Matrix (Fin k) (Fin d) ℂ} {F : Matrix (Fin d) (Fin k) ℂ} (hEF : E * F = 1)
    (h : ∀ i, F * E * M i * F = M i * F) {ν : ℂ}
    (hν : Module.End.HasEigenvalue (Kraus.mapLM fun i ↦ E * M i * F) ν) :
    Module.End.HasEigenvalue (Kraus.mapLM M) ν := by
  have hinj : Function.Injective (sandwich F) := fun X Y hXY ↦ by
    rw [← sandwich_sandwich hEF X, hXY, sandwich_sandwich hEF Y]
  have := hasEigenvalue_of_injective (f := Kraus.mapLM M) (sandwich F) hinj one_ne_zero
    (fun X ↦ ?_) hν
  · simpa using this
  simp only [one_smul, sandwich_apply, Kraus.mapLM_apply, Kraus.map_apply, Matrix.mul_sum,
    Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc M i * (F * X * Fᴴ) * (M i)ᴴ = (M i * F) * X * (M i * F)ᴴ := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = (F * E * M i * F) * X * (F * E * M i * F)ᴴ := by rw [h i]
    _ = F * (E * M i * F * X * (E * M i * F)ᴴ) * Fᴴ := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- **Compression onto an invariant kernel.** If `E F = 1` and the kernel of `E` is invariant
under every `M^i`, every eigenvalue of the Kraus map of the compressions `E M^i F` is an
eigenvalue of the Kraus map of `M`. -/
theorem hasEigenvalue_mapLM_of_ker (M : ι → Matrix (Fin d) (Fin d) ℂ)
    {E : Matrix (Fin k) (Fin d) ℂ} {F : Matrix (Fin d) (Fin k) ℂ} (hEF : E * F = 1)
    (h : ∀ i, E * M i * F * E = E * M i) {ν : ℂ}
    (hν : Module.End.HasEigenvalue (Kraus.mapLM fun i ↦ E * M i * F) ν) :
    Module.End.HasEigenvalue (Kraus.mapLM M) ν := by
  refine hasEigenvalue_of_surjective (sandwich E)
    (fun X ↦ ⟨sandwich F X, sandwich_sandwich hEF X⟩) (fun Y ↦ ?_) hν
  simp only [sandwich_apply, Kraus.mapLM_apply, Kraus.map_apply, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc E * (M i * Y * (M i)ᴴ) * Eᴴ = (E * M i) * Y * (E * M i)ᴴ := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = (E * M i * F * E) * Y * (E * M i * F * E)ᴴ := by rw [h i]
    _ = E * M i * F * (E * Y * Eᴴ) * (E * M i * F)ᴴ := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]

end Compression

/-! ### Irreducible and spectrally aperiodic families are normal -/

/-- **An irreducible family with spectrally aperiodic transfer map is normal.** Rescaling and a
gauge turn the nonzero irreducible family `X` into a left-canonical periodic tensor whose
peripheral eigenvalues are the `m`-th roots of unity; these are, up to the scale, eigenvalues of
the transfer map of `X`, so spectral aperiodicity forces `m = 1`. A primitive irreducible
left-canonical tensor is normal (arXiv:1708.00362v2, `prop:NormalIFFPrimitive`, line 391; Wolf,
Theorem 6.7). -/
theorem isNormal_of_isSpectrallyAperiodic {ι : Type*} [Fintype ι] {D : ℕ}
    (X : ι → Matrix (Fin D) (Fin D) ℂ) (hIrr : IsIrreducibleAction X) (hX : ∃ i, X i ≠ 0)
    (hH : IsSpectrallyAperiodic (Kraus.mapLM X)) : Kraus.IsNormal X := by
  obtain ⟨i₀, hi₀⟩ := hX
  have : NeZero D := ⟨by rintro rfl; exact hi₀ (Subsingleton.elim _ _)⟩
  obtain ⟨B, ζ, m, hζ, ⟨g, hg⟩, -, hB⟩ :=
    MPSTensor.exists_leftCanonical_periodic_scale_of_irreducible
      (Kraus.isIrreducibleFamily_of_isIrreducibleAction X hIrr) ⟨i₀, hi₀⟩
  have hc : ζ * star ζ ≠ 0 := mul_ne_zero hζ (star_ne_zero.2 hζ)
  have hgB : ∀ i, ((g⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) * B i =
      ζ • (X i * ((g⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) := fun i ↦ by
    rw [hg i, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul,
      Matrix.smul_mul]
  have hinj : Function.Injective
      (sandwich ((g⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) := fun Y Z hYZ ↦ by
    rw [← sandwich_sandwich (Units.mul_inv g) Y, hYZ, sandwich_sandwich (Units.mul_inv g) Z]
  have hEig : ∀ ν, ν ≠ 0 → Module.End.HasEigenvalue (Kraus.mapLM B) ν →
      Module.End.HasEigenvalue (Kraus.mapLM X) ((ζ * star ζ)⁻¹ * ν) := fun ν _ hν ↦ by
    refine hasEigenvalue_of_injective _ hinj hc (fun Y ↦ ?_) hν
    simp only [sandwich_apply, Kraus.mapLM_apply, Kraus.map_apply, Finset.smul_sum, Matrix.mul_sum,
      Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (↑g⁻¹ : Matrix (Fin D) (Fin D) ℂ) * (B i * Y * (B i)ᴴ) * (↑g⁻¹)ᴴ =
        (↑g⁻¹ * B i) * Y * (↑g⁻¹ * B i)ᴴ by simp only [conjTranspose_mul, Matrix.mul_assoc],
      hgB i]
    simp only [conjTranspose_smul, conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.mul_assoc, mul_comm (star ζ) ζ]
  have hH' : IsSpectrallyAperiodic (Kraus.mapLM B) :=
    hH.of_hasEigenvalue (inv_ne_zero hc) hEig
  obtain ⟨ω, hω⟩ := hB.primitiveRoot
  have hmem : ∀ μ : ℂ, μ ^ m = 1 → Module.End.HasEigenvalue (Kraus.mapLM B) μ := by
    intro μ hμ
    have : μ ∈ peripheralEigenvalues (Kraus.mapLM B) := by
      rw [hB.peripheral_eq]
      exact hμ
    exact this.1
  have hω1 : ω = 1 := hH' 1 ω one_ne_zero (hmem 1 (one_pow m)) (hmem ω hω.pow_eq_one) m
    hB.period_pos (by rw [hω.pow_eq_one, one_pow])
  have hm : m = 1 := by
    rw [hω1] at hω
    exact hω.unique IsPrimitiveRoot.one
  subst hm
  obtain ⟨hIrrB, hTP, hPrim⟩ := (MPSTensor.IsPeriodic.one_iff_primitive B).1 hB
  exact (MPSTensor.isNormal_smul_iff hζ X).1 (MPTensor.isNormal_of_gaugeEquiv
    (MPSTensor.isNormal_of_tp_primitive_irreducible B hTP hPrim hIrrB)
    (MPTensor.GaugeEquiv.symm ⟨g, hg⟩))

/-! ### The pairs of the reduction -/

section Pairs

variable {α κ : Type*} [Fintype α] [Fintype κ]

/-- Spectral aperiodicity of `E_{AB}` gives that of `E_{BA}`: with `E_{AB} = E_A ∘ E_B` and
`E_{BA} = E_B ∘ E_A`, the two maps have the same nonzero eigenvalues (the lemma in the proof of
`prop:RedToNormal`, arXiv:1708.00362v2, lines 2262–2268). -/
theorem IsSpectrallyAperiodic.mapLM_mul_comm {m n : ℕ} {A : α → Matrix (Fin m) (Fin n) ℂ}
    {B : κ → Matrix (Fin n) (Fin m) ℂ}
    (h : IsSpectrallyAperiodic (Kraus.mapLM fun q : α × κ ↦ A q.1 * B q.2)) :
    IsSpectrallyAperiodic (Kraus.mapLM fun q : κ × α ↦ B q.1 * A q.2) := by
  rw [← Kraus.mapLM_comp] at h ⊢
  refine h.of_hasEigenvalue one_ne_zero fun ν hν hBA ↦ ?_
  rw [one_mul]
  exact (LinearMap.hasEigenvalue_comp_comm _ _ hν).2 hBA

omit [Fintype α] [Fintype κ] in
/-- If all letters of `AB`, or all letters of `BA`, vanish, every word of positive length of
`AB` is traceless. -/
private theorem trace_evalWord_eq_zero_of_letters {m n : ℕ} {A : α → Matrix (Fin m) (Fin n) ℂ}
    {B : κ → Matrix (Fin n) (Fin m) ℂ}
    (h : (∀ q : α × κ, A q.1 * B q.2 = 0) ∨ ∀ q : κ × α, B q.1 * A q.2 = 0)
    (w : List (α × κ)) (hw : w ≠ []) :
    trace (Kraus.evalWord (fun q ↦ A q.1 * B q.2) w) = 0 := by
  obtain ⟨q, w, rfl⟩ := List.exists_cons_of_ne_nil hw
  rw [Kraus.evalWord_cons]
  rcases h with h | h
  · rw [h q, Matrix.zero_mul, Matrix.trace_zero]
  · rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    cases w with
    | nil => rw [Kraus.evalWord_nil, Matrix.one_mul, h (q.2, q.1), Matrix.trace_zero]
    | cons q' w =>
      rw [Kraus.evalWord_cons, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        h (q.2, q'.1), Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero]

/-- **The reduction ends at normal pairs.** If the transfer map of `AB` is spectrally aperiodic,
the reduction to irreducible pairs (`LGT.MPS.exists_pairs_of_reduction`) yields pairs of
compressions `A_χ^i = P_χ A^i Q'_χ`, `B_χ^j = Q_χ B^j P'_χ` with `A_χB_χ` and `B_χA_χ` normal and
`A_χB_χ` irreducible and nonzero, such that every word of positive length of `AB` has the trace
of the sum of the corresponding words of the `A_χB_χ`.

Source: arXiv:1708.00362v2, proof of `prop:RedToNormal`, lines 2229–2261, with the local fix of
`LGTLean.States.ReductionToNormal`. -/
theorem exists_normal_pairs_of_isSpectrallyAperiodic {m n : ℕ}
    (A : α → Matrix (Fin m) (Fin n) ℂ) (B : κ → Matrix (Fin n) (Fin m) ℂ)
    (hA : IsSpectrallyAperiodic (Kraus.mapLM fun q : α × κ ↦ A q.1 * B q.2)) :
    ∃ (χ : Type) (_ : Fintype χ) (d₁ d₂ : χ → ℕ) (P : ∀ c, Matrix (Fin (d₁ c)) (Fin m) ℂ)
      (P' : ∀ c, Matrix (Fin m) (Fin (d₁ c)) ℂ) (Q : ∀ c, Matrix (Fin (d₂ c)) (Fin n) ℂ)
      (Q' : ∀ c, Matrix (Fin n) (Fin (d₂ c)) ℂ),
      (∀ c, P c * P' c = 1 ∧ Q c * Q' c = 1 ∧ 0 < d₁ c ∧ 0 < d₂ c ∧
        IsIrreducibleAction (fun q : α × κ ↦ P c * A q.1 * Q' c * (Q c * B q.2 * P' c)) ∧
        (∃ q : α × κ, P c * A q.1 * Q' c * (Q c * B q.2 * P' c) ≠ 0) ∧
        Kraus.IsNormal (fun q : α × κ ↦ P c * A q.1 * Q' c * (Q c * B q.2 * P' c)) ∧
        Kraus.IsNormal (fun q : κ × α ↦ Q c * B q.1 * P' c * (P c * A q.2 * Q' c))) ∧
      ∀ w : List (α × κ), w ≠ [] →
        trace (Kraus.evalWord (fun q ↦ A q.1 * B q.2) w) =
          ∑ c, trace (Kraus.evalWord (fun q ↦ P c * A q.1 * Q' c * (Q c * B q.2 * P' c)) w) :=
  exists_pairs_of_reduction (fun _ M ↦ IsSpectrallyAperiodic (Kraus.mapLM M))
    (fun _ _ A B ↦ IsIrreducibleAction (fun q : α × κ ↦ A q.1 * B q.2) ∧
      (∃ q : α × κ, A q.1 * B q.2 ≠ 0) ∧ Kraus.IsNormal (fun q : α × κ ↦ A q.1 * B q.2) ∧
        Kraus.IsNormal (fun q : κ × α ↦ B q.1 * A q.2))
    (fun _ _ M _ _ hEF h hM ↦ hM.of_hasEigenvalue one_ne_zero fun _ _ hν ↦ by
      simpa using hasEigenvalue_mapLM_of_range M hEF h hν)
    (fun _ _ M _ _ hEF h hM ↦ hM.of_hasEigenvalue one_ne_zero fun _ _ hν ↦ by
      simpa using hasEigenvalue_mapLM_of_ker M hEF h hν)
    (fun _ _ A B _ _ hInv hAB hBA ↦ by
      by_cases h : (∃ q : α × κ, A q.1 * B q.2 ≠ 0) ∧ ∃ q : κ × α, B q.1 * A q.2 ≠ 0
      · exact Or.inl ⟨hAB, h.1, isNormal_of_isSpectrallyAperiodic _ hAB h.1 hInv,
          isNormal_of_isSpectrallyAperiodic _ hBA h.2 hInv.mapLM_mul_comm⟩
      · refine Or.inr (trace_evalWord_eq_zero_of_letters ?_)
        simpa only [not_and_or, not_exists, not_not] using h)
    A B hA

/-! ### Blocking -/

/-- The letters `B^j (AB)^v` of the second tensor of the pair blocked to `b + 1` copies of `AB`,
for `j` an index of `B` and `v` a word of length `b` of `AB`: then `A^i (B^j (AB)^v)` is the
letter of `AB_{×(b+1)}` at the word `(i, j) v`. -/
def blockedRight {m n : ℕ} (A : α → Matrix (Fin m) (Fin n) ℂ) (B : κ → Matrix (Fin n) (Fin m) ℂ)
    (b : ℕ) : κ × (Fin b → α × κ) → Matrix (Fin n) (Fin m) ℂ :=
  fun x ↦ B x.1 * Kraus.evalWord (fun q : α × κ ↦ A q.1 * B q.2) (List.ofFn x.2)

variable {m n : ℕ} (A : α → Matrix (Fin m) (Fin n) ℂ) (B : κ → Matrix (Fin n) (Fin m) ℂ)
  (b : ℕ)

omit [Fintype α] [Fintype κ] in
theorem mul_blockedRight (i : α) (x : κ × (Fin b → α × κ)) :
    A i * blockedRight A B b x =
      Kraus.block (fun q : α × κ ↦ A q.1 * B q.2) (b + 1) (Fin.cons (i, x.1) x.2) := by
  simp [blockedRight, List.ofFn_succ, Matrix.mul_assoc]

/-- The transfer map of the blocked pair is `E_{AB}^{b + 1}`. -/
theorem mapLM_mul_blockedRight :
    Kraus.mapLM (fun q : α × (κ × (Fin b → α × κ)) ↦ A q.1 * blockedRight A B b q.2) =
      Kraus.mapLM (fun q : α × κ ↦ A q.1 * B q.2) ^ (b + 1) := by
  let e : α × (κ × (Fin b → α × κ)) ≃ (Fin (b + 1) → α × κ) :=
    (Equiv.prodAssoc α κ (Fin b → α × κ)).symm.trans (Fin.consEquiv fun _ ↦ α × κ)
  rw [← Kraus.mapLM_evalWord_ofFn, ← Kraus.mapLM_equiv e]
  congr 1
  funext σ
  simp [e, mul_blockedRight, Fin.cons_self_tail]

omit [Fintype α] [Fintype κ] in
private theorem evalWord_ofFn_congr {ι ι' : Type*} {D : ℕ} (K : ι → Matrix (Fin D) (Fin D) ℂ)
    (K' : ι' → Matrix (Fin D) (Fin D) ℂ) {N : ℕ} (f : Fin N → ι) (g : Fin N → ι')
    (h : ∀ t, K (f t) = K' (g t)) :
    Kraus.evalWord K (List.ofFn f) = Kraus.evalWord K' (List.ofFn g) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.ofFn_succ, List.ofFn_succ, Kraus.evalWord_cons, Kraus.evalWord_cons, h,
      ih _ _ fun t ↦ h t.succ]

/-! ### Proposition `prop:RedToNormal` -/

/-- **Proposition `prop:RedToNormal`.** For tensors `A^i : ℂ^n → ℂ^m` and `B^j : ℂ^m → ℂ^n`
there are a blocking length `b + 1`, finitely many pairs of tensors `A_χ`, with the physical index
of `A`, and `B_χ`, with the remaining physical indices of a block of `AB_{×(b+1)}`, and nonzero
constants `μ_χ`, such that `A_χB_χ` and `B_χA_χ` are normal, their transfer maps have spectral
radius `1`, and `ψ^N_{AB_{×(b+1)}} = Σ_χ μ_χ^N ψ^N_{A_χB_χ}` for every `N ≥ 1`: the coefficient of
`ψ^N_{AB_{×(b+1)}}` at the blocks `σ_1, …, σ_N` is the trace of the corresponding product of the
`A_χB_χ`, each block `σ_t` split into its first index of `A`, its first index of `B`, and the
rest.

With the local fixes of the module docstring (positive lengths, blocking scheme).

Source: arXiv:1708.00362v2, Proposition `prop:RedToNormal` (line 1161), proof at lines
2229–2269. -/
theorem exists_normal_pairs :
    ∃ (b : ℕ) (χ : Type) (_ : Fintype χ) (d₁ d₂ : χ → ℕ)
      (A' : ∀ c, α → Matrix (Fin (d₁ c)) (Fin (d₂ c)) ℂ)
      (B' : ∀ c, κ × (Fin b → α × κ) → Matrix (Fin (d₂ c)) (Fin (d₁ c)) ℂ) (μ : χ → ℂ),
      (∀ c, μ c ≠ 0 ∧
        Kraus.IsNormal (fun q : α × (κ × (Fin b → α × κ)) ↦ A' c q.1 * B' c q.2) ∧
        Kraus.IsNormal (fun q : (κ × (Fin b → α × κ)) × α ↦ B' c q.1 * A' c q.2) ∧
        spectralRadius ℂ
          (Kraus.mapLM fun q : α × (κ × (Fin b → α × κ)) ↦ A' c q.1 * B' c q.2) = 1 ∧
        spectralRadius ℂ
          (Kraus.mapLM fun q : (κ × (Fin b → α × κ)) × α ↦ B' c q.1 * A' c q.2) = 1) ∧
      ∀ N : ℕ, 0 < N → ∀ σ : Fin N → Fin (b + 1) → α × κ,
        trace (Kraus.evalWord (Kraus.block (fun q : α × κ ↦ A q.1 * B q.2) (b + 1))
            (List.ofFn σ)) =
          ∑ c, μ c ^ N * trace (Kraus.evalWord (fun q ↦ A' c q.1 * B' c q.2)
            (List.ofFn fun t ↦ ((σ t 0).1, (σ t 0).2, Fin.tail (σ t)))) := by
  classical
  obtain ⟨b₀, hb₀, hH⟩ :=
    exists_isSpectrallyAperiodic_pow (Kraus.mapLM fun q : α × κ ↦ A q.1 * B q.2)
  obtain ⟨b, rfl⟩ : ∃ b, b₀ = b + 1 := ⟨b₀ - 1, by omega⟩
  obtain ⟨χ, _, d₁, d₂, P, P', Q, Q', hc, hw⟩ :=
    exists_normal_pairs_of_isSpectrallyAperiodic A (blockedRight A B b)
      (by rw [mapLM_mul_blockedRight]; exact hH)
  -- the Perron eigenvalue of each pair
  have hρ : ∀ c, ∃ (ρ : Matrix (Fin (d₁ c)) (Fin (d₁ c)) ℂ) (r : ℝ), ρ.PosDef ∧ 0 < r ∧
      Kraus.mapLM (fun q : α × (κ × (Fin b → α × κ)) ↦
        P c * A q.1 * Q' c * (Q c * blockedRight A B b q.2 * P' c)) ρ = (r : ℂ) • ρ := by
    intro c
    obtain ⟨-, -, hd₁, -, hirr, hne, -, -⟩ := hc c
    have : NeZero (d₁ c) := ⟨hd₁.ne'⟩
    exact MPSTensor.exists_posDef_transferMap_eigenvector_of_irreducible _
      (Kraus.isIrreducibleFamily_of_isIrreducibleAction _ hirr) hne
  choose ρ r hρ hr hEig using hρ
  let μ : χ → ℂ := fun c ↦ (Real.sqrt (r c) : ℂ)
  have hμ : ∀ c, μ c ≠ 0 := fun c ↦ Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hr c)).ne'
  have eAB : ∀ c, (fun q : α × (κ × (Fin b → α × κ)) ↦
      (μ c)⁻¹ • (P c * A q.1 * Q' c) * (Q c * blockedRight A B b q.2 * P' c)) =
      fun q ↦ (μ c)⁻¹ • (P c * A q.1 * Q' c * (Q c * blockedRight A B b q.2 * P' c)) :=
    fun c ↦ funext fun q ↦ Matrix.smul_mul _ _ _
  refine ⟨b, χ, inferInstance, d₁, d₂, fun c i ↦ (μ c)⁻¹ • (P c * A i * Q' c),
    fun c x ↦ Q c * blockedRight A B b x * P' c, μ, fun c ↦ ?_, ?_⟩
  · obtain ⟨-, -, hd₁, -, hirr, -, hAB, hBA⟩ := hc c
    have : NeZero (d₁ c) := ⟨hd₁.ne'⟩
    have hrad : spectralRadius ℂ (Kraus.mapLM fun q : α × (κ × (Fin b → α × κ)) ↦
        (μ c)⁻¹ • (P c * A q.1 * Q' c) * (Q c * blockedRight A B b q.2 * P' c)) = 1 := by
      rw [eAB]
      have hfix : Kraus.mapLM (fun q : α × (κ × (Fin b → α × κ)) ↦
          (μ c)⁻¹ • (P c * A q.1 * Q' c * (Q c * blockedRight A B b q.2 * P' c))) (ρ c) =
          ((1 : ℝ) : ℂ) • ρ c := by
        rw [MPSTensor.transferMap_smul, hEig, smul_smul]
        congr 1
        have hr' : ((Real.sqrt (r c) : ℝ) : ℂ) * ((Real.sqrt (r c) : ℝ) : ℂ) = (r c : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hr c).le]
        simp only [μ, map_inv₀, Complex.conj_ofReal, Complex.ofReal_one]
        rw [← hr']
        have h0 : ((Real.sqrt (r c) : ℝ) : ℂ) ≠ 0 := hμ c
        field_simp
      have h := spectralRadius_eq_of_posDef_eigenvector_of_positive _
        (Kraus.isPositiveMap_mapLM _) (ρ c) 1 (hρ c) one_pos hfix
      simpa only [spectralRadius, quasispectrum_eq_spectrum_union_zero, AlgEquiv.spectrum_eq,
        ENNReal.ofReal_one] using h
    refine ⟨hμ c, ?_, ?_, hrad, ?_⟩
    · rw [eAB]
      exact (MPSTensor.isNormal_smul_iff (inv_ne_zero (hμ c)) _).2 hAB
    · have eBA : (fun q : (κ × (Fin b → α × κ)) × α ↦
          Q c * blockedRight A B b q.1 * P' c * ((μ c)⁻¹ • (P c * A q.2 * Q' c))) =
          fun q ↦ (μ c)⁻¹ • (Q c * blockedRight A B b q.1 * P' c * (P c * A q.2 * Q' c)) :=
        funext fun q ↦ Matrix.mul_smul _ _ _
      rw [eBA]
      exact (MPSTensor.isNormal_smul_iff (inv_ne_zero (hμ c)) _).2 hBA
    · exact (Kraus.spectralRadius_mapLM_mul_comm
        (fun i ↦ (μ c)⁻¹ • (P c * A i * Q' c))
        (fun x ↦ Q c * blockedRight A B b x * P' c)).symm.trans hrad
  · intro N hN σ
    have hne : (List.ofFn fun t ↦ ((σ t 0).1, (σ t 0).2, Fin.tail (σ t))) ≠ [] := by
      simpa [List.ofFn_eq_nil_iff] using hN.ne'
    rw [evalWord_ofFn_congr _
      (fun q : α × (κ × (Fin b → α × κ)) ↦ A q.1 * blockedRight A B b q.2) σ
      (fun t ↦ ((σ t 0).1, (σ t 0).2, Fin.tail (σ t)))
      (fun t ↦ by simp [mul_blockedRight, Fin.cons_self_tail]), hw _ hne]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [eAB, Kraus.evalWord_smul, Matrix.trace_smul, List.length_ofFn, smul_eq_mul,
      ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (hμ c), one_pow, one_mul]

end Pairs

end LGT.MPS
