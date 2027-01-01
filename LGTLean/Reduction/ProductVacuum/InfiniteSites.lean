/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.MinMaxProjection
import LGTLean.Reduction.ProductVacuum.LocalOperators
import LGTLean.Reduction.ProductVacuum.OperatorNorm

/-!
# Weak perturbations of a product vacuum with infinitely many states per site

Let `M` have a basis `b` labelled by the configurations of finitely many sites, each with an
arbitrary set of states, finite or not, and a vacuum state `o e`. Consider

  `H = Σ_e ε_e + Σ_i A_i`,

where `ε_e ≥ 0` is diagonal, vanishes on the vacuum state and is at least `Δ` on the others, and the
`A_i` are local on sets `S_i` of at most `k` sites for an exchange factor `σ`
(`LGT.ProductVacuum.localAlgebra`), at most `d` of them at a site, of norm at most `v` in the inner
product in which `b` is orthonormal, with a symmetric sum, and `2 e 2^{k/2} v d (k + 1) ≤ Δ`
(`LGT.ProductVacuum.IsWeakPerturbationOn`). For `σ = 1` these are the operators of the sites in
`S_i`; for fermions, the even ones with their strings. Then with `δ = Δ - 2 e 2^{k/2} v d > 0`, the
second min–max value of `H` is at least `E₀ + δ`, `E₀` the lowest one
(`LGT.ProductVacuum.IsWeakPerturbationOn.add_le_of_mem_minMaxBoundsOn`). If an orthogonal projection
`P` commutes with `Σ_e ε_e` and `Σ_i A_i` and fixes the vacuum, the lowest min–max value on the
range of `P` is `E₀` as well
(`LGT.ProductVacuum.IsWeakPerturbationOn.minMaxValueOn_range_eq`).

The constants do not depend on the number of sites or of terms, and there is no truncation: the
operators act on all finite combinations of the basis. When finitely many configurations have
energy below every level, the closure of `H` is self-adjoint with a simple lowest eigenvalue `E₀`
and no other spectrum below `E₀ + δ`
(`LGT.ProductVacuum.IsWeakPerturbationOn.isGappedOperator`).

*Proof.* A two-dimensional trial space lies in the span of the configurations of finitely many
states per site, which contain the vacuum states. The matrix of `H` on them is a weak perturbation
in the sense of `LGTLean/Reduction/ProductVacuum/OperatorNorm.lean`, with the same constants, since
the matrices of local operators are local and their norms do not grow. Its lowest eigenvalue is a
trial energy of `H`, so at least `E₀`, and its second one is at most the largest energy on the
trial space.

This file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody
open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace ProductVacuum

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, DecidableEq (X e)]
  {M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis (Config X) ℂ M} {o : Config X}
  {σ : ExchangeFactor o} {ε : ∀ e, X e → ℝ} {ι : Type*} [Fintype ι] {S : ι → Finset E}
  {A : ι → Module.End ℂ M} {Δ v : ℝ} {k d : ℕ}

variable (b ε) in
/-- The sum of the energies of the sites, as an operator that is diagonal in the basis. -/
def energyEnd : Module.End ℂ M :=
  b.constr ℂ fun y ↦ (energy ε y : ℂ) • b y

omit [DecidableEq E] [∀ e, DecidableEq (X e)] in
theorem energyEnd_basis (y : Config X) : energyEnd b ε (b y) = (energy ε y : ℂ) • b y :=
  b.constr_basis ℂ _ y

variable (b σ ε S A Δ v k d) in
/-- **A weak perturbation of a product vacuum** by operators on a space with a basis of
configurations: the conditions `LGT.ProductVacuum.IsWeakCoupling` on the energies, the supports and
the constants, and terms that are local for the exchange factor `σ`, of norm at most `v`, with a
symmetric sum. -/
structure IsWeakPerturbationOn : Prop
    extends IsWeakCoupling o ε S Δ (√2 ^ k * v) k d where
  /-- The terms are local. -/
  mem_localAlgebra : ∀ i, A i ∈ localAlgebra b σ (S i)
  /-- The terms have norm at most `v`. -/
  bounded : ∀ i, IsL2Bounded b (A i) v
  /-- The sum of the terms is symmetric. -/
  isAdjoint : IsAdjoint b (∑ i, A i) (∑ i, A i)

namespace IsWeakPerturbationOn

variable (h : IsWeakPerturbationOn b σ ε S A Δ v k d)

include h

theorem bound_nonneg : 0 ≤ v :=
  nonneg_of_mul_nonneg_right h.nonneg (by positivity)

/-- The gap is positive. -/
theorem gap_pos' : 0 < Δ - 2 * Real.exp 1 * (√2 ^ k * v) * d := by
  have h1 : (0 : ℝ) < k := by exact_mod_cast h.one_le
  exact lt_of_lt_of_le (mul_pos h.gap_pos (by positivity)) h.gap_sub_pos

/-- The perturbation with a smaller coupling. -/
theorem smul {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    IsWeakPerturbationOn b σ ε S (fun i ↦ (t : ℂ) • A i) Δ v k d where
  toIsWeakCoupling := h.toIsWeakCoupling
  mem_localAlgebra i := Subalgebra.smul_mem _ (h.mem_localAlgebra i) _
  bounded i := ((h.bounded i).smul _).mono (by
    rw [Complex.norm_real, Real.norm_of_nonneg h0]
    exact mul_le_of_le_one_left h.bound_nonneg h1)
  isAdjoint := by
    have h2 := h.isAdjoint.smul (t : ℂ)
    rwa [Complex.star_def, Complex.conj_ofReal, Finset.smul_sum] at h2

theorem energy_nonneg (y : Config X) : 0 ≤ energy ε y :=
  Finset.sum_nonneg fun e _ ↦ by
    by_cases he : y e = o e
    · rw [he, h.energy_vacuum]
    · exact h.gap_pos.le.trans (h.le_energy e _ he)

/-- The energies of the sites are not negative. -/
theorem re_basisInner_energyEnd_nonneg (x : M) : 0 ≤ (basisInner b x (energyEnd b ε x)).re := by
  have h1 : ∀ y, b.repr (energyEnd b ε x) y = (energy ε y : ℂ) * b.repr x y := fun y ↦ by
    have h2 : FunLike.evalLinearMap ℂ (Config X →₀ ℂ) y ∘ₗ b.repr.toLinearMap ∘ₗ energyEnd b ε =
        (energy ε y : ℂ) • FunLike.evalLinearMap ℂ (Config X →₀ ℂ) y ∘ₗ b.repr.toLinearMap := by
      refine b.ext fun z ↦ ?_
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, energyEnd_basis]
      by_cases hzy : z = y
      · subst hzy
        simp
      · simp [Ne.symm hzy]
    exact LinearMap.congr_fun h2 x
  rw [basisInner_eq_sum b Finset.Subset.rfl, Complex.re_sum]
  refine Finset.sum_nonneg fun y _ ↦ ?_
  rw [h1, mul_left_comm, Complex.star_def, Complex.conj_mul', Complex.re_ofReal_mul,
    ← Complex.ofReal_pow, Complex.ofReal_re]
  exact mul_nonneg (h.energy_nonneg y) (sq_nonneg _)

theorem isL2Bounded_sum : IsL2Bounded b (∑ i, A i) (Fintype.card ι * v) := by
  have h1 := IsL2Bounded.sum Finset.univ fun i (_ : i ∈ Finset.univ) ↦ h.bounded i
  simpa using h1

/-- The energies are bounded below, by a number that depends on the number of terms. -/
theorem neg_le_re_basisInner (x : M) : -(Fintype.card ι * v) * (basisInner b x x).re ≤
    (basisInner b x ((energyEnd b ε + ∑ i, A i) x)).re := by
  have h1 := (abs_le.1 (h.isL2Bounded_sum.abs_re_basisInner_le x)).1
  have h2 := h.re_basisInner_energyEnd_nonneg x
  rw [LinearMap.add_apply, map_add, Complex.add_re]
  linarith

/-- **The gap of a weakly perturbed product vacuum**, without truncation and uniformly in the number
of sites. Let `q` be a charge that is additive over disjoint excitations and preserved by the terms,
and let the configurations of charge zero be central for the exchange factor; for fermions `q` is
the parity, for `σ = 1` it may be zero. Then every Rayleigh bound of `Σ_e ε_e + Σ_i A_i` on a
two-dimensional space of states is at least `E₀ + Δ - 2 e 2^{k/2} v d`, `E₀` the lowest min–max
value. -/
theorem add_le_of_mem_minMaxBoundsOn {Q : Type*} [AddCommGroup Q] {q : Config X → Q}
    (hq : ∀ x y, Apart o x y → q (join o x y) = q x + q y)
    (hσ : ∀ x, q x = 0 → σ.IsCentral x)
    (hA : ∀ i x y, b.repr (A i (b y)) x ≠ 0 → q x = q y) {e : ℝ}
    (he : e ∈ minMaxBoundsOn b (energyEnd b ε + ∑ i, A i) ⊤ 1) :
    minMaxValueOn b (energyEnd b ε + ∑ i, A i) ⊤ 0 +
      (Δ - 2 * Real.exp 1 * (√2 ^ k * v) * d) ≤ e := by
  classical
  set H := energyEnd b ε + ∑ i, A i with hH
  obtain ⟨W, -, hW, hWe⟩ := he
  have : Module.Finite ℂ W := Module.finite_of_finrank_pos (by omega)
  -- The states of the sites that occur in the trial space.
  obtain ⟨F, hF⟩ := exists_support_repr_subset b W
  let s : ∀ e, Finset (X e) := fun e ↦ insert (o e) (F.image (· e))
  let o' : Config fun e ↦ s e := fun e ↦ ⟨o e, Finset.mem_insert_self _ _⟩
  have ho : incl s o' = o := rfl
  let ε' : ∀ e, s e → ℝ := fun e a ↦ ε e a
  have hrange : W ≤ LinearMap.range (siteEmb b s) := by
    intro x hx
    rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun y hy ↦ Submodule.smul_mem _ _ ?_
    have hy' : ∀ e, y e ∈ s e := fun e ↦
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hF x hx hy))
    exact ⟨Pi.single (fun e ↦ ⟨y e, hy' e⟩) 1, siteEmb_single s _⟩
  -- The matrix of the Hamiltonian on them.
  have hmat : siteMatrix b s H = Matrix.diagonal (fun x ↦ (energy ε' x : ℂ)) +
      ∑ i, siteMatrix b s (A i) := by
    ext z y
    rw [Matrix.add_apply, Matrix.sum_apply]
    simp only [siteMatrix, Matrix.of_apply, hH, LinearMap.add_apply, LinearMap.sum_apply, map_add,
      map_sum, Finsupp.add_apply, Finsupp.finsetSum_apply, energyEnd_basis, map_smul, b.repr_self,
      Finsupp.smul_apply, Finsupp.single_apply, (incl_injective s).eq_iff]
    congr 1
    rw [Matrix.diagonal_apply]
    by_cases hzy : z = y
    · subst hzy
      simp [energy, ε', incl]
    · simp [hzy, Ne.symm hzy]
  have hcoup : IsWeakCoupling o' ε' S Δ (√2 ^ k * v) k d :=
    { energy_vacuum := h.energy_vacuum
      le_energy := fun e a ha ↦ h.le_energy e a fun h' ↦ ha (Subtype.ext h')
      gap_pos := h.gap_pos
      card_support_le := h.card_support_le
      one_le := h.one_le
      card_terms_le := h.card_terms_le
      nonneg := h.nonneg
      weak := h.weak }
  have hweak := hcoup.isWeakPerturbationIn (σ := σ.restrict s ho)
    (fun i ↦ isLocal_siteMatrix ho (h.mem_localAlgebra i)) fun i ↦
      norm_siteMatrix_le s h.bound_nonneg fun m ↦ by
        rw [re_basisInner_self, re_basisInner_self, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (h.bounded i m) 2
  obtain ⟨E₀, ψ, hψ⟩ := hweak.exists_isDressedVacuum (q := fun x ↦ q (incl s x))
    (fun x y hxy ↦ by rw [incl_join ho, hq _ _ ((apart_incl ho x y).2 hxy)])
    (fun x hx y hxy ↦ hσ _ hx _ ((apart_incl ho x y).2 hxy)) fun i x y hxy ↦ hA i _ _ hxy
  rw [← hmat] at hψ
  -- The matrix is Hermitian.
  have hHsymm : IsAdjoint b H H := by
    refine IsAdjoint.add (isAdjoint_iff.2 fun y z ↦ ?_) h.isAdjoint
    rw [energyEnd_basis, energyEnd_basis, map_smul, map_smul, b.repr_self, b.repr_self,
      Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_apply, Finsupp.single_apply]
    by_cases hzy : y = z
    · subst hzy
      simp
    · simp [hzy, Ne.symm hzy]
  have hform : ∀ f f', basisInner b (siteEmb b s f) (H (siteEmb b s f')) =
      basisInner (Pi.basisFun ℂ (Config fun e ↦ s e)) f ((siteMatrix b s H).mulVecLin f') :=
    fun f f' ↦ by rw [basisInner_siteEmb, Matrix.mulVecLin_apply, siteMatrix_mulVec]
  have hsymm : IsAdjoint (Pi.basisFun ℂ (Config fun e ↦ s e)) (siteMatrix b s H).mulVecLin
      (siteMatrix b s H).mulVecLin := fun f f' ↦ by
    rw [← hform, ← star_basisInner, ← hform, star_basisInner, hHsymm]
  have hreal : ∀ (lam : ℂ) (φ : Config (fun e ↦ s e) → ℂ), φ ≠ 0 →
      siteMatrix b s H *ᵥ φ = lam • φ → basisInner b (siteEmb b s φ) (H (siteEmb b s φ)) =
        lam * basisInner b (siteEmb b s φ) (siteEmb b s φ) := fun lam φ _ hlam ↦ by
    rw [hform, Matrix.mulVecLin_apply, hlam, map_smul, smul_eq_mul, basisInner_siteEmb,
      siteCoord_siteEmb]
  -- Two eigenvectors of the matrix with eigenvalues at most `e`.
  have he' := mem_minMaxBoundsOn_of_le_range (b' := Pi.basisFun ℂ (Config fun e ↦ s e))
    (A := (siteMatrix b s H).mulVecLin) (siteEmb_injective s)
    (fun f f' ↦ by rw [basisInner_siteEmb, siteCoord_siteEmb]) hform (L := ⊤) le_top hW hrange hWe
  obtain ⟨φ, hφ, hφe⟩ := exists_eigenvectors_of_mem_minMaxBoundsOn hsymm
    (fun _ _ ↦ Submodule.mem_top) he'
  choose hφL μ hμ hμe using hφe
  have hex : ∃ i, (μ i : ℂ) ≠ E₀ := by
    by_contra! hall
    have h0 := hψ.eq_smul (φ 0) (by rw [← hall 0]; exact hμ 0)
    have h1 := hψ.eq_smul (φ 1) (by rw [← hall 1]; exact hμ 1)
    have h2 : φ 1 o' • φ 0 + (-φ 0 o') • φ 1 = 0 := by
      rw [h0, h1]
      simp only [Pi.smul_apply, hψ.apply_vacuum, smul_eq_mul, mul_one, smul_smul]
      rw [← add_smul]
      ring_nf
      simp
    have h3 := LinearIndependent.pair_iff.1 (show LinearIndependent ℂ ![φ 0, φ 1] by
      convert hφ using 1
      ext i
      fin_cases i <;> rfl) _ _ h2
    have h4 : φ 0 = 0 := by
      rw [h0, neg_eq_zero.1 h3.2, zero_smul]
    exact hφ.ne_zero 0 h4
  obtain ⟨i, hi⟩ := hex
  have hgap := hψ.gap (μ i) (φ i) (hφ.ne_zero i) (hμ i) hi
  rw [Complex.ofReal_re] at hgap
  -- The lowest eigenvalue of the matrix is a trial energy.
  have hψ0 : ψ ≠ 0 := fun h0 ↦ by
    have := hψ.apply_vacuum
    rw [h0] at this
    simp at this
  have hle : minMaxValueOn b H ⊤ 0 ≤ E₀.re := by
    refine csInf_le ⟨_, fun e he ↦ le_of_mem_minMaxBoundsOn
      (fun x _ ↦ h.neg_le_re_basisInner x) he⟩ (mem_minMaxBoundsOn_zero_of_le
        (Submodule.mem_top (x := siteEmb b s ψ))
        ((map_ne_zero_iff _ (siteEmb_injective s)).2 hψ0) (le_of_eq ?_))
    have h1 : basisInner b (siteEmb b s ψ) (siteEmb b s ψ) =
        ((basisInner b (siteEmb b s ψ) (siteEmb b s ψ)).re : ℂ) :=
      (Complex.conj_eq_iff_re.1 (star_basisInner _ _)).symm
    rw [hreal E₀ ψ hψ0 hψ.mulVec_eq, h1, Complex.re_mul_ofReal, Complex.ofReal_re]
  linarith [hμe i]

/-- **The ground state has the symmetries of the vacuum.** Under the same assumptions, let `P` be an
orthogonal projection that commutes with the energy of the sites and with the sum of the terms, and
fixes the vacuum. Then the lowest min–max value on the range of `P` is the one on all states. -/
theorem minMaxValueOn_range_eq {Q : Type*} [AddCommGroup Q] {q : Config X → Q}
    (hq : ∀ x y, Apart o x y → q (join o x y) = q x + q y)
    (hσ : ∀ x, q x = 0 → σ.IsCentral x)
    (hA : ∀ i x y, b.repr (A i (b y)) x ≠ 0 → q x = q y) {P : Module.End ℂ M}
    (hP : IsAdjoint b P P) (hP2 : P * P = P) (hPD : Commute P (energyEnd b ε))
    (hPA : Commute P (∑ i, A i)) (hPo : P (b o) = b o) :
    minMaxValueOn b (energyEnd b ε + ∑ i, A i) (LinearMap.range P) 0 =
      minMaxValueOn b (energyEnd b ε + ∑ i, A i) ⊤ 0 := by
  refine ManyBody.minMaxValueOn_range_eq hP hP2 hPD hPA h.re_basisInner_energyEnd_nonneg
    (mul_nonneg (Nat.cast_nonneg _) h.bound_nonneg) h.isL2Bounded_sum hPo (b.ne_zero o) ?_
    h.gap_pos' fun t h0 h1 e he ↦ ?_
  · rw [energyEnd_basis, energy, Finset.sum_eq_zero fun e _ ↦ h.energy_vacuum e]
    simp
  · rw [Finset.smul_sum] at he ⊢
    refine (h.smul h0 h1).add_le_of_mem_minMaxBoundsOn hq hσ (fun i x y hxy ↦ hA i x y ?_) he
    intro h2
    rw [LinearMap.smul_apply, map_smul, Finsupp.smul_apply, h2, smul_zero] at hxy
    exact hxy rfl

/-- `H` as a diagonal operator plus one bounded symmetric term. -/
theorem isDiagonalAddTerms : IsDiagonalAddTerms b (energyEnd b ε + ∑ i, A i) (energy ε)
    (fun _ : Unit ↦ ∑ i, A i) fun _ ↦ Fintype.card ι * v where
  apply_basis y := by
    rw [LinearMap.add_apply, energyEnd_basis]
    simp
  nonneg _ := mul_nonneg (Nat.cast_nonneg _) h.bound_nonneg
  bounded _ := h.isL2Bounded_sum
  symm _ := h.isAdjoint

/-- **The gap of the self-adjoint operator**: when finitely many configurations have energy below
every level, the closure of `H = Σ_e ε_e + Σ_i A_i` on the square-summable combinations of the
configurations is self-adjoint, its lowest spectral value `E₀` is a simple eigenvalue, and the rest
of the spectrum is at least `E₀ + Δ - 2 e 2^{k/2} v d`. This is the case `L = ⊤`; it holds with the
same `E₀` on every invariant subspace `L ≠ 0` with the same lowest min–max value, such as the range
of a projection (`LGT.ProductVacuum.IsWeakPerturbationOn.minMaxValueOn_range_eq`). -/
theorem isGappedOperator {Q : Type*} [AddCommGroup Q] {q : Config X → Q}
    (hq : ∀ x y, Apart o x y → q (join o x y) = q x + q y)
    (hσ : ∀ x, q x = 0 → σ.IsCentral x)
    (hA : ∀ i x y, b.repr (A i (b y)) x ≠ 0 → q x = q y)
    (hfin : ∀ r, {y | energy ε y ≤ r}.Finite) {L : Submodule ℂ M} (hL : L ≠ ⊥)
    (hHL : ∀ x ∈ L, (energyEnd b ε + ∑ i, A i) x ∈ L) (hAL : ∀ x ∈ L, (∑ i, A i) x ∈ L)
    (h0 : minMaxValueOn b (energyEnd b ε + ∑ i, A i) L 0 =
      minMaxValueOn b (energyEnd b ε + ∑ i, A i) ⊤ 0) :
    IsGappedOperator (operatorOn (M := L) (toL2Closure b L)
        ((energyEnd b ε + ∑ i, A i).restrict hHL)).closure
      (minMaxValueOn b (energyEnd b ε + ∑ i, A i) ⊤ 0)
      (Δ - 2 * Real.exp 1 * (√2 ^ k * v) * d) := by
  rw [← h0]
  refine h.isDiagonalAddTerms.isGappedOperator_of_forall_le hfin hHL (by simpa using hAL) hL
    h.gap_pos' fun e he ↦ ?_
  rw [h0]
  exact h.add_le_of_mem_minMaxBoundsOn hq hσ hA (minMaxBoundsOn_mono le_top he)

end IsWeakPerturbationOn

end ProductVacuum

end LGT

end
