/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.FiniteFlux

/-!
# Truncation of the electric flux in pure Abelian lattice gauge theory

The pure Kogut–Susskind Hamiltonian on an arbitrary finite lattice, with fluxes in a group `F`,

`H = ∑_e f_e(l_e) + ∑_p (β_p W_p + h.c.)`,

on the finitely supported functions of the flux configurations. As with matter
(`LGTLean/Models/FluxMatter/Leakage.lean`), it generates one unitary group on the square-summable
functions; with `χ = 2 ∑_{p ∋ e} |β_p|` the flux of the link `e` leaks beyond `k + n` by at most
`(χ|T|)^{n+1} / (n+1)!` (`LGT.PureFlux.leakage`), the truncation of all links at `k + n` changes
the evolution by at most `√|E| (χ|T|)^{n+1}/(n+1)! + |E| (χ|T|)^{n+2}/(n+2)!`
(`LGT.PureFlux.truncation`), and fluxes modulo `N` in place of integer fluxes change it by at most
twice this, plus the difference of the electric energies on the fluxes at most `k + n`, for
`2 (k + n) + 1 < N` (`LGT.PureFlux.norm_evolution_zmod_sub_le`).

*Source.* Tong, Albert, McClean, Preskill and Su, arXiv:2110.06942, `main_quantum.tex`, lines
593–684 and `thm:truncate_ham`, lines 954–971, for `U(1)` without matter: `χ = 4 |g_B|` in two
dimensions.
-/

open scoped lp Nat
open ManyBody

noncomputable section

namespace LGT

namespace PureFlux

open AbelianFlux

variable {G : Type*} [Group G] {F : Type*} [AddCommGroup F]
  (χ : Multiplicative F →* G →* ℂˣ) (u : F) {c : G →* ℂˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  {V E : Type*} [DecidableEq V] [DecidableEq E] (Λ : Lattice V E)
  {P : Type*} (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ)

variable (F E) in
/-- The basis of states of definite flux. -/
abbrev fluxBasis : Module.Basis (E → F) ℂ ((E → F) →₀ ℂ) := Finsupp.basisSingleOne

/-- A loop and its adjoint, as a term of the Hamiltonian on the flux basis. -/
def loopTerm (p : P) : Module.End ℂ ((E → F) →₀ ℂ) :=
  β p • raise (fun e ↦ (plaq p).2.flow e • u) + star (β p) • lower fun e ↦ (plaq p).2.flow e • u

omit [DecidableEq E] in
/-- Raising and lowering the fluxes are adjoint. -/
theorem isAdjointPair_raise (w : E → F) :
    IsAdjointPair (fluxBasis F E) (raise w) (lower w) (fun _ ↦ 1) (fun _ ↦ 1) (· + w) (· - w) where
  left l := by simp
  right l := by simp
  left_inv l _ := ⟨by simp, by simp⟩
  right_inv l _ := ⟨by simp, by simp⟩

variable [Fintype V] [Fintype E] [Fintype P] (f : E → F → ℝ)

/-- **The Hermitian Hamiltonian of the pure theory**: real electric energies `f` and the loops
`plaq` with couplings `β` and their adjoints. -/
abbrev hermitianHamiltonian : Module.End ℂ ((E → F) →₀ ℂ) :=
  hamiltonian χ u hc Λ (withReverse Λ plaq) (Sum.elim β fun p ↦ star (β p))
    fun e l ↦ (f e l : ℂ)

theorem hermitianHamiltonian_eq :
    hermitianHamiltonian χ u hc Λ plaq β f =
      diagEnd (fun l ↦ ((∑ e, f e (l e) : ℝ) : ℂ)) + ∑ p, loopTerm u Λ plaq β p := by
  rw [hermitianHamiltonian, hamiltonian_eq, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  congr 1
  · congr 1; funext l; push_cast; rfl
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [withReverse, Sum.elim_inl, Sum.elim_inr, Lattice.Path.flow_reverse, loopTerm,
    ← raise_neg]
  congr 3
  funext e
  simp [neg_smul]

/-- **The Hamiltonian is a diagonal operator plus terms of norm at most `2 |β_p|`.** -/
theorem isDiagonalAddTerms :
    IsDiagonalAddTerms (fluxBasis F E) (hermitianHamiltonian χ u hc Λ plaq β f)
      (fun l ↦ ∑ e, f e (l e)) (loopTerm u Λ plaq β) fun p ↦ 2 * ‖β p‖ where
  apply_basis l := by
    rw [hermitianHamiltonian_eq, LinearMap.add_apply, LinearMap.sum_apply,
      Finsupp.coe_basisSingleOne,
      diagEnd_single, Finsupp.smul_single, smul_eq_mul]
  nonneg p := by positivity
  bounded p := ((isAdjointPair_raise _).smul (β p)).isL2Bounded_add_two (norm_nonneg _)
    fun _ ↦ by simp
  symm p x y := ((isAdjointPair_raise _).smul (β p)).basisInner_add_apply x y

omit [DecidableEq V] [Fintype V] [Fintype E] in
/-- **The flux of a link is a height**, raised by the loops through the link. -/
theorem isHeight {η : F → ℕ} (hη : ∀ l, η (l + u) ≤ η l + 1) (hη' : ∀ l, η (l - u) ≤ η l + 1)
    (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) (e : E) :
    IsHeight (fluxBasis F E) (loopTerm u Λ plaq β) (fun l ↦ η (l e))
      (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0) where
  le_of_notMem p hp l j hj := by
    have h0 : (plaq p).2.flow e = 0 := by simpa using hp
    rcases ((isAdjointPair_raise _).smul (β p)).of_repr_add_ne_zero hj with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
      simp [h0]
  le_of_mem p _ l j hj := by
    have h1 : (plaq p).2.flow e = -1 ∨ (plaq p).2.flow e = 0 ∨ (plaq p).2.flow e = 1 := by
      have := abs_le.1 (hflow p e); omega
    rcases ((isAdjointPair_raise _).smul (β p)).of_repr_add_ne_zero hj
      with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases h1 with h | h | h <;> simp only [Pi.add_apply,
        Pi.sub_apply, h]
    · simpa [sub_eq_add_neg] using hη' (l e)
    · simp
    · simpa using hη (l e)
    · simpa using hη (l e)
    · simp
    · simpa using hη' (l e)

/-- **The evolution of the pure theory** on the square-summable functions of the fluxes: one unitary
group is generated by the Hamiltonian. -/
theorem existsUnique_isGeneratedBy :
    ∃! U, IsGeneratedBy (fluxBasis F E) U (hermitianHamiltonian χ u hc Λ plaq β f) :=
  (isDiagonalAddTerms χ u hc Λ plaq β f).existsUnique_isGeneratedBy

section Bounds

variable {η : F → ℕ} (hη : ∀ l, η (l + u) ≤ η l + 1) (hη' : ∀ l, η (l - u) ≤ η l + 1)
  (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) {U U' : UnitaryFlow ℓ²(E → F, ℂ)}
  (hU : IsGeneratedBy (fluxBasis F E) U (hermitianHamiltonian χ u hc Λ plaq β f))

include hη hη' hflow hU

/-- **Leakage of the flux of a link**, with the constant `2 ∑_{p ∋ e} |β_p|`. -/
theorem leakage (e : E) {k : ℕ} {x : ℓ²(E → F, ℂ)} (hx : x ∈ cutoffSpace fun l ↦ η (l e) ≤ k)
    (n : ℕ) (T : ℝ) :
    ‖U T x - (cutoffSpace fun l ↦ η (l e) ≤ k + n).starProjection (U T x)‖ ≤
      ((2 * ∑ p with (plaq p).2.flow e ≠ 0, ‖β p‖) * |T|) ^ (n + 1) / (n + 1)! * ‖x‖ := by
  rw [Finset.mul_sum]
  exact hU.leakage (isDiagonalAddTerms χ u hc Λ plaq β f)
    (isHeight u Λ plaq β hη hη' hflow e) hx n T

/-- **Truncating the flux of all links**: with `2 ∑_{p ∋ e} |β_p| ≤ χ₀` for every link, the
evolution by the truncated Hamiltonian of a state of flux at most `k` differs by at most
`√|E| (χ₀|T|)^{n+1}/(n+1)! + |E| (χ₀|T|)^{n+2}/(n+2)!`. -/
theorem truncation {χ₀ : ℝ} (hχ : ∀ e, 2 * ∑ p with (plaq p).2.flow e ≠ 0, ‖β p‖ ≤ χ₀)
    (hχ0 : 0 ≤ χ₀) {k n : ℕ}
    (hU' : IsGeneratedBy (fluxBasis F E) U'
      (cutoffEnd (fluxBasis F E) (fun l ↦ ∀ e, η (l e) ≤ k + n) *
        hermitianHamiltonian χ u hc Λ plaq β f *
        cutoffEnd (fluxBasis F E) fun l ↦ ∀ e, η (l e) ≤ k + n))
    {x : ℓ²(E → F, ℂ)} (hx : ∀ e, x ∈ cutoffSpace fun l ↦ η (l e) ≤ k) (T : ℝ) :
    ‖U T x - U' T x‖ ≤ (√(Fintype.card E) * ((χ₀ * |T|) ^ (n + 1) / (n + 1)!) +
      Fintype.card E * ((χ₀ * |T|) ^ (n + 2) / (n + 2)!)) * ‖x‖ :=
  hU.truncation (isDiagonalAddTerms χ u hc Λ plaq β f) (f := fun e l ↦ η (l e))
    (fun e ↦ isHeight u Λ plaq β hη hη' hflow e) hχ0
    (fun e ↦ (Finset.mul_sum _ _ _).symm.trans_le (hχ e)) hU' hx T

end Bounds

/-! ### Fluxes modulo `N` -/

section FiniteFlux

variable {N : ℕ}

variable (E N) in
/-- The integer fluxes of smallest absolute value with given residues modulo `N`. -/
def representative (l : E → ZMod N) : E → ℤ := fun e ↦ (l e).valMinAbs

omit [DecidableEq E] [Fintype E] in
theorem injective_representative : Function.Injective (representative E N) := fun _ _ h ↦
  funext fun e ↦ ZMod.injective_valMinAbs (congrFun h e)

omit [DecidableEq E] [Fintype E] in
theorem mem_range_representative {M : ℕ} (hN : 2 * M + 1 < N) {l : E → ℤ}
    (hl : ∀ e, (l e).natAbs ≤ M) : l ∈ Set.range (representative E N) := by
  have : NeZero N := ⟨by omega⟩
  refine ⟨fun e ↦ (l e : ZMod N), funext fun e ↦ ?_⟩
  refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_, ?_⟩ <;> · have := hl e; omega

omit [DecidableEq E] [Fintype E] in
theorem add_eq_iff_representative {M : ℕ} (hN : 2 * M + 1 < N) {l j : E → ZMod N} {w : E → ℤ}
    (hw : ∀ e, |w e| ≤ 1) (hl : ∀ e, (l e).valMinAbs.natAbs ≤ M)
    (hj : ∀ e, (j e).valMinAbs.natAbs ≤ M) :
    (l + fun e ↦ (w e : ZMod N)) = j ↔ representative E N l + w = representative E N j := by
  rw [funext_iff, funext_iff]
  exact forall_congr' fun e ↦ add_intCast_eq_iff_valMinAbs hN (hw e) (hl e) (hj e)

variable {G' : Type*} [Group G']
  (χ₁ : Multiplicative ℤ →* G →* ℂˣ) {c₁ : G →* ℂˣ} (hc₁ : χ₁ (Multiplicative.ofAdd 1) = c₁)
  (χ' : Multiplicative (ZMod N) →* G' →* ℂˣ) {c' : G' →* ℂˣ}
  (hc' : χ' (Multiplicative.ofAdd 1) = c')

/-- **`ℤ_N` in place of `U(1)` in the pure theory.** Let `U` be the unitary group of the theory with
integer fluxes and electric energies `f`, and `U'` that of the theory with fluxes modulo `N`,
electric energies `f'` and the same plaquette couplings. Let `2 ∑_{p ∋ e} |β_p| ≤ χ₀` for every
link, `2 (k + n) + 1 < N`, and `|f_e - f'_e| ≤ δ_e` on the fluxes at most `k + n`. For a state `x`
of flux at most `k` on every link and its restriction `J x` to the fluxes in `(-N/2, N/2]`
`‖J U(T) x - U'(T) J x‖ ≤
  (2 (√|E| (χ₀|T|)^{n+1}/(n+1)! + |E| (χ₀|T|)^{n+2}/(n+2)!) + |T| ∑_e δ_e) ‖x‖`. -/
theorem norm_evolution_zmod_sub_le {f : E → ℤ → ℝ} {f' : E → ZMod N → ℝ}
    (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) {χ₀ : ℝ}
    (hχ : ∀ e, 2 * ∑ p with (plaq p).2.flow e ≠ 0, ‖β p‖ ≤ χ₀) (hχ0 : 0 ≤ χ₀)
    {U : UnitaryFlow ℓ²(E → ℤ, ℂ)} {U' : UnitaryFlow ℓ²(E → ZMod N, ℂ)}
    (hU : IsGeneratedBy (fluxBasis ℤ E) U (hermitianHamiltonian χ₁ 1 hc₁ Λ plaq β f))
    (hU' : IsGeneratedBy (fluxBasis (ZMod N) E) U' (hermitianHamiltonian χ' 1 hc' Λ plaq β f'))
    {k n : ℕ} (hN : 2 * (k + n) + 1 < N) {δ : E → ℝ}
    (hδ : ∀ e, ∀ l : ZMod N, l.valMinAbs.natAbs ≤ k + n → |f e l.valMinAbs - f' e l| ≤ δ e)
    {x : ℓ²(E → ℤ, ℂ)} (hx : ∀ e, x ∈ cutoffSpace fun l ↦ (l e).natAbs ≤ k) (T : ℝ) :
    ‖pullbackL2 (representative E N) injective_representative (U T x) -
        U' T (pullbackL2 (representative E N) injective_representative x)‖ ≤
      (2 * (√(Fintype.card E) * ((χ₀ * |T|) ^ (n + 1) / (n + 1)!) +
        Fintype.card E * ((χ₀ * |T|) ^ (n + 2) / (n + 2)!)) + (∑ e, δ e) * |T|) * ‖x‖ := by
  have : NeZero N := ⟨by omega⟩
  have hχ' : ∀ e, ∑ p with (plaq p).2.flow e ≠ 0, 2 * ‖β p‖ ≤ χ₀ := fun e ↦
    (Finset.mul_sum _ _ _).symm.trans_le (hχ e)
  refine hU.norm_pullback_sub_le_two (isDiagonalAddTerms χ₁ 1 hc₁ Λ plaq β f)
    (f := fun e l ↦ (l e).natAbs)
    (fun e ↦ isHeight 1 Λ plaq β FluxMatter.natAbs_add_one_le FluxMatter.natAbs_sub_one_le hflow e)
    hχ0 hχ' injective_representative (fun j hj ↦ mem_range_representative hN hj) hU'
    (isDiagonalAddTerms χ' 1 hc' Λ plaq β f')
    (fun e ↦ isHeight 1 Λ plaq β (η := fun l : ZMod N ↦ l.valMinAbs.natAbs)
      natAbs_valMinAbs_add_one_le natAbs_valMinAbs_sub_one_le hflow e) hχ'
    (fun l j hl hj ↦ ?_)
    (Finset.sum_nonneg fun e _ ↦ (abs_nonneg _).trans (hδ e 0 (by simp))) (fun l hl ↦ ?_) hx T
  · simp only [LinearMap.sum_apply, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [loopTerm, LinearMap.add_apply, LinearMap.smul_apply, (isAdjointPair_raise _).left,
      (isAdjointPair_raise _).right, one_smul, map_add, map_smul, Finsupp.add_apply,
      Finsupp.smul_apply]
    congr 2
    · refine repr_basis_eq_repr_basis ?_
      convert add_eq_iff_representative hN (hflow p) hl hj using 3 <;> simp
    · refine repr_basis_eq_repr_basis ?_
      convert add_eq_iff_representative hN (w := -(plaq p).2.flow)
        (fun e ↦ by simpa using hflow p e) hl hj using 2 <;>
      · rw [sub_eq_add_neg]; congr 1; funext e; simp
  · rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ hδ e _ (hl e))

end FiniteFlux

end PureFlux

end LGT

end
