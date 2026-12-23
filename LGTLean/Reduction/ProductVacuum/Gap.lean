/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.ClusterEquation
import QICLean.ManyBody.Hamiltonian.GroundSpace

/-!
# The gap of a weakly perturbed product vacuum

Let `H = Σ_e ε_e + Σ_p V_p` be a weak perturbation of a product vacuum
(`LGT.ProductVacuum.IsWeakPerturbation`): one-site energies vanishing on the vacuum state of the
site and at least `Δ` elsewhere, terms supported on at most `k` sites, at most `d` of them at
any site, with column sums at most `v`, and `2 e v d (k + 1) ≤ Δ`. Put `η = 2 e v d`, so that
`η ≤ Δ / (k + 1)`. Then

* `H` has an eigenvector `ψ` whose component on the vacuum is one, and its eigenvalue `E₀` is
  geometrically simple;
* every other eigenvalue has real part at least `Re E₀ + (Δ - η)`;
* if the terms preserve a charge `q` and every configuration of charge `c` other than the vacuum
  has at least `n` excited sites, then every other eigenvalue with an eigenvector of charge `c`
  has real part at least `Re E₀ + (Δ - η) n`.

The constants do not depend on the number of sites, on the number of states of a site, or on the
number of terms. No Hermiticity is assumed; for a Hermitian `H` the number `E₀` is the ground
state energy and `H` is gapped with a unique ground state.

*Proof.* Let `T` be the solution of the cluster equation, `ψ = e^T |o⟩` and `K = e^{-T} H e^T`, so
that `K |o⟩ = E₀ |o⟩`. For the creation operator `a†_x` of a configuration `x`,
`K |x⟩ = a†_x K |o⟩ + [K, a†_x] |o⟩ = (E₀ + ε(x)) |x⟩ + Σ_p [e^{-T} V_p e^T, a†_x] |o⟩`, and the
commutators vanish for the terms that act on no excited site of `x`; there are at most
`d |supp x|` others, each contributing at most `2 e v`. So `K` differs from the diagonal operator
`E₀ + ε` by at most `η |supp x|` on `|x⟩`, in the `ℓ¹` norm, while `ε(x) ≥ Δ |supp x|`; an
eigenvector of `K` with eigenvalue `λ`, `Re λ < Re E₀ + (Δ - η) n`, whose configurations have at
least `n` excited sites has no component outside the vacuum.

The method is that of the theory of weak perturbations of product ground states, D. Yarotsky,
arXiv:math-ph/0412040 and J. Stat. Phys. 118 (2005) 119; the argument here is a variant for a
finite system with constants of its own, not a transcription. This file mentions no gauge theory;
it belongs in QICLean.

## Main definitions

* `LGT.ProductVacuum.IsDressedVacuum` — the conclusions above for a matrix `H`.
* `LGT.ProductVacuum.IsDressing` — the same before a charge is chosen, in terms of the operator
  `e^T`; for nonabelian symmetries see `LGTLean/Reduction/ProductVacuum/Symmetry.lean`.

## Main results

* `LGT.ProductVacuum.IsWeakPerturbation.exists_isDressedVacuum` — a weak perturbation of a
  product vacuum has a dressed vacuum with gap `Δ - 2 e v d`.
* `LGT.ProductVacuum.IsDressedVacuum.unique` — the dressed vacuum is unique.
* `LGT.ProductVacuum.IsDressedVacuum.isGapped` — for a Hermitian matrix, the ground state is
  unique and the Hamiltonian is gapped.
-/

open ManyBody
open scoped Matrix ComplexOrder

noncomputable section

namespace LGT

namespace ProductVacuum

/-! ### Eigenvectors of nearly diagonal operators in the `ℓ¹` norm -/

section Diagonal

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- **An eigenvector of a nearly diagonal operator**: if `K |x⟩` differs from `a(x) |x⟩` by at most
`b(x)`, then every eigenvector satisfies `Σ_x |λ - a(x)| |f x| ≤ Σ_x b(x) |f x|`. -/
theorem sum_norm_sub_mul_le {K : L1 Ω →L[ℂ] L1 Ω} {a : Ω → ℂ} {b : Ω → ℝ}
    (hK : ∀ x, ‖K (ket x) - a x • ket x‖ ≤ b x) {f : L1 Ω} {lam : ℂ} (hf : K f = lam • f) :
    ∑ x, ‖lam - a x‖ * ‖f x‖ ≤ ∑ x, b x * ‖f x‖ := by
  have key : lam • f - diag a f = ∑ x, f x • (K (ket x) - a x • ket x) := by
    rw [← hf, apply_eq_sum K, apply_eq_sum (diag a), ← Finset.sum_sub_distrib]
    simp only [diag_ket, smul_sub]
  calc _ = ‖lam • f - diag a f‖ := by
        rw [PiLp.norm_eq_of_L1]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [PiLp.sub_apply, PiLp.smul_apply, diag_apply, smul_eq_mul, ← sub_mul, norm_mul]
    _ ≤ _ := by
        rw [key]
        refine norm_sum_le_of_le _ fun x _ ↦ ?_
        rw [norm_smul, mul_comm]
        gcongr
        exact hK x

end Diagonal

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] (o : Config X) {Q : Type*} [AddCommGroup Q]

/-! ### Dressed vacua -/

/-- **A dressed vacuum** of a matrix `H` on configurations, with gap `δ` for every excited site:
an eigenvector `ψ` with component one on the vacuum `o`, neutral for the charge `q`, whose
eigenvalue `E₀` is simple and separated from every other eigenvalue by `δ`, and by `δ n` from the
other eigenvalues with an eigenvector of a charge whose configurations have at least `n` excited
sites. -/
structure IsDressedVacuum (H : Matrix (Config X) (Config X) ℂ) (δ : ℝ) (q : Config X → Q)
    (E₀ : ℂ) (ψ : Config X → ℂ) : Prop where
  /-- `ψ` is an eigenvector. -/
  mulVec_eq : H *ᵥ ψ = E₀ • ψ
  /-- The component of `ψ` on the vacuum is one. -/
  apply_vacuum : ψ o = 1
  /-- `ψ` is neutral. -/
  neutral : ∀ x, q x ≠ 0 → ψ x = 0
  /-- The eigenvalue `E₀` is simple. -/
  eq_smul : ∀ φ : Config X → ℂ, H *ᵥ φ = E₀ • φ → φ = φ o • ψ
  /-- Every other eigenvalue is at a distance `δ`. -/
  gap : ∀ (lam : ℂ) (φ : Config X → ℂ), φ ≠ 0 → H *ᵥ φ = lam • φ → lam ≠ E₀ →
    E₀.re + δ ≤ lam.re
  /-- Every other eigenvalue with an eigenvector of charge `c` is at a distance `δ n`, when the
  configurations of charge `c` other than the vacuum have at least `n` excited sites. -/
  charge_gap : ∀ (c : Q) (n : ℕ), (∀ x, q x = c → x ≠ o → n ≤ (excited o x).card) →
    ∀ (lam : ℂ) (φ : Config X → ℂ), φ ≠ 0 → H *ᵥ φ = lam • φ → (∀ x, q x ≠ c → φ x = 0) →
      lam ≠ E₀ → E₀.re + δ * n ≤ lam.re

namespace IsDressedVacuum

variable {o} {H : Matrix (Config X) (Config X) ℂ} {δ : ℝ} {q : Config X → Q} {E₀ : ℂ}
  {ψ : Config X → ℂ}

/-- **The energy of a nonzero charge**: every eigenvalue with an eigenvector of charge `c ≠ 0` is
at least `δ n` above the vacuum, when the configurations of charge `c` have at least `n` excited
sites. -/
theorem le_of_charge_ne_zero (h : IsDressedVacuum o H δ q E₀ ψ) {c : Q} (hc : c ≠ 0) {n : ℕ}
    (hn : ∀ x, q x = c → n ≤ (excited o x).card) {lam : ℂ} {φ : Config X → ℂ} (hφ : φ ≠ 0)
    (hlam : H *ᵥ φ = lam • φ) (hφc : ∀ x, q x ≠ c → φ x = 0) : E₀.re + δ * n ≤ lam.re := by
  refine h.charge_gap c n (fun x hx _ ↦ hn x hx) lam φ hφ hlam hφc ?_
  rintro rfl
  refine hφ (funext fun x ↦ ?_)
  have h1 := congrFun (h.eq_smul φ hlam) x
  by_cases hx : q x = 0
  · exact hφc x fun h' ↦ hc (h'.symm.trans hx)
  · rw [h1, Pi.smul_apply, h.neutral x hx, smul_zero, Pi.zero_apply]

theorem ne_zero (h : IsDressedVacuum o H δ q E₀ ψ) : ψ ≠ 0 := fun h0 ↦ by
  simpa [h0] using h.apply_vacuum

/-- **The dressed vacuum is unique**, for a positive gap and whatever the charges. -/
theorem unique (h : IsDressedVacuum o H δ q E₀ ψ) {Q' : Type*} [AddCommGroup Q']
    {q' : Config X → Q'} {E₀' : ℂ} {ψ' : Config X → ℂ} (h' : IsDressedVacuum o H δ q' E₀' ψ')
    (hδ : 0 < δ) : E₀' = E₀ ∧ ψ' = ψ := by
  have hE : E₀' = E₀ := by
    by_contra hne
    have h1 := h.gap E₀' ψ' h'.ne_zero h'.mulVec_eq hne
    have h2 := h'.gap E₀ ψ h.ne_zero h.mulVec_eq (Ne.symm hne)
    linarith
  subst hE
  refine ⟨rfl, ?_⟩
  rw [h.eq_smul ψ' h'.mulVec_eq, h'.apply_vacuum, one_smul]

/-- The eigenvalue of a Hermitian matrix at its dressed vacuum is real. -/
theorem ofReal_re (h : IsDressedVacuum o H δ q E₀ ψ) (hH : H.IsHermitian) :
    ((E₀.re : ℝ) : ℂ) = E₀ := by
  have h1 : star ψ ⬝ᵥ (H *ᵥ ψ) = E₀ * (star ψ ⬝ᵥ ψ) := by
    rw [h.mulVec_eq, _root_.dotProduct_smul, smul_eq_mul]
  have h2 : star (star ψ ⬝ᵥ (H *ᵥ ψ)) = star ψ ⬝ᵥ (H *ᵥ ψ) := by
    rw [← Matrix.star_dotProduct, Matrix.star_mulVec, hH.eq, ← Matrix.dotProduct_mulVec]
  have h3 : star (star ψ ⬝ᵥ ψ) = star ψ ⬝ᵥ ψ := (Matrix.star_dotProduct ψ ψ).symm
  have h4 : star ψ ⬝ᵥ ψ ≠ 0 := fun h0 ↦ h.ne_zero (dotProduct_star_self_eq_zero.mp h0)
  rw [h1, star_mul, h3, mul_comm] at h2
  exact Complex.conj_eq_iff_re.mp (mul_right_cancel₀ h4 h2)

/-- **The gap of a Hermitian Hamiltonian**: `H` is gapped at the energy of its dressed vacuum,
with gap `δ`, and its ground space is one-dimensional. -/
theorem isGapped (h : IsDressedVacuum o H δ q E₀ ψ) (hH : H.IsHermitian) :
    IsGapped H E₀.re δ ∧ groundSpace H E₀.re = ℂ ∙ WithLp.toLp 2 ψ := by
  have hE := h.ofReal_re hH
  have hspan : groundSpace H E₀.re = ℂ ∙ WithLp.toLp 2 ψ := by
    ext φ
    rw [mem_groundSpace_iff_mulVec, hE, Submodule.mem_span_singleton]
    constructor
    · intro hφ
      refine ⟨φ o, ?_⟩
      ext x
      exact (congrFun (h.eq_smul _ hφ) x).symm
    · rintro ⟨a, rfl⟩
      rw [WithLp.ofLp_smul, Matrix.mulVec_smul, h.mulVec_eq, smul_comm]
  refine ⟨⟨?_, fun μ hμ ↦ ?_⟩, hspan⟩
  · rw [hspan, Ne, Submodule.span_singleton_eq_bot]
    exact fun h0 ↦ h.ne_zero (congrArg WithLp.ofLp h0)
  · obtain ⟨φ, hφ⟩ := hμ.exists_hasEigenvector
    have h1 : H *ᵥ WithLp.ofLp φ = μ • WithLp.ofLp φ := congrArg WithLp.ofLp hφ.apply_eq_smul
    have h2 : (μ.re : ℂ) = μ := by
      have := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH).conj_eigenvalue_eq_self hμ
      exact Complex.conj_eq_iff_re.mp this
    by_cases hne : μ = E₀
    · exact Or.inl (hne.trans hE.symm)
    · refine Or.inr ?_
      rw [← h2, Complex.real_le_real]
      exact h.gap μ _ (fun h0 ↦ hφ.2 (WithLp.ofLp_injective 2 h0)) h1 hne

end IsDressedVacuum

/-! ### The dressed vacuum of a weak perturbation -/

/-- **A dressing** of the vacuum of a matrix `H` by the invertible operator `S = e^{a†(T)}`: the
state `S |o⟩` is an eigenvector of `H` with a simple eigenvalue `E₀`, and an eigenvector `φ` with
another eigenvalue `λ` satisfies `Re λ ≥ Re E₀ + δ n` as soon as the configurations of `S⁻¹ φ`,
other than the vacuum, have at least `n` excited sites. -/
structure IsDressing (H : Matrix (Config X) (Config X) ℂ) (δ : ℝ) (T : Config X → ℂ) (E₀ : ℂ) :
    Prop where
  /-- The dressing does not change the component on the vacuum. -/
  apply_vacuum : ∀ f : L1 (Config X), NormedSpace.exp (creation o T) f o = f o
  /-- The dressed vacuum is an eigenvector. -/
  mulVec_eq : H *ᵥ WithLp.ofLp (NormedSpace.exp (creation o T) (ket o)) =
    E₀ • WithLp.ofLp (NormedSpace.exp (creation o T) (ket o))
  /-- Its eigenvalue is simple. -/
  eq_smul : ∀ φ : Config X → ℂ, H *ᵥ φ = E₀ • φ →
    φ = φ o • WithLp.ofLp (NormedSpace.exp (creation o T) (ket o))
  /-- The other eigenvalues, by the excitations of the undressed eigenvector. -/
  gap : ∀ (n : ℕ) (lam : ℂ) (φ : Config X → ℂ), φ ≠ 0 → H *ᵥ φ = lam • φ → lam ≠ E₀ →
    (∀ x, NormedSpace.exp (-creation o T) (WithLp.toLp 1 φ) x ≠ 0 → x ≠ o →
      n ≤ (excited o x).card) → E₀.re + δ * n ≤ lam.re

variable {ι : Type*} [Fintype ι] {S : ι → Finset E} {o}
  {ε : ∀ e, X e → ℝ} {Φ : Interaction X S} {Δ v : ℝ} {k d : ℕ}

namespace IsWeakPerturbation

/-- **The conjugated Hamiltonian is nearly diagonal.** For a solution `T` of the cluster equation,
`K = e^{-T} H e^T` sends `|x⟩` to `(E₀ + ε(x)) |x⟩` up to an error of norm at most
`2 e v d |supp x|`, where `E₀ = ⟨o| e^{-T} (Σ_p V_p) e^T |o⟩`. -/
theorem norm_conjExp_ket_sub_le (h : IsWeakPerturbation o ε Φ Δ v k d) {T : Config X → ℂ}
    (hT : ∀ e, siteNorm o T e ≤ 1 / (2 * k))
    (heq : ∀ x ≠ o, (energy ε x : ℂ) * T x =
      -(conjExp (creation o T) (ofMatrix Φ.hamiltonian) (ket o) x)) (x : Config X) :
    ‖conjExp (creation o T) (diag (fun y ↦ (energy ε y : ℂ)) + ofMatrix Φ.hamiltonian) (ket x) -
        (conjExp (creation o T) (ofMatrix Φ.hamiltonian) (ket o) o + energy ε x) • ket x‖ ≤
      2 * Real.exp 1 * v * d * (excited o x).card := by
  set C := creation o T with hC
  set E₀ := conjExp C (ofMatrix Φ.hamiltonian) (ket o) o with hE₀
  have hadd : ∀ x y, Apart o x y →
      (energy ε (join o x y) : ℂ) = (energy ε x : ℂ) + (energy ε y : ℂ) := fun x y hxy ↦ by
    rw [h.energy_join hxy]
    push_cast
    rfl
  set D := diag (fun y : Config X ↦ (energy ε y : ℂ)) with hD
  set W := creation o fun x ↦ (energy ε x : ℂ) * T x with hW
  have hsplit : conjExp C (D + ofMatrix Φ.hamiltonian) =
      D + W + conjExp C (ofMatrix Φ.hamiltonian) := by
    rw [conjExp_add, conjExp_of_mul_eq (diag_mul_creation o hadd T) (commute_creation o _ _)]
  -- The vacuum is an eigenvector.
  have hvac : (D + W + conjExp C (ofMatrix Φ.hamiltonian)) (ket o) = E₀ • ket o := by
    ext y
    rw [add_apply, add_apply, hD, diag_ket, h.energy_eq_zero, Complex.ofReal_zero, zero_smul,
      zero_add, PiLp.add_apply, creation_vacuum_apply, PiLp.smul_apply, ket_apply]
    by_cases hy : y = o
    · rw [hy, h.energy_eq_zero, Complex.ofReal_zero, zero_mul, zero_add]
      simp [hE₀]
    · rw [heq y hy]
      simp [hy]
  have hWx : Commute W (create o x) :=
    commute_creation_of_forall o fun y _ ↦ commute_create o y x
  have hCx : Commute C (create o x) :=
    commute_creation_of_forall o fun y _ ↦ commute_create o y x
  set F : ι → L1 (Config X) →L[ℂ] L1 (Config X) := fun p ↦ conjExp C (ofMatrix (Φ.term p)) with hF
  have hsum : conjExp C (ofMatrix Φ.hamiltonian) = ∑ p, F p := by
    rw [Interaction.hamiltonian, ofMatrix_sum, conjExp_sum]
  have hcomm : (D + W + conjExp C (ofMatrix Φ.hamiltonian)) * create o x =
      create o x * (D + W + conjExp C (ofMatrix Φ.hamiltonian)) + (energy ε x : ℂ) • create o x +
        ∑ p, (F p * create o x - create o x * F p) := by
    rw [hsum, add_mul, add_mul, mul_add, mul_add, hD, diag_mul_create o hadd, hWx.eq,
      Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
    abel
  have hdiff : conjExp C (D + ofMatrix Φ.hamiltonian) (ket x) - (E₀ + energy ε x) • ket x =
      ∑ p, (F p * create o x - create o x * F p) (ket o) := by
    have h1 := congrArg (fun B : L1 (Config X) →L[ℂ] L1 (Config X) ↦ B (ket o)) hcomm
    simp only [mul_apply_eq_comp, add_apply _ (∑ p, (F p * create o x - create o x * F p)),
      add_apply _ ((energy ε x : ℂ) • create o x), smul_apply, create_vacuum, hvac, map_smul,
      sum_apply] at h1
    rw [hsplit, h1]
    module
  rw [hdiff]
  -- Only the terms acting on an excited site of `x` contribute.
  have hterm : ∀ p, ‖(F p * create o x - create o x * F p) (ket o)‖ ≤
      if ∃ e ∈ S p, x e ≠ o e then 2 * (v * Real.exp 1) else 0 := by
    intro p
    split_ifs with hp
    · have h1 : ‖F p‖ ≤ v * Real.exp 1 :=
        norm_conjExp_creation_le o (Φ.mem p) (h.norm_term_le p) (h.sum_norm_near_le_half hT p)
      have h2 := norm_create_le o x
      refine (norm_apply_ket_le _ _).trans ((norm_sub_le _ _).trans ?_)
      rw [two_mul]
      refine add_le_add ((norm_mul_le _ _).trans ?_) ((norm_mul_le _ _).trans ?_)
      · exact (mul_le_of_le_one_right (norm_nonneg _) h2).trans h1
      · exact (mul_le_of_le_one_left (norm_nonneg _) h2).trans h1
    · push Not at hp
      have h3 : Commute (F p) (create o x) :=
        commute_conjExp hCx (commute_create_ofMatrix o (Φ.mem p) hp).symm
      rw [h3.eq, sub_self, zero_apply, norm_zero]
  have hv := h.nonneg
  calc _ ≤ ∑ p, if ∃ e ∈ S p, x e ≠ o e then 2 * (v * Real.exp 1) else 0 :=
        norm_sum_le_of_le _ fun p _ ↦ hterm p
    _ = (Finset.univ.filter fun p ↦ ∃ e ∈ S p, x e ≠ o e).card * (2 * (v * Real.exp 1)) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (d * (excited o x).card : ℝ) * (2 * (v * Real.exp 1)) := by
        gcongr
        exact_mod_cast h.card_terms_excited_le x
    _ = _ := by ring

/-- The gap is positive: `2 e v d ≤ Δ / (k + 1) < Δ`. -/
theorem gap_sub_pos (h : IsWeakPerturbation o ε Φ Δ v k d) :
    Δ * (k / (k + 1)) ≤ Δ - 2 * Real.exp 1 * v * d := by
  have h1 : 2 * Real.exp 1 * v * d ≤ Δ / (k + 1) := by
    rw [le_div_iff₀ (by positivity)]
    exact h.weak
  have h2 : Δ * (k / (k + 1)) = Δ - Δ / (k + 1) := by field_simp; ring
  linarith

/-- **The dressing of a weakly perturbed product vacuum.** Let `H = Σ_e ε_e + Σ_p V_p` be a weak
perturbation, `2 e v d (k + 1) ≤ Δ`, and let `L` be a subspace preserved by the cluster equation.
There is `T` in `L` such that `e^T` dresses the vacuum of `H`, with `δ = Δ - 2 e v d`. -/
theorem exists_isDressing (h : IsWeakPerturbation o ε Φ Δ v k d)
    (L : Submodule ℂ (Config X → ℂ)) (hL : ∀ T ∈ L, h.step T ∈ L) :
    ∃ T ∈ L, ∃ E₀, IsDressing o (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + Φ.hamiltonian)
      (Δ - 2 * Real.exp 1 * v * d) T E₀ := by
  classical
  obtain ⟨T, hTL, hT0, hT, heq⟩ := h.exists_cluster_solution_mem L hL
  set C := creation o T with hC
  set E₀ := conjExp C (ofMatrix Φ.hamiltonian) (ket o) o with hE₀
  set H := Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + Φ.hamiltonian with hH
  have hHop : ofMatrix H = diag (fun x ↦ (energy ε x : ℂ)) + ofMatrix Φ.hamiltonian := by
    rw [hH, ofMatrix_add, ofMatrix_diagonal]
  have hK := h.norm_conjExp_ket_sub_le hT heq
  rw [← hHop] at hK
  set K := conjExp C (ofMatrix H) with hKdef
  have hKvac : K (ket o) = E₀ • ket o := by
    have h1 := hK o
    rw [(excited_eq_empty_iff o).mpr rfl, Finset.card_empty, Nat.cast_zero, mul_zero,
      norm_le_zero_iff, sub_eq_zero, h.energy_eq_zero, Complex.ofReal_zero, add_zero] at h1
    exact h1
  have hKe : NormedSpace.exp C * K = ofMatrix H * NormedSpace.exp C := by
    rw [hKdef, conjExp, ← mul_assoc, ← mul_assoc, exp_mul_exp_neg, one_mul]
  have hKe' : K * NormedSpace.exp (-C) = NormedSpace.exp (-C) * ofMatrix H := by
    rw [hKdef, conjExp, mul_assoc, exp_mul_exp_neg, mul_one]
  -- The dressing does not change the component on the vacuum.
  have hcoef : ∀ f : L1 (Config X), NormedSpace.exp C f o = f o := by
    intro f
    have h1 : diag (fun x ↦ if x = o then 1 else 0) * C = 0 := by
      refine ext_ket fun y ↦ ?_
      rw [mul_apply_eq_comp, hC, creation_ket, map_sum, zero_apply]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hx : x = o
      · rw [hx, hT0, zero_smul, map_zero]
      · rw [map_smul, create_ket]
        split_ifs with hxy
        · rw [diag_ket, ite_eq_right, zero_smul, smul_zero]
          intro hj
          refine hx (funext fun e ↦ ?_)
          by_contra he
          have := congrFun hj e
          rw [join, ite_eq_right he] at this
          exact he this
        · rw [map_zero, smul_zero]
    have h2 := congrArg (fun B : L1 (Config X) →L[ℂ] L1 (Config X) ↦ B f o)
      (mul_exp_of_mul_eq_zero h1)
    simpa [mul_apply_eq_comp] using h2
  -- Matrix eigenvectors are eigenvectors of `K` after undressing.
  have hund : ∀ (lam : ℂ) (φ : Config X → ℂ), H *ᵥ φ = lam • φ →
      K (NormedSpace.exp (-C) (WithLp.toLp 1 φ)) =
        lam • NormedSpace.exp (-C) (WithLp.toLp 1 φ) := by
    intro lam φ hφ
    have h1 : ofMatrix H (WithLp.toLp 1 φ) = lam • WithLp.toLp 1 φ := by
      ext x
      rw [ofMatrix_apply]
      exact congrFun hφ x
    rw [← mul_apply_eq_comp, hKe', mul_apply_eq_comp, h1, map_smul]
  have hredress : ∀ φ : L1 (Config X), NormedSpace.exp C (NormedSpace.exp (-C) φ) = φ := by
    intro φ
    rw [← mul_apply_eq_comp, exp_mul_exp_neg, one_apply_eq_self]
  -- An eigenvector of `K` below the bound is a multiple of the vacuum.
  have hη : 0 < Δ - 2 * Real.exp 1 * v * d := by
    refine lt_of_lt_of_le ?_ h.gap_sub_pos
    have := h.gap_pos
    have := h.one_le
    positivity
  have hmain : ∀ (n : ℕ) (lam : ℂ) (f : L1 (Config X)), K f = lam • f →
      (∀ x, f x ≠ 0 → x ≠ o → n ≤ (excited o x).card) →
      lam.re < E₀.re + (Δ - 2 * Real.exp 1 * v * d) * n ∨ lam = E₀ → f = f o • ket o := by
    intro n lam f hf hn hlam
    have h1 := sum_norm_sub_mul_le hK hf
    rw [← sub_nonpos, ← Finset.sum_sub_distrib] at h1
    have h2 : ∀ x, x ≠ o → f x ≠ 0 →
        0 < ‖lam - (E₀ + energy ε x)‖ - 2 * Real.exp 1 * v * d * (excited o x).card := by
      intro x hx hfx
      have h3 : energy ε x + E₀.re - lam.re ≤ ‖lam - (E₀ + energy ε x)‖ := by
        have := Complex.abs_re_le_norm (lam - (E₀ + energy ε x))
        have h4 := neg_abs_le (lam - (E₀ + energy ε x)).re
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re] at this h4
        linarith
      have h5 := h.mul_card_le_energy x
      have h6 : (1 : ℝ) ≤ (excited o x).card := by exact_mod_cast one_le_card_excited o hx
      rcases hlam with hlam | rfl
      · have h7 : (n : ℝ) ≤ (excited o x).card := by exact_mod_cast hn x hfx hx
        have h8 := mul_le_mul_of_nonneg_left h7 hη.le
        linarith
      · have h8 := mul_le_mul_of_nonneg_left h6 hη.le
        linarith
    have h3 : ∀ x ∈ Finset.univ, 0 ≤ ‖lam - (E₀ + energy ε x)‖ * ‖f x‖ -
        2 * Real.exp 1 * v * d * (excited o x).card * ‖f x‖ := by
      intro x _
      by_cases hx : x = o
      · rw [hx, (excited_eq_empty_iff o).mpr rfl]
        simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul, sub_zero]
        positivity
      · by_cases hfx : f x = 0
        · simp [hfx]
        · rw [← sub_mul]
          have := h2 x hx hfx
          positivity
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg h3).mp (le_antisymm h1 (Finset.sum_nonneg h3))
    ext x
    rw [PiLp.smul_apply, ket_apply]
    by_cases hx : x = o
    · simp [hx]
    · rw [ite_eq_right hx, smul_zero]
      by_contra hfx
      have h5 := h4 x (Finset.mem_univ x)
      rw [← sub_mul] at h5
      exact (mul_pos (h2 x hx hfx) (norm_pos_iff.mpr hfx)).ne' h5
  -- The bound on the other eigenvalues.
  have hgap : ∀ (n : ℕ) (lam : ℂ) (φ : Config X → ℂ), φ ≠ 0 → H *ᵥ φ = lam • φ → lam ≠ E₀ →
      (∀ x, NormedSpace.exp (-C) (WithLp.toLp 1 φ) x ≠ 0 → x ≠ o → n ≤ (excited o x).card) →
      E₀.re + (Δ - 2 * Real.exp 1 * v * d) * n ≤ lam.re := by
    intro n lam φ hφ hHφ hne hn
    by_contra! hlt
    set f := NormedSpace.exp (-C) (WithLp.toLp 1 φ) with hf
    have h1 := hmain n lam f (hund lam φ hHφ) hn (Or.inl hlt)
    have h2 : f ≠ 0 := fun h0 ↦ hφ (by
      have := hredress (WithLp.toLp 1 φ)
      rw [← hf, h0, map_zero] at this
      exact (congrArg WithLp.ofLp this).symm)
    have h3 := hund lam φ hHφ
    rw [← hf, h1, map_smul, hKvac, smul_comm, ← h1] at h3
    exact hne (smul_left_injective ℂ h2 h3).symm
  refine ⟨T, hTL, E₀, hcoef, ?_, fun φ hφ ↦ ?_, hgap⟩
  · have h1 : ofMatrix H (NormedSpace.exp C (ket o)) = E₀ • NormedSpace.exp C (ket o) := by
      rw [← mul_apply_eq_comp, ← hKe, mul_apply_eq_comp, hKvac, map_smul]
    funext x
    rw [← ofMatrix_apply, h1]
    rfl
  · have h1 := hmain 0 E₀ _ (hund E₀ φ hφ) (fun _ _ _ ↦ Nat.zero_le _) (Or.inr rfl)
    have h2 := hredress (WithLp.toLp 1 φ)
    have h3 : NormedSpace.exp (-C) (WithLp.toLp 1 φ) o = φ o := by
      rw [← hcoef, hredress]
    rw [h1, h3, map_smul] at h2
    exact (congrArg WithLp.ofLp h2).symm

/-- **The dressed vacuum of a weakly perturbed product vacuum.** Let `H = Σ_e ε_e + Σ_p V_p` be a
weak perturbation, `2 e v d (k + 1) ≤ Δ`, and let `q` be a charge that is additive over disjoint
excitations and preserved by the terms. Then `H` has a simple eigenvalue `E₀` with a neutral
eigenvector of component one on the vacuum, and every other eigenvalue has real part at least
`Re E₀ + (Δ - 2 e v d) n`, `n` the least number of excited sites of the configurations, other than
the vacuum, of the charge of its eigenvector. The bounds are uniform in the number of sites, of
states of a site, and of terms.

The gap is at least `Δ k / (k + 1)` (`LGT.ProductVacuum.IsWeakPerturbation.gap_sub_pos`). -/
theorem exists_isDressedVacuum (h : IsWeakPerturbation o ε Φ Δ v k d) {q : Config X → Q}
    (hq : ∀ x y, Apart o x y → q (join o x y) = q x + q y)
    (hΦ : ∀ p x y, Φ.term p x y ≠ 0 → q x = q y) :
    ∃ E₀ ψ, IsDressedVacuum o (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + Φ.hamiltonian)
      (Δ - 2 * Real.exp 1 * v * d) q E₀ ψ := by
  classical
  obtain ⟨T, hTq, E₀, hT⟩ := h.exists_isDressing
    { carrier := {T | ∀ x, q x ≠ 0 → T x = 0}
      add_mem' := fun h1 h2 x hx ↦ by simp [h1 x hx, h2 x hx]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun c T h1 x hx ↦ by simp [h1 x hx] }
    fun T hT ↦ h.step_eq_zero_of_charge hq hΦ hT
  refine ⟨E₀, WithLp.ofLp (NormedSpace.exp (creation o T) (ket o)), hT.mulVec_eq, ?_,
    fun x hx ↦ ?_, hT.eq_smul, fun lam φ hφ hHφ hne ↦ ?_, fun c n hn lam φ hφ hHφ hc hne ↦ ?_⟩
  · rw [hT.apply_vacuum, ket_apply, ite_eq_left rfl]
  · have h1 := (commute_creation_charge o hq hTq fun c ↦ if c = 0 then 1 else 0).exp_left
    have h2 := congrArg (fun B : L1 (Config X) →L[ℂ] L1 (Config X) ↦ B (ket o) x) h1.eq
    simpa [mul_apply_eq_comp, charge_vacuum o hq, hx] using h2
  · have h1 := hT.gap 1 lam φ hφ hHφ hne fun x _ hx ↦ one_le_card_excited o hx
    simpa using h1
  · refine hT.gap n lam φ hφ hHφ hne fun x hx hxo ↦ hn x ?_ hxo
    by_contra hqx
    refine hx ?_
    have h1 := (commute_creation_charge o hq hTq
      fun c' ↦ if c' = c then 1 else 0).neg_left.exp_left
    have h2 := congrArg
      (fun B : L1 (Config X) →L[ℂ] L1 (Config X) ↦ B (WithLp.toLp 1 φ) x) h1.eq
    have h3 : diag (fun y ↦ if q y = c then 1 else 0) (WithLp.toLp 1 φ) = WithLp.toLp 1 φ := by
      ext y
      by_cases hy : q y = c
      · simp [hy]
      · simp [hy, hc y hy]
    simpa [mul_apply_eq_comp, h3, hqx] using h2

end IsWeakPerturbation

end ProductVacuum

end LGT

end
