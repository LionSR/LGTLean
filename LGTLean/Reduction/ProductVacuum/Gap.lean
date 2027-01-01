/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.ClusterEquation
import QICLean.ManyBody.Hamiltonian.GroundSpace
import LGTLean.Net.ProductFormula.Basic

/-!
# The gap of a weakly perturbed product vacuum

Let `H = Σ_e ε_e + Σ_p V_p` be a weak perturbation of a product vacuum
(`LGT.ProductVacuum.IsWeakPerturbationIn`): one-site energies vanishing on the vacuum state of the
site and at least `Δ` elsewhere, terms supported on at most `k` sites, at most `d` of them at
any site, of norm at most `v`, and `2 e v d (k + 1) ≤ Δ`. The norm is a block norm
`Σ_I ‖P_I f‖_p`, `P_I f` the part of `f` with excited set `I`: for `p = 1` the bound `v` follows
from column sums at most `v` (`LGT.ProductVacuum.IsWeakPerturbation`), for `p = 2` from operator
norms at most `2^{-k/2} v` (`LGTLean/Reduction/ProductVacuum/OperatorNorm.lean`). Put
`η = 2 e v d`, so that `η ≤ Δ / (k + 1)`. Then

* `H` has an eigenvector `ψ` whose component on the vacuum is one, and its eigenvalue `E₀` is
  geometrically simple;
* every other eigenvalue has real part at least `Re E₀ + (Δ - η)`;
* if the terms preserve a charge `q` and every configuration of charge `c` other than the vacuum
  has at least `n` excited sites, then every other eigenvalue with an eigenvector of charge `c`
  has real part at least `Re E₀ + (Δ - η) n`.

The terms may be local for an exchange factor `σ` (`LGT.ProductVacuum.IsLocal`), such as the even
operators of fermions with their strings. Then `q` has to be such that the neutral configurations
are central; for fermions it contains the parity. In the proof `a†(f)` is then an arbitrary creation
operator, `f` even or not, and commutes with `a†(T)` because `T` is even.

The constants do not depend on the number of sites, on the number of states of a site, or on the
number of terms. No Hermiticity is assumed; for a Hermitian `H` the number `E₀` is the ground
state energy and `H` is gapped with a unique ground state.

*Proof.* Let `T` be the solution of the cluster equation, `ψ = e^T |o⟩` and `K = e^{-T} H e^T`, so
that `K |o⟩ = E₀ |o⟩`. For the creation operator `a†(f)` of a function `f`,
`K f = a†(f) K |o⟩ + [K, a†(f)] |o⟩ = (E₀ + ε) f + Σ_p [e^{-T} V_p e^T, a†(f)] |o⟩`, and in the
commutator with the term `p` only the part of `f` that is excited on the support of `V_p`
contributes, at most `2 e v` times its norm. A configuration `x` is excited on at most `d |supp x|`
supports, so `K` differs from the diagonal operator `E₀ + ε` by at most `η |supp x|`, while
`ε(x) ≥ Δ |supp x|`; an eigenvector of `K` with eigenvalue `λ`, `Re λ < Re E₀ + (Δ - η) n`, whose
configurations have at least `n` excited sites has no component outside the vacuum.

The method is that of the theory of weak perturbations of product ground states, D. Yarotsky,
arXiv:math-ph/0412040 and J. Stat. Phys. 118 (2005) 119; the argument here is a variant for a
finite system with constants of its own, not a transcription. This file mentions no gauge theory;
it belongs in QICLean.

## Main definitions

* `LGT.ProductVacuum.IsDressedVacuum` — the conclusions above for a matrix `H`.
* `LGT.ProductVacuum.IsDressing` — the same before a charge is chosen, in terms of the operator
  `e^T`; for nonabelian symmetries see `LGTLean/Reduction/ProductVacuum/Symmetry.lean`.

## Main results

* `LGT.ProductVacuum.IsWeakPerturbationIn.exists_isDressedVacuum` — a weak perturbation of a
  product vacuum has a dressed vacuum with gap `Δ - 2 e v d`;
  `LGT.ProductVacuum.IsWeakPerturbation.exists_isDressedVacuum` is the case of column sums.
* `LGT.ProductVacuum.IsDressedVacuum.unique` — the dressed vacuum is unique.
* `LGT.ProductVacuum.IsDressedVacuum.isGapped` — for a Hermitian matrix, the ground state is
  unique and the Hamiltonian is gapped.
-/

open ManyBody
open scoped ENNReal Matrix ComplexOrder

noncomputable section

namespace LGT

namespace ProductVacuum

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

variable {o} in
/-- **A dressing** of the vacuum of a matrix `H` by the invertible operator `S = e^{a†(T)}`: the
state `S |o⟩` is an eigenvector of `H` with a simple eigenvalue `E₀`, and an eigenvector `φ` with
another eigenvalue `λ` satisfies `Re λ ≥ Re E₀ + δ n` as soon as the configurations of `S⁻¹ φ`,
other than the vacuum, have at least `n` excited sites. -/
structure IsDressing (σ : ExchangeFactor o) (H : Matrix (Config X) (Config X) ℂ) (δ : ℝ)
    (T : Config X → ℂ) (E₀ : ℂ) : Prop where
  /-- The dressing does not change the component on the vacuum. -/
  apply_vacuum : ∀ f : L1 (Config X), NormedSpace.exp (creation σ T) f o = f o
  /-- The dressed vacuum is an eigenvector. -/
  mulVec_eq : H *ᵥ WithLp.ofLp (NormedSpace.exp (creation σ T) (ket o)) =
    E₀ • WithLp.ofLp (NormedSpace.exp (creation σ T) (ket o))
  /-- Its eigenvalue is simple. -/
  eq_smul : ∀ φ : Config X → ℂ, H *ᵥ φ = E₀ • φ →
    φ = φ o • WithLp.ofLp (NormedSpace.exp (creation σ T) (ket o))
  /-- The other eigenvalues, by the excitations of the undressed eigenvector. -/
  gap : ∀ (n : ℕ) (lam : ℂ) (φ : Config X → ℂ), φ ≠ 0 → H *ᵥ φ = lam • φ → lam ≠ E₀ →
    (∀ x, NormedSpace.exp (-creation σ T) (WithLp.toLp 1 φ) x ≠ 0 → x ≠ o →
      n ≤ (excited o x).card) → E₀.re + δ * n ≤ lam.re

variable {o} in
/-- **A dressing** as in `LGT.ProductVacuum.IsDressing`, with the bound of the other eigenvalues in
terms of a weight `m` of the sets of excited sites: an eigenvector `φ` with an eigenvalue `λ ≠ E₀`
satisfies `Re λ ≥ Re E₀ + M` as soon as `m ≥ M` on the configurations of `S⁻¹ φ` other than the
vacuum. -/
structure IsDressingWith (σ : ExchangeFactor o) (H : Matrix (Config X) (Config X) ℂ)
    (m : Finset E → ℝ) (T : Config X → ℂ) (E₀ : ℂ) : Prop where
  /-- The dressing does not change the component on the vacuum. -/
  apply_vacuum : ∀ f : L1 (Config X), NormedSpace.exp (creation σ T) f o = f o
  /-- The dressed vacuum is an eigenvector. -/
  mulVec_eq : H *ᵥ WithLp.ofLp (NormedSpace.exp (creation σ T) (ket o)) =
    E₀ • WithLp.ofLp (NormedSpace.exp (creation σ T) (ket o))
  /-- Its eigenvalue is simple. -/
  eq_smul : ∀ φ : Config X → ℂ, H *ᵥ φ = E₀ • φ →
    φ = φ o • WithLp.ofLp (NormedSpace.exp (creation σ T) (ket o))
  /-- The other eigenvalues, by the excitations of the undressed eigenvector. -/
  gap : ∀ (M : ℝ) (lam : ℂ) (φ : Config X → ℂ), φ ≠ 0 → H *ᵥ φ = lam • φ → lam ≠ E₀ →
    (∀ x, NormedSpace.exp (-creation σ T) (WithLp.toLp 1 φ) x ≠ 0 → x ≠ o →
      M ≤ m (excited o x)) → E₀.re + M ≤ lam.re

variable {ι : Type*} [Fintype ι] {S : ι → Finset E} {o}
  {ε : ∀ e, X e → ℝ} {Φ : Interaction X S} {Δ v : ℝ} {k d : ℕ} {σ : ExchangeFactor o}
  {A : ι → Matrix (Config X) (Config X) ℂ}

omit [Fintype E] [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)] in
/-- The gap is positive: `2 e v d ≤ Δ / (k + 1) < Δ`. -/
theorem IsWeakCoupling.gap_sub_pos (h : IsWeakCoupling o ε S Δ v k d) :
    Δ * (k / (k + 1)) ≤ Δ - 2 * Real.exp 1 * v * d := by
  have h1 : 2 * Real.exp 1 * v * d ≤ Δ / (k + 1) := by
    rw [le_div_iff₀ (by positivity)]
    exact h.weak
  have h2 : Δ * (k / (k + 1)) = Δ - Δ / (k + 1) := by field_simp; ring
  linarith

/-- Undressing by a neutral operator preserves the charge of a vector. -/
theorem exp_neg_creation_of_charge {q : Config X → Q} {c : Q} {T φ : Config X → ℂ}
    (hq : ∀ x y, Apart o x y → q (join o x y) = q x + q y)
    (hTq : ∀ x, q x ≠ 0 → T x = 0) (hc : ∀ x, q x ≠ c → φ x = 0)
    (x : Config X) (hqx : q x ≠ c) :
    NormedSpace.exp (-creation σ T) (WithLp.toLp 1 φ) x = 0 := by
  classical
  have h1 := (commute_creation_charge σ hq hTq
    fun c' ↦ if c' = c then 1 else 0).neg_left.exp_left
  have h2 := congrArg
    (fun B : L1 (Config X) →L[ℂ] L1 (Config X) ↦ B (WithLp.toLp 1 φ) x) h1.eq
  have h3 : diag (fun y ↦ if q y = c then 1 else 0) (WithLp.toLp 1 φ) = WithLp.toLp 1 φ := by
    ext y
    by_cases hy : q y = c
    · simp [hy]
    · simp [hy, hc y hy]
  simpa [mul_apply_eq_comp, h3, hqx] using h2

/-- A lower bound for the real parts of the non-vacuum eigenvalues in a
specified charge sector. The eigenvalue `E₀` is excluded. Its simplicity is
a separate assertion. -/
def HasGapOfCharge (H : Matrix (Config X) (Config X) ℂ) (q : Config X → Q) (c : Q)
    (E₀ : ℂ) (γ : ℝ) : Prop :=
  ∀ (lam : ℂ) (φ : Config X → ℂ), φ ≠ 0 → H *ᵥ φ = lam • φ →
    (∀ x, q x ≠ c → φ x = 0) → lam ≠ E₀ → E₀.re + γ ≤ lam.re

/-- A linear lower bound on the weights gives a gap per excited site. -/
theorem IsDressingWith.isDressing {H : Matrix (Config X) (Config X) ℂ}
    {m : Finset E → ℝ} {T : Config X → ℂ} {E₀ : ℂ} {δ : ℝ}
    (h : IsDressingWith σ H m T E₀) (hδ : 0 ≤ δ) (hm : ∀ I, δ * I.card ≤ m I) :
    IsDressing σ H δ T E₀ := by
  refine ⟨h.apply_vacuum, h.mulVec_eq, h.eq_smul, fun n lam φ hφ hHφ hne hn ↦
    h.gap _ lam φ hφ hHφ hne fun x hx hxo ↦ ?_⟩
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hn x hx hxo) hδ).trans (hm _)

/-- Within one sector the full weight of the excited set may be used. -/
theorem IsDressingWith.hasGapOfCharge {H : Matrix (Config X) (Config X) ℂ}
    {m : Finset E → ℝ} {T : Config X → ℂ} {E₀ : ℂ} {q : Config X → Q} {c : Q} {γ : ℝ}
    (h : IsDressingWith σ H m T E₀) (hq : ∀ x y, Apart o x y → q (join o x y) = q x + q y)
    (hTq : ∀ x, q x ≠ 0 → T x = 0)
    (hm : ∀ x, q x = c → x ≠ o → γ ≤ m (excited o x)) :
    HasGapOfCharge H q c E₀ γ := by
  intro lam φ hφ hHφ hc hne
  refine h.gap γ lam φ hφ hHφ hne fun x hx hxo ↦ hm x ?_ hxo
  by_contra hqx
  exact hx (exp_neg_creation_of_charge hq hTq hc x hqx)

namespace IsWeakPerturbationIn

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The conjugated Hamiltonian minus its diagonal part is a sum of commutators.** For a solution
`T` of the cluster equation, `e^{-T} H e^T f - (E₀ + ε) f = Σ_i [e^{-T} A_i e^T, a†(f)] |o⟩`, with
`E₀ = ⟨o| e^{-T} (Σ_i A_i) e^T |o⟩`. This uses the one-site energies only. -/
theorem _root_.LGT.ProductVacuum.IsWeakCoupling.conjExp_sub_eq_sum_commutator
    (h : IsWeakCoupling o ε S Δ v k d) {T : Config X → ℂ} (hTc : σ.IsCentralFun T)
    (heq : ∀ x ≠ o, (energy ε x : ℂ) * T x =
      -(conjExp (creation σ T) (ofMatrix (∑ i, A i)) (ket o) x)) (f : Config X → ℂ) :
    WithLp.ofLp (conjExp (creation σ T)
        (diag (fun y ↦ (energy ε y : ℂ)) + ofMatrix (∑ i, A i)) (WithLp.toLp 1 f)) -
        (fun x ↦ (conjExp (creation σ T) (ofMatrix (∑ i, A i)) (ket o) o + energy ε x) * f x) =
      ∑ i, WithLp.ofLp ((conjExp (creation σ T) (ofMatrix (A i)) * creation σ f -
        creation σ f * conjExp (creation σ T) (ofMatrix (A i))) (ket o)) := by
  set C := creation σ T with hC
  set E₀ := conjExp C (ofMatrix (∑ i, A i)) (ket o) o with hE₀
  have hadd : ∀ x y, Apart o x y →
      (energy ε (join o x y) : ℂ) = (energy ε x : ℂ) + (energy ε y : ℂ) := fun x y hxy ↦ by
    rw [h.energy_join hxy]
    push_cast
    rfl
  set D := diag (fun y : Config X ↦ (energy ε y : ℂ)) with hD
  set W := creation σ fun x ↦ (energy ε x : ℂ) * T x with hW
  have hWc : σ.IsCentralFun fun x ↦ (energy ε x : ℂ) * T x :=
    hTc.mono fun _ hx ↦ right_ne_zero_of_mul hx
  have hsplit : conjExp C (D + ofMatrix (∑ i, A i)) =
      D + W + conjExp C (ofMatrix (∑ i, A i)) := by
    rw [conjExp_add, conjExp_of_mul_eq (diag_mul_creation σ hadd T) (commute_creation hTc _).symm]
  -- The vacuum is an eigenvector.
  have hvac : (D + W + conjExp C (ofMatrix (∑ i, A i))) (ket o) = E₀ • ket o := by
    ext y
    rw [add_apply, add_apply, hD, diag_ket, h.energy_eq_zero, Complex.ofReal_zero,
      zero_smul, zero_add, PiLp.add_apply, creation_vacuum_apply, PiLp.smul_apply, ket_apply]
    by_cases hy : y = o
    · rw [hy, h.energy_eq_zero, Complex.ofReal_zero, zero_mul, zero_add]
      simp [hE₀]
    · rw [heq y hy]
      simp [hy]
  have hvacf : ∀ g : Config X → ℂ, creation σ g (ket o) = WithLp.toLp 1 g := fun g ↦ by
    ext x
    exact creation_vacuum_apply σ g x
  set F : ι → L1 (Config X) →L[ℂ] L1 (Config X) := fun i ↦ conjExp C (ofMatrix (A i)) with hF
  have hsum : conjExp C (ofMatrix (∑ i, A i)) = ∑ i, F i := by
    rw [ofMatrix_sum, conjExp_sum]
  have hcomm : (D + W + conjExp C (ofMatrix (∑ i, A i))) * creation σ f =
      creation σ f * (D + W + conjExp C (ofMatrix (∑ i, A i))) +
        creation σ (fun x ↦ (energy ε x : ℂ) * f x) +
        ∑ i, (F i * creation σ f - creation σ f * F i) := by
    rw [hsum, add_mul, add_mul, mul_add, mul_add, hD, diag_mul_creation σ hadd,
      (commute_creation hWc f).eq, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
    abel
  have h1 := congrArg (fun B : L1 (Config X) →L[ℂ] L1 (Config X) ↦ B (ket o)) hcomm
  simp only [mul_apply_eq_comp, add_apply _ (∑ i,
    (F i * creation σ f - creation σ f * F i)),
    add_apply _ (creation σ fun x ↦ (energy ε x : ℂ) * f x), hvacf, hvac, map_smul,
    sum_apply] at h1
  rw [hsplit, h1]
  funext x
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- **The conjugated Hamiltonian is nearly diagonal.** For a solution `T` of the cluster equation,
`K = e^{-T} H e^T` differs from `E₀ + ε` by at most `2 e v d |supp x|`: for every function `f`,
`‖K f - (E₀ + ε) f‖ ≤ 2 e v d ‖ |supp x| f ‖` in the block norm, where
`E₀ = ⟨o| e^{-T} (Σ_p V_p) e^T |o⟩`. For the creation operator `a†(f)` of `f`, the difference is
`Σ_p [e^{-T} V_p e^T, a†(f)] |o⟩`, and only the part of `f` near the support of `V_p` contributes to
the commutator with it. -/
theorem blockNorm_conjExp_sub_le (h : IsWeakPerturbationIn σ p ε S A Δ v k d) {T : Config X → ℂ}
    (hTc : σ.IsCentralFun T) (hT : ∀ e, siteNorm o p T e ≤ 1 / (2 * k))
    (heq : ∀ x ≠ o, (energy ε x : ℂ) * T x =
      -(conjExp (creation σ T) (ofMatrix (∑ i, A i)) (ket o) x)) (f : Config X → ℂ) :
    blockNorm p o (WithLp.ofLp (conjExp (creation σ T)
        (diag (fun y ↦ (energy ε y : ℂ)) + ofMatrix (∑ i, A i)) (WithLp.toLp 1 f)) -
        fun x ↦ (conjExp (creation σ T) (ofMatrix (∑ i, A i)) (ket o) o + energy ε x) * f x) ≤
      2 * Real.exp 1 * v * d * blockNorm p o (weigh o (fun I ↦ (I.card : ℝ)) f) := by
  rw [h.toIsWeakCoupling.conjExp_sub_eq_sum_commutator hTc heq f]
  set F : ι → L1 (Config X) →L[ℂ] L1 (Config X) := fun i ↦
    conjExp (creation σ T) (ofMatrix (A i)) with hF
  -- Only the part of `f` near the support of a term contributes.
  have hterm : ∀ i, blockNorm p o
      (WithLp.ofLp ((F i * creation σ f - creation σ f * F i) (ket o))) ≤
      2 * (v * Real.exp 1) * blockNorm p o (near o (S i) f) := by
    intro i
    have hf : f = near o (S i) f + fun x ↦ if ∃ e ∈ S i, x e ≠ o e then 0 else f x := by
      funext x
      simp only [near_apply, Pi.add_apply]
      split_ifs <;> simp
    have h3 : Commute (F i) (creation σ fun x ↦ if ∃ e ∈ S i, x e ≠ o e then 0 else f x) := by
      refine commute_conjExp (commute_creation hTc _)
        ((h.isLocal i).commute_creation fun x hx e he ↦ ?_).symm
      by_contra h
      exact hx (ite_eq_left ⟨e, he, h⟩)
    have h4 : F i * creation σ f - creation σ f * F i =
        F i * creation σ (near o (S i) f) - creation σ (near o (S i) f) * F i := by
      conv_lhs => rw [hf, creation_add, mul_add, add_mul, h3.eq]
      abel
    have h1 : blockOpNorm p o (F i) ≤ v * Real.exp 1 :=
      norm_conjExp_creation_le o p (h.isLocal i) (h.blockOpNorm_term_le i) hTc
        (h.blockNorm_near_le_half hT i)
    have h2 := blockOpNorm_creation_le p σ (near o (S i) f)
    have h5 := blockOpNorm_nonneg p o (F i)
    have h6 := blockOpNorm_nonneg p o (creation σ (near o (S i) f))
    have hv := h.nonneg
    rw [h4]
    refine (blockNorm_apply_vacuum_le p o _).trans ((blockOpNorm_sub_le p o _ _).trans ?_)
    calc _ ≤ blockOpNorm p o (F i) * blockOpNorm p o (creation σ (near o (S i) f)) +
          blockOpNorm p o (creation σ (near o (S i) f)) * blockOpNorm p o (F i) :=
          add_le_add (blockOpNorm_mul_le p o _ _) (blockOpNorm_mul_le p o _ _)
      _ = 2 * (blockOpNorm p o (F i) * blockOpNorm p o (creation σ (near o (S i) f))) := by ring
      _ ≤ 2 * (v * Real.exp 1 * blockNorm p o (near o (S i) f)) := by gcongr
      _ = _ := by ring
  have hv := h.nonneg
  calc _ ≤ ∑ i, 2 * (v * Real.exp 1) * blockNorm p o (near o (S i) f) :=
        (blockNorm_sum_le p o _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm i)
    _ ≤ 2 * (v * Real.exp 1) * (d * blockNorm p o (weigh o (fun I ↦ (I.card : ℝ)) f)) := by
        rw [← Finset.mul_sum]
        gcongr
        exact h.sum_blockNorm_near_le f
    _ = _ := by ring

/-- **A nearly diagonal conjugated Hamiltonian dresses the vacuum, for any weights.** Let `T` have
no vacuum component, let `ℓ ≥ 0`, `ℓ(∅) = 0`, and `m` be weights of the sets of excited sites with
`m(I) ≥ c > 0` for `I ≠ ∅`, let the energy of a configuration with the excited sites `I` be at least
`ℓ(I) + m(I)`, and let `K = e^{-a†(T)} H e^{a†(T)}` satisfy `‖K f - (E₀ + ε) f‖ ≤ ‖ℓ f‖`. Then
`e^{a†(T)}` dresses the vacuum, and the other eigenvalues are at least `m` above `E₀`. -/
theorem _root_.LGT.ProductVacuum.isDressingWith_of_sub_le (hε0 : energy ε o = 0)
    {T : Config X → ℂ} (hT0 : T o = 0) {E₀ : ℂ} {ℓ m : Finset E → ℝ} (hℓ : ∀ I, 0 ≤ ℓ I)
    (hℓ0 : ℓ ∅ = 0) {c : ℝ}
    (hc : 0 < c) (hm : ∀ I : Finset E, I.Nonempty → c ≤ m I)
    (hℓm : ∀ x, x ≠ o → ℓ (excited o x) + m (excited o x) ≤ energy ε x)
    (hK : ∀ f : Config X → ℂ, blockNorm p o (WithLp.ofLp (conjExp (creation σ T)
        (diag (fun y ↦ (energy ε y : ℂ)) + ofMatrix (∑ i, A i)) (WithLp.toLp 1 f)) -
        fun x ↦ (E₀ + energy ε x) * f x) ≤ blockNorm p o (weigh o ℓ f)) :
    IsDressingWith σ (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + ∑ i, A i) m T E₀ := by
  classical
  set C := creation σ T with hC
  set H := Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + ∑ i, A i with hH
  have hHop : ofMatrix H = diag (fun x ↦ (energy ε x : ℂ)) + ofMatrix (∑ i, A i) := by
    rw [hH, ofMatrix_add, ofMatrix_diagonal]
  rw [← hHop] at hK
  set K := conjExp C (ofMatrix H) with hKdef
  have hKvac : K (ket o) = E₀ • ket o := by
    have h0 : weigh o ℓ (WithLp.ofLp (ket o)) = 0 := by
      funext x
      by_cases hx : x = o
      · rw [weigh, hx, (excited_eq_empty_iff o).mpr rfl, hℓ0, Complex.ofReal_zero, zero_mul,
          Pi.zero_apply]
      · rw [weigh, ket_apply, ite_eq_right hx, mul_zero, Pi.zero_apply]
    have h1 := hK (WithLp.ofLp (ket o))
    rw [h0, blockNorm_zero] at h1
    ext x
    have h2 := norm_le_zero_iff.mp ((norm_apply_le_blockNorm p o _ x).trans h1)
    rw [Pi.sub_apply, sub_eq_zero] at h2
    refine h2.trans ?_
    rw [PiLp.smul_apply, ket_apply]
    by_cases hx : x = o
    · rw [hx, hε0, Complex.ofReal_zero, add_zero, smul_eq_mul]
    · simp [hx]
  have hKe : NormedSpace.exp C * K = ofMatrix H * NormedSpace.exp C := by
    rw [hKdef, conjExp, ← mul_assoc, ← mul_assoc, ProductFormula.exp_mul_exp_neg, one_mul]
  have hKe' : K * NormedSpace.exp (-C) = NormedSpace.exp (-C) * ofMatrix H := by
    rw [hKdef, conjExp, mul_assoc, ProductFormula.exp_mul_exp_neg, mul_one]
  have hcoef : ∀ f : L1 (Config X), NormedSpace.exp C f o = f o :=
    exp_creation_apply_vacuum hT0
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
    rw [← mul_apply_eq_comp, ProductFormula.exp_mul_exp_neg, one_apply_eq_self]
  -- An eigenvector of `K` below the bound is a multiple of the vacuum.
  have hmain : ∀ (M : ℝ) (lam : ℂ) (f : L1 (Config X)), K f = lam • f →
      (∀ x, f x ≠ 0 → x ≠ o → M ≤ m (excited o x)) →
      lam.re < E₀.re + M ∨ lam = E₀ → f = f o • ket o := by
    intro M lam f hf hn hlam
    -- The distance of the eigenvalue from the bound at every other configuration of `f`.
    obtain ⟨τ, hτ, hlow⟩ : ∃ τ > 0, ∀ x, x ≠ o → f x ≠ 0 →
        ℓ (excited o x) + τ ≤ ‖lam - (E₀ + energy ε x)‖ := by
      have h3 : ∀ x, energy ε x + E₀.re - lam.re ≤ ‖lam - (E₀ + energy ε x)‖ := fun x ↦ by
        have := Complex.abs_re_le_norm (lam - (E₀ + energy ε x))
        have h4 := neg_abs_le (lam - (E₀ + energy ε x)).re
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re] at this h4
        linarith
      rcases hlam with hlam | rfl
      · refine ⟨_, sub_pos.mpr hlam, fun x hx hfx ↦ ?_⟩
        linarith [h3 x, hℓm x hx, hn x hfx hx]
      · refine ⟨_, hc, fun x hx _ ↦ ?_⟩
        have h7 := hm (excited o x) (Finset.card_pos.1 (one_le_card_excited o hx))
        linarith [h3 x, hℓm x hx]
    set w : Finset E → ℝ := fun I ↦ if I = ∅ then 0 else 1 with hw
    have hw0 : ∀ I, 0 ≤ w I := fun I ↦ by simp only [hw]; split_ifs <;> norm_num
    have h1 := hK (WithLp.ofLp f)
    have h2 : blockNorm p o (weigh o ℓ (WithLp.ofLp f)) +
        blockNorm p o (weigh o (fun I ↦ τ * w I) (WithLp.ofLp f)) ≤
        blockNorm p o (weigh o ℓ (WithLp.ofLp f)) := by
      rw [blockNorm_weigh_add p o hℓ fun I ↦ mul_nonneg hτ.le (hw0 I)]
      refine (blockNorm_mono p o fun x ↦ ?_).trans h1
      have h4 : K (WithLp.toLp 1 (WithLp.ofLp f)) = lam • f := hf
      rw [h4, weigh, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ← sub_mul,
        norm_mul, norm_mul, Complex.norm_real]
      by_cases hfx : f x = 0
      · simp [hfx]
      gcongr
      by_cases hx : x = o
      · simp [hw, (excited_eq_empty_iff o).mpr hx, hℓ0]
      · have h5 : w (excited o x) = 1 :=
          ite_eq_right fun h0 ↦ hx ((excited_eq_empty_iff o).mp h0)
        rw [h5, mul_one, Real.norm_of_nonneg (add_nonneg (hℓ _) hτ.le)]
        exact hlow x hx hfx
    rw [blockNorm_weigh_mul p o hτ.le, add_le_iff_nonpos_right] at h2
    have h3 : blockNorm p o (weigh o w (WithLp.ofLp f)) ≤ 0 := nonpos_of_mul_nonpos_right h2 hτ
    ext x
    rw [PiLp.smul_apply, ket_apply]
    by_cases hx : x = o
    · simp [hx]
    · have h4 := norm_le_zero_iff.mp ((norm_apply_le_blockNorm p o _ x).trans h3)
      have h5 : w (excited o x) = 1 := ite_eq_right fun h0 ↦ hx ((excited_eq_empty_iff o).mp h0)
      rw [weigh, h5, Complex.ofReal_one, one_mul] at h4
      rw [ite_eq_right hx, smul_zero, h4]
  -- The bound on the other eigenvalues.
  have hgap : ∀ (M : ℝ) (lam : ℂ) (φ : Config X → ℂ), φ ≠ 0 → H *ᵥ φ = lam • φ → lam ≠ E₀ →
      (∀ x, NormedSpace.exp (-C) (WithLp.toLp 1 φ) x ≠ 0 → x ≠ o → M ≤ m (excited o x)) →
      E₀.re + M ≤ lam.re := by
    intro M lam φ hφ hHφ hne hn
    by_contra! hlt
    set f := NormedSpace.exp (-C) (WithLp.toLp 1 φ) with hf
    have h1 := hmain M lam f (hund lam φ hHφ) hn (Or.inl hlt)
    have h2 : f ≠ 0 := fun h0 ↦ hφ (by
      have := hredress (WithLp.toLp 1 φ)
      rw [← hf, h0, map_zero] at this
      exact (congrArg WithLp.ofLp this).symm)
    have h3 := hund lam φ hHφ
    rw [← hf, h1, map_smul, hKvac, smul_comm, ← h1] at h3
    exact hne (smul_left_injective ℂ h2 h3).symm
  refine ⟨hcoef, ?_, fun φ hφ ↦ ?_, hgap⟩
  · have h1 : ofMatrix H (NormedSpace.exp C (ket o)) = E₀ • NormedSpace.exp C (ket o) := by
      rw [← mul_apply_eq_comp, ← hKe, mul_apply_eq_comp, hKvac, map_smul]
    funext x
    rw [← ofMatrix_apply, h1]
    rfl
  · have h1 := hmain 0 E₀ _ (hund E₀ φ hφ) (fun x _ hx ↦ hc.le.trans
      (hm _ (Finset.card_pos.1 (one_le_card_excited o hx)))) (Or.inr rfl)
    have h2 := hredress (WithLp.toLp 1 φ)
    have h3 : NormedSpace.exp (-C) (WithLp.toLp 1 φ) o = φ o := by
      rw [← hcoef, hredress]
    rw [h1, h3, map_smul] at h2
    exact (congrArg WithLp.ofLp h2).symm

/-- **A nearly diagonal conjugated Hamiltonian dresses the vacuum.** Let `T` have no vacuum
component, and let `K = e^{-a†(T)} H e^{a†(T)}` differ from `E₀ + ε` by at most `η |supp x|`, that
is `‖K f - (E₀ + ε) f‖ ≤ η ‖ |supp x| f ‖` for every function `f`, with `0 ≤ η < Δ`. Then
`e^{a†(T)}` dresses the vacuum of `H`, with `δ = Δ - η`. This uses the one-site energies only. -/
theorem _root_.LGT.ProductVacuum.IsWeakCoupling.isDressing_of_sub_le
    (h : IsWeakCoupling o ε S Δ v k d) {T : Config X → ℂ} (hT0 : T o = 0) {E₀ : ℂ} {η : ℝ}
    (hη0 : 0 ≤ η) (hηΔ : η < Δ)
    (hK : ∀ f : Config X → ℂ, blockNorm p o (WithLp.ofLp (conjExp (creation σ T)
        (diag (fun y ↦ (energy ε y : ℂ)) + ofMatrix (∑ i, A i)) (WithLp.toLp 1 f)) -
        fun x ↦ (E₀ + energy ε x) * f x) ≤ η * blockNorm p o (weigh o (fun I ↦ (I.card : ℝ)) f)) :
    IsDressing σ (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + ∑ i, A i) (Δ - η) T E₀ := by
  have h1 := isDressingWith_of_sub_le (p := p) (σ := σ) (A := A) (ε := ε) h.energy_eq_zero hT0
    (E₀ := E₀) (ℓ := fun I ↦ η * I.card) (m := fun I ↦ (Δ - η) * I.card) (fun I ↦ by positivity)
    (by simp) (sub_pos.2 hηΔ) (fun I hI ↦ le_mul_of_one_le_right (sub_pos.2 hηΔ).le
      (by exact_mod_cast hI.card_pos)) (fun x _ ↦ by linarith [h.mul_card_le_energy x])
    fun f ↦ (hK f).trans (blockNorm_weigh_mul p o hη0 f).ge
  exact h1.isDressing (sub_pos.2 hηΔ).le (fun _ ↦ le_rfl)

/-- **A solution of the cluster equation dresses the vacuum**: a central function `T` without vacuum
component, with `siteNorm T ≤ 1 / (2 k)` and `ε T = -e^{-T} (Σ_p V_p) e^T |o⟩` away from the
vacuum. -/
theorem isDressing_of_cluster (h : IsWeakPerturbationIn σ p ε S A Δ v k d) {T : Config X → ℂ}
    (hTc : σ.IsCentralFun T) (hT0 : T o = 0) (hT : ∀ e, siteNorm o p T e ≤ 1 / (2 * k))
    (heq : ∀ x ≠ o, (energy ε x : ℂ) * T x =
      -(conjExp (creation σ T) (ofMatrix (∑ i, A i)) (ket o) x)) :
    IsDressing σ (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + ∑ i, A i)
      (Δ - 2 * Real.exp 1 * v * d) T
      (conjExp (creation σ T) (ofMatrix (∑ i, A i)) (ket o) o) := by
  have hv := h.nonneg
  have h1 := h.gap_pos
  have h2 : (0 : ℝ) < k := by exact_mod_cast h.one_le
  have h3 : 0 < Δ * (k / (k + 1)) := by positivity
  exact h.isDressing_of_sub_le hT0 (by positivity) (by linarith [h.gap_sub_pos])
    (h.blockNorm_conjExp_sub_le hTc hT heq)

/-- **The dressing of a weakly perturbed product vacuum.** Let `H = Σ_e ε_e + Σ_p V_p` be a weak
perturbation, `2 e v d (k + 1) ≤ Δ`, and let `L` be a subspace of central functions that is
preserved by the cluster equation. There is `T` in `L` such that `e^T` dresses the
vacuum of `H`, with `δ = Δ - 2 e v d`. -/
theorem exists_isDressing (h : IsWeakPerturbationIn σ p ε S A Δ v k d)
    (L : Submodule ℂ (Config X → ℂ)) (hLc : ∀ T ∈ L, σ.IsCentralFun T)
    (hL : ∀ T ∈ L, clusterStep ε σ A T ∈ L) :
    ∃ T ∈ L, ∃ E₀, IsDressing σ (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + ∑ i, A i)
      (Δ - 2 * Real.exp 1 * v * d) T E₀ := by
  obtain ⟨T, hTL, hT0, hT, heq⟩ := h.exists_cluster_solution_mem L hLc hL
  exact ⟨T, hTL, _, h.isDressing_of_cluster (hLc T hTL) hT0 hT heq⟩

omit ε Δ v k d A [Fintype ι] in
/-- **A dressing by neutral excitations gives a dressed vacuum**, for a charge that is additive over
disjoint excitations. -/
theorem _root_.LGT.ProductVacuum.IsDressing.isDressedVacuum_of_charge
    {H : Matrix (Config X) (Config X) ℂ} {δ : ℝ} {T : Config X → ℂ} {E₀ : ℂ}
    (hT : IsDressing σ H δ T E₀) {q : Config X → Q}
    (hq : ∀ x y, Apart o x y → q (join o x y) = q x + q y) (hTq : ∀ x, q x ≠ 0 → T x = 0) :
    IsDressedVacuum o H δ q E₀ (WithLp.ofLp (NormedSpace.exp (creation σ T) (ket o))) := by
  classical
  refine ⟨hT.mulVec_eq, ?_,
    fun x hx ↦ ?_, hT.eq_smul, fun lam φ hφ hHφ hne ↦ ?_, fun c n hn lam φ hφ hHφ hc hne ↦ ?_⟩
  · rw [hT.apply_vacuum, ket_apply, ite_eq_left rfl]
  · have h1 := (commute_creation_charge σ hq hTq fun c ↦ if c = 0 then 1 else 0).exp_left
    have h2 := congrArg (fun B : L1 (Config X) →L[ℂ] L1 (Config X) ↦ B (ket o) x) h1.eq
    simpa [mul_apply_eq_comp, charge_vacuum o hq, hx] using h2
  · have h1 := hT.gap 1 lam φ hφ hHφ hne fun x _ hx ↦ one_le_card_excited o hx
    simpa using h1
  · refine hT.gap n lam φ hφ hHφ hne fun x hx hxo ↦ hn x ?_ hxo
    by_contra hqx
    refine hx ?_
    exact exp_neg_creation_of_charge hq hTq hc x hqx

/-- **The dressed vacuum of a weakly perturbed product vacuum.** Let `H = Σ_e ε_e + Σ_p V_p` be a
weak perturbation, `2 e v d (k + 1) ≤ Δ`, with terms that are local for an exchange factor `σ`, and
let `q` be a charge that is additive over disjoint excitations and preserved by the terms, such that
the neutral configurations are central for `σ`. For `σ = 1` every configuration is central; for
fermions `q` has to contain the parity. Then `H` has a simple eigenvalue `E₀` with a neutral
eigenvector of component one on the vacuum, and every other eigenvalue has real part at least
`Re E₀ + (Δ - 2 e v d) n`, `n` the least number of excited sites of the configurations, other than
the vacuum, of the charge of its eigenvector. The bounds are uniform in the number of sites, of
states of a site, and of terms.

The gap is at least `Δ k / (k + 1)` (`LGT.ProductVacuum.IsWeakCoupling.gap_sub_pos`). -/
theorem exists_isDressedVacuum (h : IsWeakPerturbationIn σ p ε S A Δ v k d) {q : Config X → Q}
    (hq : ∀ x y, Apart o x y → q (join o x y) = q x + q y)
    (hσ : ∀ x, q x = 0 → σ.IsCentral x) (hA : ∀ i x y, A i x y ≠ 0 → q x = q y) :
    ∃ E₀ ψ, IsDressedVacuum o (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + ∑ i, A i)
      (Δ - 2 * Real.exp 1 * v * d) q E₀ ψ := by
  classical
  obtain ⟨T, hTq, E₀, hT⟩ := h.exists_isDressing
    { carrier := {T | ∀ x, q x ≠ 0 → T x = 0}
      add_mem' := fun h1 h2 x hx ↦ by simp [h1 x hx, h2 x hx]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun c T h1 x hx ↦ by simp [h1 x hx] }
    (fun T hT x hx ↦ hσ x (not_not.1 fun h0 ↦ hx (hT x h0)))
    fun T hT ↦ clusterStep_eq_zero_of_charge hq hA hT
  exact ⟨E₀, _, hT.isDressedVacuum_of_charge hq hTq⟩

end IsWeakPerturbationIn

/-- **The dressed vacuum for bounded column sums**: the case `p = 1` of
`LGT.ProductVacuum.IsWeakPerturbationIn.exists_isDressedVacuum`. -/
theorem IsWeakPerturbation.exists_isDressedVacuum (h : IsWeakPerturbation o ε Φ Δ v k d)
    {q : Config X → Q} (hq : ∀ x y, Apart o x y → q (join o x y) = q x + q y)
    (hΦ : ∀ p x y, Φ.term p x y ≠ 0 → q x = q y) :
    ∃ E₀ ψ, IsDressedVacuum o (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + Φ.hamiltonian)
      (Δ - 2 * Real.exp 1 * v * d) q E₀ ψ :=
  h.isWeakPerturbationIn.exists_isDressedVacuum hq (fun _ _ ↦ ExchangeFactor.isCentral_trivial _)
    hΦ

end ProductVacuum

end LGT

end
