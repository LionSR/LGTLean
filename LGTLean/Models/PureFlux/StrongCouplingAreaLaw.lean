/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureFlux.StrongCouplingConfinement
import LGTLean.Reduction.ProductVacuum.EntropyBound

/-!
# The entanglement area law of compact QED and the `ℤ_N` theory at strong coupling

The pure Kogut–Susskind Hamiltonians `(g²/2) Σ_e L_e² - (1/g²) Σ_p cos θ_p` of compact QED, with
the flux of every link cut off at `|l_e| ≤ M`, and `-λ Σ_e cos(2π l_e/N) - β Σ_p cos θ_p` of the
`ℤ_N` theory, with no cutoff, on an arbitrary finite lattice whose plaquettes have at most `k`
links and whose links lie in at most `d` plaquettes. At strong coupling the entropy of the ground
state on a set `A` of links is at most `4 ρ / k` times the number of links of `A` that share a
plaquette with a link outside `A`, with `ρ` the ratio of the magnetic to the electric term in the
units of the convergence condition. The bound does not depend on the size of the lattice, the
dimension of space, the cutoff `M`, or, with the couplings of the limit `N → ∞`, on `N`.

The entropy is that of the tensor product of the spaces of the links in the flux basis. The
Hamiltonian acts on all of this space, without the Gauss law; its ground state is unique and has no
charges (`LGTLean/Models/PureFlux/StrongCouplingConfinement.lean`).

**Scope restriction (strong coupling, fixed lattice spacing, flux cutoff):** the coupling `g` is
larger than an explicit constant, and compact QED is treated with a flux cutoff, with a bound
uniform in it. That the gapped ground states of two-dimensional gauge theories obey an area law is
an assumption of the tensor network literature; see
`docs/paper-gaps/area_law_strong_coupling.tex` and `docs/conjectures/area_law_2d.md`.

## Main definitions

* `LGT.StrongCoupling.configMatrix` — the matrix of an operator between the configurations with
  fluxes in a finite set.
* `LGT.StrongCoupling.HasAreaLaw` — a unique gapped ground state with an area law.

## Main results

* `LGT.StrongCoupling.exists_isWeakPerturbation_plaquettes` — the interaction of the plaquettes.
* `LGT.StrongCoupling.hasAreaLaw_plaquettes` — a truncated abelian theory at strong coupling.
* `LGT.StrongCoupling.hasAreaLaw_hamiltonianKS` — compact QED with a flux cutoff.
* `LGT.StrongCoupling.hasAreaLaw_hamiltonianZN`,
  `LGT.StrongCoupling.hasAreaLaw_hamiltonianZN_coupling` — the `ℤ_N` theory.
-/

open ManyBody LGT.ZNLimit LGT.AbelianFlux LGT.Compression Real
open scoped Matrix

noncomputable section

namespace LGT

namespace StrongCoupling

variable {V E F P : Type*} [Fintype E] [DecidableEq E] [AddCommGroup F] [DecidableEq F]
  [Fintype P]

omit [Fintype E] [DecidableEq E] [AddCommGroup F] [DecidableEq F] in
/-- **The matrix of an operator between the configurations with fluxes in `K`**: the compression of
`T` to these configurations, on the tensor product of the spaces of the links. -/
def configMatrix (K : Finset F) (T : Module.End ℂ ((E → F) →₀ ℂ)) :
    Matrix (Config fun _ : E ↦ K) (Config fun _ : E ↦ K) ℂ :=
  .of fun x y ↦ T (Finsupp.single (fun e ↦ (y e : F)) 1) fun e ↦ (x e : F)

/-- **A unique gapped ground state with an area law**: the matrix `H` has a unique ground state with
gap at least `δ`, and for every set `A` of links the entropy, and the Rényi entropy of order `1/2`,
of the ground state are at most `c` times the number of links of `A` that share a support `S p` with
a link outside `A`. -/
def HasAreaLaw {X : E → Type*} [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)] (S : P → Finset E)
    (H : Matrix (Config X) (Config X) ℂ) (δ c : ℝ) : Prop :=
  ∃ (E₀ : ℝ) (ψ : EuclideanSpace ℂ (Config X)), ‖ψ‖ = 1 ∧ IsGapped H E₀ δ ∧
    groundSpace H E₀ = Submodule.span ℂ {ψ} ∧ ∀ χ ∈ groundSpace H E₀, ‖χ‖ = 1 → ∀ A : Finset E,
      regionEntropy χ A ≤ renyiEntropy (regionState χ A) (regionState_isHermitian A χ) (1 / 2) ∧
      renyiEntropy (regionState χ A) (regionState_isHermitian A χ) (1 / 2) ≤
        c * (ProductVacuum.termBoundary S A).card

/-- A constant added to the Hamiltonian changes neither the ground state nor the gap. -/
theorem HasAreaLaw.of_add_smul_one {X : E → Type*} [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)]
    {S : P → Finset E} {H : Matrix (Config X) (Config X) ℂ} {δ c a : ℝ}
    (h : HasAreaLaw S (H + (a : ℂ) • 1) δ c) : HasAreaLaw S H δ c := by
  obtain ⟨E₀, ψ, h1, h2, h3, h4⟩ := h
  have hH : H + (a : ℂ) • 1 - (a : ℂ) • 1 = H := add_sub_cancel_right _ _
  have hg := groundSpace_sub_smul_one (H + (a : ℂ) • 1) a E₀
  have hG := h2.sub_smul_one a
  rw [hH] at hg hG
  exact ⟨E₀ - a, ψ, h1, hG, hg.trans h3, fun χ hχ ↦ h4 χ (hg ▸ hχ)⟩

omit [DecidableEq E] [AddCommGroup F] in
theorem configMatrix_add_smul_one (K : Finset F)
    (T : Module.End ℂ ((E → F) →₀ ℂ)) (a : ℂ) :
    configMatrix K (T + a • 1) = configMatrix K T + a • 1 := by
  ext x y
  have h : ((fun e ↦ (x e : F)) = fun e ↦ (y e : F)) ↔ x = y :=
    ⟨fun h ↦ funext fun e ↦ Subtype.ext (congrFun h e), fun h ↦ by rw [h]⟩
  simp [configMatrix, Finsupp.single_apply, Matrix.one_apply, h]

/-- **The magnetic term of a truncated abelian theory is a weak perturbation of the electric
energy.** Let `K` be a finite set of fluxes containing `0`, and let `T` be the sum of the electric
energy `Σ_e f(l_e)`, with `f(0) = 0` and `f ≥ Δ > 0` on the other fluxes of `K`, and of the magnetic
term `Σ_p c (|l + w_p⟩⟨l| + |l - w_p⟩⟨l|)`, with `w_p` zero outside a set `S p` of at most `k`
links, at most `d` of these sets containing any link. If `4 e |c| d (k + 1) ≤ Δ`, the matrix of `T`
is the electric energy plus an interaction with Hermitian terms that is a weak perturbation of the
state without flux. -/
theorem exists_isWeakPerturbation_plaquettes {K : Finset F} (h0 : 0 ∈ K) {S : P → Finset E}
    {w : P → E → F} {c : ℝ} {f : F → ℝ} {T : Module.End ℂ ((E → F) →₀ ℂ)}
    (hT : T = diagEnd (fun l ↦ ((∑ e, f (l e) : ℝ) : ℂ)) +
      ∑ p, (c : ℂ) • (raise (w p) + lower (w p)))
    {Δ : ℝ} {k d : ℕ} (hf0 : f 0 = 0) (hf : ∀ a ∈ K, a ≠ 0 → Δ ≤ f a) (hΔ : 0 < Δ)
    (hS : ∀ p, ∀ e ∉ S p, w p e = 0) (hSk : ∀ p, (S p).card ≤ k) (hk : 1 ≤ k)
    (hSd : ∀ e, (Finset.univ.filter fun p ↦ e ∈ S p).card ≤ d)
    (hstrong : 4 * exp 1 * |c| * d * (k + 1) ≤ Δ) :
    ∃ Φ : Interaction (fun _ : E ↦ K) S, (∀ p, (Φ.term p).IsHermitian) ∧
      ProductVacuum.IsWeakPerturbation (fun _ : E ↦ (⟨0, h0⟩ : K)) (fun _ a ↦ f a) Φ Δ (2 * |c|)
        k d ∧
      Matrix.diagonal (fun x ↦ (ProductVacuum.energy (fun _ : E ↦ fun a : K ↦ f a) x : ℂ)) +
        Φ.hamiltonian = configMatrix K T := by
  classical
  let X : E → Type _ := fun _ ↦ K
  let o : Config X := fun _ ↦ ⟨0, h0⟩
  let u : Config X → E → F := fun x e ↦ x e
  have hu : Function.Injective u := fun x y h ↦ funext fun e ↦ Subtype.ext (congrFun h e)
  -- A shift that acts on `s` only is supported on `s`.
  have hshift : ∀ (s : Finset E) (a : E → F), (∀ e ∉ s, a e = 0) →
      (.of fun x y ↦ if u y + a = u x then (1 : ℂ) else 0 :
        Matrix (Config X) (Config X) ℂ) ∈ supportedOperators X s := by
    intro s a ha
    refine mem_supportedOperators_iff.mpr ⟨fun x y ⟨e, he, hne⟩ ↦ ?_,
      fun x y x' y' h1 h2 h3 h4 ↦ ?_⟩
    · refine ite_eq_right fun h ↦ hne (Subtype.ext ?_)
      have := congrFun h e
      rw [Pi.add_apply, ha e he, add_zero] at this
      exact this.symm
    · refine if_congr ?_ rfl rfl
      rw [funext_iff, funext_iff]
      refine forall_congr' fun e ↦ ?_
      simp only [Pi.add_apply, u]
      by_cases he : e ∈ s
      · rw [h1 e he, h2 e he]
      · simp [ha e he, h3 e he, h4 e he]
  -- The column sums of a shift are at most one.
  have hcol : ∀ (a : E → F) (y : Config X), ∑ x, ‖if u y + a = u x then (1 : ℂ) else 0‖ ≤ 1 := by
    intro a y
    by_cases h : ∃ x, u y + a = u x
    · obtain ⟨x, hx⟩ := h
      rw [Finset.sum_eq_single x]
      · simp [hx]
      · intro x' _ hne
        rw [ite_eq_right fun h' ↦ hne (hu (h'.symm.trans hx)), norm_zero]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · push Not at h
      exact (Finset.sum_eq_zero fun x _ ↦ by rw [ite_eq_right (h x), norm_zero]).trans_le
        zero_le_one
  let Φ : Interaction X S :=
    { term p := (c : ℂ) • ((.of fun x y ↦ if u y + w p = u x then (1 : ℂ) else 0) +
        .of fun x y ↦ if u y + -w p = u x then (1 : ℂ) else 0)
      mem p := SMulMemClass.smul_mem (c : ℂ) (add_mem (hshift (S p) (w p) (hS p))
        (hshift (S p) (-w p) fun e he ↦ by rw [Pi.neg_apply, hS p e he, neg_zero])) }
  have hweak : ProductVacuum.IsWeakPerturbation o (fun _ a ↦ f a) Φ Δ (2 * |c|) k d :=
    { energy_vacuum _ := hf0
      le_energy e a ha := hf a a.property fun h ↦ ha (Subtype.ext h)
      gap_pos := hΔ
      card_support_le := hSk
      one_le := hk
      card_terms_le := hSd
      nonneg := by positivity
      column_sum_le p y := by
        calc _ ≤ ∑ x, |c| * (‖if u y + w p = u x then (1 : ℂ) else 0‖ +
              ‖if u y + -w p = u x then (1 : ℂ) else 0‖) := by
              refine Finset.sum_le_sum fun x _ ↦ ?_
              change ‖(c : ℂ) * (_ + _)‖ ≤ _
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg c)
          _ ≤ 2 * |c| := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib]
              nlinarith [hcol (w p) y, hcol (-w p) y, abs_nonneg c]
      weak := le_trans (le_of_eq (by ring)) hstrong }
  -- The matrix of `T`.
  have hHT : Matrix.diagonal (fun x ↦ (ProductVacuum.energy (fun _ : E ↦ fun a : K ↦ f a) x : ℂ)) +
      Φ.hamiltonian = configMatrix K T := by
    ext x y
    rw [configMatrix, Matrix.of_apply, hT, Matrix.add_apply, LocalInteraction.hamiltonian,
      Matrix.sum_apply]
    simp only [LinearMap.add_apply, diagEnd_single, mul_one, LinearMap.sum_apply,
      LinearMap.smul_apply, raise_single, lower_single, smul_eq_mul,
      Finsupp.add_apply, _root_.sum_apply, Finsupp.single_apply, Matrix.diagonal_apply,
      _root_.smul_apply, sub_eq_add_neg]
    refine congrArg₂ (· + ·) ?_ ?_
    by_cases h : x = y
    · subst h
      simp [ProductVacuum.energy]
    · rw [ite_eq_right h, ite_eq_right fun h' ↦ h (hu h')]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [Φ, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, smul_eq_mul, u, eq_comm]
  refine ⟨Φ, fun p ↦ ?_, hweak, hHT⟩
  ext x y
  change star ((c : ℂ) * ((if u x + w p = u y then (1 : ℂ) else 0) +
    if u x + -w p = u y then (1 : ℂ) else 0)) =
    (c : ℂ) * ((if u y + w p = u x then (1 : ℂ) else 0) +
    if u y + -w p = u x then (1 : ℂ) else 0)
  have h1 : u x + w p = u y ↔ u y + -w p = u x := by
    rw [← sub_eq_add_neg, sub_eq_iff_eq_add, eq_comm]
  have h2 : u x + -w p = u y ↔ u y + w p = u x := by
    rw [← sub_eq_add_neg, sub_eq_iff_eq_add, eq_comm]
  rw [star_mul', star_add, Complex.star_def, Complex.conj_ofReal,
    add_comm ((starRingEnd ℂ) _) ((starRingEnd ℂ) _)]
  simp only [h1, h2, apply_ite (starRingEnd ℂ), map_one, map_zero]

/-- **The area law of a truncated abelian theory at strong coupling.** Let `K` be a finite set of
fluxes containing `0`, and let `T` be the sum of the electric energy `Σ_e f(l_e)`, with `f(0) = 0`
and `f ≥ Δ > 0` on the other fluxes of `K`, and of the magnetic term
`Σ_p c (|l + w_p⟩⟨l| + |l - w_p⟩⟨l|)`, with `w_p` zero outside a set `S p` of at most `k` links, at
most `d` of these sets containing any link. If `4 e |c| d (k + 1) ≤ ρ Δ` with `0 < ρ < 1` and
`2 ρ k d ≤ 1`, the ground state of the truncated theory is unique, its gap is at least
`Δ k/(k + 1)`, and its entropy on every set `A` of links is at most `4 ρ / k` times the number of
links of `A` that share a set `S p` with a link outside. No constant depends on the lattice or on
`K`. -/
theorem hasAreaLaw_plaquettes {K : Finset F} (h0 : 0 ∈ K) {S : P → Finset E} {w : P → E → F} {c : ℝ}
    {f : F → ℝ} {T : Module.End ℂ ((E → F) →₀ ℂ)}
    (hT : T = diagEnd (fun l ↦ ((∑ e, f (l e) : ℝ) : ℂ)) +
      ∑ p, (c : ℂ) • (raise (w p) + lower (w p)))
    (hherm : IsHermitianKernel T) {Δ : ℝ} {k d : ℕ} (hf0 : f 0 = 0)
    (hf : ∀ a ∈ K, a ≠ 0 → Δ ≤ f a) (hΔ : 0 < Δ) (hS : ∀ p, ∀ e ∉ S p, w p e = 0)
    (hSk : ∀ p, (S p).card ≤ k) (hk : 1 ≤ k)
    (hSd : ∀ e, (Finset.univ.filter fun p ↦ e ∈ S p).card ≤ d) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1)
    (hstrong : 4 * exp 1 * |c| * d * (k + 1) ≤ ρ * Δ) (hρk : 2 * ρ * (k * d) ≤ 1) :
    HasAreaLaw S (configMatrix K T) (Δ * (k / (k + 1))) (4 * ρ / k) := by
  have hle : ρ * Δ ≤ Δ := mul_le_of_le_one_left hΔ.le hρ.le
  obtain ⟨Φ, -, hweak, hHT⟩ := exists_isWeakPerturbation_plaquettes h0 hT hf0 hf hΔ hS hSk hk hSd
    (hstrong.trans hle)
  have hH : (Matrix.diagonal (fun x ↦
      (ProductVacuum.energy (fun _ : E ↦ fun a : K ↦ f a) x : ℂ)) + Φ.hamiltonian).IsHermitian := by
    rw [hHT]
    ext x y
    rw [Matrix.conjTranspose_apply, configMatrix, Matrix.of_apply, Matrix.of_apply, hherm]
    exact star_star _
  have h := hweak.exists_areaLaw hρ0 hρ (le_trans (le_of_eq (by ring)) hstrong) hρk hH
  rw [hHT] at h
  exact h

/-! ### Compact QED and the `ℤ_N` theory -/

section Lattice

variable [Fintype V] [DecidableEq V] (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x)

/-- **The area law of compact QED at strong coupling**, with the fluxes cut off at `|l_e| ≤ M`: if
every plaquette has at most `k` links, every link lies in at most `d` plaquettes, and
`4 e d (k + 1) ≤ ρ g⁴` with `0 < ρ < 1` and `2 ρ k d ≤ 1`, the ground state of the Kogut–Susskind
Hamiltonian is unique, its gap is at least `(g²/2) k/(k + 1)`, and its entropy on every set `A` of
links is at most `4 ρ / k` times the number of links of `A` that share a plaquette with a link
outside. No constant depends on the lattice or on `M`. -/
theorem hasAreaLaw_hamiltonianKS {g : ℝ} (hg : g ≠ 0) {k d : ℕ} (hk : 1 ≤ k)
    (hplaq : ∀ p, (plaq p).2.links.card ≤ k)
    (hlink : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ρ < 1) (hstrong : 4 * exp 1 * d * (k + 1) ≤ ρ * g ^ 4) (hρk : 2 * ρ * (k * d) ≤ 1)
    (M : ℕ) :
    HasAreaLaw (fun p ↦ (plaq p).2.links)
      (configMatrix (Finset.Icc (-(M : ℤ)) M) (hamiltonianKS Λ plaq g))
      (g ^ 2 / 2 * (k / (k + 1))) (4 * ρ / k) := by
  have hg2 : 0 < g ^ 2 := by positivity
  have habs : |(-((g ^ 2)⁻¹ / 2) : ℝ)| = (g ^ 2)⁻¹ / 2 := by
    rw [abs_neg, abs_of_pos (by positivity)]
  refine hasAreaLaw_plaquettes (w := fun p ↦ (plaq p).2.flow) (c := -((g ^ 2)⁻¹ / 2))
    (f := fun a : ℤ ↦ g ^ 2 / 2 * (a : ℝ) ^ 2) (by simp) ?_
    (isHermitianKernel_hamiltonianKS Λ plaq g) (by simp) ?_ (by positivity)
    (fun p e he ↦ (plaq p).2.flow_eq_zero_of_notMem_links he) hplaq hk hlink hρ0 hρ ?_ hρk
  · rw [hamiltonianKS_eq, ← diagEnd_const_mul]
    congr 2
    funext l
    push_cast
    rw [Finset.mul_sum]
  · intro a _ ha
    have h1 : (1 : ℝ) ≤ (a : ℝ) ^ 2 := by
      exact_mod_cast (one_le_sq_iff_one_le_abs a).mpr (Int.one_le_abs ha)
    nlinarith
  · rw [habs]
    have h1 : 4 * exp 1 * ((g ^ 2)⁻¹ / 2) * d * (k + 1) =
        (4 * exp 1 * d * (k + 1)) / (2 * g ^ 2) := by
      field_simp
    rw [h1, div_le_iff₀ (by positivity)]
    refine hstrong.trans (le_of_eq ?_)
    ring

/-- The `ℤ_N` theory at strong coupling, with any lower bound `Δ` of the electric energy of a link
carrying flux. -/
theorem hasAreaLaw_hamiltonianZN_of_le {N : ℕ} [NeZero N] {lam β Δ : ℝ} (hΔ : 0 < Δ)
    (hel : ∀ a : ZMod N, a ≠ 0 → Δ ≤ lam * (1 - cos (2 * π / N * a.val))) {k d : ℕ} (hk : 1 ≤ k)
    (hplaq : ∀ p, (plaq p).2.links.card ≤ k)
    (hlink : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ρ < 1) (hstrong : 2 * exp 1 * |β| * d * (k + 1) ≤ ρ * Δ) (hρk : 2 * ρ * (k * d) ≤ 1) :
    HasAreaLaw (fun p ↦ (plaq p).2.links) (configMatrix Finset.univ (hamiltonianZN Λ plaq N lam β))
      (Δ * (k / (k + 1))) (4 * ρ / k) := by
  have habs : |(-(β / 2) : ℝ)| = |β| / 2 := by rw [abs_neg, abs_div, abs_two]
  refine HasAreaLaw.of_add_smul_one (a := lam * Fintype.card E) ?_
  rw [← configMatrix_add_smul_one]
  refine hasAreaLaw_plaquettes (w := fun p ↦ reduce E N (plaq p).2.flow) (c := -(β / 2))
    (f := fun a : ZMod N ↦ lam * (1 - cos (2 * π / N * a.val))) (Finset.mem_univ _) ?_
    (isHermitianKernel_hamiltonianZN Λ plaq N lam β _) (by simp) (fun a _ ↦ hel a) hΔ
    (fun p e he ↦ by simp [(plaq p).2.flow_eq_zero_of_notMem_links he]) hplaq hk hlink hρ0 hρ ?_ hρk
  · rw [hamiltonianZN_eq, add_right_comm, electricZN_add_smul_one]
    simp only [Finset.mul_sum]
  · rw [habs]
    linarith

/-- **The area law of the `ℤ_N` theory at strong coupling**, `N ≥ 2`, with no truncation: if
`2 e |β| d (k + 1) ≤ ρ λ (1 - cos(2π/N))`, `λ > 0`, `0 < ρ < 1` and `2 ρ k d ≤ 1`, the ground state
is unique and its entropy on every set `A` of links is at most `4 ρ / k` times the number of links
of `A` that share a plaquette with a link outside. -/
theorem hasAreaLaw_hamiltonianZN {N : ℕ} [NeZero N] (hN : 2 ≤ N) {lam β : ℝ} (hlam : 0 < lam)
    {k d : ℕ} (hk : 1 ≤ k) (hplaq : ∀ p, (plaq p).2.links.card ≤ k)
    (hlink : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ρ < 1) (hstrong : 2 * exp 1 * |β| * d * (k + 1) ≤ ρ * (lam * (1 - cos (2 * π / N))))
    (hρk : 2 * ρ * (k * d) ≤ 1) :
    HasAreaLaw (fun p ↦ (plaq p).2.links) (configMatrix Finset.univ (hamiltonianZN Λ plaq N lam β))
      (lam * (1 - cos (2 * π / N)) * (k / (k + 1))) (4 * ρ / k) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  refine hasAreaLaw_hamiltonianZN_of_le Λ plaq (mul_pos hlam ?_) (fun a ha ↦ ?_) hk hplaq hlink hρ0
    hρ hstrong hρk
  · have h : cos (2 * π / N) < cos 0 := by
      refine cos_lt_cos_of_nonneg_of_le_pi le_rfl ?_ (by positivity)
      rw [div_le_iff₀ (by positivity)]
      nlinarith [pi_pos]
    rw [cos_zero] at h
    linarith
  · exact mul_le_mul_of_nonneg_left (by linarith [cos_val_le ha]) hlam.le

/-- **The area law of the `ℤ_N` theory, uniformly in `N`**: with the couplings `λ = g² N²/(4π²)`,
`β = 1/g²` for which the `ℤ_N` theory tends to compact QED, and `e π² d (k + 1) ≤ ρ g⁴`. No constant
depends on the lattice or on `N`. -/
theorem hasAreaLaw_hamiltonianZN_coupling {N : ℕ} [NeZero N] {g : ℝ} (hg : g ≠ 0) {k d : ℕ}
    (hk : 1 ≤ k) (hplaq : ∀ p, (plaq p).2.links.card ≤ k)
    (hlink : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ρ < 1) (hstrong : exp 1 * π ^ 2 * d * (k + 1) ≤ ρ * g ^ 4) (hρk : 2 * ρ * (k * d) ≤ 1) :
    HasAreaLaw (fun p ↦ (plaq p).2.links)
      (configMatrix Finset.univ (hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹))
      (2 * g ^ 2 / π ^ 2 * (k / (k + 1))) (4 * ρ / k) := by
  have hg2 : 0 < g ^ 2 := by positivity
  have hπ := pow_pos pi_pos 2
  refine hasAreaLaw_hamiltonianZN_of_le Λ plaq (by positivity) (fun a ha ↦ ?_) hk hplaq hlink hρ0 hρ
    ?_ hρk
  · refine le_trans ?_ (le_coupling_mul_one_sub_cos g a)
    have h0 : a.valMinAbs ≠ 0 := by simpa using ha
    have h1 : (1 : ℝ) ≤ (a.valMinAbs : ℝ) ^ 2 := by
      exact_mod_cast (one_le_sq_iff_one_le_abs _).mpr (Int.one_le_abs h0)
    exact le_mul_of_one_le_right (by positivity) h1
  · rw [abs_of_pos (inv_pos.2 hg2)]
    have h1 : 2 * exp 1 * (g ^ 2)⁻¹ * d * (k + 1) =
        2 * (exp 1 * π ^ 2 * d * (k + 1)) / (π ^ 2 * g ^ 2) := by
      field_simp
    have h2 : ρ * (2 * g ^ 2 / π ^ 2) = 2 * (ρ * g ^ 4) / (π ^ 2 * g ^ 2) := by
      field_simp
    rw [h1, h2]
    gcongr

end Lattice

end StrongCoupling

end LGT

end
