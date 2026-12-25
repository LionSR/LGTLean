/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.Configurations
import LGTLean.Net.OnSiteDynamics

/-!
# The dynamics of an infinite system on a finite register

The sites `𝔼`, infinite in number, have the states `κ`, infinite in number, with on-site energies
`E_x : κ → ℝ` that need not be bounded, and a potential `Φ` with bounded terms. The dynamics `τ_t`
of the infinite system is the limit of the evolutions of the finite regions
(`ManyBody.IsDecayingPotential.dynamics`). A height `f x : κ → ℕ` is given at every site, and every
term of the potential raises the heights by at most one.

* `ManyBody.registerFlow`: the unitary group of `Σ_{x ∈ Λ} E_x + P Φ_Λ P` for a finite set `Λ` of
  sites, `P` the projection onto the states of height at most `N` at the sites of `Λ`. If only
  finitely many states of a site have height at most `N`, it is the exponential of a finite matrix
  (`LGTLean.Net.RegisterMatrix`).
* `ManyBody.IsDecayingPotential.norm_inner_dynamics_sub_register_le`: the matrix elements of
  `τ_t(X)`, `X` a local observable, between states of bounded height in `Λ` differ from those of the
  register by the sum of a Lieb–Robinson tail for the sites outside `Λ` and of
  `ManyBody.cutoffError` for the states above the cutoff.
* `ManyBody.IsDecayingPotential.exists_register`: for every finite set of sites, time and accuracy
  there is a finite register that reproduces `τ_t(X)`.

The cutoff error is that of `ManyBody.UnitaryFlow.norm_perturb_sub_perturb_compress_le_card`
(arXiv:2110.06942, `thm:truncate_ham`) for the finitely many sites of `Λ`. The states `ψ` are states
of the infinite system in the representation on `ℓ²(𝔼 → κ)`; only their heights in `Λ` are
restricted.
-/

open Filter Topology LGT LGT.PeriodicAverage
open scoped InnerProductSpace lp Nat

noncomputable section

namespace ManyBody

variable {𝔼 κ : Type*}

/-! ### Heights of the sites -/

/-- An operator on the sites of `Z` does not change the state of the other sites. -/
theorem apply_mem_cutoffSpace_of_mem_region {Z : Finset 𝔼}
    {X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hX : X ∈ (configNet 𝔼 κ).region Z) {x : 𝔼}
    (hx : x ∉ Z) (p : κ → Prop) {ψ : ConfigL2 𝔼 κ} (hψ : ψ ∈ cutoffSpace fun k ↦ p (k x)) :
    X ψ ∈ cutoffSpace fun k : 𝔼 → κ ↦ p (k x) := fun k hk ↦ by
  have h1 := ((hasSum_smul_ketL2 ψ).mapL X).mapL (innerSL ℂ (ketL2 k))
  simp only [innerSL_apply_apply, inner_ketL2, map_smul, smul_eq_mul] at h1
  refine h1.unique (hasSum_zero.congr_fun fun a ↦ ?_)
  by_cases h : k x = a x
  · rw [hψ a (fun h' ↦ hk (by simpa only [h] using h')), zero_mul]
  · rw [(mem_configNet_region_iff.1 hX).1 k a ⟨x, hx, h⟩, mul_zero]

variable {f : 𝔼 → κ → ℕ} {Φ : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}

variable (f Φ) in
/-- **A potential of range one in the heights** `f x` of the states of the sites: every term raises
the height of every site by at most one. -/
def IsHeightStep : Prop :=
  ∀ Z x n, ∀ ψ ∈ cutoffSpace fun k : 𝔼 → κ ↦ f x (k x) ≤ n,
    Φ Z ψ ∈ cutoffSpace fun k : 𝔼 → κ ↦ f x (k x) ≤ n + 1

variable (f) in
/-- **The states of a register**: the height is at most `N` at every site of `Λ`. -/
def registerSpace (Λ : Finset 𝔼) (N : ℕ) : Submodule ℂ (ConfigL2 𝔼 κ) :=
  cutoffSpace fun k ↦ ∀ x ∈ Λ, f x (k x) ≤ N

instance (Λ : Finset 𝔼) (N : ℕ) : (registerSpace (κ := κ) f Λ N).HasOrthogonalProjection :=
  inferInstanceAs (cutoffSpace _).HasOrthogonalProjection

variable (f) in
theorem registerSpace_mono (Λ : Finset 𝔼) {N N' : ℕ} (h : N ≤ N') :
    registerSpace (κ := κ) f Λ N ≤ registerSpace f Λ N' := fun _ hψ k hk ↦
  hψ k fun h' ↦ hk fun x hx ↦ (h' x hx).trans h

theorem iInf_cutoffSpace_eq_registerSpace (Λ : Finset 𝔼) (N : ℕ) :
    ⨅ x : Λ, cutoffSpace (fun k : 𝔼 → κ ↦ f x (k x) ≤ N) = registerSpace f Λ N := by
  rw [iInf_cutoffSpace, registerSpace]
  simp only [Subtype.forall]

/-! ### The dynamics on the register -/

variable (E : 𝔼 → κ → ℝ) (hΦs : star Φ = Φ)

variable (f) in
/-- **The dynamics on a finite register**: the unitary group of
`Σ_{x ∈ Λ} E_x + P Φ_Λ P`, `P` the projection onto the states of height at most `N` at the sites of
`Λ`. -/
def registerFlow (Λ : Finset 𝔼) (N : ℕ) : UnitaryFlow (ConfigL2 𝔼 κ) :=
  (diagonalFlow fun k ↦ ∑ x ∈ Λ, E x (k x)).perturb
    (Leakage.compress (registerSpace f Λ N) (Potential.totalOn Λ Φ))
    (Leakage.isSymmetric_compress _ (isSymmetric_totalOn hΦs Λ))

/-- The error `√n y^{m+1} / (m+1)! + n y^{m+2} / (m+2)!` of the cutoff of `n` heights. -/
def cutoffError (n : ℕ) (y : ℝ) (m : ℕ) : ℝ :=
  √n * (y ^ (m + 1) / (m + 1)!) + n * (y ^ (m + 2) / (m + 2)!)

theorem cutoffError_nonneg (n : ℕ) {y : ℝ} (hy : 0 ≤ y) (m : ℕ) : 0 ≤ cutoffError n y m := by
  rw [cutoffError]; positivity

variable {Λ : Finset 𝔼} [DecidableEq 𝔼]

/-- **The error of the cutoff in a finite region.** Let the terms of the potential at a site have
total norm at most `χ`. For states of height at most `k` at the sites of `Λ`, the cutoff `k + m`
changes the evolution of the region `Λ` by at most `ManyBody.cutoffError |Λ| (χ |t|) m`. -/
theorem norm_onSiteFlow_sub_registerFlow_le (hΦ : Potential.IsLocal (configNet 𝔼 κ) Φ)
    (hf : IsHeightStep f Φ) {χ : ℝ} (hχ0 : 0 ≤ χ)
    (hχ : ∀ x ∈ Λ, ∑ Z ∈ Λ.powerset with x ∈ Z, ‖Φ Z‖ ≤ χ) {k : ℕ} {ψ : ConfigL2 𝔼 κ}
    (hψ : ψ ∈ registerSpace f Λ k) (m : ℕ) (t : ℝ) :
    ‖onSiteFlow E hΦs Λ t ψ - registerFlow f E hΦs Λ (k + m) t ψ‖ ≤
      cutoffError Λ.card (χ * |t|) m * ‖ψ‖ := by
  have hsa : ∀ s : Finset (Finset 𝔼), (∑ Z ∈ s, Φ Z).IsSymmetric := fun s ↦
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
      (isSelfAdjoint_sum _ fun Z _ ↦ (congrFun hΦs Z : star (Φ Z) = Φ Z))
  have hWR : ∀ x : Λ, Potential.totalOn Λ Φ - ∑ Z ∈ Λ.powerset with ¬(x : 𝔼) ∈ Z, Φ Z =
      ∑ Z ∈ Λ.powerset with (x : 𝔼) ∈ Z, Φ Z := fun x ↦ by
    rw [Potential.totalOn, ← Finset.sum_filter_add_sum_filter_not Λ.powerset
      (fun Z ↦ (x : 𝔼) ∈ Z), add_sub_cancel_right]
  have hψ1 : ∀ x : Λ, ψ ∈ cutoffSpace fun a : 𝔼 → κ ↦ f x (a x) ≤ k := fun x ↦ by
    rw [← iInf_cutoffSpace_eq_registerSpace, Submodule.mem_iInf] at hψ
    exact hψ x
  have hR : ∀ (x : Λ) (n : ℕ), ∀ z ∈ cutoffSpace fun a : 𝔼 → κ ↦ f x (a x) ≤ n,
      (∑ Z ∈ Λ.powerset with ¬(x : 𝔼) ∈ Z, Φ Z) z ∈ cutoffSpace fun a ↦ f x (a x) ≤ n :=
    fun x n z hz ↦ by
      rw [sum_apply]
      exact Submodule.sum_mem _ fun Z hZ ↦ apply_mem_cutoffSpace_of_mem_region (hΦ Z)
        (Finset.mem_filter.1 hZ).2 (fun a ↦ f x a ≤ n) hz
  have hF : ∀ (x : Λ) (n : ℕ), ∀ z ∈ cutoffSpace fun a : 𝔼 → κ ↦ f x (a x) ≤ n,
      (Potential.totalOn Λ Φ - ∑ Z ∈ Λ.powerset with ¬(x : 𝔼) ∈ Z, Φ Z) z ∈
        cutoffSpace fun a ↦ f x (a x) ≤ n + 1 := fun x n z hz ↦ by
    rw [hWR, sum_apply]
    exact Submodule.sum_mem _ fun Z _ ↦ hf Z x n z hz
  have hmain := UnitaryFlow.norm_perturb_sub_perturb_compress_le_card
    (V := diagonalFlow fun a : 𝔼 → κ ↦ ∑ x ∈ Λ, E x (a x))
    (F := fun (x : Λ) n ↦ cutoffSpace fun a : 𝔼 → κ ↦ f x (a x) ≤ n) (k := k) (m := m)
    (isSymmetric_totalOn hΦs Λ)
    (fun i j ↦ starProjection_cutoffSpace_comm _ _)
    (fun x ↦ monotone_cutoffSpace fun a : 𝔼 → κ ↦ f x (a x))
    (fun x ↦ topologicalClosure_iSup_cutoffSpace fun a : 𝔼 → κ ↦ f x (a x))
    (fun x n ↦ preserves_cutoffSpace _ _)
    (R := fun x ↦ ∑ Z ∈ Λ.powerset with ¬(x : 𝔼) ∈ Z, Φ Z) (fun x ↦ hsa _) hR hF hχ0
    (fun x ↦ by rw [hWR]; exact (norm_sum_le _ _).trans (hχ x x.property)) hψ1 t
  rw [Fintype.card_coe] at hmain
  have h3 : ∀ (K K' : Submodule ℂ (ConfigL2 𝔼 κ)) [K.HasOrthogonalProjection]
      [K'.HasOrthogonalProjection], K = K' →
        Leakage.compress K (Potential.totalOn Λ Φ) =
          Leakage.compress K' (Potential.totalOn Λ Φ) := by
    intro K K' _ _ hKK'
    subst hKK'
    rfl
  have h4 := h3 _ _ (iInf_cutoffSpace_eq_registerSpace (κ := κ) (f := f) Λ (k + m))
  have h5 : ∀ (B B' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (hB : B.IsSymmetric) (hB' : B'.IsSymmetric),
      B = B' → (diagonalFlow fun a : 𝔼 → κ ↦ ∑ x ∈ Λ, E x (a x)).perturb B hB =
        (diagonalFlow fun a : 𝔼 → κ ↦ ∑ x ∈ Λ, E x (a x)).perturb B' hB' := by
    intro B B' _ _ h
    subst h
    rfl
  rw [h5 _ _ _ (Leakage.isSymmetric_compress _ (isSymmetric_totalOn hΦs Λ)) h4] at hmain
  exact hmain

/-! ### The infinite system -/

omit [DecidableEq 𝔼] in
theorem UnitaryFlow.inner_conj_apply (V : UnitaryFlow (ConfigL2 𝔼 κ)) (t : ℝ)
    (X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (ψ ψ' : ConfigL2 𝔼 κ) :
    ⟪ψ, V.conj t X ψ'⟫_ℂ = ⟪V t ψ, X (V t ψ')⟫_ℂ := by
  rw [V.inner_apply_left]
  rfl

/-- **The dynamics of the infinite system in a finite region.** For a weight `ω ≥ 1` on the sites
`S₀ ⊆ Λ` of the observable `X`, the evolution of the region `Λ` differs from the one of the infinite
system by at most `2 |t| e^{2J|t|} q ‖X‖`, `q` a bound of the weight of the terms outside `Λ`. -/
theorem IsDecayingPotential.norm_dynamics_sub_conj_le (h : IsDecayingPotential Φ)
    {ω : 𝔼 → ℝ} (hω : ∀ x, 0 ≤ ω x) {J : ℝ}
    (hJ : 0 ≤ J) (hωJ : ∀ x, ∑ Y ∈ Λ.powerset with x ∈ Y, ‖Φ Y‖ * ∑ y ∈ Y, ω y ≤ J * ω x)
    {S₀ : Finset 𝔼} (hS : ∀ x ∈ S₀, 1 ≤ ω x) (hSΛ : S₀ ⊆ Λ) {q : ℝ}
    (hq : ∀ Λ', Λ ⊆ Λ' → ∑ Z ∈ Λ'.powerset \ Λ.powerset, ‖Φ Z‖ * ∑ x ∈ Z, ω x ≤ q)
    {X : (configNet 𝔼 κ).quasiLocal}
    (hX : (X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) ∈ (configNet 𝔼 κ).region S₀) (t : ℝ) :
    ‖(h.dynamics E t X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) -
        (onSiteFlow E h.star_eq Λ).conj t (X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)‖ ≤
      2 * |t| * Real.exp (2 * J * |t|) * q * ‖(X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)‖ := by
  refine le_of_tendsto (((h.tendsto_dynamics E t X).sub_const _).norm)
    ((eventually_ge_atTop Λ).mono fun Λ' hΛ' ↦ ?_)
  refine (norm_conj_onSiteFlow_sub_le E h.star_eq h.isLocal hω hJ hωJ hS hX hSΛ hΛ' t).trans ?_
  calc _ ≤ |t| * (2 * ‖(X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)‖ * (Real.exp (2 * J * |t|) * q)) := by
        gcongr; exact hq Λ' hΛ'
    _ = _ := by ring

/-- **The dynamics of the infinite system on a finite register.** Let `Φ` be a decaying potential
that raises the heights of the sites by at most one, with terms of total norm at most `χ` at every
site of `Λ`. Let `ω` be a weight for the Lieb–Robinson bound with `ω ≥ 1` on the sites `S₀ ⊆ Λ` of
the observable `X`, and let the terms that are not in `Λ` have the weight
`Σ_{Z ⊄ Λ} ‖Φ_Z‖ Σ_{x ∈ Z} ω(x) ≤ q`. For all states `ψ`, `ψ'` of height at most `k` at the sites
of `Λ`, the matrix element of `τ_t(X)` differs from the one of the register with the sites `Λ` and
the heights at most `k + m` by at most
`(2 |t| e^{2J|t|} q + 2 δ) ‖X‖ ‖ψ‖ ‖ψ'‖`, `δ = ManyBody.cutoffError |Λ| (χ|t|) m`. Neither the
number of sites of the system nor the on-site energies enter. -/
theorem IsDecayingPotential.norm_inner_dynamics_sub_register_le (h : IsDecayingPotential Φ)
    (hf : IsHeightStep f Φ) {χ : ℝ} (hχ0 : 0 ≤ χ)
    (hχ : ∀ x ∈ Λ, ∑ Z ∈ Λ.powerset with x ∈ Z, ‖Φ Z‖ ≤ χ) {ω : 𝔼 → ℝ} (hω : ∀ x, 0 ≤ ω x) {J : ℝ}
    (hJ : 0 ≤ J) (hωJ : ∀ x, ∑ Y ∈ Λ.powerset with x ∈ Y, ‖Φ Y‖ * ∑ y ∈ Y, ω y ≤ J * ω x)
    {S₀ : Finset 𝔼} (hS : ∀ x ∈ S₀, 1 ≤ ω x) (hSΛ : S₀ ⊆ Λ) {q : ℝ}
    (hq : ∀ Λ', Λ ⊆ Λ' → ∑ Z ∈ Λ'.powerset \ Λ.powerset, ‖Φ Z‖ * ∑ x ∈ Z, ω x ≤ q)
    {X : (configNet 𝔼 κ).quasiLocal}
    (hX : (X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) ∈ (configNet 𝔼 κ).region S₀) {k : ℕ}
    {ψ ψ' : ConfigL2 𝔼 κ} (hψ : ψ ∈ registerSpace f Λ k) (hψ' : ψ' ∈ registerSpace f Λ k)
    (m : ℕ) (t : ℝ) :
    ‖⟪ψ, (h.dynamics E t X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) ψ'⟫_ℂ -
        ⟪registerFlow f E h.star_eq Λ (k + m) t ψ,
          (X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (registerFlow f E h.star_eq Λ (k + m) t ψ')⟫_ℂ‖ ≤
      (2 * |t| * Real.exp (2 * J * |t|) * q + 2 * cutoffError Λ.card (χ * |t|) m) *
        ‖(X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)‖ * ‖ψ‖ * ‖ψ'‖ := by
  set Y : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ := X.val with hY
  set U := onSiteFlow E h.star_eq Λ with hU
  set U' := registerFlow f E h.star_eq Λ (k + m) with hU'
  set δ := cutoffError Λ.card (χ * |t|) m with hδ
  -- the infinite system and the region
  have h1 : ‖(h.dynamics E t X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) - U.conj t Y‖ ≤
      2 * |t| * Real.exp (2 * J * |t|) * q * ‖Y‖ :=
    h.norm_dynamics_sub_conj_le E hω hJ hωJ hS hSΛ hq hX t
  have h2 : ‖⟪ψ, ((h.dynamics E t X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) - U.conj t Y) ψ'⟫_ℂ‖ ≤
      2 * |t| * Real.exp (2 * J * |t|) * q * ‖Y‖ * ‖ψ‖ * ‖ψ'‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    calc _ ≤ ‖ψ‖ * (2 * |t| * Real.exp (2 * J * |t|) * q * ‖Y‖ * ‖ψ'‖) := by
          gcongr
          exact ContinuousLinearMap.le_of_opNorm_le _ h1 _
      _ = _ := by ring
  -- the region and the register
  have h3 := norm_onSiteFlow_sub_registerFlow_le E h.star_eq h.isLocal hf hχ0 hχ hψ m t
  have h4 := norm_onSiteFlow_sub_registerFlow_le E h.star_eq h.isLocal hf hχ0 hχ hψ' m t
  rw [← hU, ← hU', ← hδ] at h3 h4
  have h5 : ‖⟪U t ψ, Y (U t ψ')⟫_ℂ - ⟪U' t ψ, Y (U' t ψ')⟫_ℂ‖ ≤ 2 * δ * ‖Y‖ * ‖ψ‖ * ‖ψ'‖ := by
    have e : ⟪U t ψ, Y (U t ψ')⟫_ℂ - ⟪U' t ψ, Y (U' t ψ')⟫_ℂ =
        ⟪U t ψ - U' t ψ, Y (U t ψ')⟫_ℂ + ⟪U' t ψ, Y (U t ψ' - U' t ψ')⟫_ℂ := by
      rw [inner_sub_left, map_sub, inner_sub_right]
      ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h6 : ‖⟪U t ψ - U' t ψ, Y (U t ψ')⟫_ℂ‖ ≤ δ * ‖ψ‖ * (‖Y‖ * ‖ψ'‖) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul h3
        ((Y.le_opNorm _).trans_eq (by rw [(U t).norm_map])) (norm_nonneg _)
          ((norm_nonneg _).trans h3))
    have h7 : ‖⟪U' t ψ, Y (U t ψ' - U' t ψ')⟫_ℂ‖ ≤ ‖ψ‖ * (‖Y‖ * (δ * ‖ψ'‖)) := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [(U' t).norm_map]
      gcongr
      exact (Y.le_opNorm _).trans (by gcongr)
    calc _ ≤ δ * ‖ψ‖ * (‖Y‖ * ‖ψ'‖) + ‖ψ‖ * (‖Y‖ * (δ * ‖ψ'‖)) := add_le_add h6 h7
      _ = _ := by ring
  have e : ⟪ψ, (h.dynamics E t X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) ψ'⟫_ℂ -
      ⟪U' t ψ, Y (U' t ψ')⟫_ℂ =
        ⟪ψ, ((h.dynamics E t X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) - U.conj t Y) ψ'⟫_ℂ +
          (⟪U t ψ, Y (U t ψ')⟫_ℂ - ⟪U' t ψ, Y (U' t ψ')⟫_ℂ) := by
    rw [sub_apply, inner_sub_right, U.inner_conj_apply]
    ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add h2 h5).trans_eq ?_)
  ring

/-- The error of the cutoff vanishes for large cutoffs. -/
theorem tendsto_cutoffError (n : ℕ) (y : ℝ) : Tendsto (cutoffError n y) atTop (𝓝 0) := by
  have h := FloorSemiring.tendsto_pow_div_factorial_atTop y
  have h1 := ((h.comp (tendsto_add_atTop_nat 1)).const_mul √n).add
    ((h.comp (tendsto_add_atTop_nat 2)).const_mul (n : ℝ))
  rw [mul_zero, mul_zero, add_zero] at h1
  exact h1

theorem cutoffError_mono (n : ℕ) {y y' : ℝ} (hy : 0 ≤ y) (h : y ≤ y') (m : ℕ) :
    cutoffError n y m ≤ cutoffError n y' m := by
  rw [cutoffError, cutoffError]
  gcongr

/-- **A finite register for an infinite system.** Let `Φ` be a decaying potential that raises the
heights of the sites by at most one, with terms of total norm at most `χ` at every site. For every
finite set `S₀` of sites, time `T`, height `k` and accuracy `ε > 0` there are a finite set `Λ` of
sites and a cutoff `M` such that the register with these sites and heights reproduces the matrix
elements of `τ_t(X)`, for all observables `X` on `S₀`, all times `|t| ≤ T` and all states of height
at most `k` in `Λ`, up to `ε ‖X‖`. -/
theorem IsDecayingPotential.exists_register (h : IsDecayingPotential Φ) (hf : IsHeightStep f Φ)
    {χ : ℝ} (hχ : ∀ (Λ : Finset 𝔼) (x : 𝔼), ∑ Z ∈ Λ.powerset with x ∈ Z, ‖Φ Z‖ ≤ χ)
    (S₀ : Finset 𝔼) (T : ℝ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Λ : Finset 𝔼) (M : ℕ), S₀ ⊆ Λ ∧ k ≤ M ∧ ∀ X : (configNet 𝔼 κ).quasiLocal,
      (X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) ∈ (configNet 𝔼 κ).region S₀ → ∀ t : ℝ, |t| ≤ T →
        ∀ ψ ∈ registerSpace f Λ k, ∀ ψ' ∈ registerSpace f Λ k,
          ‖⟪ψ, (h.dynamics E t X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) ψ'⟫_ℂ -
            ⟪registerFlow f E h.star_eq Λ M t ψ,
              (X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (registerFlow f E h.star_eq Λ M t ψ')⟫_ℂ‖ ≤
          ε * ‖(X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)‖ * ‖ψ‖ * ‖ψ'‖ := by
  obtain ⟨ω, J, hω, hJ, hS, hωJ, hsum⟩ := h.exists_weight S₀
  set A := 2 * |T| * Real.exp (2 * J * |T|) with hA
  have hA0 : 0 ≤ A := by positivity
  -- the region
  obtain ⟨F, hF⟩ := summable_iff_vanishing_norm.1 hsum (ε / (2 * (A + 1))) (by positivity)
  set Λ := S₀ ∪ F.sup id with hΛ
  have hq : ∀ Λ', Λ ⊆ Λ' →
      ∑ Z ∈ Λ'.powerset \ Λ.powerset, ‖Φ Z‖ * ∑ x ∈ Z, ω x ≤ ε / (2 * (A + 1)) := fun Λ' _ ↦ by
    refine (Real.le_norm_self _).trans (hF _ ?_).le
    refine Finset.disjoint_left.2 fun Z hZ hZF ↦ (Finset.mem_sdiff.1 hZ).2 ?_
    exact Finset.mem_powerset.2 ((Finset.le_sup (f := id) hZF).trans Finset.subset_union_right)
  -- the cutoff
  have hχ' : ∀ x ∈ Λ, ∑ Z ∈ Λ.powerset with x ∈ Z, ‖Φ Z‖ ≤ max χ 0 := fun x _ ↦
    (hχ Λ x).trans (le_max_left _ _)
  obtain ⟨m, hm⟩ := ((tendsto_cutoffError Λ.card (max χ 0 * |T|)).eventually_lt_const
    (by positivity : 0 < ε / 4)).exists
  refine ⟨Λ, k + m, Finset.subset_union_left, Nat.le_add_right _ _,
    fun X hX t ht ψ hψ ψ' hψ' ↦ ?_⟩
  refine (h.norm_inner_dynamics_sub_register_le E hf (le_max_right χ 0) hχ' hω hJ (hωJ Λ) hS
    Finset.subset_union_left hq hX hψ hψ' m t).trans ?_
  have ht' : |t| ≤ |T| := ht.trans (le_abs_self T)
  have h1 : 2 * |t| * Real.exp (2 * J * |t|) * (ε / (2 * (A + 1))) ≤ ε / 2 := by
    have h2 : 2 * |t| * Real.exp (2 * J * |t|) ≤ A := by rw [hA]; gcongr
    calc _ ≤ A * (ε / (2 * (A + 1))) := by gcongr
      _ = A / (A + 1) * (ε / 2) := by field_simp
      _ ≤ 1 * (ε / 2) := by
        gcongr
        exact (div_le_one (by positivity)).2 (by linarith)
      _ = _ := one_mul _
  have h3 : 2 * cutoffError Λ.card (max χ 0 * |t|) m ≤ ε / 2 := by
    have := cutoffError_mono Λ.card (y := max χ 0 * |t|) (by positivity)
      (mul_le_mul_of_nonneg_left ht' (le_max_right χ 0)) m
    linarith
  have h4 := add_le_add h1 h3
  rw [add_halves] at h4
  gcongr

end ManyBody

end
