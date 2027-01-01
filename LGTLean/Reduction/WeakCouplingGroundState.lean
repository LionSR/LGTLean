/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.RegisterCircuit
import LGTLean.Reduction.BoxCompression
import LGTLean.Reduction.GroundStateLimit
import LGTLean.Reduction.ProductVacuum.ExchangeDressing
import LGTLean.Reduction.ProductVacuum.GroundVector
import LGTLean.Reduction.ProductVacuum.LocalOperators
import LGTLean.Reduction.ProductVacuum.OperatorNorm

/-!
# The gap at weak coupling of the sites, with any number of states of a site

Let `H = Σ_e u_e(k_e) + Σ_p T_p` on `ℓ²(𝔼 → κ)`, with a finite set `𝔼` of sites and any set `κ` of
states of a site. Let `u_e` vanish on one state `o` and be at least `Δ > 0` on the others, and let
the `T_p` be self-adjoint operators on at most `k` sites, at most `d` of them at a site, of norm
**less** than `v`, by a factor `ρ < 1`, with `2 e 2^{k/2} v d (k + 1) ≤ Δ`. **Then `H` has a
normalized ground state with a gap of at least `δ = Δ - 2 e 2^{k/2} v d > 0` on all states**
(`LGT.LocalCutoff.exists_isGappedGroundState_of_isWeakCoupling`). Neither the number of sites nor
that of the states of a site enters, and the energies `u_e` may have infinitely many states below a
level.

**Fermions.** The same holds for terms that are local for an exchange factor
(`LGT.LocalCutoff.IsLocalFor.exists_isGappedGroundState`), such as the hopping terms of fermions
with their Jordan–Wigner strings. The ground state is then the limit of the vectors `e^{a†(T)} |o⟩`
of the boxes, with the dressings `T`.

*Proof.* On finitely many states of a site this is
`LGT.ProductVacuum.IsDressedVacuum.exists_unit_groundVector`. The ground states of the boxes
converge (`LGT.FluxTail.exists_isGappedGroundState_of_directed`).

The file mentions no gauge theory and belongs in QICLean.
-/

open Filter ManyBody Matrix Topology LGT.FluxTail LGT.ProductVacuum
open scoped lp InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace LocalCutoff

variable {𝔼 κ P : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype P]
  {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {S : P → Finset 𝔼} {u : 𝔼 → κ → ℝ} {o : κ}
  {Δ v ρ : ℝ} {k d : ℕ}

/-- The quadratic form of the matrix on a box is the energy. -/
theorem _root_.LGT.FluxTail.energyForm_boxIncl {X I : Type*} [Fintype I] [DecidableEq I]
    (j : I ↪ X) (d : X → ℝ) (T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (φ : EuclideanSpace ℂ I) :
    energyForm d T (boxIncl j φ) =
      (star (WithLp.ofLp φ) ⬝ᵥ (boxMatrix j d T *ᵥ WithLp.ofLp φ)).re := by
  rw [energyForm, ← re_inner_boxMatrix, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

/-- **The ground state on a box** from an eigenvector `χ` of the matrix of the Hamiltonian with a
gap. -/
theorem box_groundState {X I : Type*} [Fintype I] [DecidableEq I] (j : I ↪ X) {f : X → ℝ}
    {O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {χ : I → ℂ} {E δ : ℝ} (h1 : ‖WithLp.toLp 2 χ‖ = 1)
    (h2 : boxMatrix j f O *ᵥ χ = (E : ℂ) • χ)
    (h4 : ∀ φ : I → ℂ, E * ‖WithLp.toLp 2 φ‖ ^ 2 +
      δ * (‖WithLp.toLp 2 φ‖ ^ 2 - ‖star χ ⬝ᵥ φ‖ ^ 2) ≤ (star φ ⬝ᵥ (boxMatrix j f O *ᵥ φ)).re) :
    ‖boxIncl j (WithLp.toLp 2 χ)‖ = 1 ∧
      Function.support (boxIncl j (WithLp.toLp 2 χ)) ⊆ Set.range j ∧
      energyForm f O (boxIncl j (WithLp.toLp 2 χ)) = E ∧
      (∀ x ∈ Set.range j, (f x : ℂ) * boxIncl j (WithLp.toLp 2 χ) x +
        O (boxIncl j (WithLp.toLp 2 χ)) x = E * boxIncl j (WithLp.toLp 2 χ) x) ∧
      ∀ y : ℓ²(X, ℂ), Function.support y ⊆ Set.range j →
        E * ‖y‖ ^ 2 + δ * (‖y‖ ^ 2 - ‖⟪boxIncl j (WithLp.toLp 2 χ), y⟫_ℂ‖ ^ 2) ≤
          energyForm f O y := by
  have hω : ∀ φ : EuclideanSpace ℂ I, Function.support (boxIncl j φ) ⊆ Set.range j := fun φ x hx ↦
    by_contra fun h' ↦ hx (boxIncl_apply_of_notMem _ _ h')
  refine ⟨?_, hω _, ?_, ?_, fun y hy ↦ ?_⟩
  · rw [LinearIsometry.norm_map, h1]
  · rw [energyForm_boxIncl, WithLp.ofLp_toLp, h2, dotProduct_smul, smul_eq_mul,
      Complex.re_ofReal_mul]
    have h5 : star χ ⬝ᵥ χ = ((‖WithLp.toLp 2 χ‖ ^ 2 : ℝ) : ℂ) := by
      have h6 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 χ)
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h6
      rw [Complex.ofReal_pow]
      exact h6
    rw [h5, h1]
    simp
  · rintro _ ⟨i, rfl⟩
    have h5 := toEuclideanLin_boxMatrix (e := j) (d := f) (T := O) (WithLp.toLp 2 χ) i
    rw [boxIncl_apply_self]
    refine h5.symm.trans ?_
    rw [toLpLin_apply, WithLp.ofLp_toLp, h2]
    rfl
  · have h5 : boxIncl j (boxRestr j y) = y := by
      rw [boxIncl_boxRestr]
      refine lp.ext (funext fun x ↦ ?_)
      by_cases hx : x ∈ Set.range j
      · rw [cut_apply_of_mem hx]
      · rw [cut_apply_of_notMem hx]
        by_contra h'
        exact hx (hy (Ne.symm h'))
    have h6 := h4 (WithLp.ofLp (boxRestr j y))
    rw [← energyForm_boxIncl, WithLp.toLp_ofLp, h5] at h6
    have h7 : ‖boxRestr j y‖ = ‖y‖ := by
      rw [← (boxIncl j).norm_map, h5]
    have h8 : ⟪boxIncl j (WithLp.toLp 2 χ), y⟫_ℂ = star χ ⬝ᵥ WithLp.ofLp (boxRestr j y) := by
      rw [inner_boxIncl, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rwa [h7, ← h8] at h6

/-- The states `insert o s` of a site contain `o`. -/
abbrev boxVacuum [DecidableEq κ] (o : κ) (s : Finset κ) :
    Config fun _ : 𝔼 ↦ (insert o s : Finset κ) :=
  fun _ ↦ ⟨o, Finset.mem_insert_self o s⟩

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem incl_boxVacuum [DecidableEq κ] (o : κ) (s : Finset κ) :
    incl (fun _ : 𝔼 ↦ insert o s) (boxVacuum o s) = fun _ ↦ o :=
  rfl

/-- **The matrices of the terms, divided by `ρ`, between the states `insert o s` of the sites.** -/
def boxTerm [DecidableEq κ] (T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (ρ : ℝ) (o : κ)
    (s : Finset κ) (p : P) : Matrix (Config fun _ : 𝔼 ↦ (insert o s : Finset κ))
      (Config fun _ : 𝔼 ↦ (insert o s : Finset κ)) ℂ :=
  (ρ : ℂ)⁻¹ • compressMatrix (boxConfig fun _ : 𝔼 ↦ insert o s) (T p)

/-- **The limit of the ground states of the boxes.** Let `χ_s` be a normalized ground vector of
`Σ_e u_e + T`, with the energy `E_s` and the gap `δ > 0`, between the states `insert o s` of the
sites, for every finite set `s` of states. Then `Σ_e u_e + T` has a ground state `Ω` with the gap
`δ` on all states, and `|⟨Ω, χ_s⟩| → 1`. -/
theorem exists_isGappedGroundState_of_boxes [DecidableEq κ] {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    {δ : ℝ} (hδ : 0 < δ) (hu : ∀ e l, 0 ≤ u e l) (o : κ)
    {χ : ∀ s : Finset κ, Config (fun _ : 𝔼 ↦ (insert o s : Finset κ)) → ℂ} {E : Finset κ → ℝ}
    (hχ : ∀ s, ‖WithLp.toLp 2 (χ s)‖ = 1)
    (heq : ∀ s, boxMatrix (boxConfig fun _ : 𝔼 ↦ insert o s) (fun k ↦ ∑ e, u e (k e)) O *ᵥ χ s =
      (E s : ℂ) • χ s)
    (hgap : ∀ s, ∀ φ : Config (fun _ : 𝔼 ↦ (insert o s : Finset κ)) → ℂ,
      E s * ‖WithLp.toLp 2 φ‖ ^ 2 + δ * (‖WithLp.toLp 2 φ‖ ^ 2 - ‖star (χ s) ⬝ᵥ φ‖ ^ 2) ≤
        (star φ ⬝ᵥ (boxMatrix (boxConfig fun _ : 𝔼 ↦ insert o s) (fun k ↦ ∑ e, u e (k e)) O *ᵥ
          φ)).re) :
    ∃ (Ω : ConfigL2 𝔼 κ) (E₀ : ℝ), FluxTail.IsGappedGroundState (fun k ↦ ∑ e, u e (k e)) O Ω E₀ δ ∧
      Tendsto (fun s ↦ ‖⟪Ω, boxIncl (boxConfig fun _ : 𝔼 ↦ insert o s)
        (WithLp.toLp 2 (χ s))⟫_ℂ‖) atTop (𝓝 1) := by
  have H := fun s ↦ box_groundState _ (hχ s) (heq s) (hgap s)
  have hrange {s : Finset κ} {x : 𝔼 → κ} (hx : ∀ e, x e ∈ s) :
      x ∈ Set.range (boxConfig fun _ : 𝔼 ↦ insert o s) :=
    ⟨fun e ↦ ⟨x e, Finset.mem_insert_of_mem (hx e)⟩, rfl⟩
  have hmono {s t : Finset κ} (hst : s ≤ t) : Set.range (boxConfig fun _ : 𝔼 ↦ insert o s) ⊆
      Set.range (boxConfig fun _ : 𝔼 ↦ insert o t) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨fun e ↦ ⟨x e, Finset.insert_subset_insert o hst (x e).property⟩, rfl⟩
  exact exists_isGappedGroundState_tendsto_of_directed
    (d := fun k ↦ ∑ e, u e (k e)) (T := O)
    (ω := fun s ↦ boxIncl (boxConfig fun _ : 𝔼 ↦ insert o s) (WithLp.toLp 2 (χ s))) (E := E)
    (fun x ↦ Finset.sum_nonneg fun e _ ↦ hu e _) hδ (fun s ↦ (H s).1)
    (fun s ↦ (H s).2.2.1) (fun s t hst ↦ by
      have h6 := (H t).2.2.2.2 _ ((H s).2.1.trans (hmono hst))
      rwa [(H s).1, one_pow, mul_one, (H s).2.2.1] at h6) (fun x ↦ by
      filter_upwards [eventually_ge_atTop (Finset.univ.image x)] with s hs
      exact (H s).2.2.2.1 x (hrange fun e ↦
        hs (Finset.mem_image_of_mem x (Finset.mem_univ e)))) fun y hy ↦ by
      filter_upwards [eventually_ge_atTop (hy.toFinset.biUnion fun x ↦ Finset.univ.image x)]
        with s hs
      exact (H s).2.2.2.2 y fun x hx ↦ hrange fun e ↦ hs (Finset.mem_biUnion.2
        ⟨x, hy.mem_toFinset.2 hx, Finset.mem_image_of_mem x (Finset.mem_univ e)⟩)

/-- **Terms that are local for an exchange factor `σ` and preserve a charge** `q` that is additive
over disjoint excitations, with central neutral configurations. For `σ = 1` these are the operators
on the sites of `S p`, and `q = 0` will do. For fermions `q` is the parity. -/
structure IsLocalFor [DecidableEq κ] (σ : ExchangeFactor fun _ : 𝔼 ↦ o) {Q : Type*}
    [AddCommGroup Q] (q : (𝔼 → κ) → Q) (S : P → Finset 𝔼)
    (T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) : Prop where
  /-- The charge is additive. -/
  join_eq : ∀ x y : 𝔼 → κ, Apart (fun _ ↦ o) x y → q (join (fun _ ↦ o) x y) = q x + q y
  /-- The neutral configurations are central. -/
  isCentral : ∀ x, q x = 0 → σ.IsCentral x
  /-- The terms preserve the charge. -/
  eq_of_ne_zero : ∀ p (x y : 𝔼 → κ), T p (ketL2 y) x ≠ 0 → q x = q y
  /-- The terms are local between finitely many states of the sites. -/
  isLocal : ∀ s p, IsLocal (σ.restrict (fun _ ↦ insert o s) (incl_boxVacuum o s)) (S p)
    (compressMatrix (boxConfig fun _ : 𝔼 ↦ insert o s) (T p))

section Exchange

variable [DecidableEq κ] {σ : ExchangeFactor fun _ : 𝔼 ↦ o} {Q : Type*} [AddCommGroup Q]
  {q : (𝔼 → κ) → Q}

/-- The matrices of the terms are a weak perturbation of the product state. -/
theorem IsLocalFor.isWeakPerturbationIn (hσ : IsLocalFor σ q S T) (hρ0 : 0 < ρ)
    (h : IsWeakCoupling (fun _ : 𝔼 ↦ o) u S Δ (√2 ^ k * v) k d) (hT : ∀ p, ‖T p‖ ≤ ρ * v)
    (s : Finset κ) : IsWeakPerturbationIn (σ.restrict (fun _ ↦ insert o s) (incl_boxVacuum o s)) 2
      (fun e (a : (insert o s : Finset κ)) ↦ u e a) S (boxTerm T ρ o s) Δ (√2 ^ k * v) k d := by
  have hw : IsWeakCoupling (boxVacuum (𝔼 := 𝔼) o s)
      (fun e (a : (insert o s : Finset κ)) ↦ u e a) S Δ (√2 ^ k * v) k d :=
    { energy_vacuum := h.energy_vacuum
      le_energy := fun e a ha ↦ h.le_energy e a fun h' ↦ ha (Subtype.ext h')
      gap_pos := h.gap_pos
      card_support_le := h.card_support_le
      one_le := h.one_le
      card_terms_le := h.card_terms_le
      nonneg := h.nonneg
      weak := h.weak }
  refine hw.isWeakPerturbationIn (fun p ↦ (hσ.isLocal s p).smul _) fun p ↦ ?_
  refine (norm_smul_le _ _).trans ?_
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hρ0.le, inv_mul_le_iff₀ hρ0]
  exact (norm_compressMatrix_le _ _).trans (hT p)

omit [Fintype P] in
theorem IsLocalFor.isCentralCharge (hσ : IsLocalFor σ q S T) (s : Finset κ) :
    IsCentralCharge (σ.restrict (fun _ ↦ insert o s) (incl_boxVacuum o s)) (boxTerm T ρ o s)
      fun x ↦ q (boxConfig (fun _ : 𝔼 ↦ insert o s) x) where
  join_eq x y hxy := (congrArg q (incl_join (incl_boxVacuum o s) x y)).trans
    (hσ.join_eq _ _ ((apart_incl (incl_boxVacuum o s) x y).2 hxy))
  eq_of_ne_zero p x y hxy := by
    refine hσ.eq_of_ne_zero p _ _ fun h0 ↦ hxy ?_
    change (ρ : ℂ)⁻¹ * _ = 0
    rw [mul_eq_zero]
    exact .inr h0
  isCentral x hx y hxy :=
    hσ.isCentral _ hx _ ((apart_incl (incl_boxVacuum o s) x y).2 hxy)

/-- **The ground state between finitely many states of the sites**, for terms that are local for an
exchange factor. It is a multiple of `e^{a†(T)} |o⟩` with the dressing `T`. -/
theorem IsLocalFor.exists_box_groundState (hσ : IsLocalFor σ q S T) (hρ0 : 0 < ρ) (hρ : ρ < 1)
    (h : IsWeakCoupling (fun _ : 𝔼 ↦ o) u S Δ (√2 ^ k * v) k d)
    (hsa : ∀ p, IsSelfAdjoint (T p)) (hT : ∀ p, ‖T p‖ ≤ ρ * v) (s : Finset κ) :
    ∃ (χ : Config (fun _ : 𝔼 ↦ (insert o s : Finset κ)) → ℂ) (E : ℝ) (r : ℂ),
      ‖WithLp.toLp 2 χ‖ = 1 ∧
      (∀ x, χ x = r * NormedSpace.exp (creation
        (σ.restrict (fun _ ↦ insert o s) (incl_boxVacuum o s))
          (dressingWith (σ.restrict (fun _ ↦ insert o s) (incl_boxVacuum o s))
            (fun e (a : (insert o s : Finset κ)) ↦ u e a) (boxTerm T ρ o s) fun _ ↦ (ρ : ℂ)))
              (ket (boxVacuum o s)) x) ∧
      boxMatrix (boxConfig fun _ : 𝔼 ↦ insert o s) (fun k ↦ ∑ e, u e (k e)) (∑ p, T p) *ᵥ χ =
        (E : ℂ) • χ ∧
      ∀ φ : Config (fun _ : 𝔼 ↦ (insert o s : Finset κ)) → ℂ, E * ‖WithLp.toLp 2 φ‖ ^ 2 +
        (Δ - 2 * Real.exp 1 * (√2 ^ k * v) * d) *
          (‖WithLp.toLp 2 φ‖ ^ 2 - ‖star χ ⬝ᵥ φ‖ ^ 2) ≤
        (star φ ⬝ᵥ (boxMatrix (boxConfig fun _ : 𝔼 ↦ insert o s) (fun k ↦ ∑ e, u e (k e))
          (∑ p, T p) *ᵥ φ)).re := by
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
  have hc : ‖fun _ : P ↦ (ρ : ℂ)‖ < 1 :=
    (pi_norm_const_le _).trans_lt (by rwa [Complex.norm_real, Real.norm_of_nonneg hρ0.le])
  have hp := hσ.isWeakPerturbationIn hρ0 h hT s
  have hq := hσ.isCentralCharge (ρ := ρ) s
  have hH : Matrix.diagonal (fun x ↦ (energy (fun e (a : (insert o s : Finset κ)) ↦ u e a) x : ℂ)) +
      ∑ p, (ρ : ℂ) • boxTerm T ρ o s p =
        boxMatrix (boxConfig fun _ : 𝔼 ↦ insert o s) (fun k ↦ ∑ e, u e (k e)) (∑ p, T p) := by
    rw [boxMatrix_eq_add_compressMatrix, compressMatrix_sum]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun p _ ↦ ?_)
    rw [boxTerm, smul_smul, mul_inv_cancel₀ hρc, one_smul]
  obtain ⟨h1, h2⟩ := hp.dressingWith_mem hq hc
  have hdr := (hp.smul hc.le).isDressing_of_cluster (hp.isCentralFun_dressingWith hq hc) h1 h2
    fun x hx ↦ hp.energy_mul_dressingWith hq hc hx
  rw [hH] at hdr
  obtain ⟨r, hn, heq, hgap⟩ := (hdr.isDressedVacuum_of_charge hq.join_eq
    (hp.dressingWith_eq_zero hq hc)).exists_unit_groundVector
      (isHermitian_boxMatrix (isSelfAdjoint_sum _ fun p _ ↦ hsa p))
  exact ⟨_, _, r, hn, fun x ↦ rfl, heq, hgap⟩

/-- **The gap at weak coupling for an exchange factor**, with any number of states of a site: the
theorem `LGT.LocalCutoff.exists_isGappedGroundState_of_isWeakCoupling` for terms that are local for
an exchange factor, such as the even operators of fermions. The ground state is the limit, up to
phases, of the ground vectors `χ_s` between the states `insert o s` of the sites, and these are the
normalized vectors `e^{a†(T)} |o⟩` with the dressing `T` of the matrices of the terms. -/
theorem IsLocalFor.exists_isGappedGroundState (hσ : IsLocalFor σ q S T) (hρ0 : 0 < ρ) (hρ : ρ < 1)
    (h : IsWeakCoupling (fun _ : 𝔼 ↦ o) u S Δ (√2 ^ k * v) k d)
    (hsa : ∀ p, IsSelfAdjoint (T p)) (hT : ∀ p, ‖T p‖ ≤ ρ * v) :
    ∃ (Ω : ConfigL2 𝔼 κ) (E₀ : ℝ)
      (χ : ∀ s : Finset κ, Config (fun _ : 𝔼 ↦ (insert o s : Finset κ)) → ℂ),
      FluxTail.IsGappedGroundState (fun k ↦ ∑ e, u e (k e)) (∑ p, T p) Ω E₀
        (Δ - 2 * Real.exp 1 * (√2 ^ k * v) * d) ∧
      Tendsto (fun s ↦ ‖⟪Ω, boxIncl (boxConfig fun _ : 𝔼 ↦ insert o s)
        (WithLp.toLp 2 (χ s))⟫_ℂ‖) atTop (𝓝 1) ∧
      ∀ s, ‖WithLp.toLp 2 (χ s)‖ = 1 ∧ ∃ r : ℂ, ∀ x, χ s x = r * NormedSpace.exp (creation
        (σ.restrict (fun _ ↦ insert o s) (incl_boxVacuum o s))
          (dressingWith (σ.restrict (fun _ ↦ insert o s) (incl_boxVacuum o s))
            (fun e (a : (insert o s : Finset κ)) ↦ u e a) (boxTerm T ρ o s) fun _ ↦ (ρ : ℂ)))
              (ket (boxVacuum o s)) x := by
  have hu (e : 𝔼) (l : κ) : 0 ≤ u e l := by
    by_cases hl : l = o
    · rw [hl, h.energy_vacuum]
    · exact h.gap_pos.le.trans (h.le_energy e l hl)
  choose χ E r hχ hr heq hgap using hσ.exists_box_groundState hρ0 hρ h hsa hT
  obtain ⟨Ω, E₀, h1, h2⟩ := exists_isGappedGroundState_of_boxes h.gapConstant_pos hu o hχ heq hgap
  exact ⟨Ω, E₀, χ, h1, h2, fun s ↦ ⟨hχ s, r s, hr s⟩⟩

end Exchange

omit [Fintype P] in
/-- Operators on the sites `S p` are local for the trivial exchange factor. -/
theorem isLocalFor_trivial [DecidableEq κ] (hmem : ∀ p, T p ∈ (configNet 𝔼 κ).region (S p)) :
    IsLocalFor (.trivial fun _ : 𝔼 ↦ o) (fun _ ↦ (0 : ℤ)) S T where
  join_eq _ _ _ := rfl
  isCentral _ _ := ExchangeFactor.isCentral_trivial _
  eq_of_ne_zero _ _ _ _ := rfl
  isLocal _ p := isLocal_of_mem_supportedOperators (compressMatrix_boxConfig_mem (hmem p) _)

/-- **The gap at weak coupling, with any number of states of a site.** Let `u_e` vanish on `o` and
be at least `Δ > 0` on the other states of a site, and let the self-adjoint terms `T_p` act on at
most `k` sites, at most `d` of them at a site, with `‖T_p‖ ≤ ρ v`, `ρ < 1`, and
`2 e 2^{k/2} v d (k + 1) ≤ Δ`. Then `H = Σ_e u_e + Σ_p T_p` has a ground state with the gap
`δ = Δ - 2 e 2^{k/2} v d` on all states. The numbers of sites and of states do not enter. -/
theorem exists_isGappedGroundState_of_isWeakCoupling (hρ0 : 0 < ρ) (hρ : ρ < 1)
    (h : IsWeakCoupling (fun _ : 𝔼 ↦ o) u S Δ (√2 ^ k * v) k d)
    (hmem : ∀ p, T p ∈ (configNet 𝔼 κ).region (S p)) (hsa : ∀ p, IsSelfAdjoint (T p))
    (hT : ∀ p, ‖T p‖ ≤ ρ * v) :
    ∃ (Ω : ConfigL2 𝔼 κ) (E₀ : ℝ), FluxTail.IsGappedGroundState (fun k ↦ ∑ e, u e (k e))
      (∑ p, T p) Ω E₀ (Δ - 2 * Real.exp 1 * (√2 ^ k * v) * d) := by
  classical
  obtain ⟨Ω, E₀, _, h1, _⟩ :=
    (isLocalFor_trivial hmem).exists_isGappedGroundState hρ0 hρ h hsa hT
  exact ⟨Ω, E₀, h1⟩

end LocalCutoff

end LGT

end
