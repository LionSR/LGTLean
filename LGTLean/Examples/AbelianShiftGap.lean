/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.StrongCouplingAreaLawUntruncated
import LGTLean.Reduction.ProductVacuum.ShiftGap

/-!
# The gap of a truncated abelian gauge theory among the states without charges

An abelian gauge theory on a finite lattice, with the fluxes of the links cut off to a finite set
`K`, has the electric energy `Σ_e f(l_e)` and the magnetic term `Σ_p c (U_p + U_p†)`, where `U_p`
shifts the fluxes by the flow `w_p` around the plaquette `p`. A shift changes the flux of every link
on which `w_p` does not vanish. So the matrix of the theory is a perturbation of the state without
flux by shifts, in the sense of `LGT.ProductVacuum.IsShiftPerturbation`, with the divergence of the
flux as the charge (`LGT.StrongCoupling.isShiftPerturbation_plaquettes`). If a nonzero closed flux
occupies at least `m` links, the gap among the states without charges is `m` times the gap for one
link.

The passage from the eigenvalues to the inequality of quadratic forms on the neutral states,
`LGT.ProductVacuum.IsDressedVacuum.le_re_dotProduct_of_neutral`, mentions no gauge theory; it
belongs in QICLean, with the files on product vacua.
-/

open ManyBody LGT.AbelianFlux
open scoped Matrix

noncomputable section

namespace LGT

/-! ### The gap among the neutral states -/

namespace ProductVacuum

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] {o : Config X} {Q : Type*} [AddCommGroup Q]

/-- A spectral lower bound on the neutral sector gives the corresponding
quadratic form bound on the whole sector, with the ground projection removed. -/
theorem IsDressedVacuum.le_re_dotProduct_of_charge_gap {H : Matrix (Config X) (Config X) ℂ} {δ : ℝ}
    {q : Config X → Q} {E₀ : ℂ} {ψ : Config X → ℂ} (h : IsDressedVacuum o H δ q E₀ ψ)
    (hH : H.IsHermitian) (hq : ∀ x y, H x y ≠ 0 → q x = q y)
    {γ : ℝ} (hγ : HasGapOfCharge H q 0 E₀ γ) {χ : EuclideanSpace ℂ (Config X)}
    (hχ : ‖χ‖ = 1) (hspan : groundSpace H E₀.re = Submodule.span ℂ {χ}) (φ : Config X → ℂ)
    (hφ : ∀ x, q x ≠ 0 → φ x = 0) :
    E₀.re * ‖WithLp.toLp 2 φ‖ ^ 2 +
        γ * (‖WithLp.toLp 2 φ‖ ^ 2 - ‖star (WithLp.ofLp χ) ⬝ᵥ φ‖ ^ 2) ≤
      (star φ ⬝ᵥ (H *ᵥ φ)).re := by
  classical
  have hE := h.ofReal_re hH
  -- the neutral configurations
  let N := {x : Config X // q x = 0}
  have hsum : ∀ f : Config X → ℂ, (∀ x, q x ≠ 0 → f x = 0) → ∑ x, f x = ∑ x : N, f x := by
    intro f hf
    rw [← Finset.sum_subtype (Finset.univ.filter fun x ↦ q x = 0) (by simp) f]
    exact (Finset.sum_filter_of_ne fun x _ hx ↦ by_contra fun h0 ↦ hx (hf x h0)).symm
  let ext : (N → ℂ) → Config X → ℂ := fun v x ↦ if hx : q x = 0 then v ⟨x, hx⟩ else 0
  have hext0 : ∀ v x, q x ≠ 0 → ext v x = 0 := fun v x hx ↦ dite_eq_right hx
  have hext1 : ∀ (v : N → ℂ) (x : N), ext v x = v x := fun v x ↦ dite_eq_left x.property
  have hextr : ∀ f : Config X → ℂ, (∀ x, q x ≠ 0 → f x = 0) → ext (fun x : N ↦ f x) = f :=
    fun f hf ↦ funext fun x ↦ by
      by_cases hx : q x = 0
      · exact dite_eq_left hx
      · exact (hext0 (fun x : N ↦ f x) x hx).trans (hf x hx).symm
  let HN : Matrix N N ℂ := H.submatrix Subtype.val Subtype.val
  have hmul : ∀ v : N → ℂ, H *ᵥ ext v = ext (HN *ᵥ v) := by
    intro v
    funext x
    by_cases hx : q x = 0
    · rw [show ext (HN *ᵥ v) x = (HN *ᵥ v) ⟨x, hx⟩ from dite_eq_left hx]
      refine (hsum (fun y ↦ H x y * ext v y) fun y hy ↦ ?_).trans ?_
      · rw [hext0 v y hy, mul_zero]
      · exact Finset.sum_congr rfl fun y _ ↦ by rw [hext1]; rfl
    · rw [hext0 _ x hx]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hy : q y = 0
      · have h0 : H x y = 0 := by
          by_contra hne
          exact hx ((hq x y hne).trans hy)
        change H x y * _ = 0
        rw [h0, zero_mul]
      · change _ * ext v y = 0
        rw [hext0 v y hy, mul_zero]
  have hsmul : ∀ (a : ℂ) (v : N → ℂ), ext (a • v) = a • ext v := fun a v ↦ funext fun x ↦ by
    by_cases hx : q x = 0
    · simp [ext, hx]
    · simp [ext, hx]
  have hinj : ∀ v w : N → ℂ, ext v = ext w → v = w := fun v w hvw ↦ funext fun x ↦ by
    rw [← hext1 v x, hvw, hext1]
  -- the ground state is neutral
  have hχmem : χ ∈ groundSpace H E₀.re := hspan ▸ Submodule.mem_span_singleton_self χ
  have hχeig : H *ᵥ WithLp.ofLp χ = E₀ • WithLp.ofLp χ := by
    rw [← hE]
    exact mem_groundSpace_iff_mulVec.1 hχmem
  have hχ0 : ∀ x, q x ≠ 0 → χ x = 0 := fun x hx ↦ by
    rw [congrFun (h.eq_smul _ hχeig) x, Pi.smul_apply, h.neutral x hx, smul_zero]
  set χN : EuclideanSpace ℂ N := WithLp.toLp 2 fun x ↦ χ x with hχN
  have hnorm : ∀ f : Config X → ℂ, (∀ x, q x ≠ 0 → f x = 0) →
      ‖WithLp.toLp 2 fun x : N ↦ f x‖ = ‖WithLp.toLp 2 f‖ := by
    intro f hf
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    have h1 := hsum (fun x ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ)) fun x hx ↦ by simp [hf x hx]
    exact_mod_cast h1.symm
  have hχN1 : ‖χN‖ = 1 := (hnorm _ hχ0).trans hχ
  have hHN : HN.IsHermitian := hH.submatrix _
  have hspanN : groundSpace HN E₀.re = Submodule.span ℂ {χN} := by
    ext v
    rw [mem_groundSpace_iff_mulVec, hE, Submodule.mem_span_singleton]
    have hχext : ext (WithLp.ofLp χN) = WithLp.ofLp χ := hextr _ hχ0
    constructor
    · intro hv
      have h1 : WithLp.toLp 2 (ext (WithLp.ofLp v)) ∈ groundSpace H E₀.re := by
        rw [mem_groundSpace_iff_mulVec, hE]
        change H *ᵥ ext (WithLp.ofLp v) = E₀ • ext (WithLp.ofLp v)
        rw [hmul, hv, hsmul]
      rw [hspan, Submodule.mem_span_singleton] at h1
      obtain ⟨a, ha⟩ := h1
      refine ⟨a, WithLp.ofLp_injective 2 (hinj _ _ ?_)⟩
      rw [WithLp.ofLp_smul, hsmul, hχext, ← WithLp.ofLp_smul, ha]
    · rintro ⟨a, rfl⟩
      refine hinj _ _ ?_
      rw [← hmul, WithLp.ofLp_smul, hsmul, hsmul, hsmul, hχext, Matrix.mulVec_smul, hχeig,
        smul_comm]
  have hgapN : IsGapped HN E₀.re γ := by
    refine ⟨?_, fun μ hμ ↦ ?_⟩
    · rw [hspanN, Ne, Submodule.span_singleton_eq_bot]
      exact fun h0 ↦ by simp [h0] at hχN1
    · obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
      have h1 : HN *ᵥ WithLp.ofLp v = μ • WithLp.ofLp v := congrArg WithLp.ofLp hv.apply_eq_smul
      have h2 : (μ.re : ℂ) = μ := by
        have := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hHN).conj_eigenvalue_eq_self hμ
        exact Complex.conj_eq_iff_re.mp this
      by_cases hne : μ = E₀
      · exact Or.inl (hne.trans hE.symm)
      · refine Or.inr ?_
        rw [← h2, Complex.real_le_real]
        refine hγ μ (ext (WithLp.ofLp v)) (fun h0 ↦ hv.2 ?_) ?_
          (hext0 _) hne
        · refine WithLp.ofLp_injective 2 (hinj _ _ (h0.trans ?_))
          funext x
          by_cases hx : q x = 0 <;> simp [ext, hx]
        · rw [hmul, h1, hsmul]
  have key := StrongCoupling.le_re_dotProduct_of_isGapped hHN hχN1 hgapN hspanN fun x : N ↦ φ x
  rw [hnorm φ hφ] at key
  have h3 : star (WithLp.ofLp χN) ⬝ᵥ (fun x : N ↦ φ x) = star (WithLp.ofLp χ) ⬝ᵥ φ :=
    (hsum (fun x ↦ star (χ x) * φ x) fun x hx ↦ by simp [hφ x hx]).symm
  have h4 : star (fun x : N ↦ φ x) ⬝ᵥ (HN *ᵥ fun x : N ↦ φ x) = star φ ⬝ᵥ (H *ᵥ φ) := by
    have h5 := hmul fun x : N ↦ φ x
    rw [hextr φ hφ] at h5
    rw [h5]
    refine ((hsum (fun x ↦ star (φ x) * ext (HN *ᵥ fun x : N ↦ φ x) x) fun x hx ↦ by
      simp [hφ x hx]).trans ?_).symm
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hext1]; rfl
  rwa [h3, h4] at key

/-- **The gap of a dressed vacuum among the neutral states**, as an inequality of quadratic forms:
`H ≥ E₀ + δ m (1 - |χ⟩⟨χ|)` on the functions supported on the neutral configurations, if `H`
preserves the charge and the neutral configurations other than the vacuum have at least `m` excited
sites. -/
theorem IsDressedVacuum.le_re_dotProduct_of_neutral {H : Matrix (Config X) (Config X) ℂ} {δ : ℝ}
    {q : Config X → Q} {E₀ : ℂ} {ψ : Config X → ℂ} (h : IsDressedVacuum o H δ q E₀ ψ)
    (hH : H.IsHermitian) (hq : ∀ x y, H x y ≠ 0 → q x = q y) {m : ℕ}
    (hm : ∀ x, q x = 0 → x ≠ o → m ≤ (excited o x).card) {χ : EuclideanSpace ℂ (Config X)}
    (hχ : ‖χ‖ = 1) (hspan : groundSpace H E₀.re = Submodule.span ℂ {χ}) (φ : Config X → ℂ)
    (hφ : ∀ x, q x ≠ 0 → φ x = 0) :
    E₀.re * ‖WithLp.toLp 2 φ‖ ^ 2 +
        δ * m * (‖WithLp.toLp 2 φ‖ ^ 2 - ‖star (WithLp.ofLp χ) ⬝ᵥ φ‖ ^ 2) ≤
      (star φ ⬝ᵥ (H *ᵥ φ)).re :=
  h.le_re_dotProduct_of_charge_gap hH hq (h.charge_gap 0 m hm) hχ hspan φ hφ

end ProductVacuum

/-! ### Plaquettes as shifts -/

namespace StrongCoupling

variable {V E F P : Type*} [Fintype E] [DecidableEq E] [AddCommGroup F] [DecidableEq F]
  [Fintype P]

/-- The matrix of the shift of the fluxes by `a`, with the fluxes cut off to `K`. -/
def shiftMatrix (K : Finset F) (a : E → F) :
    Matrix (Config fun _ : E ↦ K) (Config fun _ : E ↦ K) ℂ :=
  .of fun x y ↦ if (fun e ↦ (y e : F)) + a = fun e ↦ (x e : F) then 1 else 0

/-- **A shift changes every site on which it does not vanish.** -/
theorem isShift_shiftMatrix (K : Finset F) (a : E → F) (c : ℝ) :
    ProductVacuum.IsShift (Finset.univ.filter fun e ↦ a e ≠ 0) ((c : ℂ) • shiftMatrix K a) |c| := by
  classical
  have hu : Function.Injective fun (x : Config fun _ : E ↦ K) e ↦ (x e : F) :=
    fun x y h ↦ funext fun e ↦ Subtype.ext (congrFun h e)
  have ha : ∀ e, e ∉ (Finset.univ.filter fun e ↦ a e ≠ 0) → a e = 0 := fun e he ↦ by simpa using he
  have hmem : shiftMatrix K a ∈ supportedOperators _ (Finset.univ.filter fun e ↦ a e ≠ 0) := by
    rw [mem_supportedOperators_iff]
    constructor
    · rintro x y ⟨e, he, hne⟩
      refine ite_eq_right fun h ↦ hne (Subtype.ext ?_)
      have := congrFun h e
      rw [Pi.add_apply, ha e he, add_zero] at this
      exact this.symm
    · intro x y x' y' h1 h2 h3 h4
      refine if_congr ?_ rfl rfl
      rw [funext_iff, funext_iff]
      refine forall_congr' fun e ↦ ?_
      simp only [Pi.add_apply]
      by_cases he : e ∈ Finset.univ.filter fun e ↦ a e ≠ 0
      · rw [h1 e he, h2 e he]
      · simp [ha e he, h3 e he, h4 e he]
  refine ⟨Subalgebra.smul_mem _ hmem _, fun x y h e he heq ↦ ?_, fun y ↦ ?_⟩
  · by_cases hxy : (fun e ↦ (y e : F)) + a = fun e ↦ (x e : F)
    · have h1 := congrFun hxy e
      rw [Pi.add_apply, heq, add_eq_left] at h1
      exact (Finset.mem_filter.1 he).2 h1
    · exact h (by simp [shiftMatrix, hxy])
  · by_cases h : ∃ x : Config fun _ : E ↦ K, (fun e ↦ (y e : F)) + a = fun e ↦ (x e : F)
    · obtain ⟨x, hx⟩ := h
      rw [Finset.sum_eq_single x]
      · simp [shiftMatrix, hx]
      · intro x' _ hne
        have : ¬ (fun e ↦ (y e : F)) + a = fun e ↦ (x' e : F) :=
          fun h' ↦ hne (hu (h'.symm.trans hx))
        simp [shiftMatrix, this]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · push Not at h
      refine (Finset.sum_eq_zero fun x _ ↦ ?_).trans_le (abs_nonneg c)
      simp [shiftMatrix, h x]

/-- The terms of the magnetic energy: for every plaquette the shift by its flow and the inverse
shift. -/
def plaquetteShift (K : Finset F) (c : ℝ) (w : P → E → F) (i : P × Bool) :
    Matrix (Config fun _ : E ↦ K) (Config fun _ : E ↦ K) ℂ :=
  (c : ℂ) • shiftMatrix K (if i.2 then w i.1 else -w i.1)

omit [DecidableEq E] in
/-- The matrix of an abelian theory is the electric energy plus shifts. -/
theorem diagonal_add_sum_plaquetteShift {K : Finset F} {w : P → E → F} {c : ℝ} {f : F → ℝ}
    {T : Module.End ℂ ((E → F) →₀ ℂ)}
    (hT : T = diagEnd (fun l ↦ ((∑ e, f (l e) : ℝ) : ℂ)) +
      ∑ p, (c : ℂ) • (raise (w p) + lower (w p))) :
    Matrix.diagonal (fun x ↦ (ProductVacuum.energy (fun _ : E ↦ fun a : K ↦ f a) x : ℂ)) +
      ∑ i, plaquetteShift K c w i = configMatrix K T := by
  classical
  have hu : Function.Injective fun (x : Config fun _ : E ↦ K) e ↦ (x e : F) :=
    fun x y h ↦ funext fun e ↦ Subtype.ext (congrFun h e)
  ext x y
  rw [configMatrix, Matrix.of_apply, hT, Matrix.add_apply, Matrix.sum_apply,
    Fintype.sum_prod_type]
  simp only [LinearMap.add_apply, diagEnd_single, mul_one, LinearMap.sum_apply,
    LinearMap.smul_apply, raise_single, lower_single, smul_eq_mul,
    Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, Matrix.diagonal_apply,
    Finsupp.smul_apply, sub_eq_add_neg, plaquetteShift, shiftMatrix, Matrix.smul_apply,
    Matrix.of_apply, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, mul_add]
  congr 1
  by_cases h : x = y
  · subst h
    simp [ProductVacuum.energy]
  · rw [ite_eq_right h, ite_eq_right fun h' ↦ h (hu h'.symm)]

/-- The support of an oriented plaquette shift. -/
def plaquetteShiftSupport (w : P → E → F) (i : P × Bool) : Finset E :=
  Finset.univ.filter fun e ↦ (if i.2 then w i.1 else -w i.1) e ≠ 0

omit [DecidableEq E] [Fintype P] in
/-- Both signs have the same support. -/
theorem mem_plaquetteShiftSupport {w : P → E → F} {i : P × Bool} {e : E} :
    e ∈ plaquetteShiftSupport w i ↔ w i.1 e ≠ 0 := by
  obtain ⟨p, b⟩ := i
  cases b <;> simp [plaquetteShiftSupport]

variable [DecidableEq V] (Λ : Lattice V E)

/-- The geometry and the selection rules of the shifts do not require a
smallness hypothesis on the coefficient of the magnetic energy. -/
theorem isShiftFamily_plaquettes {K : Finset F} (h0 : 0 ∈ K) {w : P → E → F} {c : ℝ}
    {f : F → ℝ} {Δ : ℝ} {k d m : ℕ} (hf0 : f 0 = 0) (hf : ∀ a ∈ K, a ≠ 0 → Δ ≤ f a) (hΔ : 0 < Δ)
    (hwdiv : ∀ p, Λ.IsDivergenceFree (w p))
    (hwk : ∀ p, (Finset.univ.filter fun e ↦ w p e ≠ 0).card ≤ k) (hk : 1 ≤ k)
    (hwd : ∀ e, (Finset.univ.filter fun p ↦ w p e ≠ 0).card ≤ d)
    (hm : ∀ l : E → F, Λ.IsDivergenceFree l → l ≠ 0 →
      m ≤ (Finset.univ.filter fun e ↦ l e ≠ 0).card) (hm1 : 1 ≤ m) :
    ProductVacuum.IsShiftFamily (fun _ : E ↦ (⟨0, h0⟩ : K)) (fun _ a ↦ f a)
      (plaquetteShiftSupport w)
      (plaquetteShift K c w) (fun x ↦ Λ.divergence fun e ↦ (x e : F)) Δ |c| k (2 * d) m where
  energy_vacuum _ := hf0
  le_energy e a ha := hf a a.property fun h ↦ ha (Subtype.ext h)
  gap_pos := hΔ
  isShift i := isShift_shiftMatrix K _ c
  nonneg := abs_nonneg c
  card_support_le i := by
    refine le_trans (Finset.card_le_card ?_) (hwk i.1)
    exact fun _ he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_plaquetteShiftSupport.mp he⟩
  one_le := hk
  card_terms_le e := by
    have h1 : (Finset.univ.filter fun i : P × Bool ↦ e ∈ plaquetteShiftSupport w i) =
        (Finset.univ.filter fun p ↦ w p e ≠ 0) ×ˢ Finset.univ := by
      ext i
      simp [mem_plaquetteShiftSupport]
    rw [h1, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
    exact Nat.mul_le_mul_left 2 (hwd e)
  charge_join x y hxy := by
    have h1 : (fun e ↦ ((ProductVacuum.join (fun _ : E ↦ (⟨0, h0⟩ : K)) x y e : K) : F)) =
        (fun e ↦ (x e : F)) + fun e ↦ (y e : F) := by
      funext e
      rw [Pi.add_apply, ProductVacuum.join]
      split_ifs with hx
      · simp [hx]
      · simp [(hxy e).resolve_left hx]
    rw [h1]
    exact funext fun v ↦ Λ.divergence_add _ _ v
  charge_eq := fun ⟨p, b⟩ x y hxy ↦ by
    have h1 : (fun e ↦ (y e : F)) + (if b then w p else -w p) = fun e ↦ (x e : F) := by
      by_contra hne
      exact hxy (by simp only [plaquetteShift, shiftMatrix, Matrix.smul_apply, Matrix.of_apply,
        ite_eq_right hne, smul_zero])
    have h2 : Λ.IsDivergenceFree (if b then w p else -w p) := by
      cases b
      · intro v
        simp only [Bool.false_eq_true, ite_false]
        rw [Λ.divergence_neg, hwdiv p v, neg_zero]
      · simpa using hwdiv p
    rw [← h1]
    exact funext fun v ↦ by rw [Λ.divergence_add, h2 v, add_zero]
  le_card_excited x hx hxo := by
    refine (hm _ (fun v ↦ congrFun hx v) fun h ↦ hxo ?_).trans (Finset.card_le_card fun e he ↦ ?_)
    · exact funext fun e ↦ Subtype.ext (congrFun h e)
    · rw [ProductVacuum.mem_excited]
      exact fun h ↦ (Finset.mem_filter.1 he).2 (congrArg Subtype.val h)
  one_le_card := hm1

/-- **A truncated abelian theory is a perturbation by shifts of closed fluxes.** Let the electric
energy be `Σ_e f(l_e)` with `f(0) = 0` and `f ≥ Δ > 0` on the other fluxes of `K`, and let the
shifts `w_p` be divergence free, with at most `k` links each and at most `d` of them at any link.
Let a nonzero closed flux occupy at least `m` links. If
`2 d |c| (q^k + (1 + 2 τ) q^{k-1} m τ) ≤ Δ m τ`, `q = 1 + τ + τ²`, the theory is a perturbation by
shifts with the divergence as the charge. -/
theorem isShiftPerturbation_plaquettes {K : Finset F} (h0 : 0 ∈ K) {w : P → E → F} {c : ℝ}
    {f : F → ℝ} {Δ τ : ℝ} {k d m : ℕ} (hf0 : f 0 = 0) (hf : ∀ a ∈ K, a ≠ 0 → Δ ≤ f a) (hΔ : 0 < Δ)
    (hwdiv : ∀ p, Λ.IsDivergenceFree (w p))
    (hwk : ∀ p, (Finset.univ.filter fun e ↦ w p e ≠ 0).card ≤ k) (hk : 1 ≤ k)
    (hwd : ∀ e, (Finset.univ.filter fun p ↦ w p e ≠ 0).card ≤ d)
    (hm : ∀ l : E → F, Λ.IsDivergenceFree l → l ≠ 0 →
      m ≤ (Finset.univ.filter fun e ↦ l e ≠ 0).card) (hm1 : 1 ≤ m) (hτ : 0 < τ)
    (hweak : 2 * d * |c| * ((1 + τ * (1 + τ)) ^ k +
      (1 + 2 * τ) * (1 + τ * (1 + τ)) ^ (k - 1) * (m * τ)) ≤ Δ * (m * τ)) :
    ProductVacuum.IsShiftPerturbation (fun _ : E ↦ (⟨0, h0⟩ : K)) (fun _ a ↦ f a)
      (fun i : P × Bool ↦ Finset.univ.filter fun e ↦ (if i.2 then w i.1 else -w i.1) e ≠ 0)
      (plaquetteShift K c w) (fun x ↦ Λ.divergence fun e ↦ (x e : F)) Δ |c| τ k (2 * d) m where
  toIsShiftFamily := isShiftFamily_plaquettes Λ h0 hf0 hf hΔ hwdiv hwk hk hwd hm hm1
  pos := hτ
  weak := by
    push_cast
    exact hweak

end StrongCoupling

end LGT

end
