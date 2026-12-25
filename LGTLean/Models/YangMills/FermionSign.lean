/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.FermionSites
import LGTLean.Net.ControlledEntropy
import LGTLean.Reduction.BoxEntropy

/-!
# The sign that absorbs the Jordan–Wigner strings, on square-summable functions

Let the basis `b` of the states of a link consist of eigenvectors of the parity `P`, the translation
by the parity element `z`, with the eigenvalues `s_k = ± 1`. Then the sign `W` of
`LGTLean/Gauge/SignDressing.lean` multiplies the coefficient of a configuration by
`(-1)^{q(p)}`, `q(p) = Σ p_e p_{e'}` over the pairs of links that interlace
(`LGT.YangMills.MatterSites.signL2_apply`). So `W` is a unitary involution that commutes with every
function of the configuration.

## Main results

* `LGT.YangMills.MatterSites.hermitianTerm_eq_signL2`: on the vectors that are fixed by the gauge
  transformation `𝒢`, `F` and `F'` with `X = W F W 𝒢`, `X' = W F' W 𝒢` satisfy
  `z F + z̄ F' = W (z X + z̄ X') W`.
* `LGT.YangMills.MatterSites.configEntropy_signL2_le`: **`W` increases the entropy of a region `A`
  by at most `log 2` for every link between `A` and its complement**, if the vertices of `A` come
  first in the order.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy
open scoped InnerProductSpace lp TensorProduct ENNReal

noncomputable section

namespace ManyBody

open LGT in
/-- **The bounded operator of a diagonal one** multiplies the coefficients. -/
theorem extendL2_apply_of_eigen {X M : Type*} [AddCommGroup M] [Module ℂ M]
    {b : Module.Basis X ℂ M} {A : Module.End ℂ M} {C : ℝ} (hA : IsL2Bounded b A C) {w : X → ℂ}
    (h : ∀ x, A (b x) = w x • b x) (ψ : ℓ²(X, ℂ)) (x : X) : extendL2 b A ψ x = w x * ψ x := by
  have hc : Continuous fun ψ : ℓ²(X, ℂ) ↦ ψ x := (lp.evalCLM ℂ (fun _ : X ↦ ℂ) 2 x).continuous
  refine (denseRange_toL2 b).induction_on (p := fun ψ ↦ extendL2 b A ψ x = w x * ψ x) ψ
    (isClosed_eq (hc.comp (extendL2 b A).continuous) (continuous_const.mul hc)) fun u ↦ ?_
  rw [extendL2_toL2 hA, toL2_apply, toL2_apply]
  have h1 : Finsupp.lapply x ∘ₗ b.repr.toLinearMap ∘ₗ A =
      w x • (Finsupp.lapply x ∘ₗ b.repr.toLinearMap : M →ₗ[ℂ] ℂ) := by
    classical
    refine b.ext fun j ↦ ?_
    change b.repr (A (b j)) x = w x * b.repr (b j) x
    rw [h, map_smul, Finsupp.smul_apply, smul_eq_mul, b.repr_self, Finsupp.single_apply]
    split_ifs with hj
    · rw [hj]
    · rw [mul_zero, mul_zero]
  exact LinearMap.congr_fun h1 u

end ManyBody

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

/-! ### The sign on the square-summable functions -/

section Sign

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*} [LinearOrder V]
  [DecidableEq E] [Fintype V] [Fintype E] {b : Module.Basis κ ℂ (Space D)}
  {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)}
  {z : G} {s : κ → ℂ}

local notation "𝐒" => siteSystem b bm Λ matter

variable (Λ s) in
/-- **The sign of a configuration** of the links with the parities `s`: `(-1)^{q(p)}`. -/
def configSign (k : E ⊕ V → κ × m) : ℂ :=
  pairSignValue Λ.interlacedPairs fun e ↦ s (k (.inl e)).1

variable (b bm Λ matter z) in
/-- **The sign that absorbs the strings**, on the square-summable functions. -/
def signL2 : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m) :=
  extendL2 (configBasisL2 (E ⊕ V) (κ × m)) ((𝐒).interlacingSign z)

variable (hz2 : z * z = 1) (hs : ∀ k, leftHom D z (b k) = s k • b k)

include hz2 hs

omit [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] in
theorem parity_mul_self (k : κ) : s k * s k = 1 := by
  have h1 : leftHom D z (leftHom D z (b k)) = b k := by
    rw [← mul_apply_eq_comp, ← map_mul, hz2, map_one]
    rfl
  rw [hs, map_smul, hs, smul_smul] at h1
  have h2 := congrArg (fun x ↦ b.repr x k) h1
  simpa using h2

theorem configSign_mul_self (k : E ⊕ V → κ × m) :
    configSign Λ s k * configSign Λ s k = 1 :=
  pairSignValue_mul_self _ fun _ ↦ parity_mul_self hz2 hs _

omit hz2 [Fintype V] [Fintype E] in
theorem centralParity_basis (e : E) (k : E ⊕ V → κ × m) :
    (𝐒).centralParity z e (configBasisL2 (E ⊕ V) (κ × m) k) =
      s (k (.inl e)).1 • configBasisL2 (E ⊕ V) (κ × m) k := by
  have h1 : ∀ a : κ × m, (leftHom D z).rTensor Mm (b.tensorProduct bm a) =
      s a.1 • b.tensorProduct bm a := fun a ↦ by
    rw [Module.Basis.tensorProduct_apply, LinearMap.rTensor_tmul, hs, TensorProduct.smul_tmul']
  have h2 : (𝐒).centralParity z e =
      siteAction (b.tensorProduct bm) (.inl e) ((leftHom D z).rTensor Mm) := rfl
  rw [h2, siteAction_basis, h1, map_smul, placeSite_basis, Function.update_eq_self]

omit hz2 in
theorem interlacingSign_basis (k : E ⊕ V → κ × m) :
    (𝐒).interlacingSign z (configBasisL2 (E ⊕ V) (κ × m) k) =
      configSign Λ s k • configBasisL2 (E ⊕ V) (κ × m) k :=
  pairSign_apply_of_eigen _ _ fun e ↦ centralParity_basis hs e k

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))

include hl

omit hs in
theorem isL2Bounded_interlacingSign :
    IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m)) ((𝐒).interlacingSign z) 1 := by
  refine (HasDefect.of_involution (isAdjoint_interlacingSign hz2 hl) ?_).isL2Bounded
  refine pairSign_mul_self ℂ _ (fun e ↦ ?_) _
  change linkAlg V b bm e (leftHom D z) * linkAlg V b bm e (leftHom D z) = 1
  rw [← map_mul, ← map_mul, hz2, map_one, map_one]

/-- **The sign multiplies the coefficients** by `± 1`. -/
theorem signL2_apply (ψ : ConfigL2 (E ⊕ V) (κ × m)) (k : E ⊕ V → κ × m) :
    signL2 b bm Λ matter z ψ k = configSign Λ s k * ψ k :=
  extendL2_apply_of_eigen (isL2Bounded_interlacingSign hz2 hl) (interlacingSign_basis hs) ψ k

theorem signL2_signL2 (ψ : ConfigL2 (E ⊕ V) (κ × m)) :
    signL2 b bm Λ matter z (signL2 b bm Λ matter z ψ) = ψ :=
  lp.ext (funext fun k ↦ by
    rw [signL2_apply hz2 hs hl, signL2_apply hz2 hs hl, ← mul_assoc,
      configSign_mul_self hz2 hs, one_mul])

theorem signL2_isometry (ψ φ : ConfigL2 (E ⊕ V) (κ × m)) :
    ⟪signL2 b bm Λ matter z ψ, signL2 b bm Λ matter z φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  have h1 := adjoint_extendL2 zero_le_one
    (isL2Bounded_interlacingSign (bm := bm) (Λ := Λ) (matter := matter) hz2 hl)
    (isAdjoint_interlacingSign hz2 hl)
  rw [← ContinuousLinearMap.adjoint_inner_right, signL2, h1]
  exact congrArg _ (signL2_signL2 hz2 hs hl φ)

/-- The sign commutes with every function of the configuration. -/
theorem cut_signL2 (S : Set (E ⊕ V → κ × m)) (ψ : ConfigL2 (E ⊕ V) (κ × m)) :
    cut S (signL2 b bm Λ matter z ψ) = signL2 b bm Λ matter z (cut S ψ) :=
  lp.ext (funext fun k ↦ by
    rw [signL2_apply hz2 hs hl]
    by_cases hk : k ∈ S
    · rw [cut_apply_of_mem hk, cut_apply_of_mem hk, signL2_apply hz2 hs hl]
    · rw [cut_apply_of_notMem hk, cut_apply_of_notMem hk, mul_zero])

theorem finite_support_signL2 {ψ : ConfigL2 (E ⊕ V) (κ × m)}
    (hψ : (Function.support ψ).Finite) :
    (Function.support (signL2 b bm Λ matter z ψ)).Finite :=
  hψ.subset fun k hk h ↦ hk (by rw [signL2_apply hz2 hs hl, h, mul_zero])

omit hs in
/-- **The transformation of a term.** Let `X = W F W 𝒢` and `X' = W F' W 𝒢` with an involution `𝒢`
that commutes with `W`. On the vectors that `𝒢` fixes, `z F + z̄ F'` is `W (z X + z̄ X') W`. -/
theorem hermitianTerm_eq_signL2 {f : κ × m → ℕ} {S : Finset (E ⊕ V)}
    {F F' 𝒢 : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)} {C : ℝ} {N : ℕ}
    (hX : IsSiteTerm f S ((𝐒).interlacingSign z * F * (𝐒).interlacingSign z * 𝒢)
      ((𝐒).interlacingSign z * F' * (𝐒).interlacingSign z * 𝒢) C N)
    (hG : IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m)) 𝒢 1) (hG2 : 𝒢 * 𝒢 = 1)
    (hW : Commute ((𝐒).interlacingSign z) 𝒢) (y : ℂ) {ψ : ConfigL2 (E ⊕ V) (κ × m)}
    (hψ : extendL2 (configBasisL2 (E ⊕ V) (κ × m)) 𝒢 ψ = ψ) :
    hermitianTerm y F F' ψ = signL2 b bm Λ matter z (hermitianTerm y
      ((𝐒).interlacingSign z * F * (𝐒).interlacingSign z * 𝒢)
      ((𝐒).interlacingSign z * F' * (𝐒).interlacingSign z * 𝒢) (signL2 b bm Λ matter z ψ)) := by
  have hWb := isL2Bounded_interlacingSign (bm := bm) (Λ := Λ) (matter := matter) hz2 hl
  have hW2 : (𝐒).interlacingSign z * (𝐒).interlacingSign z = 1 := by
    refine pairSign_mul_self ℂ _ (fun e ↦ ?_) _
    change linkAlg V b bm e (leftHom D z) * linkAlg V b bm e (leftHom D z) = 1
    rw [← map_mul, ← map_mul, hz2, map_one, map_one]
  set W := (𝐒).interlacingSign z with hWdef
  have h1 : ∀ F, W * ((W * F * W * 𝒢) * (W * 𝒢)) = F := fun F ↦ by
    calc W * ((W * F * W * 𝒢) * (W * 𝒢)) = W * W * F * (W * (𝒢 * W) * 𝒢) := by
          simp only [mul_assoc]
      _ = F := by
          rw [← hW.eq, hW2, one_mul, ← mul_assoc W W, hW2, one_mul, hG2, mul_one]
  have hB := hX.isL2Bounded_smul_add y
  have hC : 0 ≤ 2 * C * ‖y‖ := mul_nonneg (mul_nonneg zero_le_two hX.nonneg) (norm_nonneg y)
  set B := y • (W * F * W * 𝒢) + star y • (W * F' * W * 𝒢) with hBdef
  have h2 : y • F + star y • F' = W * (B * (W * 𝒢)) := by
    rw [hBdef, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, h1,
      h1]
  have h3 := hWb.mul zero_le_one hG
  rw [hermitianTerm, h2, extendL2_mul zero_le_one hWb (hB.mul hC h3), extendL2_mul hC hB h3,
    extendL2_mul zero_le_one hWb hG]
  simp only [mul_apply_eq_comp]
  rw [hψ]
  rfl

/-! ### The entropy -/

omit [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] hz2 hs hl in
/-- The finite sections of the coefficients of a unit vector have norm at most one. -/
theorem sum_norm_sq_splitMatrix_le {𝔼 X : Type*} [DecidableEq 𝔼] {Ω : ConfigL2 𝔼 X}
    (hΩ : ‖Ω‖ = 1) (S : Finset 𝔼)
    (t : Finset ({e // e ∈ S} → X)) (t' : Finset ({e // e ∉ S} → X)) :
    ∑ x ∈ t, ∑ y ∈ t', ‖splitMatrix Ω S x y‖ ^ 2 ≤ 1 := by
  classical
  let g : ({e // e ∈ S} → X) × ({e // e ∉ S} → X) → 𝔼 → X :=
    fun q e ↦ if h : e ∈ S then q.1 ⟨e, h⟩ else q.2 ⟨e, h⟩
  have hg : Function.Injective g := fun q q' h ↦ by
    refine Prod.ext (funext fun e ↦ ?_) (funext fun e ↦ ?_)
    · simpa only [g, dite_eq_left e.property] using congrFun h e
    · simpa only [g, dite_eq_right e.property] using congrFun h e
  have h1 : Summable fun k ↦ ‖Ω k‖ ^ 2 := memℓp_two_iff.1 (lp.memℓp Ω)
  have h2 : ∑' k, ‖Ω k‖ ^ 2 = 1 := by
    rw [tsum_norm_sq, hΩ, one_pow]
  rw [← Finset.sum_product', ← h2]
  calc ∑ q ∈ t ×ˢ t', ‖splitMatrix Ω S q.1 q.2‖ ^ 2 =
        ∑ k ∈ (t ×ˢ t').map ⟨g, hg⟩, ‖Ω k‖ ^ 2 := by rw [Finset.sum_map]; rfl
    _ ≤ _ := h1.sum_le_tsum _ fun _ _ ↦ sq_nonneg _

omit [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] hz2 hs hl in
/-- Multiplication with contractions that depend on one side only does not increase the entropy. -/
theorem _root_.LGT.BoxEntropy.configEntropy_le_of_sign {𝔼 X : Type*} [DecidableEq 𝔼]
    {Ω Ω' : (𝔼 → X) → ℂ} {S : Finset 𝔼}
    (hΩ : ∀ (s : Finset ({e // e ∈ S} → X)) (s' : Finset ({e // e ∉ S} → X)),
      ∑ x ∈ s, ∑ y ∈ s', ‖splitMatrix Ω S x y‖ ^ 2 ≤ 1)
    {u : ({e // e ∈ S} → X) → ℂ} {w : ({e // e ∉ S} → X) → ℂ} (hu : ∀ x, ‖u x‖ ≤ 1)
    (hw : ∀ y, ‖w y‖ ≤ 1) (h : ∀ x y, splitMatrix Ω' S x y = u x * w y * splitMatrix Ω S x y) :
    configEntropy Ω' S ≤ configEntropy Ω S := by
  have h1 := SiteEntropy.entanglementEntropy_controlled_le hΩ (fun _ ↦ ()) (fun _ ↦ ())
    (u := fun x _ ↦ u x) (v := fun y _ ↦ w y) (fun x _ ↦ hu x) fun y _ ↦ hw y
  have h2 : splitMatrix Ω' S = fun x y ↦ u x * (w y * splitMatrix Ω S x y) :=
    funext fun x ↦ funext fun y ↦ by rw [h, mul_assoc]
  rw [Fintype.card_unit, Nat.cast_one, Real.log_one, add_zero, ENNReal.ofReal_zero, add_zero] at h1
  rwa [configEntropy, h2]

omit [AddCommGroup Mm] [Module ℂ Mm] hz2 hs hl in
/-- **The sign factorizes across a cut** in which the vertices of `A` come first: it is a function
of the configuration on one side and of the parities of the links between `A` and its complement
that belong to the other side, times a function with the roles of the sides exchanged. -/
theorem exists_configSign_eq_mul (hsq : ∀ k, s k * s k = 1) {A : Finset V}
    (hA : ∀ x ∈ A, ∀ y ∉ A, x < y) {S : Finset (E ⊕ V)} (hS : ∀ e, .inl e ∈ S ↔ Λ.src e ∈ A) :
    ∃ (J K : Finset E) (β : ({e // e ∉ S} → κ × m) → K → Bool)
      (α : ({e // e ∈ S} → κ × m) → J → Bool) (u : ({e // e ∈ S} → κ × m) → (K → Bool) → ℂ)
      (v : ({e // e ∉ S} → κ × m) → (J → Bool) → ℂ),
      J.card + K.card = (Λ.crossing A).card ∧ (∀ x q, u x q * u x q = 1) ∧
        (∀ y q, v y q * v y q = 1) ∧ ∀ x y,
          configSign Λ s (fun e ↦ if h : e ∈ S then x ⟨e, h⟩ else y ⟨e, h⟩) =
            u x (β y) * v y (α x) := by
  classical
  have hsign : ∀ k, s k = 1 ∨ s k = -1 := fun k ↦ mul_self_eq_one_iff.1 (hsq k)
  -- the links from `A` to the complement, and from the complement to `A`
  let J := (Λ.crossing A).filter fun e ↦ Λ.src e ∈ A
  let K := (Λ.crossing A).filter fun e ↦ Λ.src e ∉ A
  let bit : Bool → ℂ := fun q ↦ if q then 1 else -1
  have hbit : ∀ q, bit q * bit q = 1 := fun q ↦ by cases q <;> simp [bit]
  have hbit' : ∀ k, bit (decide (s k = 1)) = s k := fun k ↦ by
    rcases hsign k with h | h
    · simp [bit, h]
    · have h1 : decide (s k = 1) = false := decide_eq_false (by rw [h]; norm_num)
      rw [h1, h]
      rfl
  -- the parities as seen from the two sides
  let σ : ({e // e ∈ S} → κ × m) → (K → Bool) → E → ℂ := fun x q e ↦
    if h : .inl e ∈ S then s (x ⟨.inl e, h⟩).1 else if h' : e ∈ K then bit (q ⟨e, h'⟩) else 1
  let σ' : ({e // e ∉ S} → κ × m) → (J → Bool) → E → ℂ := fun y q e ↦
    if h : .inl e ∉ S then s (y ⟨.inl e, h⟩).1 else if h' : e ∈ J then bit (q ⟨e, h'⟩) else 1
  have hσ : ∀ x q e, σ x q e * σ x q e = 1 := fun x q e ↦ by
    simp only [σ]
    split_ifs <;> first | exact hsq _ | exact hbit _ | exact one_mul 1
  have hσ' : ∀ y q e, σ' y q e * σ' y q e = 1 := fun y q e ↦ by
    simp only [σ']
    split_ifs <;> first | exact hsq _ | exact hbit _ | exact one_mul 1
  let β : ({e // e ∉ S} → κ × m) → K → Bool := fun y e ↦
    decide (s (y ⟨.inl e, fun h ↦ (Finset.mem_filter.1 e.property).2 ((hS _).1 h)⟩).1 = 1)
  let α : ({e // e ∈ S} → κ × m) → J → Bool := fun x e ↦
    decide (s (x ⟨.inl e, (hS _).2 (Finset.mem_filter.1 e.property).2⟩).1 = 1)
  let P : Sym2 E → Prop := fun p ↦ ∀ e ∈ p, Λ.src e ∈ A ∨ e ∈ K
  let u : ({e // e ∈ S} → κ × m) → (K → Bool) → ℂ := fun x q ↦
    pairSignValue (Λ.interlacedPairs.filter P) (σ x q)
  let v : ({e // e ∉ S} → κ × m) → (J → Bool) → ℂ := fun y q ↦
    pairSignValue (Λ.interlacedPairs.filter fun p ↦ ¬P p) (σ' y q)
  refine ⟨J, K, β, α, u, v, Finset.card_filter_add_card_filter_not _,
    fun x q ↦ pairSignValue_mul_self _ (hσ x q), fun y q ↦ pairSignValue_mul_self _ (hσ' y q),
    fun x y ↦ ?_⟩
  set k : E ⊕ V → κ × m := fun e ↦ if h : e ∈ S then x ⟨e, h⟩ else y ⟨e, h⟩ with hk
  have hσk : ∀ e, Λ.src e ∈ A ∨ e ∈ K → s (k (.inl e)).1 = σ x (β y) e := fun e he ↦ by
    by_cases h : .inl e ∈ S
    · simp only [hk, σ, dite_eq_left h]
    · have h' : e ∈ K := he.resolve_left fun h1 ↦ h ((hS e).2 h1)
      simp only [hk, σ, dite_eq_right h, dite_eq_left h', β, hbit']
  have hσk' : ∀ e, Λ.src e ∉ A ∨ e ∈ J → s (k (.inl e)).1 = σ' y (α x) e := fun e he ↦ by
    by_cases h : .inl e ∉ S
    · simp only [hk, σ', dite_eq_right h, dite_eq_left h]
    · have h' : e ∈ J := he.resolve_left fun h1 ↦ h fun h2 ↦ h1 ((hS e).1 h2)
      simp only [hk, σ', dite_eq_left (not_not.1 h), dite_eq_right h, dite_eq_left h', α, hbit']
  rw [configSign, pairSignValue, ← Finset.prod_filter_mul_prod_filter_not _ P]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun p hp ↦ ?_)
    (Finset.prod_congr rfl fun p hp ↦ ?_)
  · exact controlledValue_congr fun e he ↦ hσk e ((Finset.mem_filter.1 hp).2 e he)
  · obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
    refine controlledValue_congr fun e he ↦ hσk' e ?_
    by_contra hne
    push Not at hne
    -- `e` lies inside `A`, and some link of the pair outside
    obtain ⟨e₂, he₂, h3⟩ : ∃ e₂ ∈ p, ¬(Λ.src e₂ ∈ A ∨ e₂ ∈ K) := by
      by_contra hcon
      exact hp2 fun e he ↦ by_contra fun h4 ↦ hcon ⟨e, he, h4⟩
    rw [not_or] at h3
    have h5 : Λ.dst e ∈ A := by
      by_contra h6
      exact hne.2 (Finset.mem_filter.2 ⟨Lattice.mem_crossing.2 (by tauto), hne.1⟩)
    have h7 : Λ.dst e₂ ∉ A := fun h6 ↦
      h3.2 (Finset.mem_filter.2 ⟨Lattice.mem_crossing.2 (by tauto), h3.1⟩)
    have h8 : p = s(e, e₂) := by
      have h9 : e ≠ e₂ := by rintro rfl; exact h3.1 hne.1
      exact (Sym2.mem_and_mem_iff h9).1 ⟨he, he₂⟩
    rw [h8, Lattice.mem_interlacedPairs] at hp1
    exact Lattice.notMem_interlaced hA hne.1 h5 h3.1 h7 hp1

/-- **The entropy after the sign.** Let the vertices in `A` come before all others in the order, and
let the set `S` of sites contain the links that begin in `A` and no other link. Then the sign `W`
increases the entropy of a unit vector on `S` by at most `log 2` for every link between `A` and its
complement. -/
theorem configEntropy_signL2_le {A : Finset V} (hA : ∀ x ∈ A, ∀ y ∉ A, x < y)
    {S : Finset (E ⊕ V)} (hS : ∀ e, .inl e ∈ S ↔ Λ.src e ∈ A)
    {Ω : ConfigL2 (E ⊕ V) (κ × m)} (hΩ : ‖Ω‖ = 1) :
    configEntropy (signL2 b bm Λ matter z Ω) S ≤
      configEntropy Ω S + ENNReal.ofReal ((Λ.crossing A).card * Real.log 2) := by
  classical
  have hnorm : ∀ {w : ℂ}, w * w = 1 → ‖w‖ ≤ 1 := fun {w} hw ↦ by
    have h3 := congrArg norm hw
    rw [norm_mul, norm_one] at h3
    nlinarith [norm_nonneg w]
  obtain ⟨J, K, β, α, u, v, hcard, hu, hv, h1⟩ :=
    exists_configSign_eq_mul (m := m) (parity_mul_self hz2 hs) hA hS
  have key : splitMatrix (signL2 b bm Λ matter z Ω) S =
      fun x y ↦ u x (β y) * (v y (α x) * splitMatrix Ω S x y) := by
    funext x y
    change signL2 b bm Λ matter z Ω _ = _
    rw [signL2_apply hz2 hs hl, h1, mul_assoc]
    rfl
  rw [configEntropy, key]
  refine (SiteEntropy.entanglementEntropy_controlled_le (sum_norm_sq_splitMatrix_le hΩ S) β α
    (fun x q ↦ hnorm (hu x q)) fun y q ↦ hnorm (hv y q)).trans (le_of_eq ?_)
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_coe,
    ← hcard]
  push_cast
  rw [Real.log_pow, Real.log_pow, add_mul, add_comm (K.card * Real.log 2 : ℝ)]
  rfl

end Sign

end MatterSites

end YangMills

end LGT

end
