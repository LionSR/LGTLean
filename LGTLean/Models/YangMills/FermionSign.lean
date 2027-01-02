/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.InterlacingCutSign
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

export InterlacingSign (configSign exists_configSign_eq_mul)
export BoxEntropy (sum_norm_sq_splitMatrix_le)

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
