/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlockEnergy
import LGTLean.Reduction.InfiniteVolumeGroundState

/-!
# The ground state of a finite volume inside the infinite system

On an infinite set `E` of links let the configurations be the functions `l : E → B` of finite
support, and let

`H_F = Σ_e φ(l_e) - c Σ_{k ∈ F} (T_{w_k} + T_{-w_k})`, `(T_w ψ)(l) = ψ(l + w)`,

for a finite set `F` of terms, with `φ ≥ 0` and `φ(0) = 0`
(`LGT.FluxTail.IsFinsuppFluxSystem`). Let `Y` be a finite set of links that contains the supports of
the shifts `w_k`, `k ∈ F`. The same formula with the links of `Y` only is the Hamiltonian of a
finite system on `ℓ²(Y → B)` (`LGT.FluxTail.IsFluxSystem`). This file proves that a normalized
ground state of the finite system, extended by zero to the configurations with a flux outside `Y`,
is a normalized ground state of `H_F` on `ℓ²(E →₀ B)`
(`LGT.FluxTail.IsFinsuppFluxSystem.isVolumeGroundState`): the links outside `Y` carry no flux, and
fluxes there cost energy and lower nothing. If `φ(b) > 0` for `b ≠ 0`, every normalized ground state
of `H_F` arises in this way (`LGT.FluxTail.IsFinsuppFluxSystem.exists_eq_extendZero`), so that the
estimates for finite systems hold for all of them.

*The argument.* That the extension is an eigenvector is a computation. For the lower bound of the
energy of a state `y` of finite support the links outside `Y` are fixed: for every configuration of
their fluxes `y` is a state of the finite system, up to the electric energy outside `Y`, which is
not negative (`LGT.FluxTail.IsFluxSystem.groundEnergy_mul_le_block`). For the converse, a ground
state of `H_F` with fixed fluxes `r ≠ 0` outside `Y` would be an eigenvector of the finite system
with an eigenvalue below its least energy.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main definitions

* `LGT.FluxTail.extendZero` — the extension by zero of a function in `ℓ²`.
* `LGT.FluxTail.extendLinks` — the extension by zero of a configuration on finitely many links.
* `LGT.FluxTail.IsFinsuppFluxSystem` — the Hamiltonians on configurations of finite support.

## Main results

* `LGT.FluxTail.IsFinsuppFluxSystem.groundEnergy_mul_norm_sq_add_le` — a lower bound of the energy
  of a finite volume.
* `LGT.FluxTail.IsFinsuppFluxSystem.isVolumeGroundState` — **the ground state of a finite volume**.
* `LGT.FluxTail.IsFinsuppFluxSystem.exists_eq_extendZero` — **every ground state of a finite
  volume** is of this form.
-/

open scoped ComplexConjugate lp

noncomputable section

namespace LGT

namespace FluxTail

open Finset

/-! ### Extension by zero -/

section Extend

variable {X X' : Type*} {j : X → X'} (hj : Function.Injective j)

/-- **The extension by zero** of `ψ ∈ ℓ²(X)` along an injective map `j : X → X'`. -/
def extendZero (ψ : ℓ²(X, ℂ)) : ℓ²(X', ℂ) :=
  ⟨Function.extend j ψ 0, by
    refine memℓp_two_iff.2 ?_
    have h1 : Function.extend j (fun x ↦ ‖ψ x‖ ^ 2) 0 =
        fun x' ↦ ‖Function.extend j ψ 0 x'‖ ^ 2 := funext fun x' ↦ by
      by_cases h : ∃ x, j x = x'
      · obtain ⟨x, rfl⟩ := h
        rw [hj.extend_apply, hj.extend_apply]
      · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]
        simp
    rw [← h1]
    refine (Function.Injective.summable_iff hj (f := Function.extend j (fun x ↦ ‖ψ x‖ ^ 2) 0)
      fun x' hx' ↦ Function.extend_apply' _ _ _ hx').1 ?_
    rw [Function.extend_comp hj]
    exact summable_norm_sq ψ⟩

@[simp]
theorem extendZero_apply (ψ : ℓ²(X, ℂ)) (x : X) : extendZero hj ψ (j x) = ψ x :=
  hj.extend_apply _ _ _

theorem extendZero_of_notMem (ψ : ℓ²(X, ℂ)) {x' : X'} (h : x' ∉ Set.range j) :
    extendZero hj ψ x' = 0 :=
  Function.extend_apply' _ _ _ h

/-- Mean values of diagonal operators in the extension by zero. -/
theorem tsum_mul_norm_extendZero_sq (G : X' → ℝ) (ψ : ℓ²(X, ℂ)) :
    ∑' x', G x' * ‖extendZero hj ψ x'‖ ^ 2 = ∑' x, G (j x) * ‖ψ x‖ ^ 2 := by
  rw [← hj.tsum_eq (f := fun x' ↦ G x' * ‖extendZero hj ψ x'‖ ^ 2) fun x' hx' ↦ by
    by_contra h
    exact hx' (by simp [extendZero_of_notMem hj ψ h])]
  exact tsum_congr fun x ↦ by rw [extendZero_apply]

theorem summable_mul_norm_extendZero_sq (G : X' → ℝ) (ψ : ℓ²(X, ℂ)) :
    (Summable fun x' ↦ G x' * ‖extendZero hj ψ x'‖ ^ 2) ↔ Summable fun x ↦ G (j x) * ‖ψ x‖ ^ 2 := by
  rw [← Function.Injective.summable_iff hj (f := fun x' ↦ G x' * ‖extendZero hj ψ x'‖ ^ 2)
    fun x' hx' ↦ by simp [extendZero_of_notMem hj ψ hx']]
  exact summable_congr fun x ↦ by rw [Function.comp_apply, extendZero_apply]

theorem norm_extendZero (ψ : ℓ²(X, ℂ)) : ‖extendZero hj ψ‖ = ‖ψ‖ := by
  have h1 := tsum_mul_norm_extendZero_sq hj (fun _ ↦ 1) ψ
  simp only [one_mul, tsum_norm_sq] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

/-- The weight of a set of configurations in the extension by zero. -/
theorem norm_cut_extendZero_sq (S : Set X') (ψ : ℓ²(X, ℂ)) :
    ‖cut S (extendZero hj ψ)‖ ^ 2 = ∑' x, (j ⁻¹' S).indicator (fun x ↦ ‖ψ x‖ ^ 2) x := by
  rw [norm_cut_sq]
  have h1 := tsum_mul_norm_extendZero_sq hj (S.indicator 1) ψ
  refine Eq.trans (tsum_congr fun x' ↦ ?_) (h1.trans (tsum_congr fun x ↦ ?_))
  · by_cases h : x' ∈ S <;> simp [h]
  · by_cases h : j x ∈ S <;> simp [h]

end Extend

/-! ### Configurations on finitely many links -/

section Links

variable {E B : Type*} [AddCommGroup B] [DecidableEq E]

/-- **The extension of a configuration by zero**: the fluxes on the links of the finite set `Y`,
and no flux elsewhere. -/
def extendLinks (Y : Finset E) : (Y → B) →+ (E →₀ B) where
  toFun l := Finsupp.onFinset Y (fun e ↦ if h : e ∈ Y then l ⟨e, h⟩ else 0) fun e he ↦ by
    by_contra h
    exact he (dite_eq_right h)
  map_zero' := Finsupp.ext fun e ↦ by simp
  map_add' l l' := Finsupp.ext fun e ↦ by
    by_cases h : e ∈ Y <;> simp [h]

theorem extendLinks_apply {Y : Finset E} (l : Y → B) {e : E} (h : e ∈ Y) :
    extendLinks Y l e = l ⟨e, h⟩ :=
  dite_eq_left h

@[simp]
theorem extendLinks_coe {Y : Finset E} (l : Y → B) (e : Y) : extendLinks Y l e = l e :=
  dite_eq_left e.2

theorem extendLinks_of_notMem {Y : Finset E} (l : Y → B) {e : E} (h : e ∉ Y) :
    extendLinks Y l e = 0 :=
  dite_eq_right h

theorem injective_extendLinks (Y : Finset E) :
    Function.Injective (extendLinks Y : (Y → B) → E →₀ B) := fun l l' h ↦ funext fun e ↦ by
  rw [← extendLinks_coe l, h, extendLinks_coe]

/-- The extensions are the configurations with support in `Y`. -/
theorem extendLinks_restrict {Y : Finset E} {x : E →₀ B} (h : x.support ⊆ Y) :
    extendLinks Y (fun e : Y ↦ x e) = x := Finsupp.ext fun e ↦ by
  by_cases he : e ∈ Y
  · rw [extendLinks_apply _ he]
  · rw [extendLinks_of_notMem _ he, Finsupp.notMem_support_iff.1 fun h' ↦ he (h h')]

theorem mem_range_extendLinks {Y : Finset E} {x : E →₀ B} :
    x ∈ Set.range (extendLinks Y : (Y → B) → E →₀ B) ↔ x.support ⊆ Y := by
  refine ⟨?_, fun h ↦ ⟨_, extendLinks_restrict h⟩⟩
  rintro ⟨l, rfl⟩ e he
  by_contra h
  exact Finsupp.mem_support_iff.1 he (extendLinks_of_notMem l h)

theorem sum_extendLinks {Y : Finset E} (l : Y → B) {φ : E → B → ℝ} (hφ : ∀ e, φ e 0 = 0) :
    (extendLinks Y l).sum φ = ∑ e : Y, φ e (l e) := by
  rw [Finsupp.sum_of_support_subset _ (mem_range_extendLinks.1 ⟨l, rfl⟩) _ fun _ _ ↦ hφ _,
    ← Finset.sum_coe_sort Y]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [extendLinks_coe]

end Links

/-! ### Eigenvectors -/

section Eigenvector

variable {X K : Type*} [Fintype K] (𝓗 : HopData X K) {ψ : ℓ²(X, ℂ)} {ε : ℝ}

/-- An eigenvector of the Hamiltonian is in the domain of the diagonal term. -/
theorem memℓp_diag_mul_of_act_eq (hψ : ∀ x, 𝓗.act ψ x = ε * ψ x) :
    Memℓp (fun x ↦ (𝓗.diag x : ℂ) * ψ x) 2 := by
  refine memℓp_diag_mul 𝓗 (lp.memℓp ψ) ?_
  rw [show 𝓗.act ψ = fun l ↦ (ε : ℂ) * ψ l from funext hψ]
  exact (lp.memℓp ψ).const_mul _

/-- The energy of an eigenvector is the eigenvalue. -/
theorem energy_of_act_eq (hψ : ∀ x, 𝓗.act ψ x = ε * ψ x) :
    energy 𝓗.diag (hoppingPart 𝓗) ψ = ε * ‖ψ‖ ^ 2 := by
  have h1 : ∀ x, 𝓗.diag x * ‖ψ x‖ ^ 2 =
      ε * ‖ψ x‖ ^ 2 - (inner ℂ (ψ x) (hoppingPart 𝓗 ψ x)).re := fun x ↦ by
    have h2 := congrArg (fun z ↦ (conj (ψ x) * z).re) (hψ x)
    simp only [act_eq, mul_add, Complex.add_re, mul_left_comm (conj (ψ x)), Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.ofReal_re] at h2
    rw [RCLike.inner_apply', ← h2]
    exact (add_sub_cancel_right _ _).symm
  rw [energy, tsum_congr h1, ((summable_norm_sq ψ).mul_left ε).tsum_sub
    (Complex.hasSum_re (lp.hasSum_inner ψ (hoppingPart 𝓗 ψ))).summable, tsum_mul_left,
    tsum_norm_sq, (Complex.hasSum_re (lp.hasSum_inner ψ (hoppingPart 𝓗 ψ))).tsum_eq,
    sub_add_cancel]

end Eigenvector

/-! ### The Hamiltonian of a finite volume -/

/-- **The Hamiltonian `Σ_e φ(l_e) - c Σ_k (T_{w_k} + T_{-w_k})`** on the functions of the
configurations `l : E → B` of finite support, the diagonal term and the terms `k`, of which there
may be infinitely many. For finitely many links and terms this is
`LGT.FluxTail.IsFluxSystem`. -/
structure IsFinsuppFluxSystem {B E K : Type*} [AddCommGroup B] (𝓗 : HopData (E →₀ B) K) (φ : B → ℝ)
    (c : ℝ) (w : K → E →₀ B) : Prop where
  diag : ∀ l, 𝓗.diag l = l.sum fun _ b ↦ φ b
  perm : ∀ k l, 𝓗.perm k l = l + w k
  coeff : ∀ k l, 𝓗.coeff k l = ((-c : ℝ) : ℂ)

namespace IsFinsuppFluxSystem

variable {B E K : Type*} [AddCommGroup B] {𝓗 : HopData (E →₀ B) K} {φ : B → ℝ} {c : ℝ}
  {w : K → E →₀ B} (h : IsFinsuppFluxSystem 𝓗 φ c w) {F : Finset K} {Y : Finset E}

include h

/-- The action of a term. -/
theorem hop_apply (k : K) (ψ : ℓ²(E →₀ B, ℂ)) (x : E →₀ B) :
    hop 𝓗 k ψ x = ((-c : ℝ) : ℂ) * (ψ (x + w k) + ψ (x - w k)) := by
  have h1 : (𝓗.perm k).symm x = x - w k := by
    rw [Equiv.symm_apply_eq, h.perm, sub_add_cancel]
  rw [FluxTail.hop_apply, h.coeff, h.coeff, h.perm, h1, Complex.conj_ofReal, mul_add]

/-- The mean value of a term `-c (T_w + T_{-w})` in a state is `-2 c Re ⟨y, T_w y⟩`. -/
theorem re_inner_hop (k : K) (y : ℓ²(E →₀ B, ℂ)) :
    (inner ℂ y (hop 𝓗 k y)).re = -(2 * c * (∑' x, conj (y x) * y (x + w k)).re) := by
  have h1 : inner ℂ y (hopOp (𝓗.coeff k) (𝓗.norm_coeff_le k) (𝓗.perm k) y) =
      ((-c : ℝ) : ℂ) * ∑' x, conj (y x) * y (x + w k) := by
    rw [lp.inner_eq_tsum, ← tsum_mul_left]
    refine tsum_congr fun x ↦ ?_
    rw [RCLike.inner_apply', hopOp_apply, h.coeff, h.perm]
    ring
  rw [hop, add_apply, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm (hopOp _ _ _ y), Complex.add_re, Complex.conj_re, h1, Complex.re_ofReal_mul]
  ring

variable {𝓗₁ : HopData (Y → B) F} (h₁ : IsFluxSystem 𝓗₁ φ c fun (k : F) (e : Y) ↦ w k e)
  (hY : ∀ k ∈ F, (w k).support ⊆ Y)

include h h₁ hY

/-- The energy of `H_F` in a state of finite support on the infinite set of links is at least the
least energy of the finite system and the diagonal energy of the links outside `Y`. -/
theorem groundEnergy_mul_norm_sq_add_le (hφ : ∀ b, 0 ≤ φ b)
    {y : ℓ²(E →₀ B, ℂ)} (hy : y ∈ trialStates (Set.univ : Set (E →₀ B))) :
    𝓗₁.groundEnergy Set.univ * ‖y‖ ^ 2 +
      ∑' x, (𝓗.diag x - ∑ e ∈ Y, φ (x e)) * ‖y x‖ ^ 2 ≤ energy 𝓗.diag (∑ k ∈ F, hop 𝓗 k) y := by
  have hj : Function.Injective (DFunLike.coe : (E →₀ B) → E → B) := DFunLike.coe_injective
  set y' : (E → B) → ℂ := Function.extend DFunLike.coe y 0 with hy'
  have hy1 : ∀ x : E →₀ B, y' x = y x := fun x ↦ hj.extend_apply _ _ x
  have hy2 : ∀ l : E → B, l ∉ Set.range (DFunLike.coe : (E →₀ B) → E → B) → y' l = 0 :=
    fun l hl ↦ Function.extend_apply' _ _ _ hl
  have hfin : (Function.support y').Finite := by
    refine (hy.1.image DFunLike.coe).subset fun l hl ↦ ?_
    by_contra hl'
    by_cases hr : l ∈ Set.range (DFunLike.coe : (E →₀ B) → E → B)
    · obtain ⟨x, rfl⟩ := hr
      exact hl' ⟨x, by rwa [Function.mem_support, hy1] at hl, rfl⟩
    · exact hl (hy2 l hr)
  have h2 := h₁.groundEnergy_mul_le_block hφ (g := ((↑) : Y → E)) Subtype.val_injective
    (w' := fun k e ↦ w k e) (fun _ _ ↦ rfl) (fun k e he ↦ by
      by_contra hne
      exact he ⟨⟨e, hY k k.2 (Finsupp.mem_support_iff.2 hne)⟩, rfl⟩) hfin
  -- the sums over the configurations of finite support
  have h3 : ∀ G : (E → B) → ℝ, ∑' l, G l * ‖y' l‖ ^ 2 = ∑' x : E →₀ B, G x * ‖y x‖ ^ 2 := by
    intro G
    rw [← hj.tsum_eq (f := fun l ↦ G l * ‖y' l‖ ^ 2) fun l hl ↦ by
      by_contra hr
      exact hl (by simp [hy2 l hr])]
    exact tsum_congr fun x ↦ by rw [hy1]
  have h4 : ∀ k : F, ∑' l, conj (y' l) * y' (l + fun e ↦ w k e) =
      ∑' x : E →₀ B, conj (y x) * y (x + w k) := by
    intro k
    rw [← hj.tsum_eq (f := fun l ↦ conj (y' l) * y' (l + fun e ↦ w k e)) fun l hl ↦ by
      by_contra hr
      exact hl (by simp [hy2 l hr])]
    refine tsum_congr fun x ↦ ?_
    rw [hy1, ← hy1 (x + w k)]
    rfl
  have h5 : ∑' l, ‖y' l‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [← tsum_norm_sq]
    simpa using h3 fun _ ↦ 1
  rw [h5, h3 fun l ↦ ∑ e : Y, φ (l e)] at h2
  simp only [h4] at h2
  have hs : ∀ G : (E →₀ B) → ℝ, Summable fun x ↦ G x * ‖y x‖ ^ 2 := fun G ↦
    summable_of_hasFiniteSupport (hy.1.subset fun x hx h ↦ hx (by simp [h]))
  have h6 : ∑' x : E →₀ B, (∑ e : Y, φ (x e)) * ‖y x‖ ^ 2 +
      ∑' x, (𝓗.diag x - ∑ e ∈ Y, φ (x e)) * ‖y x‖ ^ 2 = ∑' x, 𝓗.diag x * ‖y x‖ ^ 2 := by
    rw [← (hs _).tsum_add (hs _)]
    refine tsum_congr fun x ↦ ?_
    rw [Finset.sum_coe_sort Y fun e ↦ φ (x e), ← add_mul, add_sub_cancel]
  rw [energy, _root_.sum_apply, inner_sum, Complex.re_sum]
  simp only [h.re_inner_hop]
  rw [sum_neg_distrib, ← mul_sum, ← Finset.sum_coe_sort F, ← sub_eq_add_neg, ← h6]
  linarith

omit h₁ hY in
/-- The diagonal energy is at least that of the links in `Y`. -/
theorem sum_le_diag (hφ : ∀ b, 0 ≤ φ b) (hφ0 : φ 0 = 0) (x : E →₀ B) :
    ∑ e ∈ Y, φ (x e) ≤ 𝓗.diag x := by
  classical
  rw [h.diag, Finsupp.sum_of_support_subset x (Finset.subset_union_right (s₁ := Y)) _
    fun _ _ ↦ hφ0]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ ↦ hφ _

/-- **The energy of the finite system is a lower bound** of the energy of `H_F` in every state of
finite support on the infinite set of links. -/
theorem groundEnergy_mul_norm_sq_le (hφ : ∀ b, 0 ≤ φ b) (hφ0 : φ 0 = 0)
    {y : ℓ²(E →₀ B, ℂ)} (hy : y ∈ trialStates (Set.univ : Set (E →₀ B))) :
    𝓗₁.groundEnergy Set.univ * ‖y‖ ^ 2 ≤ energy 𝓗.diag (∑ k ∈ F, hop 𝓗 k) y :=
  (le_add_of_nonneg_right (tsum_nonneg fun x ↦ mul_nonneg
    (sub_nonneg.2 (h.sum_le_diag hφ hφ0 x)) (sq_nonneg _))).trans
      (h.groundEnergy_mul_norm_sq_add_le h₁ hY hφ hy)

variable [DecidableEq E]

/-- **The extension by zero of an eigenvector of the finite system** is an eigenvector of `H_F`. -/
theorem act_extendZero (hφ0 : φ 0 = 0) {ψ : ℓ²(Y → B, ℂ)} {ε : ℝ}
    (hψ : ∀ l, 𝓗₁.act ψ l = ε * ψ l) (x : E →₀ B) :
    𝓗.diag x * extendZero (injective_extendLinks Y) ψ x +
      (∑ k ∈ F, hop 𝓗 k) (extendZero (injective_extendLinks Y) ψ) x =
        ε * extendZero (injective_extendLinks Y) ψ x := by
  set Ψ := extendZero (injective_extendLinks Y) ψ with hΨ
  have hw : ∀ k : F, extendLinks Y (fun e : Y ↦ w k e) = w k := fun k ↦
    extendLinks_restrict (hY k k.2)
  have h2 : (∑ k ∈ F, hop 𝓗 k) Ψ x =
      ∑ k : F, ((-c : ℝ) : ℂ) * (Ψ (x + w k) + Ψ (x - w k)) := by
    rw [_root_.sum_apply, lp.coeFn_sum, Finset.sum_apply, ← Finset.sum_coe_sort F]
    exact Finset.sum_congr rfl fun k _ ↦ h.hop_apply k Ψ x
  rw [h2]
  by_cases hx : x ∈ Set.range (extendLinks Y : (Y → B) → E →₀ B)
  · obtain ⟨l, rfl⟩ := hx
    have h3 := hψ l
    rw [act_eq, hoppingPart_apply] at h3
    rw [hΨ, extendZero_apply, h.diag, sum_extendLinks l fun _ ↦ hφ0, ← h₁.diag, ← h3]
    refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
    have h4 : (𝓗₁.perm k).symm l = l - fun e : Y ↦ w k e := by
      rw [Equiv.symm_apply_eq, h₁.perm, sub_add_cancel]
    rw [h₁.coeff, h₁.coeff, h₁.perm, h4, Complex.conj_ofReal, ← mul_add]
    conv_lhs => rw [← hw k, ← map_add (extendLinks (B := B) Y), ← map_sub (extendLinks (B := B) Y), extendZero_apply, extendZero_apply]
  · have h3 : ∀ x', x' ∉ Set.range (extendLinks Y : (Y → B) → E →₀ B) → Ψ x' = 0 :=
      fun x' ↦ extendZero_of_notMem _ ψ
    have h4 : ∀ k : F, Ψ (x + w k) = 0 ∧ Ψ (x - w k) = 0 := fun k ↦ by
      refine ⟨h3 _ fun ⟨l, hl⟩ ↦ hx ⟨l - fun e : Y ↦ w k e, ?_⟩,
        h3 _ fun ⟨l, hl⟩ ↦ hx ⟨l + fun e : Y ↦ w k e, ?_⟩⟩
      · rw [map_sub, hl, hw, add_sub_cancel_right]
      · rw [map_add, hl, hw, sub_add_cancel]
    rw [h3 x hx, mul_zero, mul_zero, zero_add]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [(h4 k).1, (h4 k).2, add_zero, mul_zero]

/-- **The ground state of a finite volume in the infinite system.** Let the finite set `Y` of links
contain the supports of the shifts `w_k`, `k ∈ F`, and let `ψ` be a normalized ground state of the
finite system on the links of `Y` with the terms of `F`. The extension of `ψ` by zero to the
configurations of finite support on all links is a normalized ground state of `H_F`. -/
theorem isVolumeGroundState {𝔄 : ManyBody.LocalNet ℂ E (ℓ²(E →₀ B, ℂ) →L[ℂ] ℓ²(E →₀ B, ℂ))}
    {S : K → Finset E} {Φ : 𝔄.Interaction S} (hΦ : ∀ k, Φ.term k = hop 𝓗 k) (hφ : ∀ b, 0 ≤ φ b)
    (hφ0 : φ 0 = 0) {ψ : ℓ²(Y → B, ℂ)} (hψ1 : ‖ψ‖ = 1)
    (hψ : ∀ l, 𝓗₁.act ψ l = 𝓗₁.groundEnergy Set.univ * ψ l) :
    IsVolumeGroundState Φ 𝓗.diag F (extendZero (injective_extendLinks Y) ψ) where
  norm_eq_one := (norm_extendZero _ ψ).trans hψ1
  exists_energy := by
    have h2 : Φ.hamiltonianOn F = ∑ k ∈ F, hop 𝓗 k := Finset.sum_congr rfl fun k _ ↦ hΦ k
    rw [h2]
    exact ⟨_, h.act_extendZero h₁ hY hφ0 hψ, fun y hy ↦ h.groundEnergy_mul_norm_sq_le h₁ hY hφ hφ0
      hy⟩

/-- The energy of the extension by zero. -/
theorem energy_extendZero (hφ0 : φ 0 = 0) (y : ℓ²(Y → B, ℂ)) :
    energy 𝓗.diag (∑ k ∈ F, hop 𝓗 k) (extendZero (injective_extendLinks Y) y) =
      energy 𝓗₁.diag (hoppingPart 𝓗₁) y := by
  rw [h₁.energy_eq, energy, _root_.sum_apply, inner_sum, Complex.re_sum]
  simp only [h.re_inner_hop]
  rw [sum_neg_distrib, ← mul_sum, ← Finset.sum_coe_sort F, ← sub_eq_add_neg,
    tsum_mul_norm_extendZero_sq]
  refine congrArg₂ _ (tsum_congr fun l ↦ by rw [h.diag, sum_extendLinks l fun _ ↦ hφ0])
    (congrArg _ (Finset.sum_congr rfl fun k _ ↦ congrArg _ ?_))
  have hj := injective_extendLinks (B := B) Y
  rw [← hj.tsum_eq (f := fun x ↦ conj (extendZero hj y x) * extendZero hj y (x + w k))
    fun x hx ↦ by
      by_contra hr
      exact hx (by simp [extendZero_of_notMem hj y hr])]
  refine tsum_congr fun l ↦ ?_
  rw [extendZero_apply, ← extendLinks_restrict (hY k k.2), ← map_add, extendZero_apply]
  simp only [extendLinks_coe]

/-- **Every ground state of a finite volume comes from the finite system**, if `φ(b) > 0` for
`b ≠ 0`: a normalized ground state of `H_F` on the configurations of finite support vanishes on the
configurations with a flux outside `Y`, and on the others it is a normalized ground state of the
finite system on the links of `Y`. -/
theorem exists_eq_extendZero {𝔄 : ManyBody.LocalNet ℂ E (ℓ²(E →₀ B, ℂ) →L[ℂ] ℓ²(E →₀ B, ℂ))}
    {S : K → Finset E} {Φ : 𝔄.Interaction S} (hΦ : ∀ k, Φ.term k = hop 𝓗 k)
    (hφ : ∀ b, b ≠ 0 → 0 < φ b) (hφ0 : φ 0 = 0) {ψ : ℓ²(E →₀ B, ℂ)}
    (hψ : IsVolumeGroundState Φ 𝓗.diag F ψ) :
    ∃ ψ₀ : ℓ²(Y → B, ℂ), ψ = extendZero (injective_extendLinks Y) ψ₀ ∧ ‖ψ₀‖ = 1 ∧
      ∀ l, 𝓗₁.act ψ₀ l = 𝓗₁.groundEnergy Set.univ * ψ₀ l := by
  have hj := injective_extendLinks (B := B) Y
  have hφ' : ∀ b, 0 ≤ φ b := fun b ↦ by
    by_cases hb : b = 0
    · rw [hb, hφ0]
    · exact (hφ b hb).le
  obtain ⟨ε, hε, hlow⟩ := hψ.exists_energy
  have hΦF : Φ.hamiltonianOn F = ∑ k ∈ F, hop 𝓗 k := Finset.sum_congr rfl fun k _ ↦ hΦ k
  rw [hΦF] at hε hlow
  -- the eigenvalue is at most the least energy of the finite system
  have h1 : ε ≤ 𝓗₁.groundEnergy Set.univ := le_groundEnergy Set.univ_nonempty fun y hy ↦ by
    rw [← h.energy_extendZero h₁ hY hφ0, ← norm_extendZero hj]
    refine hlow _ ⟨(hy.1.image (extendLinks Y)).subset fun x hx ↦ ?_, Set.subset_univ _⟩
    by_cases hr : x ∈ Set.range (extendLinks Y : (Y → B) → E →₀ B)
    · obtain ⟨l, rfl⟩ := hr
      exact ⟨l, by rwa [Function.mem_support, extendZero_apply] at hx, rfl⟩
    · exact absurd (extendZero_of_notMem hj y hr) hx
  -- the state for fixed fluxes `r` outside `Y`
  have hr' : ∀ r : E →₀ B, Function.Injective fun l : Y → B ↦ r + extendLinks Y l :=
    fun r l l' h ↦ hj (add_left_cancel h)
  let s : (E →₀ B) → ℓ²(Y → B, ℂ) := fun r ↦ ⟨fun l ↦ ψ (r + extendLinks Y l),
    memℓp_two_iff.2 ((summable_norm_sq ψ).comp_injective (hr' r))⟩
  have hs : ∀ r l, s r l = ψ (r + extendLinks Y l) := fun _ _ ↦ rfl
  -- it is an eigenvector of the finite system
  have h2 : ∀ r : E →₀ B, (∀ e ∈ Y, r e = 0) → ∀ l,
      𝓗₁.act (s r) l = ((ε - r.sum fun _ b ↦ φ b : ℝ) : ℂ) * s r l := by
    intro r hr l
    have h3 := hε (r + extendLinks Y l)
    have h4 : 𝓗.diag (r + extendLinks Y l) = (r.sum fun _ b ↦ φ b) + ∑ e, φ (l e) := by
      rw [h.diag, Finsupp.sum_add_index_of_disjoint, sum_extendLinks l fun _ ↦ hφ0]
      rw [Finset.disjoint_left]
      exact fun e he he' ↦ Finsupp.mem_support_iff.1 he
        (hr e (mem_range_extendLinks.1 ⟨l, rfl⟩ he'))
    rw [h4, _root_.sum_apply, lp.coeFn_sum, Finset.sum_apply, ← Finset.sum_coe_sort F] at h3
    rw [act_eq, hoppingPart_apply, h₁.diag]
    have h5 : ∑ k, (𝓗₁.coeff k l * s r (𝓗₁.perm k l) +
        conj (𝓗₁.coeff k ((𝓗₁.perm k).symm l)) * s r ((𝓗₁.perm k).symm l)) =
        ∑ k : F, hop 𝓗 k ψ (r + extendLinks Y l) := Finset.sum_congr rfl fun k _ ↦ by
      have h6 : (𝓗₁.perm k).symm l = l - fun e : Y ↦ w k e := by
        rw [Equiv.symm_apply_eq, h₁.perm, sub_add_cancel]
      rw [h₁.coeff, h₁.coeff, h₁.perm, h6, Complex.conj_ofReal, ← mul_add, h.hop_apply]
      change _ * (ψ (r + extendLinks Y (l + _)) + ψ (r + extendLinks Y (l - _))) = _
      rw [map_add (extendLinks (B := B) Y), map_sub (extendLinks (B := B) Y), extendLinks_restrict (hY k k.2), add_assoc, add_sub_assoc]
    rw [h5, hs]
    push_cast at h3 ⊢
    linear_combination h3
  -- so its energy is the eigenvalue, which is not below the least energy
  have h3 : ∀ r : E →₀ B, (∀ e ∈ Y, r e = 0) → s r ≠ 0 →
      𝓗₁.groundEnergy Set.univ ≤ ε - r.sum fun _ b ↦ φ b := by
    intro r hr hne
    have h4 := 𝓗₁.groundEnergy_mul_norm_sq_le (h₁.zero_le_diag hφ')
      (memℓp_diag_mul_of_act_eq 𝓗₁ (h2 r hr))
    rw [energy_of_act_eq 𝓗₁ (h2 r hr)] at h4
    exact le_of_mul_le_mul_right h4 (by positivity)
  -- the state vanishes if there is a flux outside `Y`
  have h5 : ∀ x ∉ Set.range (extendLinks Y : (Y → B) → E →₀ B), ψ x = 0 := by
    intro x hx
    set r := x - extendLinks Y fun e : Y ↦ x e with hr
    have hrY : ∀ e ∈ Y, r e = 0 := fun e he ↦ by
      rw [hr, Finsupp.sub_apply, extendLinks_apply _ he, sub_self]
    have hr0 : r ≠ 0 := fun h0 ↦ hx ⟨_, (sub_eq_zero.1 h0).symm⟩
    have hpos : 0 < r.sum fun _ b ↦ φ b := Finset.sum_pos
      (fun e he ↦ hφ _ (Finsupp.mem_support_iff.1 he)) (Finsupp.support_nonempty_iff.2 hr0)
    have h6 : s r = 0 := by
      by_contra hne
      linarith [h3 r hrY hne]
    have h7 := hs r fun e : Y ↦ x e
    rw [h6, hr, sub_add_cancel] at h7
    exact h7.symm
  have h6 : ψ = extendZero hj (s 0) := lp.ext <| funext fun x ↦ by
    by_cases hr : x ∈ Set.range (extendLinks Y : (Y → B) → E →₀ B)
    · obtain ⟨l, rfl⟩ := hr
      rw [extendZero_apply, hs, zero_add]
    · rw [h5 x hr, extendZero_of_notMem hj _ hr]
  have h7 : ‖s 0‖ = 1 := by rw [← norm_extendZero hj, ← h6, hψ.norm_eq_one]
  have h8 := h3 0 (fun _ _ ↦ rfl) fun h0 ↦ by
    rw [h0, norm_zero] at h7
    exact zero_ne_one h7
  rw [Finsupp.sum_zero_index, sub_zero] at h8
  refine ⟨s 0, h6, h7, fun l ↦ ?_⟩
  rw [h2 0 (fun _ _ ↦ rfl) l, Finsupp.sum_zero_index, sub_zero, le_antisymm h1 h8]

end IsFinsuppFluxSystem

end FluxTail

end LGT
