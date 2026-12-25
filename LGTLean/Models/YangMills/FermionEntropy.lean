/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Reordering
import LGTLean.Models.YangMills.FermionSign

/-!
# The entropy of a region in a gauge theory with fermions

Let `Ψ` be a vector of a lattice gauge theory with fermions, on the configurations of the links and
of the occupations of the vertices, with the Jordan–Wigner strings of an order `r` of the vertices.
The operators `ψ_v`, `ψ†_v` at the vertices `v` of a region `A` have strings that leave `A`, unless
the vertices of `A` come first. The entropy of `A` is therefore defined after a change of the order
(`LGT.YangMills.MatterSites.fermionEntropy`): it is the entropy of the tensor factor of `A` in the
vector `R Ψ`, where `R` is the sign of the change to an order in which `A` comes first.

* `R` carries the operators `ψ_v`, `ψ†_v` with the strings of `r` to those with the strings of the
  new order (`LGT.GaugeSystem.reorderSign_mul_string`). For `v` in `A` these are operators on the
  sites of `A` (`LGT.YangMills.MatterSites.isBoundedLocal_string`), and `R` commutes with the
  operators of the links. So it is the entropy of the state on an algebra that contains the fermion
  operators at the vertices of `A` and the operators of the links that begin in `A`.
* **It does not depend on the new order**, as long as the vertices of `A` come first
  (`LGT.YangMills.MatterSites.fermionEntropy_eq`).

`R` multiplies the coefficient of a configuration by `-1` for every pair of odd vertices, one in `A`
and one not, that are exchanged. It is the usual sign of the reordering of fermions.
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy
open scoped InnerProductSpace lp TensorProduct ENNReal

noncomputable section

namespace LGT

/-- **The order in which the vertices of `A` come first**, and the vertices of `A` and of its
complement are ordered among themselves as by `r`. -/
def firstRank {V : Type*} [Fintype V] [DecidableEq V] (r : V ↪ ℕ) (A : Finset V) : V ↪ ℕ where
  toFun v := if v ∈ A then r v else Finset.univ.sup r + 1 + r v
  inj' v w h := by
    have h1 : ∀ v, r v ≤ Finset.univ.sup r := fun v ↦ Finset.le_sup (Finset.mem_univ v)
    have h2 := h1 v
    have h3 := h1 w
    dsimp only at h
    refine r.injective ?_
    split_ifs at h <;> omega

theorem firstRank_lt {V : Type*} [Fintype V] [DecidableEq V] (r : V ↪ ℕ) (A : Finset V) :
    ∀ v ∈ A, ∀ w ∉ A, firstRank r A v < firstRank r A w := fun v hv w hw ↦ by
  have h1 : r v ≤ Finset.univ.sup r := Finset.le_sup (Finset.mem_univ v)
  change (if v ∈ A then r v else _) < if w ∈ A then r w else _
  rw [ite_eq_left hv, ite_eq_right hw]
  omega

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

/-! ### The sign of a configuration -/

section Value

variable {κ m V E : Type*} [Fintype V] [DecidableEq V] {t : V → m → ℂ}

/-- **The sign of a configuration in the change of the order** from `r` to `r'`, with the parities
`t` of the states of the vertices. -/
def orderValue (t : V → m → ℂ) (r r' : V → ℕ) (k : E ⊕ V → κ × m) : ℂ :=
  pairSignValue (invertedPairs r r') fun v ↦ t v (k (.inr v)).2

variable (ht : ∀ v μ, t v μ * t v μ = 1)

include ht

theorem orderValue_mul_self (r r' : V → ℕ) (k : E ⊕ V → κ × m) :
    orderValue t r r' k * orderValue t r r' k = 1 :=
  pairSignValue_mul_self _ fun _ ↦ ht _ _

/-- Changing the order twice. -/
theorem orderValue_mul_orderValue {r r' r'' : V → ℕ} (hr : Function.Injective r)
    (hr' : Function.Injective r') (hr'' : Function.Injective r'') (k : E ⊕ V → κ × m) :
    orderValue t r r' k * orderValue t r' r'' k = orderValue t r r'' k := by
  rw [orderValue, orderValue, pairSignValue_mul fun _ ↦ ht _ _, orderValue]
  congr 1
  ext p
  induction p with
  | _ v w =>
    rw [Finset.mem_symmDiff, mem_invertedPairs, mem_invertedPairs, mem_invertedPairs]
    by_cases hvw : v = w
    · subst hvw; simp
    · have h1 := hr.ne hvw
      have h2 := hr'.ne hvw
      have h3 := hr''.ne hvw
      omega

/-- The sign of a change between two orders in which `A` comes first is a product of signs of the
two sides. -/
theorem exists_orderValue_eq_mul [DecidableEq E] {r r' : V → ℕ} {A : Finset V}
    (hA : ∀ v ∈ A, ∀ w ∉ A, r v < r w)
    (hA' : ∀ v ∈ A, ∀ w ∉ A, r' v < r' w) {S : Finset (E ⊕ V)} (hS : ∀ v, .inr v ∈ S ↔ v ∈ A) :
    ∃ (u : ({e // e ∈ S} → κ × m) → ℂ) (w : ({e // e ∉ S} → κ × m) → ℂ),
      (∀ x, u x * u x = 1) ∧ (∀ y, w y * w y = 1) ∧ ∀ x y,
        orderValue t r r' (fun e ↦ if h : e ∈ S then x ⟨e, h⟩ else y ⟨e, h⟩) = u x * w y := by
  classical
  let σ : ({e // e ∈ S} → κ × m) → V → ℂ := fun x v ↦
    if h : .inr v ∈ S then t v (x ⟨.inr v, h⟩).2 else 1
  let σ' : ({e // e ∉ S} → κ × m) → V → ℂ := fun y v ↦
    if h : .inr v ∉ S then t v (y ⟨.inr v, h⟩).2 else 1
  let P : Sym2 V → Prop := fun p ↦ ∀ v ∈ p, v ∈ A
  refine ⟨fun x ↦ pairSignValue ((invertedPairs r r').filter P) (σ x),
    fun y ↦ pairSignValue ((invertedPairs r r').filter fun p ↦ ¬P p) (σ' y),
    fun x ↦ pairSignValue_mul_self _ fun v ↦ ?_, fun y ↦ pairSignValue_mul_self _ fun v ↦ ?_,
    fun x y ↦ ?_⟩
  · simp only [σ]; split_ifs <;> first | exact ht _ _ | exact one_mul 1
  · simp only [σ']; split_ifs <;> first | exact ht _ _ | exact one_mul 1
  · rw [orderValue, pairSignValue, ← Finset.prod_filter_mul_prod_filter_not _ P]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun p hp ↦ ?_)
      (Finset.prod_congr rfl fun p hp ↦ ?_)
    · refine controlledValue_congr fun v hv ↦ ?_
      have h : .inr v ∈ S := (hS v).2 ((Finset.mem_filter.1 hp).2 v hv)
      simp only [σ, dite_eq_left h]
    · obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      refine controlledValue_congr fun v hv ↦ ?_
      have hvA : v ∉ A := fun hvA ↦ by
        obtain ⟨w, hw, hwA⟩ : ∃ w ∈ p, w ∉ A := by
          by_contra hcon
          exact hp2 fun e he ↦ by_contra fun h4 ↦ hcon ⟨e, he, h4⟩
        have h9 : v ≠ w := by rintro rfl; exact hwA hvA
        rw [(Sym2.mem_and_mem_iff h9).1 ⟨hv, hw⟩, mem_invertedPairs] at hp1
        have h1 := hA v hvA w hwA
        have h2 := hA' v hvA w hwA
        omega
      have h : .inr v ∉ S := fun h ↦ hvA ((hS v).1 h)
      simp only [σ', dite_eq_left h]
      rw [dite_eq_right h]

/-- The sites of a region: its vertices and the links that begin there. -/
def regionSites [Fintype E] [DecidableEq E] (Λ : Lattice V E) (A : Finset V) : Finset (E ⊕ V) :=
  Finset.univ.filter fun e ↦ Sum.elim Λ.src id e ∈ A

variable [Fintype E] [DecidableEq E]

omit ht in
@[simp]
theorem inl_mem_regionSites {Λ : Lattice V E} {A : Finset V} {e : E} :
    .inl e ∈ regionSites Λ A ↔ Λ.src e ∈ A := by
  simp [regionSites]

omit ht in
@[simp]
theorem inr_mem_regionSites {Λ : Lattice V E} {A : Finset V} {v : V} :
    .inr v ∈ regionSites Λ A ↔ v ∈ A := by
  simp [regionSites]

/-- **The entropy of the region `A` in a state with fermions**, given by the coefficients `Ψ` in the
order `r` of the vertices, with the parities `t` of the states of a vertex: the entropy of the sites
of `A` after the change to an order in which the vertices of `A` come first. -/
def fermionEntropy (Λ : Lattice V E) (t : V → m → ℂ) (r : V ↪ ℕ) (Ψ : (E ⊕ V → κ × m) → ℂ)
    (A : Finset V) : ℝ≥0∞ :=
  configEntropy (fun k ↦ orderValue t r (firstRank r A) k * Ψ k) (regionSites Λ A)

/-- **The entropy does not depend on the order**: it is the entropy of the sites of `A` after the
change to any order `r'` in which the vertices of `A` come first. -/
theorem fermionEntropy_eq {Λ : Lattice V E} {r r' : V ↪ ℕ} {A : Finset V}
    (hA : ∀ v ∈ A, ∀ w ∉ A, r' v < r' w) {Ψ : ConfigL2 (E ⊕ V) (κ × m)} (hΨ : ‖Ψ‖ = 1) :
    fermionEntropy Λ t r Ψ A =
      configEntropy (fun k ↦ orderValue t r r' k * Ψ k) (regionSites Λ A) := by
  have hnorm : ∀ {w : ℂ}, w * w = 1 → ‖w‖ = 1 := fun {w} hw ↦ by
    have h3 := congrArg norm hw
    rw [norm_mul, norm_one] at h3
    nlinarith [norm_nonneg w]
  have hsec : ∀ r' : V ↪ ℕ, ∀ (s : Finset ({e // e ∈ regionSites Λ A} → κ × m))
      (s' : Finset ({e // e ∉ regionSites Λ A} → κ × m)), ∑ x ∈ s, ∑ y ∈ s',
        ‖splitMatrix (fun k ↦ orderValue t r r' k * Ψ k) (regionSites Λ A) x y‖ ^ 2 ≤ 1 :=
    fun r' s s' ↦ by
      refine le_of_eq_of_le ?_ (sum_norm_sq_splitMatrix_le hΨ (regionSites Λ A) s s')
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      change ‖orderValue t r r' _ * _‖ ^ 2 = _
      rw [norm_mul, hnorm (orderValue_mul_self ht _ _ _), one_mul]
      rfl
  have key : ∀ r₁ r₂ : V ↪ ℕ, (∀ v ∈ A, ∀ w ∉ A, r₁ v < r₁ w) → (∀ v ∈ A, ∀ w ∉ A, r₂ v < r₂ w) →
      configEntropy (fun k ↦ orderValue t r r₂ k * Ψ k) (regionSites Λ A) ≤
        configEntropy (fun k ↦ orderValue t r r₁ k * Ψ k) (regionSites Λ A) := by
    intro r₁ r₂ h1 h2
    obtain ⟨u, w, hu, hw, huw⟩ := exists_orderValue_eq_mul (κ := κ) (E := E) ht h1 h2
      (S := regionSites Λ A) fun v ↦ inr_mem_regionSites
    refine configEntropy_le_of_sign (hsec r₁) (fun x ↦ (hnorm (hu x)).le)
      (fun y ↦ (hnorm (hw y)).le) fun x y ↦ ?_
    rw [← huw]
    change orderValue t r r₂ _ * Ψ _ = _ * (orderValue t r r₁ _ * Ψ _)
    rw [← orderValue_mul_orderValue ht r.injective r₁.injective r₂.injective]
    ring
  exact (key _ _ hA (firstRank_lt r A)).antisymm (key _ _ (firstRank_lt r A) hA)

end Value

/-! ### The change of the order on the square-summable functions -/

section Operator

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] {b : Module.Basis κ ℂ (Space D)}
  {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)}
  {τ : V → Module.End ℂ Mm} {t : V → m → ℂ}

local notation "𝐒" => siteSystem b bm Λ matter

variable (b bm Λ matter τ) in
/-- **The change of the order** from `r` to `r'` on the square-summable functions. -/
def reorderL2 (r r' : V → ℕ) : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m) :=
  extendL2 (configBasisL2 (E ⊕ V) (κ × m)) ((𝐒).reorderSign τ r r')

variable (ht : ∀ v μ, τ v (bm μ) = t v μ • bm μ) (hτ : ∀ v, τ v * τ v = 1)
  (hτa : ∀ v, IsAdjoint bm (τ v) (τ v))

include ht

omit [DecidableEq E] in
omit [DecidableEq V] [Fintype V] in
include hτ in
theorem string_value_mul_self (v : V) (μ : m) : t v μ * t v μ = 1 := by
  have h1 : τ v (τ v (bm μ)) = bm μ := by
    rw [← mul_apply_eq_comp, hτ]
    rfl
  rw [ht, map_smul, ht, smul_smul] at h1
  have h2 := congrArg (fun x ↦ bm.repr x μ) h1
  simpa using h2

theorem reorderSign_basis (r r' : V → ℕ) (k : E ⊕ V → κ × m) :
    (𝐒).reorderSign τ r r' (configBasisL2 (E ⊕ V) (κ × m) k) =
      orderValue t r r' k • configBasisL2 (E ⊕ V) (κ × m) k := by
  refine pairSign_apply_of_eigen _ _ fun v ↦ ?_
  have h1 : ∀ a : κ × m, (τ v).lTensor (Space D) (b.tensorProduct bm a) =
      t v a.2 • b.tensorProduct bm a := fun a ↦ by
    rw [Module.Basis.tensorProduct_apply, LinearMap.lTensor_tmul, ht, TensorProduct.tmul_smul]
  have h2 : (𝐒).matterEmb v (τ v) =
      siteAction (b.tensorProduct bm) (.inr v) ((τ v).lTensor (Space D)) := rfl
  rw [h2, siteAction_basis, h1, map_smul, placeSite_basis, Function.update_eq_self]

include hτ hτa

omit ht hτ in
theorem isAdjoint_reorderSign (r r' : V → ℕ) :
    IsAdjoint (configBasisL2 (E ⊕ V) (κ × m)) ((𝐒).reorderSign τ r r')
      ((𝐒).reorderSign τ r r') :=
  isAdjoint_pairSign _ (fun v ↦ isAdjoint_matterAlg v (hτa v)) _

omit ht in
theorem isL2Bounded_reorderSign (r r' : V → ℕ) :
    IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m)) ((𝐒).reorderSign τ r r') 1 :=
  (HasDefect.of_involution (isAdjoint_reorderSign hτa r r')
    ((𝐒).reorderSign_mul_self hτ r r')).isL2Bounded

theorem reorderL2_apply (r r' : V → ℕ) (ψ : ConfigL2 (E ⊕ V) (κ × m)) (k : E ⊕ V → κ × m) :
    reorderL2 b bm Λ matter τ r r' ψ k = orderValue t r r' k * ψ k :=
  extendL2_apply_of_eigen (isL2Bounded_reorderSign hτ hτa r r') (reorderSign_basis ht r r') ψ k

theorem reorderL2_reorderL2 (r r' : V → ℕ) (ψ : ConfigL2 (E ⊕ V) (κ × m)) :
    reorderL2 b bm Λ matter τ r r' (reorderL2 b bm Λ matter τ r r' ψ) = ψ :=
  lp.ext (funext fun k ↦ by
    rw [reorderL2_apply ht hτ hτa, reorderL2_apply ht hτ hτa, ← mul_assoc,
      orderValue_mul_self (string_value_mul_self ht hτ), one_mul])

theorem reorderL2_isometry (r r' : V → ℕ) (ψ φ : ConfigL2 (E ⊕ V) (κ × m)) :
    ⟪reorderL2 b bm Λ matter τ r r' ψ, reorderL2 b bm Λ matter τ r r' φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  have h1 := adjoint_extendL2 zero_le_one
    (isL2Bounded_reorderSign (b := b) (Λ := Λ) (matter := matter) hτ hτa r r')
    (isAdjoint_reorderSign hτa r r')
  rw [← ContinuousLinearMap.adjoint_inner_right, reorderL2, h1]
  exact congrArg _ (reorderL2_reorderL2 ht hτ hτa r r' φ)

/-- The change of the order commutes with every function of the configuration. -/
theorem cut_reorderL2 (r r' : V → ℕ) (S : Set (E ⊕ V → κ × m)) (ψ : ConfigL2 (E ⊕ V) (κ × m)) :
    cut S (reorderL2 b bm Λ matter τ r r' ψ) = reorderL2 b bm Λ matter τ r r' (cut S ψ) :=
  lp.ext (funext fun k ↦ by
    rw [reorderL2_apply ht hτ hτa]
    by_cases hk : k ∈ S
    · rw [cut_apply_of_mem hk, cut_apply_of_mem hk, reorderL2_apply ht hτ hτa]
    · rw [cut_apply_of_notMem hk, cut_apply_of_notMem hk, mul_zero])

omit ht in
/-- The conjugation of a bounded term with the change of the order. -/
theorem hermitianTerm_reorderL2 {F F' X X' : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)} {r r' : V → ℕ}
    (h : (𝐒).reorderSign τ r r' * F * (𝐒).reorderSign τ r r' = X)
    (h' : (𝐒).reorderSign τ r r' * F' * (𝐒).reorderSign τ r r' = X') {C : ℝ} (hC : 0 ≤ C) (y : ℂ)
    (hF : IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m)) (y • F + star y • F') C) :
    hermitianTerm y X X' * reorderL2 b bm Λ matter τ r r' =
      reorderL2 b bm Λ matter τ r r' * hermitianTerm y F F' := by
  have h1 := isL2Bounded_reorderSign (b := b) (Λ := Λ) (matter := matter) hτ hτa r r'
  have h2 := (𝐒).reorderSign_mul_self hτ r r'
  have h3 : y • X + star y • X' =
      (𝐒).reorderSign τ r r' * ((y • F + star y • F') * (𝐒).reorderSign τ r r') := by
    rw [← h, ← h', add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
      mul_assoc, mul_assoc]
  have h4 : hermitianTerm y X X' = reorderL2 b bm Λ matter τ r r' *
      (hermitianTerm y F F' * reorderL2 b bm Λ matter τ r r') := by
    rw [hermitianTerm, h3, extendL2_mul zero_le_one h1 (hF.mul hC h1), extendL2_mul hC hF h1]
    rfl
  have h5 : reorderL2 b bm Λ matter τ r r' * reorderL2 b bm Λ matter τ r r' = 1 := by
    rw [reorderL2, ← extendL2_mul zero_le_one h1 h1, h2, extendL2_eq_of_toL2 (T := 1) .one
      fun _ ↦ rfl]
  rw [h4, mul_assoc, mul_assoc, h5, mul_one]

omit ht in
/-- **The fermion operators of a region are operators on its sites**, if the vertices of the region
come first in the order: `ψ_v`, `ψ†_v` with their strings, for `v` in `A`, act on the vertices in
`A` only. -/
theorem isBoundedLocal_string [Fintype E] {r : V → ℕ} {A : Finset V}
    (hA : ∀ v ∈ A, ∀ w ∉ A, r v < r w) {v : V} (hv : v ∈ A) {a a' : Module.End ℂ Mm}
    (ha : HasDefect bm a a') :
    IsBoundedLocal (regionSites Λ A)
      ((𝐒).jwStringOn τ (rankBelow r v) * (𝐒).matterEmb v a) := by
  have h1 : ∀ w ∈ A, ∀ {a a' : Module.End ℂ Mm}, HasDefect bm a a' →
      IsBoundedLocal (regionSites Λ A) ((𝐒).matterEmb w a) := fun w hw a a' ha ↦ by
    have h2 : IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m)) ((𝐒).matterEmb w a) 1 :=
      (ha.map (b' := configBasisL2 (E ⊕ V) (κ × m)) (matterAlg E b bm w)
        (isAdjoint_matterAlg w)).isL2Bounded
    have h3 : (𝐒).matterEmb w a =
        siteAction (b.tensorProduct bm) (.inr w) (a.lTensor (Space D)) := rfl
    refine IsBoundedLocal.mono (Λ := {.inr w}) ⟨1, zero_le_one, h2, ?_⟩
      (Finset.singleton_subset_iff.2 (inr_mem_regionSites.2 hw))
    rw [h3] at h2 ⊢
    exact extendL2_siteAction_mem _ h2
  refine IsBoundedLocal.mul ?_ (h1 v hv ha)
  have h4 : ∀ s ⊆ A, IsBoundedLocal (regionSites Λ A) ((𝐒).jwStringOn τ s) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; rw [jwStringOn_empty]; exact .one
    | insert w s hw ih =>
      intro hs
      rw [Finset.insert_eq, (𝐒).jwStringOn_union τ (Finset.disjoint_singleton_left.2 hw),
        jwStringOn_singleton]
      exact (h1 w (hs (Finset.mem_insert_self _ _)) (.of_involution (hτa w) (hτ w))).mul
        (ih fun x hx ↦ hs (Finset.mem_insert_of_mem hx))
  refine h4 _ fun w hw ↦ ?_
  by_contra hwA
  exact (hA v hv w hwA).not_gt (Finset.mem_filter.1 hw).2

end Operator

end MatterSites

end YangMills

end LGT

end
