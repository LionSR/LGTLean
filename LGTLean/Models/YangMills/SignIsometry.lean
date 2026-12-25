/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.SignCover
import LGTLean.Reduction.FluxTailDynamics

/-!
# The isometry into the theory with the auxiliary `ℤ₂` gauge field

A state `Ψ` of the links and the fermions of a gauge theory of `G` is mapped to the state

`(J Ψ)(k, ε) = c Ψ(k)` if `ε` obeys the `ℤ₂` Gauss law with the fermions of `k`, and `0` otherwise,

of the theory of `G × ℤ₂` (`LGT.YangMills.MatterSites.signIsometry`). The Gauss law at the vertex
`v` is `∏_{e ∋ v} (-1)^{ε_e} = σ_v (-1)^{n_v}` (`LGT.YangMills.MatterSites.IsCompatible`), with
constants `σ_v = ±1`. The configurations `k` for which it has a solution `ε` form a **parity
sector** (`LGT.YangMills.MatterSites.paritySector`): the product of the parities of the fermions
over a connected component of the lattice is that of the `σ_v`
(`LGT.YangMills.MatterSites.prod_eq_of_mem_paritySector`). The number of solutions is the same for
all `k` in the sector, the number `N` of the closed sets of links modulo two, and `c = N^{-1/2}`.

**Main results.**

* `J` is isometric on the sector (`LGT.YangMills.MatterSites.inner_signIsometry`), with the adjoint
  `LGT.YangMills.MatterSites.signCoisometry` as its inverse.
* `J` maps onto the functions that vanish unless `ε` obeys the Gauss law and do not change if a
  closed set of links is added to `ε` (`LGT.YangMills.MatterSites.signIsometry_signCoisometry`).
* If `A'` covers `A`, with a shift whose boundary is the change of the parities, then `A' J = J A`
  (`LGT.YangMills.MatterSites.extendL2_signIsometry`).

This is the map `Ψ ↦ Σ_L e^{iπ n_L} Ψ ⊗ |L⟩` of arXiv:1805.05347, lines 414–444, in the basis in
which the auxiliary electric field is diagonal, on the square-summable functions; for the algebraic
statement see `LGTLean/Reduction/FermionElimination/Z2Equivalence.lean`.
-/

open ManyBody LGT.FluxTail
open scoped TensorProduct lp InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

variable {κ m V E : Type*} [Fintype E] [DecidableEq V]

/-! ### The boundary of a set of links -/

/-- **The boundary of a set of links** modulo two: the sign `∏_{e ∋ v} (-1)^{ε_e}` at the vertex
`v`. A link with both ends at `v` does not contribute. -/
def vertexSign (Λ : Lattice V E) (ε : E → Bool) (v : V) : ℂ :=
  ∏ e, (if Λ.src e = v then bitSign (ε e) else 1) * if Λ.dst e = v then bitSign (ε e) else 1

variable {Λ : Lattice V E}

theorem vertexSign_addBits (ε δ : E → Bool) (v : V) :
    vertexSign Λ (addBits ε δ) v = vertexSign Λ ε v * vertexSign Λ δ v := by
  rw [vertexSign, vertexSign, vertexSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  simp only [addBits, bitSign_xor]
  split_ifs <;> ring

theorem vertexSign_mul_self (ε : E → Bool) (v : V) :
    vertexSign Λ ε v * vertexSign Λ ε v = 1 := by
  rw [vertexSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun e _ ↦ ?_
  have h1 := bitSign_mul_self (ε e)
  split_ifs
  · linear_combination (bitSign (ε e) * bitSign (ε e) + 1) * h1
  · linear_combination h1
  · linear_combination h1
  · ring

theorem vertexSign_zero (v : V) : vertexSign Λ (fun _ ↦ false) v = 1 :=
  Finset.prod_eq_one fun e _ ↦ by simp [bitSign]

omit [Fintype E] [DecidableEq V] in
theorem addBits_self (ε : E → Bool) : addBits ε ε = fun _ ↦ false :=
  funext fun _ ↦ Bool.xor_self _

omit [Fintype E] [DecidableEq V] in
theorem addBits_addBits_cancel (ε δ : E → Bool) : addBits (addBits ε δ) δ = ε := by
  rw [addBits_assoc, addBits_self, addBits_zero]

variable [DecidableEq E]

theorem vertexSign_oneBit (e : E) (v : V) :
    vertexSign Λ (oneBit e) v =
      bitSign (decide (v = Λ.src e)) * bitSign (decide (v = Λ.dst e)) := by
  rw [vertexSign, Finset.prod_eq_single e (fun e' _ he ↦ by simp [oneBit, he, bitSign]) (by simp)]
  simp only [oneBit, decide_true, bitSign, ite_true, decide_eq_true_eq, eq_comm (a := v)]

/-- **The boundary of the links of a path** is the set of its two ends. -/
theorem vertexSign_pathBits {x y : V} (p : Λ.Path x y) (v : V) :
    vertexSign Λ (pathBits p) v = bitSign (xor (decide (v = x)) (decide (v = y))) := by
  induction p with
  | nil w => rw [pathBits, vertexSign_zero, Bool.xor_self]; rfl
  | @forward e w p ih =>
    rw [pathBits, vertexSign_addBits, ih, vertexSign_oneBit, bitSign_xor, bitSign_xor]
    linear_combination bitSign (decide (v = Λ.src e)) * bitSign (decide (v = w)) *
      bitSign_mul_self (decide (v = Λ.dst e))
  | @backward e w p ih =>
    rw [pathBits, vertexSign_addBits, ih, vertexSign_oneBit, bitSign_xor, bitSign_xor]
    linear_combination bitSign (decide (v = Λ.dst e)) * bitSign (decide (v = w)) *
      bitSign_mul_self (decide (v = Λ.src e))

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem addBits_comm (ε δ : E → Bool) : addBits ε δ = addBits δ ε :=
  funext fun _ ↦ Bool.xor_comm _ _

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem addBits_assoc' (ε δ δ' : E → Bool) :
    addBits (addBits ε δ) δ' = addBits ε (addBits δ δ') := by
  rw [addBits_assoc, addBits_comm δ']

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem addBits_cancel_left (ε δ : E → Bool) : addBits ε (addBits ε δ) = δ := by
  rw [← addBits_assoc', addBits_self, addBits_comm, addBits_zero]

omit [Fintype E] [DecidableEq V] in
theorem pathBits_append {x y w : V} (p : Λ.Path x y) (p' : Λ.Path y w) :
    pathBits (p.append p') = addBits (pathBits p) (pathBits p') := by
  induction p with
  | nil v => rw [pathBits, addBits_comm, addBits_zero]; rfl
  | forward e p ih => exact (congrArg _ (ih p')).trans (addBits_assoc' _ _ _).symm
  | backward e p ih => exact (congrArg _ (ih p')).trans (addBits_assoc' _ _ _).symm

omit [Fintype E] [DecidableEq V] in
theorem pathBits_reverse {x y : V} (p : Λ.Path x y) : pathBits p.reverse = pathBits p := by
  have h1 : ∀ e : E, addBits (oneBit e) (fun _ ↦ false) = oneBit e := fun e ↦ addBits_zero _
  induction p with
  | nil v => rfl
  | forward e p ih =>
    rw [Lattice.Path.reverse, pathBits_append, ih, addBits_comm]
    exact congrArg (addBits · _) (h1 e)
  | backward e p ih =>
    rw [Lattice.Path.reverse, pathBits_append, ih, addBits_comm]
    exact congrArg (addBits · _) (h1 e)

/-! ### The Gauss law of the auxiliary field -/

variable (Λ) in
/-- **The `ℤ₂` Gauss law**: at every vertex the sign of the links is `σ_v` times the parity `q_v` of
the fermions. -/
def IsCompatible (σ : V → ℂ) (q : V → m → ℂ) (ε : E → Bool) (k : E ⊕ V → κ × m) : Prop :=
  ∀ v, vertexSign Λ ε v = σ v * q v (k (.inr v)).2

variable {σ : V → ℂ} {q : V → m → ℂ}

omit [DecidableEq E] in
theorem IsCompatible.add_closed {ε ζ : E → Bool} {k : E ⊕ V → κ × m} (h : IsCompatible Λ σ q ε k)
    (hζ : ∀ v, vertexSign Λ ζ v = 1) : IsCompatible Λ σ q (addBits ε ζ) k := fun v ↦ by
  rw [vertexSign_addBits, hζ, mul_one, h v]

omit [DecidableEq E] in
theorem IsCompatible.closed {ε ε' : E → Bool} {k : E ⊕ V → κ × m} (h : IsCompatible Λ σ q ε k)
    (h' : IsCompatible Λ σ q ε' k) (v : V) : vertexSign Λ (addBits ε ε') v = 1 := by
  rw [vertexSign_addBits, h v, ← h' v, vertexSign_mul_self]

open Classical in
variable (Λ) in
/-- The number of the closed sets of links modulo two. -/
def closedCard : ℕ := (Finset.univ.filter fun ζ : E → Bool ↦ ∀ v, vertexSign Λ ζ v = 1).card

variable (Λ) in
theorem closedCard_pos : 0 < closedCard Λ := by
  classical
  rw [closedCard]
  exact Finset.card_pos.2 ⟨fun _ ↦ false, Finset.mem_filter.2 ⟨Finset.mem_univ _, vertexSign_zero⟩⟩

open Classical in
/-- **The number of solutions of the Gauss law** is the number of closed sets of links. -/
theorem card_isCompatible {ε₀ : E → Bool} {k : E ⊕ V → κ × m} (h : IsCompatible Λ σ q ε₀ k) :
    (Finset.univ.filter fun ε ↦ IsCompatible Λ σ q ε k).card = closedCard Λ := by
  refine Finset.card_bij' (fun ε _ ↦ addBits ε ε₀) (fun ζ _ ↦ addBits ζ ε₀) (fun ε hε ↦ ?_)
    (fun ζ hζ ↦ ?_) (fun ε _ ↦ addBits_addBits_cancel _ _) fun ζ _ ↦ addBits_addBits_cancel _ _
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ((Finset.mem_filter.1 hε).2).closed h⟩
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [addBits_comm]
    exact h.add_closed (Finset.mem_filter.1 hζ).2

variable (κ) in
/-- **The parity sector** of the signs `σ`: the functions that vanish on the configurations for
which the `ℤ₂` Gauss law has no solution. -/
def paritySector (Λ : Lattice V E) (σ : V → ℂ) (q : V → m → ℂ) :
    Submodule ℂ (ConfigL2 (E ⊕ V) (κ × m)) where
  carrier := {ψ | ∀ k, (∀ ε, ¬IsCompatible Λ σ q ε k) → ψ k = 0}
  zero_mem' _ _ := rfl
  add_mem' h h' k hk := by rw [lp.coeFn_add, Pi.add_apply, h k hk, h' k hk, add_zero]
  smul_mem' c ψ h k hk := by rw [lp.coeFn_smul, Pi.smul_apply, h k hk, smul_zero]

omit [DecidableEq E] in
/-- **The product of the signs of the vertices** of a set that no link leaves is one. -/
theorem prod_vertexSign {A : Finset V} (hA : ∀ e, Λ.src e ∈ A ↔ Λ.dst e ∈ A) (ε : E → Bool) :
    ∏ v ∈ A, vertexSign Λ ε v = 1 := by
  simp only [vertexSign]
  rw [Finset.prod_comm]
  refine Finset.prod_eq_one fun e _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.prod_ite_eq]
  by_cases h : Λ.src e ∈ A
  · rw [ite_eq_left h, ite_eq_left ((hA e).1 h), bitSign_mul_self]
  · rw [ite_eq_right h, ite_eq_right (mt (hA e).2 h), one_mul]

omit [DecidableEq E] in
/-- **The parity in a sector.** On a set `A` of vertices that no link leaves, such as the set of all
vertices, the product of the parities of the fermions is the product of the signs `σ_v`, in every
configuration on which a function of the sector does not vanish. -/
theorem prod_eq_of_mem_paritySector (hσ : ∀ v, σ v * σ v = 1) {A : Finset V}
    (hA : ∀ e, Λ.src e ∈ A ↔ Λ.dst e ∈ A) {ψ : ConfigL2 (E ⊕ V) (κ × m)}
    (hψ : ψ ∈ paritySector κ Λ σ q) {k : E ⊕ V → κ × m} (hk : ψ k ≠ 0) :
    ∏ v ∈ A, q v (k (.inr v)).2 = ∏ v ∈ A, σ v := by
  obtain ⟨ε, hε⟩ : ∃ ε, IsCompatible Λ σ q ε k := by
    by_contra h0
    exact hk (hψ k (not_exists.1 h0))
  have h1 := prod_vertexSign hA ε
  rw [Finset.prod_congr rfl fun v _ ↦ hε v, Finset.prod_mul_distrib] at h1
  have h2 : (∏ v ∈ A, σ v) * ∏ v ∈ A, σ v = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun v _ ↦ hσ v
  linear_combination (∏ v ∈ A, σ v) * h1 - (∏ v ∈ A, q v (k (.inr v)).2) * h2

/-! ### The isometry -/

variable (κ) in
/-- **The map into the enlarged theory**, `(J Ψ)(k, ε) = N^{-1/2} Ψ(k)` if `ε` obeys the `ℤ₂` Gauss
law, and `0` otherwise. -/
def signIsometry (Λ : Lattice V E) (σ : V → ℂ) (q : V → m → ℂ) :
    ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) ((κ × Bool) × m) :=
  (((√(closedCard Λ))⁻¹ : ℝ) : ℂ) • ∑ ε : E → Bool,
    (embedL2 (addSign ε)).toContinuousLinearMap ∘L cut {k | IsCompatible Λ σ q ε k}

variable (κ) in
/-- The adjoint of `signIsometry`. -/
def signCoisometry (Λ : Lattice V E) (σ : V → ℂ) (q : V → m → ℂ) :
    ConfigL2 (E ⊕ V) ((κ × Bool) × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m) :=
  (((√(closedCard Λ))⁻¹ : ℝ) : ℂ) • ∑ ε : E → Bool, cut {k | IsCompatible Λ σ q ε k} ∘L
    ContinuousLinearMap.adjoint (embedL2 (addSign ε)).toContinuousLinearMap

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem addSign_injective₂ {ε ε' : E → Bool} {k k' : E ⊕ V → κ × m}
    (h : addSign ε k = addSign ε' k') : ε = ε' ∧ k = k' := by
  have h1 : ε = ε' := funext fun e ↦ by
    have h2 := congrFun h (.inl e)
    simp only [addSign_apply, siteBit, Sum.elim_inl, Prod.mk.injEq] at h2
    exact h2.1.2
  subst h1
  exact ⟨rfl, (addSign ε).injective h⟩

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
/-- A configuration of the enlarged theory is `(k, ε)`, unless the idle bit of a vertex is set. -/
theorem exists_addSign (K : E ⊕ V → (κ × Bool) × m) (hK : ∀ v, (K (.inr v)).1.2 = false) :
    K = addSign (fun e ↦ (K (.inl e)).1.2) fun s ↦ ((K s).1.1, (K s).2) :=
  funext fun s ↦ by
    rcases s with e | v
    · rfl
    · rw [addSign_apply]
      simp only [siteBit, Sum.elim_inr, ← hK v]

open Classical in
theorem signIsometry_addSign (ψ : ConfigL2 (E ⊕ V) (κ × m)) (ε : E → Bool)
    (k : E ⊕ V → κ × m) : signIsometry κ Λ σ q ψ (addSign ε k) =
      (((√(closedCard Λ))⁻¹ : ℝ) : ℂ) * if IsCompatible Λ σ q ε k then ψ k else 0 := by
  rw [signIsometry, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, sum_apply,
    lp.coeFn_sum, Finset.sum_apply]
  congr 1
  rw [Finset.sum_eq_single ε (fun ε' _ hε' ↦ ?_) (by simp)]
  · rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      embedL2_apply_map]
    split_ifs with h
    exacts [cut_apply_of_mem h ψ, cut_apply_of_notMem h ψ]
  · rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
    exact embedL2_apply_of_notMem _ _ fun k' h ↦ hε' (addSign_injective₂ h).1

theorem signIsometry_of_bit (ψ : ConfigL2 (E ⊕ V) (κ × m)) {K : E ⊕ V → (κ × Bool) × m} {v : V}
    (hK : (K (.inr v)).1.2 = true) : signIsometry κ Λ σ q ψ K = 0 := by
  have h1 : ∀ ε : E → Bool, ((embedL2 (addSign (κ := κ) (m := m) (V := V) ε)
      ).toContinuousLinearMap ∘L cut {k | IsCompatible Λ σ q ε k}) ψ K = 0 := fun ε ↦ by
    rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
    refine embedL2_apply_of_notMem _ _ fun k h ↦ ?_
    have h1 : (addSign ε k (.inr v)).1.2 = false := rfl
    rw [h, hK] at h1
    exact Bool.noConfusion h1
  rw [signIsometry, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, sum_apply,
    lp.coeFn_sum, Finset.sum_apply]
  exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ε _ ↦ h1 ε)

open Classical in
theorem signCoisometry_apply (φ : ConfigL2 (E ⊕ V) ((κ × Bool) × m)) (k : E ⊕ V → κ × m) :
    signCoisometry κ Λ σ q φ k = (((√(closedCard Λ))⁻¹ : ℝ) : ℂ) *
      ∑ ε : E → Bool, if IsCompatible Λ σ q ε k then φ (addSign ε k) else 0 := by
  rw [signCoisometry, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, sum_apply,
    lp.coeFn_sum, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  rw [ContinuousLinearMap.comp_apply]
  split_ifs with h
  · rw [cut_apply_of_mem h, inner_embedL2_ketL2]
  · exact cut_apply_of_notMem h _

/-- The restriction to a set of configurations is self-adjoint. -/
theorem inner_cut_left {X : Type*} (S : Set X) (ψ φ : ℓ²(X, ℂ)) :
    ⟪cut S ψ, φ⟫_ℂ = ⟪ψ, cut S φ⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x ∈ S
  · rw [cut_apply_of_mem hx, cut_apply_of_mem hx]
  · rw [cut_apply_of_notMem hx, cut_apply_of_notMem hx, inner_zero_left, inner_zero_right]

theorem inner_signIsometry_left (ψ : ConfigL2 (E ⊕ V) (κ × m))
    (φ : ConfigL2 (E ⊕ V) ((κ × Bool) × m)) :
    ⟪signIsometry κ Λ σ q ψ, φ⟫_ℂ = ⟪ψ, signCoisometry κ Λ σ q φ⟫_ℂ := by
  rw [signIsometry, signCoisometry, smul_apply, smul_apply, sum_apply, sum_apply, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, sum_inner, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← inner_cut_left,
    ContinuousLinearMap.adjoint_inner_right]

variable (Λ) in
theorem norm_mul_closedCard :
    (((√(closedCard Λ))⁻¹ : ℝ) : ℂ) * (closedCard Λ * (((√(closedCard Λ))⁻¹ : ℝ) : ℂ)) = 1 := by
  have h1 : (0 : ℝ) < closedCard Λ := by exact_mod_cast closedCard_pos Λ
  have h2 : (√(closedCard Λ))⁻¹ * (closedCard Λ * (√(closedCard Λ))⁻¹) = 1 := by
    have h3 := Real.mul_self_sqrt h1.le
    have h4 := (Real.sqrt_pos.2 h1).ne'
    field_simp
    rw [sq, h3]
  exact_mod_cast congrArg (fun x : ℝ ↦ (x : ℂ)) h2

/-- **`J` is inverted by its adjoint on the sector.** -/
theorem signCoisometry_signIsometry {ψ : ConfigL2 (E ⊕ V) (κ × m)}
    (hψ : ψ ∈ paritySector κ Λ σ q) :
    signCoisometry κ Λ σ q (signIsometry κ Λ σ q ψ) = ψ := by
  classical
  refine lp.ext (funext fun k ↦ ?_)
  rw [signCoisometry_apply]
  by_cases h : ∃ ε, IsCompatible Λ σ q ε k
  · obtain ⟨ε₀, h⟩ := h
    have h1 : ∀ ε : E → Bool, (if IsCompatible Λ σ q ε k then
        signIsometry κ Λ σ q ψ (addSign ε k) else 0) = if IsCompatible Λ σ q ε k then
          (((√(closedCard Λ))⁻¹ : ℝ) : ℂ) * ψ k else 0 := fun ε ↦ by
      split_ifs with h2
      · rw [signIsometry_addSign, ite_eq_left h2]
      · rfl
    rw [Finset.sum_congr rfl fun ε _ ↦ h1 ε, ← Finset.sum_filter, Finset.sum_const,
      card_isCompatible h, nsmul_eq_mul]
    linear_combination ψ k * norm_mul_closedCard Λ
  · rw [hψ k (not_exists.1 h)]
    exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ε _ ↦
      ite_eq_right fun h2 ↦ h ⟨ε, h2⟩)

/-- **`J` is isometric on the sector.** -/
theorem inner_signIsometry {ψ : ConfigL2 (E ⊕ V) (κ × m)} (hψ : ψ ∈ paritySector κ Λ σ q)
    (φ : ConfigL2 (E ⊕ V) (κ × m)) :
    ⟪signIsometry κ Λ σ q ψ, signIsometry κ Λ σ q φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  rw [← inner_conj_symm, inner_signIsometry_left, signCoisometry_signIsometry hψ, inner_conj_symm]

variable (κ Λ σ q) in
theorem signCoisometry_mem (φ : ConfigL2 (E ⊕ V) ((κ × Bool) × m)) :
    signCoisometry κ Λ σ q φ ∈ paritySector κ Λ σ q := fun k hk ↦ by
  classical
  rw [signCoisometry_apply]
  exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ε _ ↦ ite_eq_right (hk ε))

/-- **The range of `J`**: a function of the enlarged theory that vanishes unless the idle bits are
zero and the `ℤ₂` Gauss law holds, and that does not change if a closed set of links is added to
`ε`, is `J` of a function of the sector. -/
theorem signIsometry_signCoisometry {φ : ConfigL2 (E ⊕ V) ((κ × Bool) × m)}
    (h0 : ∀ K v, (K (.inr v)).1.2 = true → φ K = 0)
    (h1 : ∀ ε k, ¬IsCompatible Λ σ q ε k → φ (addSign ε k) = 0)
    (h2 : ∀ ε ζ k, (∀ v, vertexSign Λ ζ v = 1) → φ (addSign (addBits ε ζ) k) = φ (addSign ε k)) :
    signIsometry κ Λ σ q (signCoisometry κ Λ σ q φ) = φ := by
  classical
  refine lp.ext (funext fun K ↦ ?_)
  by_cases hK : ∃ v, (K (.inr v)).1.2 = true
  · obtain ⟨v, hv⟩ := hK
    rw [h0 K v hv, signIsometry_of_bit _ hv]
  · push Not at hK
    rw [exists_addSign K fun v ↦ by simpa using hK v]
    set ε := fun e ↦ (K (.inl e)).1.2
    set k : E ⊕ V → κ × m := fun s ↦ ((K s).1.1, (K s).2)
    rw [signIsometry_addSign]
    split_ifs with h
    · have h3 : ∀ ε' : E → Bool, (if IsCompatible Λ σ q ε' k then φ (addSign ε' k) else 0) =
          if IsCompatible Λ σ q ε' k then φ (addSign ε k) else 0 := fun ε' ↦ by
        split_ifs with h4
        · rw [← h2 ε (addBits ε ε') k (h.closed h4), addBits_cancel_left]
        · rfl
      rw [signCoisometry_apply, Finset.sum_congr rfl fun ε' _ ↦ h3 ε', ← Finset.sum_filter,
        Finset.sum_const, card_isCompatible h, nsmul_eq_mul]
      linear_combination φ (addSign ε k) * norm_mul_closedCard Λ
    · rw [mul_zero, h1 ε k h]

/-- The adjoint of `J` preserves finite supports. -/
theorem finite_support_signCoisometry {φ : ConfigL2 (E ⊕ V) ((κ × Bool) × m)}
    (hφ : (Function.support φ).Finite) :
    (Function.support (signCoisometry κ Λ σ q φ)).Finite := by
  classical
  refine (hφ.image fun K s ↦ ((K s).1.1, (K s).2)).subset fun k hk ↦ ?_
  rw [Function.mem_support, signCoisometry_apply] at hk
  obtain ⟨ε, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hk)
  exact ⟨addSign ε k, (ite_ne_right_iff.1 h).2, rfl⟩

/-- **The functions of `k`** are not changed by `J`. -/
theorem signIsometry_diag {d : (E ⊕ V → κ × m) → ℝ} {d' : (E ⊕ V → (κ × Bool) × m) → ℝ}
    (hd : ∀ ε k, d' (addSign ε k) = d k) {ψ η : ConfigL2 (E ⊕ V) (κ × m)}
    (h : ∀ k, η k = d k * ψ k) (K : E ⊕ V → (κ × Bool) × m) :
    signIsometry κ Λ σ q η K = d' K * signIsometry κ Λ σ q ψ K := by
  classical
  by_cases hK : ∃ v, (K (.inr v)).1.2 = true
  · obtain ⟨v, hv⟩ := hK
    rw [signIsometry_of_bit _ hv, signIsometry_of_bit _ hv, mul_zero]
  · push Not at hK
    rw [exists_addSign K fun v ↦ by simpa using hK v, signIsometry_addSign, signIsometry_addSign,
      hd]
    split_ifs
    · rw [h]; ring
    · ring

/-- The restriction to a set of configurations `k` commutes with `J`. -/
theorem cut_signIsometry {S : Set (E ⊕ V → κ × m)} {S' : Set (E ⊕ V → (κ × Bool) × m)}
    (hS : ∀ ε k, addSign ε k ∈ S' ↔ k ∈ S) (ψ : ConfigL2 (E ⊕ V) (κ × m)) :
    cut S' (signIsometry κ Λ σ q ψ) = signIsometry κ Λ σ q (cut S ψ) := by
  classical
  refine lp.ext (funext fun K ↦ ?_)
  have h1 := signIsometry_diag (Λ := Λ) (σ := σ) (q := q) (d := S.indicator 1)
    (d' := S'.indicator 1) (fun ε k ↦ by simp only [Set.indicator, hS, Pi.one_apply])
    (ψ := ψ) (η := cut S ψ)
    (fun k ↦ by
      by_cases hk : k ∈ S
      · rw [cut_apply_of_mem hk, Set.indicator_of_mem hk]; simp
      · rw [cut_apply_of_notMem hk, Set.indicator_of_notMem hk]; simp) K
  rw [h1]
  by_cases hK : K ∈ S'
  · rw [cut_apply_of_mem hK, Set.indicator_of_mem hK]; simp
  · rw [cut_apply_of_notMem hK, Set.indicator_of_notMem hK]; simp

/-! ### The operators -/

section Operators

variable {P : V → Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)}
  {A' : Module.End ℂ ((E ⊕ V → (κ × Bool) × m) →₀ ℂ)}
  {A : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)} {δ : E → Bool} {π : V → Bool} {C C' : ℝ}

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem toL2_addSignEnd (ε : E → Bool) (x : (E ⊕ V → κ × m) →₀ ℂ) :
    toL2 (configBasisL2 (E ⊕ V) ((κ × Bool) × m)) (addSignEnd κ m V ε x) =
      embedL2 (addSign ε) (toL2 (configBasisL2 (E ⊕ V) (κ × m)) x) := by
  have h1 : (toL2 (configBasisL2 (E ⊕ V) ((κ × Bool) × m))) ∘ₗ addSignEnd κ m V ε =
      (embedL2 (addSign ε)).toLinearMap ∘ₗ toL2 (configBasisL2 (E ⊕ V) (κ × m)) :=
    (configBasisL2 (E ⊕ V) (κ × m)).ext fun k ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, addSignEnd_basis, toL2_configBasisL2,
        toL2_configBasisL2, LinearIsometry.coe_toLinearMap, embedL2_ketL2]
  exact LinearMap.congr_fun h1 x

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem Covers.extendL2_embedL2 (h : Covers P A' A δ π)
    (hA' : IsL2Bounded (configBasisL2 (E ⊕ V) ((κ × Bool) × m)) A' C')
    (hA : IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m)) A C) (ε : E → Bool)
    (ψ : ConfigL2 (E ⊕ V) (κ × m)) :
    extendL2 (configBasisL2 (E ⊕ V) ((κ × Bool) × m)) A' (embedL2 (addSign ε) ψ) =
      embedL2 (addSign (addBits ε δ)) (extendL2 (configBasisL2 (E ⊕ V) (κ × m)) A ψ) := by
  refine (denseRange_toL2 (configBasisL2 (E ⊕ V) (κ × m))).induction_on (p := fun ψ ↦
    extendL2 (configBasisL2 (E ⊕ V) ((κ × Bool) × m)) A' (embedL2 (addSign ε) ψ) =
      embedL2 (addSign (addBits ε δ)) (extendL2 (configBasisL2 (E ⊕ V) (κ × m)) A ψ)) ψ
    (isClosed_eq (by fun_prop) (by fun_prop)) fun x ↦ ?_
  rw [← toL2_addSignEnd, extendL2_toL2 hA', extendL2_toL2 hA, ← toL2_addSignEnd, h.map]

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- An operator that covers maps a set `S` of configurations to a set `S'` if membership is a
function of the parities of the vertices, which change by `π`. -/
theorem Covers.extendL2_cut_of (h : Covers P A' A δ π)
    (hP : ∀ v k, P v (configBasisL2 (E ⊕ V) (κ × m) k) =
      q v (k (.inr v)).2 • configBasisL2 (E ⊕ V) (κ × m) k)
    (hA : IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m)) A C) {S S' : Set (E ⊕ V → κ × m)}
    (hS : ∀ k j : E ⊕ V → κ × m,
      (∀ v, q v (j (.inr v)).2 = bitSign (π v) * q v (k (.inr v)).2) → (j ∈ S' ↔ k ∈ S))
    (ψ : ConfigL2 (E ⊕ V) (κ × m)) :
    extendL2 (configBasisL2 (E ⊕ V) (κ × m)) A (cut S ψ) =
      cut S' (extendL2 (configBasisL2 (E ⊕ V) (κ × m)) A ψ) := by
  classical
  set B := configBasisL2 (E ⊕ V) (κ × m) with hB
  have hPr : ∀ v x j, B.repr (P v x) j = q v (j (.inr v)).2 * B.repr x j := fun v x j ↦ by
    have h1 : P v = diagonalEnd B fun k ↦ q v (k (.inr v)).2 :=
      B.ext fun k ↦ by rw [hP, diagonalEnd_basis]
    rw [h1, repr_diagonalEnd]
  -- the parities of the configurations connected by `A`
  have h1 : ∀ k j, B.repr (A (B k)) j ≠ 0 → (j ∈ S' ↔ k ∈ S) := fun k j hj ↦ by
    refine hS k j fun v ↦ ?_
    have h2 := congrArg (fun F : Module.End ℂ _ ↦ B.repr (F (B k)) j) (h.parity v)
    simp only [mul_apply_eq_comp, LinearMap.smul_apply, hP, map_smul, hPr, Finsupp.smul_apply,
      smul_eq_mul] at h2
    exact mul_right_cancel₀ hj (by rw [h2]; ring)
  refine DFunLike.congr_fun (ext_ketL2 (S := extendL2 B A ∘L cut S)
    (T := cut S' ∘L extendL2 B A) fun k ↦ ?_) ψ
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have h5 : extendL2 B A (ketL2 k) = toL2 B (A (B k)) := by
    rw [← toL2_configBasisL2, extendL2_toL2 hA]
  have h6 : cut S (ketL2 k) =
      if k ∈ S then ketL2 k else 0 := by
    refine lp.ext (funext fun j ↦ ?_)
    by_cases hj : j = k
    · subst hj
      split_ifs with h7
      exacts [cut_apply_of_mem h7 _, cut_apply_of_notMem h7 _]
    · have h8 : ketL2 k j = 0 := by rw [ketL2_apply, ite_eq_right hj]
      have h9 : cut S (ketL2 k) j = 0 := by
        by_cases h7 : j ∈ S
        exacts [(cut_apply_of_mem h7 _).trans h8, cut_apply_of_notMem h7 _]
      rw [h9]
      split_ifs
      exacts [h8.symm, rfl]
  refine lp.ext (funext fun j ↦ ?_)
  rw [h6]
  by_cases hj : B.repr (A (B k)) j = 0
  · have h7 : cut S' (extendL2 B A (ketL2 k)) j = 0 := by
      by_cases h8 : j ∈ S'
      · rw [cut_apply_of_mem h8, h5, toL2_apply, hj]
      · exact cut_apply_of_notMem h8 _
    rw [h7]
    split_ifs
    · rw [h5, toL2_apply, hj]
    · rw [map_zero]; rfl
  · by_cases h8 : k ∈ S
    · rw [ite_eq_left h8]
      exact (cut_apply_of_mem (B := S')
        ((h1 k j hj).2 h8) _).symm
    · rw [ite_eq_right h8, map_zero]
      exact (cut_apply_of_notMem (B := S')
        (mt (h1 k j hj).1 h8) _).symm

/-- The change of the parities by the boundary of `δ` in the Gauss law. -/
theorem isCompatible_addBits_iff (hδ : ∀ v, vertexSign Λ δ v = bitSign (π v)) (ε : E → Bool)
    {k j : E ⊕ V → κ × m}
    (h : ∀ v, q v (j (.inr v)).2 = bitSign (π v) * q v (k (.inr v)).2) :
    IsCompatible Λ σ q (addBits ε δ) j ↔ IsCompatible Λ σ q ε k := by
  refine forall_congr' fun v ↦ ?_
  rw [vertexSign_addBits, hδ, h v]
  have h4 := bitSign_mul_self (π v)
  constructor
  · intro h5
    linear_combination bitSign (π v) * h5 - (vertexSign Λ ε v - σ v * q v (k (.inr v)).2) * h4
  · intro h5
    linear_combination bitSign (π v) * h5

/-- **An operator that covers** maps the solutions of the Gauss law for `ε` to those for
`ε + δ`. -/
theorem Covers.extendL2_cut (h : Covers P A' A δ π)
    (hP : ∀ v k, P v (configBasisL2 (E ⊕ V) (κ × m) k) =
      q v (k (.inr v)).2 • configBasisL2 (E ⊕ V) (κ × m) k)
    (hδ : ∀ v, vertexSign Λ δ v = bitSign (π v))
    (hA : IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m)) A C) (ε : E → Bool)
    (ψ : ConfigL2 (E ⊕ V) (κ × m)) :
    extendL2 (configBasisL2 (E ⊕ V) (κ × m)) A (cut {k | IsCompatible Λ σ q ε k} ψ) =
      cut {k | IsCompatible Λ σ q (addBits ε δ) k}
        (extendL2 (configBasisL2 (E ⊕ V) (κ × m)) A ψ) :=
  h.extendL2_cut_of hP hA (fun _ _ hkj ↦ isCompatible_addBits_iff hδ ε hkj) ψ

/-- **An operator that covers** commutes with the projection onto the parity sector. -/
theorem Covers.extendL2_cut_sector (h : Covers P A' A δ π)
    (hP : ∀ v k, P v (configBasisL2 (E ⊕ V) (κ × m) k) =
      q v (k (.inr v)).2 • configBasisL2 (E ⊕ V) (κ × m) k)
    (hδ : ∀ v, vertexSign Λ δ v = bitSign (π v))
    (hA : IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m)) A C) (ψ : ConfigL2 (E ⊕ V) (κ × m)) :
    extendL2 (configBasisL2 (E ⊕ V) (κ × m)) A (cut {k | ∃ ε, IsCompatible Λ σ q ε k} ψ) =
      cut {k | ∃ ε, IsCompatible Λ σ q ε k}
        (extendL2 (configBasisL2 (E ⊕ V) (κ × m)) A ψ) := by
  refine h.extendL2_cut_of hP hA (fun k j hkj ↦ ?_) ψ
  constructor
  · rintro ⟨ε, hε⟩
    refine ⟨addBits ε δ, (isCompatible_addBits_iff hδ _ hkj).1 ?_⟩
    rwa [addBits_addBits_cancel]
  · rintro ⟨ε, hε⟩
    exact ⟨addBits ε δ, (isCompatible_addBits_iff hδ ε hkj).2 hε⟩

theorem mem_paritySector_iff {ψ : ConfigL2 (E ⊕ V) (κ × m)} :
    ψ ∈ paritySector κ Λ σ q ↔ cut {k | ∃ ε, IsCompatible Λ σ q ε k} ψ = ψ := by
  constructor
  · intro h
    refine lp.ext (funext fun k ↦ ?_)
    by_cases hk : k ∈ {k | ∃ ε, IsCompatible Λ σ q ε k}
    · exact cut_apply_of_mem hk _
    · rw [cut_apply_of_notMem hk, h k (not_exists.1 hk)]
  · intro h k hk
    rw [← h]
    exact cut_apply_of_notMem (B := {k | ∃ ε, IsCompatible Λ σ q ε k}) (not_exists.2 hk) _

/-- **An operator that covers** preserves the parity sector. -/
theorem Covers.extendL2_mem_paritySector (h : Covers P A' A δ π)
    (hP : ∀ v k, P v (configBasisL2 (E ⊕ V) (κ × m) k) =
      q v (k (.inr v)).2 • configBasisL2 (E ⊕ V) (κ × m) k)
    (hδ : ∀ v, vertexSign Λ δ v = bitSign (π v))
    (hA : IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m)) A C) {ψ : ConfigL2 (E ⊕ V) (κ × m)}
    (hψ : ψ ∈ paritySector κ Λ σ q) :
    extendL2 (configBasisL2 (E ⊕ V) (κ × m)) A ψ ∈ paritySector κ Λ σ q := by
  rw [mem_paritySector_iff] at hψ ⊢
  rw [← h.extendL2_cut_sector hP hδ hA, hψ]

/-- **`A' J = J A`** if `A'` covers `A` with a shift `δ` of the links whose boundary is the change
`π` of the parities. -/
theorem Covers.extendL2_signIsometry (h : Covers P A' A δ π)
    (hP : ∀ v k, P v (configBasisL2 (E ⊕ V) (κ × m) k) =
      q v (k (.inr v)).2 • configBasisL2 (E ⊕ V) (κ × m) k)
    (hδ : ∀ v, vertexSign Λ δ v = bitSign (π v))
    (hA' : IsL2Bounded (configBasisL2 (E ⊕ V) ((κ × Bool) × m)) A' C')
    (hA : IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m)) A C) (ψ : ConfigL2 (E ⊕ V) (κ × m)) :
    extendL2 (configBasisL2 (E ⊕ V) ((κ × Bool) × m)) A' (signIsometry κ Λ σ q ψ) =
      signIsometry κ Λ σ q (extendL2 (configBasisL2 (E ⊕ V) (κ × m)) A ψ) := by
  rw [signIsometry, smul_apply, smul_apply, map_smul, sum_apply, sum_apply, map_sum]
  congr 1
  refine Finset.sum_equiv (Function.Involutive.toPerm (addBits · δ)
    fun ε ↦ addBits_addBits_cancel ε δ) (fun _ ↦ by simp) fun ε _ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.coe_toContinuousLinearMap,
    h.extendL2_embedL2 hA' hA, h.extendL2_cut hP hδ hA]
  rfl

end Operators

end MatterSites

end YangMills

end LGT

end
