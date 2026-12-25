/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.SignIsometry
import LGTLean.Reduction.GroundStateIsometry

/-!
# An auxiliary `ℤ₂` field on a graph of positions

Let the sites `S` of a system have positions in a set `P`, and let `w_x(k) = ±1` be the parity of
the configuration `k` at the position `x`. Take a graph `Γ` with the vertices `P` and the edges `F`,
which **need not be the lattice of the system**, and a qubit `ε_f` on every edge. The map

`(J Ψ)(k, ε) = c Ψ(k)` if `∏_{f ∋ x} (-1)^{ε_f} = w_x(k)` for all `x`, and `0` otherwise,

(`LGT.PositionParity.lift`) is the isometry of `LGTLean/Models/YangMills/SignIsometry.lean`, where
`Γ` is the lattice of the system. For a system on a torus that is folded into the plane, `Γ` is a
square, on which all closed sets of edges are sums of plaquettes.

**Main results.**

* `J` is isometric on the functions that vanish if the condition has no solution
  (`LGT.PositionParity.inner_lift`), with the adjoint `LGT.PositionParity.colift` as its inverse.
* `J` maps onto the functions that obey the condition and do not change if a closed set of edges is
  added to `ε` (`LGT.PositionParity.lift_colift`).
* If `T'` is `T` with the edges `δ` added to `ε`, and `T` changes the parities at the boundary of
  `δ`, then `T' J = J T` (`LGT.PositionParity.lift_comm`).
-/

open ManyBody LGT.FluxTail LGT.YangMills.MatterSites
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PositionParity

variable {S α P F : Type*}

/-- **The configuration `(k, ε)`**: the qubit of a site is idle, and an edge has the state `o` of
the system. -/
def addEdges (o : α) (ε : F → Bool) : (S → α) ↪ (S ⊕ F → α × Bool) where
  toFun k := Sum.elim (fun s ↦ (k s, false)) fun f ↦ (o, ε f)
  inj' _ _ h := funext fun s ↦ (Prod.mk.inj (congrFun h (.inl s))).1

@[simp] theorem addEdges_inl (o : α) (ε : F → Bool) (k : S → α) (s : S) :
    addEdges o ε k (.inl s) = (k s, false) := rfl

@[simp] theorem addEdges_inr (o : α) (ε : F → Bool) (k : S → α) (f : F) :
    addEdges o ε k (.inr f) = (o, ε f) := rfl

theorem addEdges_injective₂ {o : α} {ε ε' : F → Bool} {k k' : S → α}
    (h : addEdges o ε k = addEdges o ε' k') : ε = ε' ∧ k = k' :=
  ⟨funext fun f ↦ (Prod.mk.inj (congrFun h (.inr f))).2,
    funext fun s ↦ (Prod.mk.inj (congrFun h (.inl s))).1⟩

/-- The configurations `(k, ε)`: the qubits of the sites and the states of the edges are idle. -/
def IsIdle (o : α) (K : S ⊕ F → α × Bool) : Prop :=
  (∀ s, (K (.inl s)).2 = false) ∧ ∀ f, (K (.inr f)).1 = o

theorem IsIdle.eq_addEdges {o : α} {K : S ⊕ F → α × Bool} (h : IsIdle o K) :
    K = addEdges o (fun f ↦ (K (.inr f)).2) fun s ↦ (K (.inl s)).1 :=
  funext fun s ↦ by
    rcases s with s | f
    exacts [Prod.ext rfl (h.1 s), Prod.ext (h.2 f) rfl]

theorem isIdle_addEdges (o : α) (ε : F → Bool) (k : S → α) : IsIdle o (addEdges o ε k) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

variable [Fintype F] [DecidableEq P] [DecidableEq F]

/-- **The Gauss law at the positions**. -/
def IsSolution (Γ : Lattice P F) (w : P → (S → α) → ℂ) (ε : F → Bool) (k : S → α) : Prop :=
  ∀ x, vertexSign Γ ε x = w x k

variable {Γ : Lattice P F} {w : P → (S → α) → ℂ} {o : α}

omit [DecidableEq F] in
theorem IsSolution.add_closed {ε ζ : F → Bool} {k : S → α} (h : IsSolution Γ w ε k)
    (hζ : ∀ x, vertexSign Γ ζ x = 1) : IsSolution Γ w (addBits ε ζ) k := fun x ↦ by
  rw [vertexSign_addBits, hζ, mul_one, h x]

omit [DecidableEq F] in
theorem IsSolution.closed {ε ε' : F → Bool} {k : S → α} (h : IsSolution Γ w ε k)
    (h' : IsSolution Γ w ε' k) (x : P) : vertexSign Γ (addBits ε ε') x = 1 := by
  rw [vertexSign_addBits, h x, ← h' x, vertexSign_mul_self]

open Classical in
theorem card_isSolution {ε₀ : F → Bool} {k : S → α} (h : IsSolution Γ w ε₀ k) :
    (Finset.univ.filter fun ε ↦ IsSolution Γ w ε k).card = closedCard Γ := by
  refine Finset.card_bij' (fun ε _ ↦ addBits ε ε₀) (fun ζ _ ↦ addBits ζ ε₀) (fun ε hε ↦ ?_)
    (fun ζ hζ ↦ ?_) (fun ε _ ↦ addBits_addBits_cancel _ _) fun ζ _ ↦ addBits_addBits_cancel _ _
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ((Finset.mem_filter.1 hε).2).closed h⟩
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [addBits_comm]
    exact h.add_closed (Finset.mem_filter.1 hζ).2

/-- **The sector**: the functions that vanish if the Gauss law has no solution. -/
def sector (Γ : Lattice P F) (w : P → (S → α) → ℂ) : Submodule ℂ (ConfigL2 S α) where
  carrier := {ψ | ∀ k, (∀ ε, ¬IsSolution Γ w ε k) → ψ k = 0}
  zero_mem' _ _ := rfl
  add_mem' h h' k hk := by rw [lp.coeFn_add, Pi.add_apply, h k hk, h' k hk, add_zero]
  smul_mem' c ψ h k hk := by rw [lp.coeFn_smul, Pi.smul_apply, h k hk, smul_zero]

/-! ### The isometry -/

/-- **The map `J`**. -/
def lift (Γ : Lattice P F) (w : P → (S → α) → ℂ) (o : α) :
    ConfigL2 S α →L[ℂ] ConfigL2 (S ⊕ F) (α × Bool) :=
  (((√(closedCard Γ))⁻¹ : ℝ) : ℂ) • ∑ ε : F → Bool,
    (embedL2 (addEdges o ε)).toContinuousLinearMap ∘L cut {k | IsSolution Γ w ε k}

/-- The adjoint of `J`. -/
def colift (Γ : Lattice P F) (w : P → (S → α) → ℂ) (o : α) :
    ConfigL2 (S ⊕ F) (α × Bool) →L[ℂ] ConfigL2 S α :=
  (((√(closedCard Γ))⁻¹ : ℝ) : ℂ) • ∑ ε : F → Bool, cut {k | IsSolution Γ w ε k} ∘L
    ContinuousLinearMap.adjoint (embedL2 (addEdges o ε)).toContinuousLinearMap

open Classical in
theorem lift_addEdges (ψ : ConfigL2 S α) (ε : F → Bool) (k : S → α) :
    lift Γ w o ψ (addEdges o ε k) =
      (((√(closedCard Γ))⁻¹ : ℝ) : ℂ) * if IsSolution Γ w ε k then ψ k else 0 := by
  rw [lift, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, sum_apply,
    lp.coeFn_sum, Finset.sum_apply]
  congr 1
  rw [Finset.sum_eq_single ε (fun ε' _ hε' ↦ ?_) (by simp)]
  · rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      embedL2_apply_map]
    split_ifs with h
    exacts [cut_apply_of_mem h ψ, cut_apply_of_notMem h ψ]
  · rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
    exact embedL2_apply_of_notMem _ _ fun k' h ↦ hε' (addEdges_injective₂ h).1

theorem lift_of_not_isIdle (ψ : ConfigL2 S α) {K : S ⊕ F → α × Bool} (hK : ¬IsIdle o K) :
    lift Γ w o ψ K = 0 := by
  rw [lift, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, sum_apply,
    lp.coeFn_sum, Finset.sum_apply]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ε _ ↦ ?_)
  rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
  exact embedL2_apply_of_notMem _ _ fun k h ↦ hK (h ▸ isIdle_addEdges o ε k)

open Classical in
theorem colift_apply (φ : ConfigL2 (S ⊕ F) (α × Bool)) (k : S → α) :
    colift Γ w o φ k = (((√(closedCard Γ))⁻¹ : ℝ) : ℂ) *
      ∑ ε : F → Bool, if IsSolution Γ w ε k then φ (addEdges o ε k) else 0 := by
  rw [colift, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, sum_apply,
    lp.coeFn_sum, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  rw [ContinuousLinearMap.comp_apply]
  split_ifs with h
  · rw [cut_apply_of_mem h, inner_embedL2_ketL2]
  · exact cut_apply_of_notMem h _

theorem inner_lift_left (ψ : ConfigL2 S α) (φ : ConfigL2 (S ⊕ F) (α × Bool)) :
    ⟪lift Γ w o ψ, φ⟫_ℂ = ⟪ψ, colift Γ w o φ⟫_ℂ := by
  rw [lift, colift, smul_apply, smul_apply, sum_apply, sum_apply, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, sum_inner, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← inner_cut_left,
    ContinuousLinearMap.adjoint_inner_right]

/-- **`J` is inverted by its adjoint on the sector.** -/
theorem colift_lift {ψ : ConfigL2 S α} (hψ : ψ ∈ sector Γ w) :
    colift Γ w o (lift Γ w o ψ) = ψ := by
  classical
  refine lp.ext (funext fun k ↦ ?_)
  rw [colift_apply]
  by_cases h : ∃ ε, IsSolution Γ w ε k
  · obtain ⟨ε₀, h⟩ := h
    have h1 : ∀ ε : F → Bool, (if IsSolution Γ w ε k then
        lift Γ w o ψ (addEdges o ε k) else 0) = if IsSolution Γ w ε k then
          (((√(closedCard Γ))⁻¹ : ℝ) : ℂ) * ψ k else 0 := fun ε ↦ by
      split_ifs with h2
      · rw [lift_addEdges, ite_eq_left h2]
      · rfl
    rw [Finset.sum_congr rfl fun ε _ ↦ h1 ε, ← Finset.sum_filter, Finset.sum_const,
      card_isSolution h, nsmul_eq_mul]
    linear_combination ψ k * norm_mul_closedCard Γ
  · rw [hψ k (not_exists.1 h)]
    exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ε _ ↦
      ite_eq_right fun h2 ↦ h ⟨ε, h2⟩)

/-- **`J` is isometric on the sector.** -/
theorem inner_lift {ψ : ConfigL2 S α} (hψ : ψ ∈ sector Γ w) (φ : ConfigL2 S α) :
    ⟪lift Γ w o ψ, lift Γ w o φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  rw [← inner_conj_symm, inner_lift_left, colift_lift hψ, inner_conj_symm]

theorem colift_mem (φ : ConfigL2 (S ⊕ F) (α × Bool)) : colift Γ w o φ ∈ sector Γ w :=
  fun k hk ↦ by
    classical
    rw [colift_apply]
    exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ε _ ↦ ite_eq_right (hk ε))

/-- **The range of `J`.** -/
theorem lift_colift {φ : ConfigL2 (S ⊕ F) (α × Bool)} (h0 : ∀ K, ¬IsIdle o K → φ K = 0)
    (h1 : ∀ ε k, ¬IsSolution Γ w ε k → φ (addEdges o ε k) = 0)
    (h2 : ∀ ε ζ k, (∀ x, vertexSign Γ ζ x = 1) →
      φ (addEdges o (addBits ε ζ) k) = φ (addEdges o ε k)) :
    lift Γ w o (colift Γ w o φ) = φ := by
  classical
  refine lp.ext (funext fun K ↦ ?_)
  by_cases hK : IsIdle o K
  · rw [hK.eq_addEdges]
    set ε := fun f ↦ (K (.inr f)).2
    set k : S → α := fun s ↦ (K (.inl s)).1
    rw [lift_addEdges]
    split_ifs with h
    · have h3 : ∀ ε' : F → Bool, (if IsSolution Γ w ε' k then φ (addEdges o ε' k) else 0) =
          if IsSolution Γ w ε' k then φ (addEdges o ε k) else 0 := fun ε' ↦ by
        split_ifs with h4
        · rw [← h2 ε (addBits ε ε') k (h.closed h4), addBits_cancel_left]
        · rfl
      rw [colift_apply, Finset.sum_congr rfl fun ε' _ ↦ h3 ε', ← Finset.sum_filter,
        Finset.sum_const, card_isSolution h, nsmul_eq_mul]
      linear_combination φ (addEdges o ε k) * norm_mul_closedCard Γ
    · rw [mul_zero, h1 ε k h]
  · rw [h0 K hK, lift_of_not_isIdle _ hK]

theorem finite_support_colift {φ : ConfigL2 (S ⊕ F) (α × Bool)}
    (hφ : (Function.support φ).Finite) : (Function.support (colift Γ w o φ)).Finite := by
  classical
  refine (hφ.image fun K s ↦ (K (.inl s)).1).subset fun k hk ↦ ?_
  rw [Function.mem_support, colift_apply] at hk
  obtain ⟨ε, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hk)
  exact ⟨addEdges o ε k, (ite_ne_right_iff.1 h).2, rfl⟩

/-- **The functions of `k`** are not changed by `J`. -/
theorem lift_diag {d : (S → α) → ℝ} {d' : (S ⊕ F → α × Bool) → ℝ}
    (hd : ∀ ε k, d' (addEdges o ε k) = d k) {ψ η : ConfigL2 S α}
    (h : ∀ k, η k = d k * ψ k) (K : S ⊕ F → α × Bool) :
    lift Γ w o η K = d' K * lift Γ w o ψ K := by
  classical
  by_cases hK : IsIdle o K
  · rw [hK.eq_addEdges, lift_addEdges, lift_addEdges, hd]
    split_ifs
    · rw [h]; ring
    · ring
  · rw [lift_of_not_isIdle _ hK, lift_of_not_isIdle _ hK, mul_zero]

/-- The restriction to a set of configurations `k` commutes with `J`. -/
theorem cut_lift {A : Set (S → α)} {A' : Set (S ⊕ F → α × Bool)}
    (hA : ∀ ε k, addEdges o ε k ∈ A' ↔ k ∈ A) (ψ : ConfigL2 S α) :
    cut A' (lift Γ w o ψ) = lift Γ w o (cut A ψ) := by
  classical
  refine lp.ext (funext fun K ↦ ?_)
  rw [lift_diag (Γ := Γ) (w := w) (o := o) (d := A.indicator 1) (d' := A'.indicator 1)
    (fun ε k ↦ by simp only [Set.indicator, hA, Pi.one_apply]) (ψ := ψ) (η := cut A ψ)
    (fun k ↦ by
      by_cases hk : k ∈ A
      · rw [cut_apply_of_mem hk, Set.indicator_of_mem hk]; simp
      · rw [cut_apply_of_notMem hk, Set.indicator_of_notMem hk]; simp) K]
  by_cases hK : K ∈ A'
  · rw [cut_apply_of_mem hK, Set.indicator_of_mem hK]; simp
  · rw [cut_apply_of_notMem hK, Set.indicator_of_notMem hK]; simp

/-! ### The operators -/

variable {T : ConfigL2 S α →L[ℂ] ConfigL2 S α} {δ : F → Bool}

/-- **`T` changes the parities at the boundary of `δ`.** -/
def ShiftsParity (Γ : Lattice P F) (w : P → (S → α) → ℂ) (δ : F → Bool)
    (T : ConfigL2 S α →L[ℂ] ConfigL2 S α) : Prop :=
  ∀ k j, T (ketL2 k) j ≠ 0 → ∀ x, w x j = vertexSign Γ δ x * w x k

omit [DecidableEq F] in
theorem ShiftsParity.comp_cut (h : ShiftsParity Γ w δ T) (ε : F → Bool) (ψ : ConfigL2 S α) :
    T (cut {k | IsSolution Γ w ε k} ψ) = cut {k | IsSolution Γ w (addBits ε δ) k} (T ψ) := by
  classical
  have h1 : ∀ k j, T (ketL2 k) j ≠ 0 →
      (IsSolution Γ w (addBits ε δ) j ↔ IsSolution Γ w ε k) := fun k j hj ↦ by
    refine forall_congr' fun x ↦ ?_
    have h4 := vertexSign_mul_self (Λ := Γ) δ x
    rw [vertexSign_addBits, h k j hj x]
    constructor
    · intro h5
      linear_combination vertexSign Γ δ x * h5 - (vertexSign Γ ε x - w x k) * h4
    · intro h5
      linear_combination vertexSign Γ δ x * h5
  refine DFunLike.congr_fun (ext_ketL2 (S := T ∘L cut {k | IsSolution Γ w ε k})
    (T := cut {k | IsSolution Γ w (addBits ε δ) k} ∘L T) fun k ↦ ?_) ψ
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have h6 : cut {k | IsSolution Γ w ε k} (ketL2 k) =
      if IsSolution Γ w ε k then ketL2 k else 0 := by
    refine lp.ext (funext fun j ↦ ?_)
    by_cases hj : j = k
    · subst hj
      split_ifs with h7
      exacts [cut_apply_of_mem h7 _, cut_apply_of_notMem h7 _]
    · have h8 : ketL2 k j = 0 := by rw [ketL2_apply, ite_eq_right hj]
      have h9 : cut {k | IsSolution Γ w ε k} (ketL2 k) j = 0 := by
        by_cases h7 : j ∈ {k | IsSolution Γ w ε k}
        exacts [(cut_apply_of_mem h7 _).trans h8, cut_apply_of_notMem h7 _]
      rw [h9]
      split_ifs
      exacts [h8.symm, rfl]
  refine lp.ext (funext fun j ↦ ?_)
  rw [h6]
  by_cases hj : T (ketL2 k) j = 0
  · have h7 : cut {k | IsSolution Γ w (addBits ε δ) k} (T (ketL2 k)) j = 0 := by
      by_cases h8 : j ∈ {k | IsSolution Γ w (addBits ε δ) k}
      · rw [cut_apply_of_mem h8, hj]
      · exact cut_apply_of_notMem h8 _
    rw [h7]
    split_ifs
    · exact hj
    · rw [map_zero]; rfl
  · by_cases h8 : IsSolution Γ w ε k
    · rw [ite_eq_left h8]
      exact (cut_apply_of_mem (B := {k | IsSolution Γ w (addBits ε δ) k}) ((h1 k j hj).2 h8) _).symm
    · rw [ite_eq_right h8, map_zero]
      exact (cut_apply_of_notMem (B := {k | IsSolution Γ w (addBits ε δ) k})
        (mt (h1 k j hj).1 h8) _).symm

/-- **`T' J = J T`.** -/
theorem lift_comm {T' : ConfigL2 (S ⊕ F) (α × Bool) →L[ℂ] ConfigL2 (S ⊕ F) (α × Bool)}
    (h : ShiftsParity Γ w δ T)
    (h' : ∀ ε ψ, T' (embedL2 (addEdges o ε) ψ) = embedL2 (addEdges o (addBits ε δ)) (T ψ))
    (ψ : ConfigL2 S α) : T' (lift Γ w o ψ) = lift Γ w o (T ψ) := by
  rw [lift, smul_apply, smul_apply, map_smul, sum_apply, sum_apply, map_sum]
  congr 1
  refine Finset.sum_equiv (Function.Involutive.toPerm (addBits · δ)
    fun ε ↦ addBits_addBits_cancel ε δ) (fun _ ↦ by simp) fun ε _ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.coe_toContinuousLinearMap, h',
    h.comp_cut]
  rfl

end PositionParity

end LGT

end
