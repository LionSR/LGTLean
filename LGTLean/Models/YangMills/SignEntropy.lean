/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.FermionSign
import LGTLean.Models.YangMills.SignIsometry
import LGTLean.Net.BranchEntropy
import LGTLean.Reduction.BoxEntropyBasis

/-!
# The entropy of a state and of its image with an auxiliary `ℤ₂` gauge field

Let `Ψ` be a state of the links and the fermions in one parity sector, and `J Ψ` the state with an
auxiliary `ℤ₂` gauge field of `LGTLean/Models/YangMills/SignIsometry.lean`. **For every set `S` of
links and vertices the entropy of `Ψ` on `S` is at most that of `J Ψ`**
(`LGT.YangMills.MatterSites.configEntropy_le_signIsometry`). There is no boundary term.

*Proof.* In the basis of the qubits in which `Z` is diagonal, the component of `J Ψ` with the values
`z_e` of the qubits is a constant times `Ψ`, multiplied by the parities of the fermions at some set
of vertices: for `z_e = θ(src e) + θ(dst e)` these are the vertices with `θ = 1`, and for a `z` that
is not of this form the component vanishes (`LGT.YangMills.MatterSites.closedSum_eq_zero`). A
product of parities is a product of signs of the two sides. So `J Ψ` has at least the entropy of
`Ψ`, since measurements on the two sides do not increase the entropy
(`LGT.SiteEntropy.entanglementEntropy_le_of_branches`), and the entropy does not depend on the basis
of a site.
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy
open scoped TensorProduct lp InnerProductSpace ENNReal

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

/-! ### The characters of sets of links -/

section Characters

variable {E : Type*}

/-- The sign `(-1)^{z w}` of two bits. -/
def bitChar (z w : Bool) : ℝ := if z && w then -1 else 1

theorem bitChar_xor (z w w' : Bool) : bitChar z (xor w w') = bitChar z w * bitChar z w' := by
  cases z <;> cases w <;> cases w' <;> simp [bitChar]

theorem bitChar_comm (z w : Bool) : bitChar z w = bitChar w z := by
  rw [bitChar, bitChar, Bool.and_comm]

theorem sum_bitChar (z z' : Bool) :
    ∑ w, bitChar z w * bitChar z' w = if z = z' then 2 else 0 := by
  cases z <;> cases z' <;> simp [bitChar, one_add_one_eq_two]

variable [Fintype E]

/-- The character `ε ↦ (-1)^{Σ_e z_e ε_e}` of the sets of links. -/
def linkChar (z ε : E → Bool) : ℝ := ∏ e, bitChar (z e) (ε e)

theorem linkChar_addBits (z ε ε' : E → Bool) :
    linkChar z (addBits ε ε') = linkChar z ε * linkChar z ε' := by
  rw [linkChar, linkChar, linkChar, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun e _ ↦ bitChar_xor _ _ _

theorem linkChar_comm (z ε : E → Bool) : linkChar z ε = linkChar ε z :=
  Finset.prod_congr rfl fun _ _ ↦ bitChar_comm _ _

variable [DecidableEq E]

/-- The orthogonality of the characters. -/
theorem sum_linkChar (z z' : E → Bool) :
    ∑ ε, linkChar z ε * linkChar z' ε = if z = z' then 2 ^ Fintype.card E else 0 := by
  have h1 : ∀ ε : E → Bool, linkChar z ε * linkChar z' ε =
      ∏ e, bitChar (z e) (ε e) * bitChar (z' e) (ε e) := fun ε ↦
    Finset.prod_mul_distrib.symm
  rw [Finset.sum_congr rfl fun ε _ ↦ h1 ε,
    ← Fintype.prod_sum fun e w ↦ bitChar (z e) w * bitChar (z' e) w,
    Finset.prod_congr rfl fun e _ ↦ sum_bitChar (z e) (z' e)]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨e, he⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right he)

end Characters

variable {κ m V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]

/-! ### The sum over the closed sets -/

/-- The differences `θ(src e) + θ(dst e)` of a set of vertices. -/
def coboundary (Λ : Lattice V E) (θ : V → Bool) : E → Bool :=
  fun e ↦ xor (θ (Λ.src e)) (θ (Λ.dst e))

variable {Λ : Lattice V E}

omit [DecidableEq E] in
/-- The signs of the boundary of `ε` at the vertices of `θ`. -/
theorem prod_vertexSign_coboundary [Fintype V] (θ : V → Bool) (ε : E → Bool) :
    ∏ v, (if θ v then vertexSign Λ ε v else 1) = (linkChar (coboundary Λ θ) ε : ℂ) := by
  have h1 : ∀ v, (if θ v then vertexSign Λ ε v else 1) = ∏ e,
      ((if Λ.src e = v then (bitChar (θ (Λ.src e)) (ε e) : ℂ) else 1) *
        if Λ.dst e = v then (bitChar (θ (Λ.dst e)) (ε e) : ℂ) else 1) := fun v ↦ by
    by_cases hv : θ v
    · rw [ite_eq_left hv, vertexSign]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      congr 1 <;> split_ifs with h2 <;> first
        | rfl
        | (rw [h2, hv]; cases ε e <;> simp [bitChar, bitSign])
    · rw [ite_eq_right hv]
      refine (Finset.prod_eq_one fun e _ ↦ ?_).symm
      have h3 : θ v = false := by simpa using hv
      split_ifs with h2 h4 h4
      · rw [h2, h4, h3]; simp [bitChar]
      · rw [h2, h3]; simp [bitChar]
      · rw [h4, h3]; simp [bitChar]
      · rw [one_mul]
  rw [Finset.prod_congr rfl fun v _ ↦ h1 v, Finset.prod_comm, linkChar, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.prod_ite_eq,
    ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _), coboundary,
    bitChar_comm (xor _ _), bitChar_xor, bitChar_comm (ε e), bitChar_comm (ε e)]
  push_cast
  ring

open Classical in
variable (Λ) in
/-- The sum of a character over the closed sets of links. -/
def closedSum (z : E → Bool) : ℝ :=
  ∑ ζ ∈ Finset.univ.filter fun ζ : E → Bool ↦ ∀ v, vertexSign Λ ζ v = 1, linkChar z ζ

/-- **The sum vanishes unless the character is a coboundary.** -/
theorem closedSum_eq_zero [Fintype V] {z : E → Bool} (hz : ∀ θ, coboundary Λ θ ≠ z) :
    closedSum Λ z = 0 := by
  classical
  -- the condition to be closed as a mean over the sets of vertices
  have h1 : ∀ ζ : E → Bool, (if ∀ v, vertexSign Λ ζ v = 1 then (1 : ℂ) else 0) =
      (2 ^ Fintype.card V)⁻¹ * ∑ θ : V → Bool, (linkChar (coboundary Λ θ) ζ : ℂ) := fun ζ ↦ by
    have h2 : ∑ θ : V → Bool, (linkChar (coboundary Λ θ) ζ : ℂ) =
        ∏ v, (vertexSign Λ ζ v + 1) := by
      rw [Finset.sum_congr rfl fun θ _ ↦ (prod_vertexSign_coboundary (Λ := Λ) θ ζ).symm,
        ← Fintype.prod_sum fun v (t : Bool) ↦ if t then vertexSign Λ ζ v else 1]
      exact Finset.prod_congr rfl fun v _ ↦ by simp
    rw [h2]
    split_ifs with h3
    · rw [Finset.prod_congr rfl fun v _ ↦ by rw [h3 v, one_add_one_eq_two], Finset.prod_const,
        Finset.card_univ, inv_mul_cancel₀ (by positivity)]
    · obtain ⟨v, hv⟩ := not_forall.1 h3
      have h4 := (mul_self_eq_one_iff.1 (vertexSign_mul_self (Λ := Λ) ζ v)).resolve_left hv
      rw [Finset.prod_eq_zero (Finset.mem_univ v) (by rw [h4]; norm_num), mul_zero]
  have h5 : (closedSum Λ z : ℂ) = 0 := by
    rw [closedSum, Finset.sum_filter, Complex.ofReal_sum]
    have h6 : ∀ ζ : E → Bool, (((if ∀ v, vertexSign Λ ζ v = 1 then linkChar z ζ else 0 : ℝ)) : ℂ) =
        (2 ^ Fintype.card V)⁻¹ * ∑ θ : V → Bool,
          ((linkChar z ζ * linkChar (coboundary Λ θ) ζ : ℝ) : ℂ) := fun ζ ↦ by
      have h7 := congrArg ((linkChar z ζ : ℂ) * ·) (h1 ζ)
      rw [mul_left_comm, Finset.mul_sum] at h7
      push_cast
      rw [← h7]
      split_ifs <;> simp
    refine (Finset.sum_congr rfl fun ζ _ ↦ by convert h6 ζ).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun θ _ ↦ ?_)
    rw [← Complex.ofReal_sum, sum_linkChar, ite_eq_right (Ne.symm (hz θ)), Complex.ofReal_zero]
  exact_mod_cast h5

/-- The sum of the squares. -/
theorem sum_closedSum_sq :
    ∑ z, closedSum Λ z ^ 2 = 2 ^ Fintype.card E * closedCard Λ := by
  classical
  set 𝒵 := Finset.univ.filter fun ζ : E → Bool ↦ ∀ v, vertexSign Λ ζ v = 1 with h𝒵
  have h1 : ∀ z, closedSum Λ z ^ 2 = ∑ ζ ∈ 𝒵, ∑ ζ' ∈ 𝒵, linkChar ζ z * linkChar ζ' z := fun z ↦ by
    rw [sq, closedSum, Finset.sum_mul_sum]
    refine Finset.sum_congr (by rw [h𝒵]) fun ζ _ ↦ Finset.sum_congr (by rw [h𝒵]) fun ζ' _ ↦ ?_
    rw [linkChar_comm z, linkChar_comm z]
  rw [Finset.sum_congr rfl fun z _ ↦ h1 z, Finset.sum_comm]
  have h2 : ∀ ζ ∈ 𝒵, ∑ z, ∑ ζ' ∈ 𝒵, linkChar ζ z * linkChar ζ' z = 2 ^ Fintype.card E :=
    fun ζ hζ ↦ by
      rw [Finset.sum_comm, Finset.sum_congr rfl fun ζ' _ ↦ sum_linkChar ζ ζ', Finset.sum_ite_eq,
        ite_eq_left hζ]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1

/-! ### The other basis of the qubits -/

variable [Fintype V]

/-- The coefficients of the change of the basis of a qubit, on the states of a site. -/
def flipCoeff [DecidableEq κ] [DecidableEq m] (l j : (κ × Bool) × m) : ℂ :=
  if l.1.1 = j.1.1 ∧ l.2 = j.2 then ((√2)⁻¹ * bitChar l.1.2 j.1.2 : ℝ) else 0

/-- The state in the basis of the qubits in which `Z` is diagonal. -/
def flipState (Φ : (E ⊕ V → (κ × Bool) × m) → ℂ) (K : E ⊕ V → (κ × Bool) × m) : ℂ :=
  (((√2)⁻¹ ^ Fintype.card (E ⊕ V) : ℝ) : ℂ) * ∑ ε : E → Bool,
    (linkChar (fun e ↦ (K (.inl e)).1.2) ε : ℂ) * Φ (addSign ε fun s ↦ ((K s).1.1, (K s).2))

/-- **The change of the basis of the qubits does not increase the entropy.** -/
theorem configEntropy_flipState_le {Φ : (E ⊕ V → (κ × Bool) × m) → ℂ}
    (hΦ : ∀ K v, (K (.inr v)).1.2 = true → Φ K = 0) (S : Finset (E ⊕ V)) :
    configEntropy (flipState Φ) S ≤ configEntropy Φ S := by
  classical
  refine configEntropy_le_of_change (r := flipCoeff)
    (S := fun l ↦ Finset.univ.image fun t : Bool ↦ ((l.1.1, t), l.2)) (fun s l l' hl hl' ↦ ?_)
    (fun s K hs ↦ ?_) S
  · by_cases h1 : l.1.1 = l'.1.1 ∧ l.2 = l'.2
    · have h2 : ∑ t : Bool, (((√2)⁻¹ * bitChar l.1.2 t : ℝ) : ℂ) *
          (((√2)⁻¹ * bitChar l'.1.2 t : ℝ) : ℂ) = if l = l' then 1 else 0 := by
        have h3 : (√2)⁻¹ * (√2)⁻¹ = (2 : ℝ)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
        have h4 : ∑ t : Bool, (√2)⁻¹ * bitChar l.1.2 t * ((√2)⁻¹ * bitChar l'.1.2 t) =
            if l.1.2 = l'.1.2 then (1 : ℝ) else 0 := by
          have h5 : ∀ t : Bool, (√2)⁻¹ * bitChar l.1.2 t * ((√2)⁻¹ * bitChar l'.1.2 t) =
              2⁻¹ * (bitChar l.1.2 t * bitChar l'.1.2 t) := fun t ↦ by rw [← h3]; ring
          rw [Finset.sum_congr rfl fun t _ ↦ h5 t, ← Finset.mul_sum, sum_bitChar]
          split_ifs <;> norm_num
        have h6 : l = l' ↔ l.1.2 = l'.1.2 :=
          ⟨fun h ↦ by rw [h], fun h ↦ Prod.ext (Prod.ext h1.1 h) h1.2⟩
        rw [if_congr h6 rfl rfl]
        have h7 := congrArg (fun x : ℝ ↦ (x : ℂ)) h4
        simp only [Complex.ofReal_sum, Complex.ofReal_mul] at h7
        simp only [Complex.ofReal_mul]
        rw [h7]
        split_ifs <;> simp
      refine Eq.trans ?_ (h2.trans (by split_ifs <;> rfl))
      refine (Fintype.sum_of_injective (fun t : Bool ↦
        (⟨((l.1.1, t), l.2), hl (Finset.mem_image_of_mem _ (Finset.mem_univ t))⟩ : s))
        (fun t t' h ↦ (Prod.mk.inj (Prod.mk.inj (Subtype.ext_iff.1 h)).1).2) _ _
        (fun j hj ↦ ?_) fun t ↦ ?_).symm
      · rw [flipCoeff, ite_eq_right, zero_mul]
        rintro ⟨h3, h4⟩
        exact hj ⟨j.val.1.2, Subtype.ext (Prod.ext (Prod.ext h3 rfl) h4)⟩
      · rw [flipCoeff, flipCoeff, ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨h1.1.symm, h1.2.symm⟩,
          Complex.star_def, Complex.conj_ofReal]
    · rw [ite_eq_right fun h ↦ h1 (by rw [h]; exact ⟨rfl, rfl⟩)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases h2 : l.1.1 = j.val.1.1 ∧ l.2 = j.val.2
      · have h3 : ¬(l'.1.1 = j.val.1.1 ∧ l'.2 = j.val.2) := fun h3 ↦
          h1 ⟨h2.1.trans h3.1.symm, h2.2.trans h3.2.symm⟩
        rw [flipCoeff, flipCoeff, ite_eq_right h3, star_zero, mul_zero]
      · rw [flipCoeff, ite_eq_right h2, zero_mul]
  · set k : E ⊕ V → κ × m := fun s ↦ ((K s).1.1, (K s).2) with hk
    have hmem : ∀ (ε : E → Bool) x, addSign ε k x ∈ s := fun ε x ↦
      hs x (Finset.mem_image.2 ⟨siteBit V ε x, Finset.mem_univ _, rfl⟩)
    rw [flipState, Finset.mul_sum]
    refine Fintype.sum_of_injective (fun ε : E → Bool ↦ fun x ↦ (⟨addSign ε k x, hmem ε x⟩ : s))
      (fun ε ε' h ↦ (addSign_injective₂ (funext fun x ↦ Subtype.ext_iff.1 (congrFun h x))).1) _ _
      (fun x hx ↦ ?_) fun ε ↦ ?_
    · by_contra h0
      have h1 := right_ne_zero_of_mul h0
      have h2 := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h0)
      have h3 : ∀ y, (K y).1.1 = (x y).val.1.1 ∧ (K y).2 = (x y).val.2 := fun y ↦ by
        by_contra h4
        exact h2 y (Finset.mem_univ y) (ite_eq_right h4)
      have h5 : ∀ v, (x (.inr v)).val.1.2 = false := fun v ↦ by
        by_contra h6
        exact h1 (hΦ _ v (by simpa using h6))
      refine hx ⟨fun e ↦ (x (.inl e)).val.1.2, funext fun y ↦ Subtype.ext ?_⟩
      have h7 := congrFun (exists_addSign (fun y ↦ (x y).val) h5) y
      refine Eq.trans ?_ h7.symm
      change addSign (fun e ↦ (x (.inl e)).val.1.2) k y = _
      rw [addSign_apply, addSign_apply, hk]
      simp only [(h3 y).1, (h3 y).2]
    · rw [← mul_assoc]
      congr 1
      have h1 : ∀ y, flipCoeff (K y) (addSign ε k y) =
          (((√2)⁻¹ * bitChar (K y).1.2 (siteBit V ε y) : ℝ) : ℂ) := fun y ↦
        ite_eq_left ⟨rfl, rfl⟩
      rw [Finset.prod_congr rfl fun y _ ↦ h1 y, ← Complex.ofReal_prod, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.prod_sum_type, linkChar, ← Complex.ofReal_mul]
      congr 2
      have h2 : ∀ v : V, bitChar (K (.inr v)).1.2 (siteBit V ε (.inr v)) = 1 := fun v ↦ by
        simp [siteBit, bitChar]
      rw [Finset.prod_eq_one fun v _ ↦ h2 v, mul_one]
      rfl

/-! ### The comparison -/

variable {σ : V → ℂ} {q : V → m → ℂ}

/-- The product of the parities at the vertices of `θ`. -/
def paritySign (σ : V → ℂ) (q : V → m → ℂ) (θ : V → Bool) (k : E ⊕ V → κ × m) : ℂ :=
  ∏ v, if θ v then σ v * q v (k (.inr v)).2 else 1

/-- **The components of `J Ψ`** in the basis in which `Z` is diagonal: products of parities applied
to `Ψ`. -/
theorem flipState_signIsometry {Ψ : ConfigL2 (E ⊕ V) (κ × m)} (hΨ : Ψ ∈ paritySector κ Λ σ q)
    {z : E → Bool} {θ : V → Bool} (hθ : closedSum Λ z ≠ 0 → coboundary Λ θ = z)
    (K : E ⊕ V → (κ × Bool) × m) (hK : ∀ e, (K (.inl e)).1.2 = z e) :
    flipState (signIsometry κ Λ σ q Ψ) K =
      (((√2)⁻¹ ^ Fintype.card (E ⊕ V) * ((√(closedCard Λ))⁻¹ * closedSum Λ z) : ℝ) : ℂ) *
        (paritySign σ q θ (fun s ↦ ((K s).1.1, (K s).2)) * Ψ fun s ↦ ((K s).1.1, (K s).2)) := by
  classical
  set k : E ⊕ V → κ × m := fun s ↦ ((K s).1.1, (K s).2) with hk
  have hz : (fun e ↦ (K (.inl e)).1.2) = z := funext hK
  rw [flipState, hz, Complex.ofReal_mul, mul_assoc]
  congr 1
  rw [Finset.sum_congr rfl fun ε _ ↦ by rw [signIsometry_addSign]]
  by_cases h0 : ∃ ε, IsCompatible Λ σ q ε k
  · obtain ⟨ε₀, h0⟩ := h0
    have h1 : ∑ ε : E → Bool, (linkChar z ε : ℂ) * ((((√(closedCard Λ))⁻¹ : ℝ) : ℂ) *
        if IsCompatible Λ σ q ε k then Ψ k else 0) =
        ((√(closedCard Λ))⁻¹ : ℝ) * ((linkChar z ε₀ : ℂ) * closedSum Λ z * Ψ k) := by
      have h2 : (closedSum Λ z : ℂ) = ∑ ε : E → Bool, if IsCompatible Λ σ q ε k then
          (linkChar z ε : ℂ) * linkChar z ε₀ else 0 := by
        rw [closedSum, Complex.ofReal_sum, Finset.sum_filter]
        refine Finset.sum_equiv (Function.Involutive.toPerm (addBits · ε₀)
          fun ε ↦ addBits_addBits_cancel ε ε₀) (fun _ ↦ by simp) fun ζ _ ↦ ?_
        change _ = if IsCompatible Λ σ q (addBits ζ ε₀) k then
          (linkChar z (addBits ζ ε₀) : ℂ) * linkChar z ε₀ else 0
        have h3 : IsCompatible Λ σ q (addBits ζ ε₀) k ↔ ∀ v, vertexSign Λ ζ v = 1 := by
          constructor
          · intro h4 v
            have h5 := h4.closed h0 v
            rwa [addBits_addBits_cancel] at h5
          · intro h4
            rw [addBits_comm]
            exact h0.add_closed h4
        rw [if_congr h3 rfl rfl]
        split_ifs
        · rw [← Complex.ofReal_mul, linkChar_addBits, mul_assoc, ← linkChar_addBits, addBits_self]
          simp [linkChar, bitChar]
        · rfl
      rw [h2, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      split_ifs
      · have h4 : (linkChar z ε₀ : ℂ) * linkChar z ε₀ = 1 := by
          rw [← Complex.ofReal_mul, ← linkChar_addBits, addBits_self]
          simp [linkChar, bitChar]
        linear_combination (-(linkChar z ε : ℂ) * ((√(closedCard Λ))⁻¹ : ℝ) * Ψ k) * h4
      · simp
    rw [h1, Complex.ofReal_mul]
    by_cases h2 : closedSum Λ z = 0
    · rw [h2]; simp
    · have h3 : (linkChar z ε₀ : ℂ) = paritySign σ q θ k := by
        rw [← hθ h2, ← prod_vertexSign_coboundary, paritySign]
        exact Finset.prod_congr rfl fun v _ ↦ by rw [h0 v]
      rw [h3]
      ring
  · rw [hΨ k (not_exists.1 h0), mul_zero, mul_zero]
    exact Finset.sum_eq_zero fun ε _ ↦ by
      rw [ite_eq_right fun h1 ↦ h0 ⟨ε, h1⟩, mul_zero, mul_zero]

/-- **The auxiliary field does not decrease the entropy**: the entropy of `Ψ` on a set of links and
vertices is at most that of `J Ψ`. -/
theorem configEntropy_le_signIsometry (hσ : ∀ v, σ v * σ v = 1) (hq : ∀ v ν, q v ν * q v ν = 1)
    {Ψ : ConfigL2 (E ⊕ V) (κ × m)} (hΨ : Ψ ∈ paritySector κ Λ σ q) (S : Finset (E ⊕ V)) :
    configEntropy Ψ S ≤ configEntropy (signIsometry κ Λ σ q Ψ) S := by
  classical
  refine le_trans ?_ (configEntropy_flipState_le (fun K v ↦ signIsometry_of_bit Ψ) S)
  -- the values of the qubits of the links, and the vertices with a parity
  let glue : ({s // s ∈ S} → Bool) → ({s // s ∉ S} → Bool) → E ⊕ V → Bool :=
    fun a a' s ↦ if h : s ∈ S then a ⟨s, h⟩ else a' ⟨s, h⟩
  have hex : ∀ z : E → Bool, ∃ θ : V → Bool, closedSum Λ z ≠ 0 → coboundary Λ θ = z := fun z ↦ by
    by_cases h : ∃ θ, coboundary Λ θ = z
    · obtain ⟨θ, h⟩ := h
      exact ⟨θ, fun _ ↦ h⟩
    · exact ⟨fun _ ↦ false, fun h0 ↦ (h0 (closedSum_eq_zero (not_exists.1 h))).elim⟩
  choose θ hθ using hex
  let zof : ({s // s ∈ S} → Bool) → ({s // s ∉ S} → Bool) → E → Bool :=
    fun a a' e ↦ glue a a' (.inl e)
  have hsq : ∀ v ν, σ v * q v ν * (σ v * q v ν) = 1 := fun v ν ↦ by
    linear_combination (q v ν * q v ν) * hσ v + hq v ν
  have hnorm : ∀ {w : ℂ}, w * w = 1 → ‖w‖ = 1 := fun {w} hw ↦ by
    rcases mul_self_eq_one_iff.1 hw with h | h <;> rw [h] <;> simp
  refine SiteEntropy.entanglementEntropy_le_of_branches (α := {s // s ∈ S} → Bool)
    (β := {s // s ∉ S} → Bool) (f := fun a x s ↦ (((x s).1, a s), (x s).2))
    (g := fun a y s ↦ (((y s).1, a s), (y s).2)) ?_ ?_
    (z := fun a a' ↦ (((√2)⁻¹ ^ Fintype.card (E ⊕ V) *
      ((√(closedCard Λ))⁻¹ * closedSum Λ (zof a a')) : ℝ) : ℂ)) ?_
    (u := fun a a' x ↦ ∏ v, if h : .inr v ∈ S then
      (if θ (zof a a') v then σ v * q v (x ⟨.inr v, h⟩).2 else 1) else 1)
    (v := fun a a' y ↦ ∏ v, if h : .inr v ∉ S then
      (if θ (zof a a') v then σ v * q v (y ⟨.inr v, h⟩).2 else 1) else 1) ?_ ?_ ?_
  · rintro ⟨a, x⟩ ⟨a', x'⟩ h
    have h1 : ∀ s, (((x s).1, a s), (x s).2) = (((x' s).1, a' s), (x' s).2) := congrFun h
    simp only [Prod.mk.injEq] at h1
    exact Prod.ext (funext fun s ↦ (h1 s).1.2) (funext fun s ↦ Prod.ext (h1 s).1.1 (h1 s).2)
  · rintro ⟨a, x⟩ ⟨a', x'⟩ h
    have h1 : ∀ s, (((x s).1, a s), (x s).2) = (((x' s).1, a' s), (x' s).2) := congrFun h
    simp only [Prod.mk.injEq] at h1
    exact Prod.ext (funext fun s ↦ (h1 s).1.2) (funext fun s ↦ Prod.ext (h1 s).1.1 (h1 s).2)
  · -- the sum of the squares
    have h1 : ∑ a : {s // s ∈ S} → Bool, ∑ a' : {s // s ∉ S} → Bool,
        closedSum Λ (zof a a') ^ 2 = ∑ ω : E ⊕ V → Bool, closedSum Λ (fun e ↦ ω (.inl e)) ^ 2 := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (· ∈ S) fun _ ↦ Bool).symm _ _
        fun p ↦ ?_
      rfl
    have h2 : ∑ ω : E ⊕ V → Bool, closedSum Λ (fun e ↦ ω (.inl e)) ^ 2 =
        2 ^ Fintype.card V * (2 ^ Fintype.card E * closedCard Λ) := by
      rw [← sum_closedSum_sq, ← (Equiv.sumArrowEquivProdArrow E V Bool).symm.sum_comp,
        Fintype.sum_prod_type]
      simp only [Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_symm_mk, Sum.elim_inl,
        Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
      rw [Finset.mul_sum]
      push_cast
      rfl
    have h3 : (0 : ℝ) < closedCard Λ := by exact_mod_cast closedCard_pos Λ
    have h4 : ∀ x : ℝ,
        ‖(((√2)⁻¹ ^ Fintype.card (E ⊕ V) * ((√(closedCard Λ))⁻¹ * x) : ℝ) : ℂ)‖ ^ 2 =
        (2 ^ Fintype.card (E ⊕ V))⁻¹ * (closedCard Λ : ℝ)⁻¹ * x ^ 2 := fun x ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow,
        inv_pow √(closedCard Λ : ℝ), Real.sq_sqrt h3.le, ← pow_mul, mul_comm (Fintype.card _) 2,
        pow_mul, inv_pow, Real.sq_sqrt (by norm_num), inv_pow, mul_assoc]
    simp only [h4, ← Finset.mul_sum]
    rw [h1, h2, Fintype.card_sum, pow_add]
    field_simp
  · intro a a' x
    rw [norm_prod]
    refine Finset.prod_eq_one fun v _ ↦ ?_
    split_ifs
    exacts [hnorm (hsq _ _), norm_one, norm_one]
  · intro a a' y
    rw [norm_prod]
    refine Finset.prod_eq_one fun v _ ↦ ?_
    split_ifs
    exacts [norm_one, hnorm (hsq _ _), norm_one]
  · intro a a' x y
    rw [splitMatrix, flipState_signIsometry hΨ (hθ (zof a a')) _ fun e ↦ ?_]
    · have h1 : (fun s ↦ (((if h : s ∈ S then (((x ⟨s, h⟩).1, a ⟨s, h⟩), (x ⟨s, h⟩).2) else
          (((y ⟨s, h⟩).1, a' ⟨s, h⟩), (y ⟨s, h⟩).2) : (κ × Bool) × m)).1.1,
            ((if h : s ∈ S then (((x ⟨s, h⟩).1, a ⟨s, h⟩), (x ⟨s, h⟩).2) else
          (((y ⟨s, h⟩).1, a' ⟨s, h⟩), (y ⟨s, h⟩).2) : (κ × Bool) × m)).2)) =
          fun s ↦ if h : s ∈ S then x ⟨s, h⟩ else y ⟨s, h⟩ := funext fun s ↦ by
        split_ifs <;> rfl
      rw [h1]
      congr 2
      rw [paritySign, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      by_cases hv : .inr v ∈ S
      · simp only [dite_eq_left hv, dite_eq_right (not_not.2 hv), mul_one]
      · simp only [dite_eq_right hv, dite_eq_left hv, one_mul]
    · change (if h : Sum.inl e ∈ S then _ else _ : (κ × Bool) × m).1.2 = glue a a' (.inl e)
      simp only [glue]
      split_ifs <;> rfl

end MatterSites

end YangMills

end LGT

end
