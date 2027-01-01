/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.FermionParity
import LGTLean.Reduction.EdgeSymmetryFamily

/-!
# An auxiliary field for the states of both parities of the number of the fermions

The auxiliary `ℤ₂` field on the edges of a graph of positions
(`LGTLean/Reduction/PositionParity.lean`) obeys the Gauss law `∏_{f ∋ x} (-1)^{ε_f} = w_x`, with the
parity `w_x` of the fermions at the position `x` up to a constant. On a connected graph there is a
solution if and only if `∏_x w_x = 1`, so that the constants fix the parity of the number of all
fermions. A Gibbs state contains the states of both parities.

Here the Gauss law at one position `x₀` is dropped. This is the Gauss law for the parities
`LGT.PositionParity.freeParity x₀ w`, which are `w_x` for `x ≠ x₀` and `∏_{y ≠ x₀} w_y` at `x₀`: the
last condition follows from the others. On a connected graph

* every configuration has a solution, and the sector is the space of all functions
  (`LGT.PositionParity.sector_freeParity`);
* a term that is dressed for `w` and for the parities with the other sign at `x₀`, by the same
  operators, is dressed for `freeParity x₀ w` (`LGT.PositionParity.IsDressed.freeParity`);
* the states without strings are fixed by local conditions
  (`LGT.PositionParity.mem_dressedSubspace_freeParity_iff`); at `x₀` there is no condition.
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff LGT.YangMills.MatterSites
open scoped lp InnerProductSpace TensorProduct

noncomputable section

namespace LGT

namespace PositionParity

variable {S α P F : Type*} [Fintype F] [LinearOrder P] [Fintype P] {Γ : Lattice P F}
  {w w₁ : P → (S → α) → ℂ} {x₀ : P}

/-- **The parities without a condition at `x₀`**: at `x₀` the product of the others. -/
def freeParity (x₀ : P) (w : P → (S → α) → ℂ) (x : P) (k : S → α) : ℂ :=
  if x = x₀ then ∏ y ∈ Finset.univ.erase x₀, w y k else w x k

theorem freeParity_of_ne {x : P} (hx : x ≠ x₀) (k : S → α) : freeParity x₀ w x k = w x k :=
  ite_eq_right hx

theorem freeParity_self (k : S → α) :
    freeParity x₀ w x₀ k = ∏ y ∈ Finset.univ.erase x₀, w y k := ite_eq_left rfl

theorem freeParity_mul_self (hw : ∀ x k, w x k * w x k = 1) (x : P) (k : S → α) :
    freeParity x₀ w x k * freeParity x₀ w x k = 1 := by
  by_cases hx : x = x₀
  · rw [hx, freeParity_self, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun y _ ↦ hw y k
  · rw [freeParity_of_ne hx, hw]

/-- The sign at `x₀` is the product of the others. -/
theorem vertexSign_eq_prod_erase (Γ : Lattice P F) (x₀ : P) (ε : F → Bool) :
    vertexSign Γ ε x₀ = ∏ y ∈ Finset.univ.erase x₀, vertexSign Γ ε y := by
  have h1 := prod_vertexSign (Λ := Γ) (A := Finset.univ) (fun _ ↦ by simp) ε
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x₀)] at h1
  linear_combination (∏ y ∈ Finset.univ.erase x₀, vertexSign Γ ε y) *
    vertexSign_mul_self (Λ := Γ) ε x₀ - vertexSign Γ ε x₀ * h1

/-- **The Gauss law at the positions except `x₀`.** -/
theorem isSolution_freeParity_iff {ε : F → Bool} {k : S → α} :
    IsSolution Γ (freeParity x₀ w) ε k ↔ ∀ x, x ≠ x₀ → vertexSign Γ ε x = w x k := by
  refine ⟨fun h x hx ↦ by rw [h x, freeParity_of_ne hx], fun h x ↦ ?_⟩
  by_cases hx : x = x₀
  · rw [hx, freeParity_self, vertexSign_eq_prod_erase]
    exact Finset.prod_congr rfl fun y hy ↦ h y (Finset.ne_of_mem_erase hy)
  · rw [freeParity_of_ne hx, h x hx]

/-- **On a connected graph the sector is the space of all functions.** -/
theorem sector_freeParity (hconn : ∀ x y, Nonempty (Γ.Path x y))
    (hw : ∀ x k, w x k * w x k = 1) (ψ : ConfigL2 S α) : ψ ∈ sector Γ (freeParity x₀ w) := by
  classical
  intro k hk
  obtain ⟨ε, hε⟩ := exists_vertexSign_eq hconn (w := fun x ↦ freeParity x₀ w x k)
    (fun x ↦ freeParity_mul_self hw x k) (by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x₀), freeParity_self,
        Finset.prod_congr rfl fun y hy ↦ freeParity_of_ne (Finset.ne_of_mem_erase hy) k,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun y _ ↦ hw y k)
  exact absurd hε (hk ε)

theorem ShiftsParity.freeParity {δ : F → Bool} {T : ConfigL2 S α →L[ℂ] ConfigL2 S α}
    (h : ShiftsParity Γ w δ T) : ShiftsParity Γ (freeParity x₀ w) δ T := by
  intro k j hj x
  by_cases hx : x = x₀
  · rw [hx, freeParity_self, freeParity_self, vertexSign_eq_prod_erase, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun y _ ↦ h k j hj y
  · rw [freeParity_of_ne hx, freeParity_of_ne hx, h k j hj x]

/-! ### Dressed terms -/

/-- The solutions without a condition at `x₀` are those for the two signs at `x₀`. -/
theorem cut_isSolution_freeParity (hw : ∀ x k, w x k * w x k = 1)
    (h₁ : ∀ x, x ≠ x₀ → ∀ k, w₁ x k = w x k) (h₀ : ∀ k, w₁ x₀ k = -w x₀ k) (ε : F → Bool)
    (ψ : ConfigL2 S α) : cut {k | IsSolution Γ (freeParity x₀ w) ε k} ψ =
      cut {k | IsSolution Γ w ε k} ψ + cut {k | IsSolution Γ w₁ ε k} ψ := by
  refine lp.ext (funext fun k ↦ ?_)
  rw [lp.coeFn_add, Pi.add_apply]
  have hne : w x₀ k ≠ 0 := fun h ↦ by
    have := hw x₀ k
    rw [h, mul_zero] at this
    exact zero_ne_one this
  by_cases h : k ∈ {k | IsSolution Γ (PositionParity.freeParity x₀ w) ε k}
  · rw [cut_apply_of_mem h]
    have h2 := isSolution_freeParity_iff.1 h
    rcases mul_self_eq_mul_self_iff.1
      ((vertexSign_mul_self (Λ := Γ) ε x₀).trans (hw x₀ k).symm) with h3 | h3
    · have h4 : k ∈ {k | IsSolution Γ w ε k} := fun x ↦ by
        by_cases hx : x = x₀
        exacts [hx ▸ h3, h2 x hx]
      have h5 : k ∉ {k | IsSolution Γ w₁ ε k} := fun h6 ↦ hne (by
        have h7 := h6 x₀
        rw [h3, h₀] at h7
        exact self_eq_neg.1 h7)
      rw [cut_apply_of_mem h4, cut_apply_of_notMem h5, add_zero]
    · have h4 : k ∈ {k | IsSolution Γ w₁ ε k} := fun x ↦ by
        by_cases hx : x = x₀
        exacts [hx ▸ h3.trans (h₀ k).symm, (h2 x hx).trans (h₁ x hx k).symm]
      have h5 : k ∉ {k | IsSolution Γ w ε k} := fun h6 ↦ hne (by
        have h7 := h6 x₀
        rw [h3] at h7
        exact self_eq_neg.1 h7.symm)
      rw [cut_apply_of_mem h4, cut_apply_of_notMem h5, zero_add]
  · have h2 : k ∉ {k | IsSolution Γ w ε k} := fun h3 ↦
      h (isSolution_freeParity_iff.2 fun x _ ↦ h3 x)
    have h3 : k ∉ {k | IsSolution Γ w₁ ε k} := fun h3 ↦
      h (isSolution_freeParity_iff.2 fun x hx ↦ (h3 x).trans (h₁ x hx k))
    rw [cut_apply_of_notMem h, cut_apply_of_notMem h2, cut_apply_of_notMem h3, add_zero]

/-- **A term that is dressed by the same operators for both signs at `x₀`** is dressed without a
condition at `x₀`. -/
theorem IsDressed.freeParity [Fintype S] [DecidableEq S] [DecidableEq F] {R Z : Finset F}
    {X X' Y Y' : Module.End ℂ ((S → α) →₀ ℂ)} (hw : ∀ x k, w x k * w x k = 1)
    (h₁ : ∀ x, x ≠ x₀ → ∀ k, w₁ x k = w x k) (h₀ : ∀ k, w₁ x₀ k = -w x₀ k)
    (h : IsDressed Γ w R Z X X' Y Y') (h' : IsDressed Γ w₁ R Z X X' Y Y') :
    IsDressed Γ (freeParity x₀ w) R Z X X' Y Y' where
  shifts := h.shifts.freeParity
  shifts_adjoint := h.shifts_adjoint.freeParity
  shifts_term := h.shifts_term.freeParity
  shifts_term_adjoint := h.shifts_term_adjoint.freeParity
  eq ε ψ := by
    rw [cut_isSolution_freeParity hw h₁ h₀, map_add, map_add, smul_add, h.eq, h'.eq]
  eq_adjoint ε ψ := by
    rw [cut_isSolution_freeParity hw h₁ h₀, map_add, map_add, smul_add, h.eq_adjoint,
      h'.eq_adjoint]

/-! ### The conditions -/

variable [Fintype S] [DecidableEq S] [DecidableEq F] {M : Type*} [AddCommGroup M] [Module ℂ M]
  {B : Module.Basis α ℂ M} {I Q : Type*} {pos : S → P} {plaq : Q → Σ x : P, Γ.Path x x} {o : α}
  {𝒜 : I → Set (Module.End ℂ ((S → α) →₀ ℂ) × (S → Module.End ℂ M))}

local notation "𝐂" => configBasisL2 (S ⊕ F) (α × Bool)

omit [Fintype S] [DecidableEq S] [DecidableEq F] in
/-- The Gauss law at `x₀` follows from the others. -/
theorem gaussEnd_freeParity_fixed (hw : ∀ x k, w x k * w x k = 1)
    {φ : ConfigL2 (S ⊕ F) (α × Bool)}
    (h : ∀ x, x ≠ x₀ → extendL2 𝐂 (gaussEnd Γ (freeParity x₀ w) x) φ = φ) (x : P) :
    extendL2 𝐂 (gaussEnd Γ (freeParity x₀ w) x) φ = φ := by
  by_cases hx : x = x₀
  swap
  · exact h x hx
  have h2 := fun x ↦ extendL2_diagonalEnd_eq_iff (B := 𝐂)
    (gaussSign_mul_self (Γ := Γ) (S := S) (α := α) (freeParity_mul_self (x₀ := x₀) hw) x) φ
  refine (h2 x).2 fun K hK ↦ ?_
  subst hx
  by_contra h0
  refine hK ?_
  have h3 : ∀ y, y ≠ x → gaussSign Γ (PositionParity.freeParity x w) y K = 1 := fun y hy ↦ by
    by_contra h4
    exact h0 ((h2 y).1 (h y hy) K h4)
  rw [gaussSign, freeParity_self, vertexSign_eq_prod_erase, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun y hy ↦ ?_
  have h4 := h3 y (Finset.ne_of_mem_erase hy)
  rwa [gaussSign, freeParity_of_ne (Finset.ne_of_mem_erase hy)] at h4

theorem siteParity_mul_self {σ : P → ℂ} (hσ : ∀ x, σ x * σ x = 1) {q : S → α → ℂ}
    (hq : ∀ s a, q s a * q s a = 1) (pos : S → P) (x : P) (k : S → α) :
    siteParity σ pos q x k * siteParity σ pos q x k = 1 := by
  have h1 : (∏ s, if pos s = x then q s (k s) else 1) *
      ∏ s, (if pos s = x then q s (k s) else 1) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun s _ ↦ by split_ifs; exacts [hq _ _, one_mul 1]
  rw [siteParity]
  linear_combination (∏ s, if pos s = x then q s (k s) else 1) *
    (∏ s, if pos s = x then q s (k s) else 1) * hσ x + h1

omit [Fintype S] [DecidableEq S] [DecidableEq F] in
theorem gaussEnd_freeParity_of_ne {x : P} (hx : x ≠ x₀) :
    gaussEnd Γ (freeParity x₀ w) x = gaussEnd Γ w x := by
  have h1 : gaussSign Γ (PositionParity.freeParity x₀ w) x = gaussSign Γ w x := funext fun K ↦ by
    rw [gaussSign, gaussSign, freeParity_of_ne hx]
  rw [gaussEnd, gaussEnd, h1]

/-- The Gauss laws as conditions of the family. -/
theorem forall_gaussPairs_freeParity_iff {σ : P → ℂ} (hσ : ∀ x, σ x * σ x = 1) {q : S → α → ℂ}
    (hq : ∀ s a, q s a * q s a = 1) (hedge : ∀ x, ∃ f, Γ.src f = x ∨ Γ.dst f = x)
    {φ : ConfigL2 (S ⊕ F) (α × Bool)} :
    (∀ x, ∀ a ∈ unitaryPairs B (gaussEnd Γ (freeParity x₀ (siteParity σ pos q)) x)
        (gaussSitesAt Γ pos x), extendL2 𝐂 a.1 φ = φ) ↔
      ∀ x, extendL2 𝐂 (gaussEnd Γ (freeParity x₀ (siteParity σ pos q)) (id x)) φ = φ := by
  refine ⟨fun h ↦ gaussEnd_freeParity_fixed (siteParity_mul_self hσ hq pos) fun x hx ↦ ?_,
    fun h x a ha ↦ by rw [ha.1]; exact h x⟩
  have h2 := gaussEnd_freeParity_of_ne (Γ := Γ) (w := siteParity σ pos q) hx
  refine (forall_unitaryPairs_iff (B := B) (T := gaussSitesAt Γ pos x) ?_ φ).1 (h x)
  rw [h2]
  exact exists_gaussFactors (B := B) (pos := pos) hσ hq (hedge x).choose_spec

/-- **The states without strings are those that the family fixes**, without a condition at `x₀`. -/
theorem mem_dressedSubspace_freeParity_iff {σ : P → ℂ} (hσ : ∀ x, σ x * σ x = 1) {q : S → α → ℂ}
    (hq : ∀ s a, q s a * q s a = 1) (hb₀ : ∀ i, ∀ a ∈ 𝒜 i, IsL2Bounded (configBasisL2 S α) a.1 1)
    (hplaq : ∀ p, ∃ f, pathBits (plaq p).2 f = true) (hedge : ∀ x, ∃ f, Γ.src f = x ∨ Γ.dst f = x)
    {φ : ConfigL2 (S ⊕ F) (α × Bool)} :
    φ ∈ dressedSubspace Γ (freeParity x₀ (siteParity σ pos q)) o plaq
        (fun a : Σ i, ↥(𝒜 i) ↦ extendL2 𝐂 (liftEnd F a.2.val.1)) ↔
      ∀ v, ∀ a ∈ enlargedFamily B Γ (freeParity x₀ (siteParity σ pos q)) o pos plaq 𝒜 v,
        extendL2 𝐂 a.1 φ = φ := by
  choose fp hfp using hplaq
  rw [mem_dressedSubspace_iff_fixed (N := P) (nx := id) hfp
    (freeParity_mul_self (siteParity_mul_self hσ hq pos)) (fun x h ↦ absurd rfl (h x))
    fun a ↦ commute_liftEnd_dress zero_le_one
      (hb₀ a.1 _ a.2.property)]
  rw [forall_enlargedFamily_iff (pr := fun X ↦ extendL2 𝐂 X φ = φ),
    forall_congr' fun y ↦ forall_unitaryPairs_iff (exists_idleFactors (B := B) o y) φ,
    forall_congr' fun p ↦ forall_unitaryPairs_iff
      (exists_fluxFactors (S := S) (B := B) (plaq p).2 (hfp p)) φ]
  rw [forall_gaussPairs_freeParity_iff hσ hq hedge]
  generalize (∀ y, extendL2 𝐂 (idleEnd o y) φ = φ) = p₁
  tauto

end PositionParity

end LGT

end
