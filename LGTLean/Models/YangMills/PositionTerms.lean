/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.LocalHopping
import LGTLean.Models.YangMills.FermionTerms
import LGTLean.Models.YangMills.SignStates
import LGTLean.Reduction.EdgeDressing
import LGTLean.Reduction.PositionParityEntropy

/-!
# The terms of a gauge theory with fermions, with a `ℤ₂` field on a graph of positions

Let the links and the vertices of a lattice have positions, let `Γ` be a graph with a linear order
of the positions, and let the vertices be ordered by their positions, with any order at a position.
The parity at a position `x` is `σ_x` times the product of the parities of the fermions at `x`
(`LGT.YangMills.MatterSites.positionParity`).

* `LGT.PositionParity.IsDressed`: a term `X`, `X'` of the Hamiltonian is, on the functions that
  obey the Gauss law of the auxiliary field, a term `Y`, `Y'` made of operators on single sites, up
  to the sign that the dressing absorbs. Then the dressed term acts on `W J ψ` as the original one
  acts on `ψ` (`LGT.PositionParity.IsDressed.hermitianTerm_dress_lift`).
* `LGT.YangMills.MatterSites.isDressed_of_commute`: a term that commutes with the parities, such as
  a Wilson loop or a mass, needs no dressing.
* `LGT.YangMills.MatterSites.exists_isDressed_hopping`: **the hopping terms**, with their strings,
  over a link between two neighbouring positions or inside one position. The group does not need an
  element that acts as the parity of the fermions.
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff
open scoped lp InnerProductSpace TensorProduct

noncomputable section

namespace LGT

namespace PositionParity

open YangMills.MatterSites

variable {S α P F : Type*} [Fintype S] [DecidableEq S] [Fintype F] [DecidableEq F]
  [LinearOrder P] [Fintype P]

/-- **A term that the flips `R` and the signs `Z` of edges dress.** `X` and `X'` change the parities
at the boundary of `R`, and on the functions that obey the Gauss law with `ε` they are `χ_ε Y` and
`χ_ε Y'`, `χ_ε = W(ε + R) W(ε) ∏_{g ∈ Z} (-1)^{ε_g}`, up to the sign of the adjoint of the edge
operator. -/
structure IsDressed (Γ : Lattice P F) (w : P → (S → α) → ℂ) (R Z : Finset F)
    (X X' Y Y' : Module.End ℂ ((S → α) →₀ ℂ)) : Prop where
  /-- The change of the parities. -/
  shifts : ShiftsParity Γ w (bitsOf R) (extendL2 (configBasisL2 S α) X)
  /-- The change of the parities, for the adjoint. -/
  shifts_adjoint : ShiftsParity Γ w (bitsOf R) (extendL2 (configBasisL2 S α) X')
  /-- The change of the parities by `Y`. -/
  shifts_term : ShiftsParity Γ w (bitsOf R) (extendL2 (configBasisL2 S α) Y)
  /-- The change of the parities by `Y'`. -/
  shifts_term_adjoint : ShiftsParity Γ w (bitsOf R) (extendL2 (configBasisL2 S α) Y')
  /-- The term. -/
  eq : ∀ ε ψ, extendL2 (configBasisL2 S α) X (cut {k | IsSolution Γ w ε k} ψ) =
    (edgeSign Γ (addBits ε (bitsOf R)) * edgeSign Γ ε * ∏ g ∈ Z, bitSign (ε g)) •
      extendL2 (configBasisL2 S α) Y (cut {k | IsSolution Γ w ε k} ψ)
  /-- The adjoint. -/
  eq_adjoint : ∀ ε ψ, extendL2 (configBasisL2 S α) X' (cut {k | IsSolution Γ w ε k} ψ) =
    (edgeSign Γ (addBits ε (bitsOf R)) * edgeSign Γ ε * ∏ g ∈ Z, bitSign (ε g)) •
      extendL2 (configBasisL2 S α) ((∏ f, if bitsOf R f && bitsOf Z f then (-1 : ℂ) else 1) • Y')
        (cut {k | IsSolution Γ w ε k} ψ)

/-- **The dressed term** acts on `W J ψ` as the original one acts on `ψ`. -/
theorem IsDressed.hermitianTerm_dress_lift {Γ : Lattice P F} {w : P → (S → α) → ℂ}
    {R Z : Finset F} {X X' Y Y' : Module.End ℂ ((S → α) →₀ ℂ)} (h : IsDressed Γ w R Z X X' Y Y')
    {o : α} {f : α → ℕ} {A : Finset S} {C C' : ℝ} {N : ℕ} (hY : IsSiteTerm f A Y Y' C N)
    (hX : IsL2Bounded (configBasisL2 S α) X C') (hX' : IsL2Bounded (configBasisL2 S α) X' C')
    (z : ℂ) (ψ : ConfigL2 S α) :
    hermitianTerm z (liftEnd F Y * edgeEnd S α R Z) (liftEnd F Y' * edgeEndAdjoint S α R Z)
      (dress Γ (lift Γ w o ψ)) = dress Γ (lift Γ w o (hermitianTerm z X X' ψ)) := by
  set s : ℂ := ∏ f, if bitsOf R f && bitsOf Z f then (-1 : ℂ) else 1 with hs
  have hd := isSiteTerm_dressedEnd (F := F) (R := R) (Z := Z) hY
  have h1 : liftEnd F Y' * edgeEndAdjoint S α R Z = liftEnd F (s • Y') * edgeEnd S α R Z := by
    rw [edgeEndAdjoint, liftEnd_smul, smul_mul_assoc, mul_smul_comm]
  have hs1 : ‖s‖ = 1 := norm_prod_sign_eq_one _ _
  have hY' : IsL2Bounded (configBasisL2 S α) (s • Y') C :=
    (hY.isL2Bounded_adjoint.smul s).mono (by rw [hs1, one_mul])
  have h2 := dressedEnd_dress_lift (o := o) hY.nonneg hY.isL2Bounded h.shifts h.eq ψ
  have h3 := dressedEnd_dress_lift (o := o) hY.nonneg hY' h.shifts_adjoint h.eq_adjoint ψ
  rw [← h1] at h3
  have h4 : ∀ {β : Type _} {U U' : Module.End ℂ ((β → α × Bool) →₀ ℂ)} {c c' : ℝ},
      IsL2Bounded (configBasisL2 β (α × Bool)) U c →
      IsL2Bounded (configBasisL2 β (α × Bool)) U' c' →
      ∀ φ, extendL2 (configBasisL2 β (α × Bool)) (z • U + star z • U') φ =
        z • extendL2 (configBasisL2 β (α × Bool)) U φ +
          star z • extendL2 (configBasisL2 β (α × Bool)) U' φ := fun hU hU' φ ↦ by
    rw [extendL2_add (hU.smul z) (hU'.smul (star z)), extendL2_smul hU, extendL2_smul hU']
    rfl
  have h5 : hermitianTerm z X X' ψ = z • extendL2 (configBasisL2 S α) X ψ +
      star z • extendL2 (configBasisL2 S α) X' ψ := by
    rw [hermitianTerm, extendL2_add (hX.smul z) (hX'.smul (star z)), extendL2_smul hX,
      extendL2_smul hX']
    rfl
  rw [h5, map_add, map_add, map_smul, map_smul, map_smul, map_smul, ← h2, ← h3]
  exact h4 hd.isL2Bounded hd.isL2Bounded_adjoint _

omit [Fintype S] [DecidableEq S] [DecidableEq F] [Fintype P] in
/-- **The change of the parities** from a commutation relation with diagonal operators. -/
theorem shiftsParity_of_mul {Γ : Lattice P F} {w : P → (S → α) → ℂ} {δ : F → Bool} {σ : P → ℂ}
    {Q : P → Module.End ℂ ((S → α) →₀ ℂ)} {q : P → (S → α) → ℂ}
    (hQ : ∀ x k, Q x (configBasisL2 S α k) = q x k • configBasisL2 S α k)
    (hw : ∀ x k, w x k = σ x * q x k) {X : Module.End ℂ ((S → α) →₀ ℂ)} {C : ℝ}
    (hX : IsL2Bounded (configBasisL2 S α) X C)
    (h : ∀ x, Q x * X = vertexSign Γ δ x • (X * Q x)) :
    ShiftsParity Γ w δ (extendL2 (configBasisL2 S α) X) := by
  classical
  intro k j hj x
  rw [← toL2_configBasisL2, extendL2_toL2 hX, toL2_apply] at hj
  set B := configBasisL2 S α with hB
  have h1 : Q x = diagonalEnd B (q x) := B.ext fun k ↦ by rw [hQ, diagonalEnd_basis]
  have h2 := congrArg (fun U : Module.End ℂ _ ↦ B.repr (U (B k)) j) (h x)
  simp only [mul_apply_eq_comp, LinearMap.smul_apply, hQ, map_smul, Finsupp.smul_apply,
    smul_eq_mul] at h2
  rw [h1, repr_diagonalEnd] at h2
  have h3 : q x j = vertexSign Γ δ x * q x k := mul_right_cancel₀ hj (by rw [h2]; ring)
  rw [hw, hw, h3]
  ring

end PositionParity

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem PositionParity

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E P F : Type*}
  [LinearOrder V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype F] [DecidableEq F]
  [LinearOrder P] [Fintype P] {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm}
  {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm}
  {q : V → m → ℂ}

local notation "𝐒" => siteSystem b bm Λ matter

local notation "𝐁" => configBasisL2 (E ⊕ V) (κ × m)

/-! ### The parities of the positions -/

/-- The sign of a site: one for a link, and the parity of the fermions for a vertex. -/
def siteSign (E κ : Type*) (q : V → m → ℂ) : E ⊕ V → κ × m → ℂ :=
  Sum.elim (fun _ _ ↦ 1) fun v a ↦ q v a.2

/-- **The parity at a position**, times the constant `σ_x`. -/
def positionParity (κ : Type*) (σ : P → ℂ) (pos : E ⊕ V → P) (q : V → m → ℂ) (x : P)
    (k : E ⊕ V → κ × m) : ℂ :=
  PositionParity.siteParity σ pos (siteSign E κ q) x k

/-- The vertices with positions in a set. -/
def verticesAt (pos : E ⊕ V → P) (A : Finset P) : Finset V :=
  Finset.univ.filter fun v ↦ pos (.inr v) ∈ A

omit [LinearOrder V] [DecidableEq E] [Fintype P] in
theorem prod_positionParity {σ : P → ℂ} (hσ : ∀ x, σ x * σ x = 1) (pos : E ⊕ V → P) (A : Finset P)
    (k : E ⊕ V → κ × m) : ∏ v ∈ verticesAt pos A, q v (k (.inr v)).2 =
      (∏ x ∈ A, σ x) * ∏ x ∈ A, positionParity κ σ pos q x k := by
  have h1 : ∀ x, positionParity κ σ pos q x k =
      σ x * ∏ v, if pos (.inr v) = x then q v (k (.inr v)).2 else 1 := fun x ↦ by
    rw [positionParity, PositionParity.siteParity, Fintype.prod_sum_type]
    simp [siteSign]
  have h2 : (∏ x ∈ A, σ x) * ∏ x ∈ A, σ x = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun x _ ↦ hσ x
  rw [Finset.prod_congr rfl fun x _ ↦ h1 x, Finset.prod_mul_distrib, ← mul_assoc, h2, one_mul,
    Finset.prod_comm, verticesAt, Finset.prod_filter]
  exact Finset.prod_congr rfl fun v _ ↦ by rw [Finset.prod_ite_eq]

variable (hF : IsFermionMatter bm matter τ q)

include hF

omit [Fintype V] [Fintype E] in
/-- A string is diagonal. -/
theorem jwStringOn_basis (s : Finset V) (k : E ⊕ V → κ × m) :
    (𝐒).jwStringOn τ s (𝐁 k) = (∏ v ∈ s, q v (k (.inr v)).2) • 𝐁 k := by
  induction s using Finset.induction_on with
  | empty => rw [jwStringOn_empty, Finset.prod_empty, one_smul]; rfl
  | insert v s hv ih =>
    have h0 : (𝐒).matterEmb v (τ v) (𝐁 k) = q v (k (.inr v)).2 • 𝐁 k :=
      matterAlg_basis hF.string_apply v k
    rw [Finset.insert_eq, (𝐒).jwStringOn_union _ (Finset.disjoint_singleton_left.2 hv),
      jwStringOn_singleton, mul_apply_eq_comp, ih, map_smul, h0, smul_smul, ← Finset.insert_eq,
      Finset.prod_insert hv, mul_comm]

/-- The string over the vertices at a position, on a configuration. -/
theorem string_position_basis {σ : P → ℂ} (hσ : ∀ x, σ x * σ x = 1) (pos : E ⊕ V → P) (x : P)
    (k : E ⊕ V → κ × m) : (𝐒).jwStringOn τ (verticesAt pos {x}) (𝐁 k) =
      (σ x * positionParity κ σ pos q x k) • 𝐁 k := by
  rw [jwStringOn_basis hF, prod_positionParity hσ, Finset.prod_singleton,
    Finset.prod_singleton]

/-- **A term that commutes with the strings** needs no dressing. -/
theorem isDressed_of_commute {Γ : Lattice P F} {σ : P → ℂ} (hσ : ∀ x, σ x * σ x = 1)
    {pos : E ⊕ V → P} {X X' : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)} {C C' : ℝ}
    (hX : IsL2Bounded 𝐁 X C) (hX' : IsL2Bounded 𝐁 X' C')
    (h : ∀ s, Commute ((𝐒).jwStringOn τ s) X) (h' : ∀ s, Commute ((𝐒).jwStringOn τ s) X') :
    IsDressed Γ (positionParity κ σ pos q) ∅ ∅ X X' X X' := by
  have h0 : bitsOf (∅ : Finset F) = fun _ ↦ false := funext fun f ↦ by simp [bitsOf]
  have hs : ∀ {X : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)} {C : ℝ}, IsL2Bounded 𝐁 X C →
      (∀ s, Commute ((𝐒).jwStringOn τ s) X) →
        ShiftsParity Γ (positionParity κ σ pos q) (bitsOf ∅) (extendL2 𝐁 X) := fun hX h ↦
    shiftsParity_of_mul (string_position_basis hF hσ pos)
      (fun x k ↦ by rw [← mul_assoc, hσ, one_mul]) hX fun x ↦ by
        rw [h0, vertexSign_zero, one_smul]
        exact (h _).eq
  have h1 : ∀ ε : F → Bool, edgeSign Γ (addBits ε (bitsOf ∅)) * edgeSign Γ ε *
      ∏ g ∈ (∅ : Finset F), bitSign (ε g) = 1 := fun ε ↦ by
    rw [h0, addBits_zero, edgeSign_mul_self, Finset.prod_empty, one_mul]
  refine ⟨hs hX h, hs hX' h', hs hX h, hs hX' h', fun ε ψ ↦ by rw [h1, one_smul], fun ε ψ ↦ ?_⟩
  have h2 : (∏ f : F, if bitsOf ∅ f && bitsOf ∅ f then (-1 : ℂ) else 1) = 1 :=
    Finset.prod_eq_one fun f _ ↦ by simp [bitsOf]
  rw [h1, one_smul, h2, one_smul]

/-- **A term times a string over a part of its vertices** is a term made of operators on single
sites. -/
theorem isSiteTerm_mul_jwStringOn {f : κ × m → ℕ} {A : Finset (E ⊕ V)}
    {X X' : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)} {C : ℝ} {N : ℕ}
    (h : IsSiteTerm f A X X' C N) (J : Finset V) {u : ℂ} (hu : ‖u‖ ≤ 1)
    (hc : (𝐒).jwStringOn τ J * X' = u • (X' * (𝐒).jwStringOn τ J)) :
    IsSiteTerm f (A ∪ J.map Function.Embedding.inr) (X * (𝐒).jwStringOn τ J)
      (u • (X' * (𝐒).jwStringOn τ J)) C N := by
  have hτ2 : ∀ v, τ v * τ v = 1 := fun v ↦ (hF.string v).mul_self
  have hins : ∀ {v : V} {J : Finset V}, v ∉ J → (𝐒).jwStringOn τ (insert v J) =
      (𝐒).jwStringOn τ J * (𝐒).matterEmb v (τ v) := fun {v J} hv ↦ by
    rw [Finset.insert_eq, (𝐒).jwStringOn_union _ (Finset.disjoint_singleton_left.2 hv),
      jwStringOn_singleton]
    exact ((𝐒).commute_jwStringOn_matterEmb τ hv (τ v)).eq.symm
  have hv : ∀ v, IsAdjoint 𝐁 ((𝐒).matterEmb v (τ v)) ((𝐒).matterEmb v (τ v)) := fun v ↦
    isAdjoint_matterAlg v (hF.isAdjoint_string v)
  have ha : ∀ J, IsAdjoint 𝐁 ((𝐒).jwStringOn τ J) ((𝐒).jwStringOn τ J) := fun J ↦ by
    induction J using Finset.induction_on with
    | empty => rw [jwStringOn_empty]; exact .one
    | insert v J hvJ ih =>
      have h1 := ih.mul (hv v)
      rwa [← ((𝐒).commute_jwStringOn_matterEmb τ hvJ (τ v)).eq, ← hins hvJ] at h1
  have hb : IsL2Bounded 𝐁 ((𝐒).jwStringOn τ J) 1 :=
    (HasDefect.of_involution (ha J) ((𝐒).jwStringOn_mul_self τ hτ2 J)).isL2Bounded
  -- the products
  have hp : ∀ {Y : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)}, IsProductSum A Y N → ∀ J₀ ⊆ J,
      IsProductSum (A ∪ J.map Function.Embedding.inr) (Y * (𝐒).jwStringOn τ J₀) N := by
    intro Y hY J₀
    induction J₀ using Finset.induction_on with
    | empty =>
      intro _
      rw [jwStringOn_empty, mul_one]
      exact hY.mono Finset.subset_union_left le_rfl
    | insert v J₀ hvJ ih =>
      intro hJ
      rw [hins hvJ, ← mul_assoc]
      have h1 : HasDefect (b.tensorProduct bm) ((τ v).lTensor (Space D))
          ((τ v).lTensor (Space D)) := .of_involution (hF.isAdjoint_string v).lTensor (by
        have h2 := congrArg (Module.End.lTensorAlgHom ℂ Mm (Space D)) (hτ2 v)
        rwa [map_mul, map_one] at h2)
      exact (ih fun w hw ↦ hJ (Finset.mem_insert_of_mem hw)).mul_siteAction
        (b := b.tensorProduct bm) (x := .inr v) (Finset.mem_union_right _
          (Finset.mem_map_of_mem _ (hJ (Finset.mem_insert_self v J₀)))) h1
  -- the heights
  have hr : ∀ s, RaisesBy 𝐁 (fun k ↦ f (k s)) 0 ((𝐒).jwStringOn τ J) := fun s k j hj ↦ by
    classical
    rw [jwStringOn_basis hF, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul] at hj
    rw [(ite_ne_right_iff.1 (right_ne_zero_of_mul hj)).1]
    exact le_rfl
  exact
    { isAdjoint := by
        have h1 := h.isAdjoint.mul (ha J)
        rwa [hc] at h1
      nonneg := h.nonneg
      isL2Bounded := (h.isL2Bounded.mul h.nonneg hb).mono (mul_one C).le
      products := hp h.products J subset_rfl
      products_adjoint := (hp h.products_adjoint J subset_rfl).smul hu
      raisesBy := fun s ↦ (h.raisesBy s).mul (hr s)
      raisesBy_adjoint := fun s ↦ ((h.raisesBy_adjoint s).mul (hr s)).smul u }

omit hF [LinearOrder V] [DecidableEq E] in
/-- The adjoint is unique. -/
theorem _root_.ManyBody.IsAdjoint.eq_of_isAdjoint {X M : Type*} [AddCommGroup M] [Module ℂ M]
    {B : Module.Basis X ℂ M} {T T₁ T₂ : Module.End ℂ M} (h₁ : IsAdjoint B T T₁)
    (h₂ : IsAdjoint B T T₂) : T₁ = T₂ :=
  B.ext fun l ↦ B.repr.injective (Finsupp.ext fun k ↦
    (isAdjoint_iff.1 h₁ k l).symm.trans (isAdjoint_iff.1 h₂ k l))

omit hF [LinearOrder V] [DecidableEq E] in
/-- A multiple of a term by a number of modulus at most one. -/
theorem _root_.LGT.LocalCutoff.IsSiteTerm.smul_of_norm_le {𝔼 X : Type*} [Fintype 𝔼] {f : X → ℕ}
    {A : Finset 𝔼} {Y Y' : Module.End ℂ ((𝔼 → X) →₀ ℂ)} {C : ℝ} {N : ℕ}
    (h : IsSiteTerm f A Y Y' C N) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    IsSiteTerm f A (c • Y) (star c • Y') C N where
  isAdjoint := h.isAdjoint.smul c
  nonneg := h.nonneg
  isL2Bounded := (h.isL2Bounded.smul c).mono (mul_le_of_le_one_left h.nonneg hc)
  products := h.products.smul hc
  products_adjoint := h.products_adjoint.smul (by rwa [norm_star])
  raisesBy s := (h.raisesBy s).smul c
  raisesBy_adjoint s := (h.raisesBy_adjoint s).smul (star c)

/-! ### The hopping terms -/

/-- The vertices whose parities remain in the hopping term of a link: the symmetric difference of
the interval between its two ends and the vertices at the positions between those of the ends. -/
def hopString (Λ : Lattice V E) (pos : E ⊕ V → P) (e : E) : Finset V :=
  symmDiff (Finset.univ.filter fun l ↦ min (Λ.src e) (Λ.dst e) ≤ l ∧ l < max (Λ.src e) (Λ.dst e))
    (Finset.univ.filter fun l ↦ min (pos (.inr (Λ.src e))) (pos (.inr (Λ.dst e))) ≤ pos (.inr l) ∧
      pos (.inr l) < max (pos (.inr (Λ.src e))) (pos (.inr (Λ.dst e))))

/-- **The edge of a link**: `R` is empty if the two ends of the link have the same position, and
otherwise it consists of an edge between the two positions. -/
def IsEdgeOf (Γ : Lattice P F) (Λ : Lattice V E) (pos : E ⊕ V → P) (e : E) (R : Finset F) : Prop :=
  (R = ∅ ∧ pos (.inr (Λ.src e)) = pos (.inr (Λ.dst e))) ∨
    ∃ f, R = {f} ∧ pos (.inr (Λ.src e)) ≠ pos (.inr (Λ.dst e)) ∧
      ((Γ.src f = pos (.inr (Λ.src e)) ∧ Γ.dst f = pos (.inr (Λ.dst e))) ∨
        (Γ.src f = pos (.inr (Λ.dst e)) ∧ Γ.dst f = pos (.inr (Λ.src e))))

omit hF [DecidableEq E] [Fintype E] in
/-- **The vertices of `hopString` have the positions of the two ends**, if the vertices are ordered
by their positions, with any order at a position. -/
theorem pos_eq_of_mem_hopString {pos : E ⊕ V → P}
    (hpos : ∀ v w, pos (.inr v) < pos (.inr w) → v < w) {e : E} {l : V}
    (hl : l ∈ hopString Λ pos e) :
    pos (.inr l) = pos (.inr (Λ.src e)) ∨ pos (.inr l) = pos (.inr (Λ.dst e)) :=
  mem_symmDiff_interval (pos := fun v ↦ pos (.inr v)) hpos hl

/-- **The hopping terms of fermions are dressed.** The hopping term over a link, with its strings,
is dressed by the flip of the edge between the positions of its ends and the signs of the edges that
touch it. What remains is the hopping term without strings times the parities of the vertices in
`hopString`. The theorem holds for every order of the vertices; the order by positions is needed for
the locality only (`LGT.YangMills.MatterSites.pos_eq_of_mem_hopString`).

The operators are the same for all constants `σ` that agree with `σ₀` at all positions except the
last one. -/
theorem exists_isDressed_hopping_of_agree {Γ : Lattice P F} {σ₀ : P → ℂ}
    (hσ₀ : ∀ x, σ₀ x * σ₀ x = 1) {pos : E ⊕ V → P} {f₀ : κ → ℕ}
    (hU : IsUnitaryLink b f₀ (linkU D) (linkUrev D)) {e : E} (he : Λ.src e ≠ Λ.dst e)
    {R : Finset F} (hR : IsEdgeOf Γ Λ pos e R) :
    ∃ c c' : ℂ, c * c = 1 ∧ c' * c' = 1 ∧
      (∀ σ : P → ℂ, (∀ x, σ x * σ x = 1) → (∀ x y, x < y → σ x = σ₀ x) →
        IsDressed Γ (positionParity κ σ pos q) R (R.biUnion Γ.dressing)
          ((𝐒).fermionHopping τ (.forward e (.nil _)))
          ((𝐒).fermionHopping τ (.backward e (.nil _)))
          (c • ((𝐒).hopping (.forward e (.nil _)) * (𝐒).jwStringOn τ (hopString Λ pos e)))
          (c' • ((𝐒).hopping (.backward e (.nil _)) * (𝐒).jwStringOn τ (hopString Λ pos e)))) ∧
      IsSiteTerm (fun a : κ × m ↦ f₀ a.1)
        (hopSites Λ e ∪ (hopString Λ pos e).map Function.Embedding.inr)
        (c • ((𝐒).hopping (.forward e (.nil _)) * (𝐒).jwStringOn τ (hopString Λ pos e)))
        (c' • ((𝐒).hopping (.backward e (.nil _)) * (𝐒).jwStringOn τ (hopString Λ pos e)))
        (Fintype.card n) (Fintype.card n * Fintype.card n) := by
  classical
  have hτ2 : ∀ v, τ v * τ v = 1 := fun v ↦ (hF.string v).mul_self
  set x := Λ.src e with hx
  set y := Λ.dst e with hy
  set hf := (𝐒).hopping (.forward e (.nil _)) with hhf
  set hb := (𝐒).hopping (.backward e (.nil _)) with hhb
  set J := hopString Λ pos e with hJ
  set IP : Finset P := Finset.univ.filter fun z ↦
    min (pos (.inr x)) (pos (.inr y)) ≤ z ∧ z < max (pos (.inr x)) (pos (.inr y)) with hIP
  set A : Finset V := verticesAt pos IP with hA
  have hA' : A = Finset.univ.filter fun l ↦ min (pos (.inr x)) (pos (.inr y)) ≤ pos (.inr l) ∧
      pos (.inr l) < max (pos (.inr x)) (pos (.inr y)) := by
    ext l; simp [hA, hIP, verticesAt]
  set I : Finset V := Finset.univ.filter fun l ↦ min x y ≤ l ∧ l < max x y with hI
  have hJA : J = symmDiff I A := by rw [hA']; rfl
  set SJ := (𝐒).jwStringOn τ J with hSJ
  set SA := (𝐒).jwStringOn τ A with hSA
  have hAA : SA * SA = 1 := (𝐒).jwStringOn_mul_self τ hτ2 A
  have hSI : SJ * SA = (𝐒).jwStringOn τ I := by
    rw [hSJ, hJA, (𝐒).jwStringOn_symmDiff τ hτ2, mul_assoc, hAA, mul_one]
  -- the two hopping terms
  obtain ⟨c₁, hc₁, h1⟩ := (𝐒).exists_fermionHopping_eq_symmDiff τ hF.string he
    (.forward e (.nil _)) A
  obtain ⟨c₂, hc₂, h2⟩ := (𝐒).exists_fermionHopping_eq_symmDiff τ hF.string he.symm
    (.backward e (.nil _)) A
  rw [min_comm y, max_comm y] at h2
  change (𝐒).fermionHopping τ _ = c₁ • (hf * (𝐒).jwStringOn τ (symmDiff I A) * SA) at h1
  change (𝐒).fermionHopping τ _ = c₂ • (hb * (𝐒).jwStringOn τ (symmDiff I A) * SA) at h2
  rw [← hJA] at h1 h2
  -- signs
  have hsgn : ∀ (p : Prop) [Decidable p], (if p then (-1 : ℂ) else 1) * (if p then (-1 : ℂ) else 1)
      = 1 := fun p _ ↦ by split_ifs <;> norm_num
  have hreal : ∀ {c : ℂ}, c * c = 1 → star c = c := fun {c} hc ↦ by
    rcases mul_self_eq_one_iff.1 hc with h | h <;> rw [h] <;> simp
  let u : Finset V → ℂ := fun s ↦ (if x ∈ s then (-1 : ℂ) else 1) * if y ∈ s then (-1 : ℂ) else 1
  have hfs : ∀ s, (𝐒).jwStringOn τ s * hf = u s • (hf * (𝐒).jwStringOn τ s) := fun s ↦
    (𝐒).jwStringOn_mul_hopping τ hF.string (.forward e (.nil _)) s
  have hbs : ∀ s, (𝐒).jwStringOn τ s * hb = u s • (hb * (𝐒).jwStringOn τ s) := fun s ↦ by
    have h3 := (𝐒).jwStringOn_mul_hopping τ hF.string (.backward e (.nil _)) s
    rw [mul_comm] at h3
    exact h3
  have huI : u I = -1 := by
    simp only [u, hI, Finset.mem_filter, Finset.mem_univ, true_and, min_le_iff, lt_max_iff,
      le_refl, true_or, or_true, lt_irrefl, false_or, or_false]
    rcases lt_or_gt_of_ne he with h | h
    · rw [ite_eq_left h, ite_eq_right h.not_gt]; norm_num
    · rw [ite_eq_right h.not_gt, ite_eq_left h]; norm_num
  set s : ℂ := ∏ f, if bitsOf R f && bitsOf (R.biUnion Γ.dressing) f then (-1 : ℂ) else 1 with hs
  -- the two cases of the edge
  have hcase : s = u A ∧ (∀ z, vertexSign Γ (bitsOf R) z = u (verticesAt pos {z})) ∧
      ∀ (σ : P → ℂ) ε k, IsSolution Γ (positionParity κ σ pos q) ε k →
        ∏ z ∈ IP, positionParity κ σ pos q z k = edgeSign Γ (addBits ε (bitsOf R)) *
          edgeSign Γ ε * ∏ g ∈ R.biUnion Γ.dressing, bitSign (ε g) := by
    have huz : ∀ z, u (verticesAt pos {z}) = (if pos (.inr x) = z then (-1 : ℂ) else 1) *
        if pos (.inr y) = z then (-1 : ℂ) else 1 := fun z ↦ by simp [u, verticesAt]
    rcases hR with ⟨rfl, hxy⟩ | ⟨f, rfl, hxy, hf0⟩
    · have hIP0 : IP = ∅ := by
        rw [hIP]
        refine Finset.filter_eq_empty_iff.2 fun z _ h ↦ ?_
        rw [← hxy, min_self, max_self] at h
        exact h.1.not_gt h.2
      have h0 : bitsOf (∅ : Finset F) = fun _ ↦ false := funext fun f ↦ by simp [bitsOf]
      have hA0 : A = ∅ := by rw [hA, hIP0]; simp [verticesAt]
      refine ⟨?_, fun z ↦ ?_, fun σ ε k _ ↦ ?_⟩
      · rw [hs, hA0, h0]
        simp [u]
      · rw [h0, vertexSign_zero, huz, ← hxy, hsgn]
      · rw [hIP0, h0, addBits_zero, edgeSign_mul_self]
        simp
    · have hone : bitsOf ({f} : Finset F) = oneBit f := funext fun g ↦ by
        simp [bitsOf, oneBit]
      have hfne : Γ.src f ≠ Γ.dst f := by
        rcases hf0 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4]
        exacts [hxy, hxy.symm]
      have hint : Γ.interval f = IP := by
        rcases hf0 with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · rw [Lattice.interval, h3, h4]
        · rw [Lattice.interval, h3, h4, min_comm, max_comm]
      refine ⟨?_, fun z ↦ ?_, fun σ ε k hk ↦ ?_⟩
      · have h3 : s = -1 := by
          rw [hs, Finset.prod_eq_single f (fun g _ hg ↦ by simp [bitsOf, hg]) (by simp)]
          have h4 := Lattice.self_mem_dressing hfne
          simp [bitsOf, h4]
        rw [h3]
        have hmem : ∀ v, v ∈ A ↔ pos (.inr v) ∈ IP := fun v ↦ by simp [hA, verticesAt]
        simp only [u, hmem, hIP, Finset.mem_filter, Finset.mem_univ, true_and, min_le_iff,
          lt_max_iff, le_refl, true_or, or_true, lt_irrefl, false_or, or_false]
        rcases lt_or_gt_of_ne hxy with h | h
        · rw [ite_eq_left h, ite_eq_right h.not_gt]; norm_num
        · rw [ite_eq_right h.not_gt, ite_eq_left h]; norm_num
      · rw [hone, vertexSign_oneBit, huz]
        have h3 : ∀ a : P, bitSign (decide (z = a)) = if a = z then (-1 : ℂ) else 1 := fun a ↦ by
          by_cases h : z = a
          · simp [bitSign, h]
          · simp [bitSign, h, Ne.symm h]
        rw [h3, h3]
        rcases hf0 with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> rw [h4, h5]
        rw [mul_comm]
      · rw [← hint, edgeSign_mul_edgeSign hk f, hone, Finset.singleton_biUnion]
  obtain ⟨hsA, hvs, hsol⟩ := hcase
  have huA2 : u A * u A = 1 := by
    have h3 := hsgn (x ∈ A)
    have h4 := hsgn (y ∈ A)
    simp only [u]
    linear_combination ((if y ∈ A then (-1 : ℂ) else 1) * if y ∈ A then (-1 : ℂ) else 1) * h3 + h4
  -- the constant of the hopping term in the opposite direction
  have h0 := isSiteTerm_hopping (Λ := Λ) (bm := bm) (matter := matter) hU hF.unitary e he
  have hSIa : IsAdjoint 𝐁 ((𝐒).jwStringOn τ I) ((𝐒).jwStringOn τ I) :=
    (hF.isUnitary (Λ := Λ) hU).isAdjoint_jwStringOn I
  have hback : c₂ • (hb * SJ) = (-c₁) • (hb * SJ) := by
    have h3 : IsAdjoint 𝐁 (c₁ • (hf * SJ * SA)) (c₂ • (hb * SJ * SA)) := by
      rw [← h1, ← h2]
      exact (hF.isUnitary (Λ := Λ) hU).isAdjoint_fermionHopping (.forward e (.nil _))
    have h4 : IsAdjoint 𝐁 (c₁ • (hf * SJ * SA)) (star c₁ • ((𝐒).jwStringOn τ I * hb)) := by
      rw [mul_assoc, hSI]
      exact (h0.isAdjoint.mul hSIa).smul c₁
    have h5 := h3.eq_of_isAdjoint h4
    rw [hreal hc₁, hbs, huI, smul_smul, mul_neg_one, mul_assoc, hSI] at h5
    have h6 := congrArg (· * SA) h5
    simp only [smul_mul_assoc, mul_assoc] at h6
    rwa [← hSI, mul_assoc, hAA, mul_one] at h6
  have hbJ : SJ * hb = (-u A) • (hb * SJ) := by
    have h3 : SA * SJ = SJ * SA := (𝐒).commute_jwStringOn_jwStringOn _ _
    have h4 : SJ = (𝐒).jwStringOn τ I * SA := by rw [← hSI, mul_assoc, hAA, mul_one]
    conv_lhs => rw [h4]
    rw [mul_assoc, hbs, mul_smul_comm, ← mul_assoc, hbs, huI, smul_mul_assoc, smul_smul,
      mul_assoc hb, ← hSA, ← h4]
    congr 1
    ring
  -- the string over the positions between the ends, on the solutions of the Gauss law
  have hSAb : IsL2Bounded 𝐁 SA 1 := (HasDefect.of_involution
    ((hF.isUnitary (Λ := Λ) hU).isAdjoint_jwStringOn A) hAA).isL2Bounded
  set sσ : ℂ := ∏ z ∈ IP, σ₀ z with hsσ
  have hsσ2 : sσ * sσ = 1 := by
    rw [hsσ, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun z _ ↦ hσ₀ z
  have hc : c₁ * sσ * (c₁ * sσ) = 1 := by linear_combination sσ * sσ * hc₁ + hsσ2
  have hnorm : ‖c₁ * sσ‖ ≤ 1 := (norm_eq_one_of_mul_self hc).le
  have hnA : ‖-u A‖ ≤ 1 := by rw [norm_neg]; exact (norm_eq_one_of_mul_self huA2).le
  have hterm := isSiteTerm_mul_jwStringOn hF h0 J hnA hbJ
  have hterm' := hterm.smul_of_norm_le hnorm
  rw [hreal hc, smul_smul] at hterm'
  have hfb := hterm.isL2Bounded
  have hbb : IsL2Bounded 𝐁 (hb * SJ) (Fintype.card n * 1) := h0.isL2Bounded_adjoint.mul
    h0.nonneg (HasDefect.of_involution ((hF.isUnitary (Λ := Λ) hU).isAdjoint_jwStringOn J)
      ((𝐒).jwStringOn_mul_self τ hτ2 J)).isL2Bounded
  refine ⟨c₁ * sσ, c₁ * sσ * -u A, hc, by linear_combination u A * u A * hc + huA2,
    fun σ hσ hag ↦ ?_, hterm'⟩
  have hIPσ : ∏ z ∈ IP, σ z = sσ := Finset.prod_congr rfl fun z hz ↦
    hag z _ (Finset.mem_filter.1 hz).2.2
  have hstr : ∀ ε ψ, extendL2 𝐁 SA (cut {k | IsSolution Γ (positionParity κ σ pos q) ε k} ψ) =
      (sσ * (edgeSign Γ (addBits ε (bitsOf R)) * edgeSign Γ ε *
        ∏ g ∈ R.biUnion Γ.dressing, bitSign (ε g))) •
          cut {k | IsSolution Γ (positionParity κ σ pos q) ε k} ψ := fun ε ψ ↦ by
    refine lp.ext (funext fun k ↦ ?_)
    rw [extendL2_apply_of_eigen hSAb (jwStringOn_basis hF A), lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul]
    by_cases hk : k ∈ {k | IsSolution Γ (positionParity κ σ pos q) ε k}
    · rw [prod_positionParity hσ, hsol σ ε k hk, hIPσ]
    · rw [cut_apply_of_notMem hk, mul_zero, mul_zero]
  -- the change of the parities
  have hshift : ∀ {h X : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)} {c : ℂ} {C : ℝ},
      (∀ s, (𝐒).jwStringOn τ s * h = u s • (h * (𝐒).jwStringOn τ s)) →
      X = c • (h * SJ * SA) → IsL2Bounded 𝐁 X C →
      ShiftsParity Γ (positionParity κ σ pos q) (bitsOf R) (extendL2 𝐁 X) := by
    intro h X c C hh hX hXb
    refine shiftsParity_of_mul (string_position_basis (b := b) (Λ := Λ) hF hσ pos)
      (fun z k ↦ by rw [← mul_assoc, hσ, one_mul]) hXb fun z ↦ ?_
    have h3 : Commute ((𝐒).jwStringOn τ (verticesAt pos {z})) ((𝐒).jwStringOn τ I) :=
      (𝐒).commute_jwStringOn_jwStringOn _ _
    rw [hX, hvs, mul_assoc, hSI, mul_smul_comm, ← mul_assoc, hh, smul_mul_assoc, mul_assoc, h3.eq,
      smul_mul_assoc, smul_comm, mul_assoc]
  have hshift' : ∀ {h X : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)} {c : ℂ} {C : ℝ},
      (∀ s, (𝐒).jwStringOn τ s * h = u s • (h * (𝐒).jwStringOn τ s)) →
      X = c • (h * SJ) → IsL2Bounded 𝐁 X C →
      ShiftsParity Γ (positionParity κ σ pos q) (bitsOf R) (extendL2 𝐁 X) := by
    intro h X c C hh hX hXb
    refine shiftsParity_of_mul (string_position_basis (b := b) (Λ := Λ) hF hσ pos)
      (fun z k ↦ by rw [← mul_assoc, hσ, one_mul]) hXb fun z ↦ ?_
    have h3 : Commute ((𝐒).jwStringOn τ (verticesAt pos {z})) SJ :=
      (𝐒).commute_jwStringOn_jwStringOn _ _
    rw [hX, hvs, mul_smul_comm, ← mul_assoc, hh, smul_mul_assoc, mul_assoc, h3.eq,
      smul_mul_assoc, smul_comm, mul_assoc]
  have hFb := (hF.isUnitary (Λ := Λ) hU).isL2Bounded_fermionHopping (.forward e (.nil _))
  have hBb := (hF.isUnitary (Λ := Λ) hU).isL2Bounded_fermionHopping (.backward e (.nil _))
  -- the terms on the solutions of the Gauss law
  have happ : ∀ {h X : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)} {c : ℂ} {C : ℝ}, 0 ≤ C →
      IsL2Bounded 𝐁 (h * SJ) C → X = c • (h * SJ * SA) → ∀ ε ψ,
      extendL2 𝐁 X (cut {k | IsSolution Γ (positionParity κ σ pos q) ε k} ψ) =
        (edgeSign Γ (addBits ε (bitsOf R)) * edgeSign Γ ε *
          ∏ g ∈ R.biUnion Γ.dressing, bitSign (ε g)) • (c * sσ) • extendL2 𝐁 (h * SJ)
            (cut {k | IsSolution Γ (positionParity κ σ pos q) ε k} ψ) := by
    intro h X c C hC hb' hX ε ψ
    rw [hX, extendL2_smul (hb'.mul hC hSAb), extendL2_mul hC hb' hSAb, _root_.smul_apply,
      mul_apply_eq_comp, hstr, map_smul, smul_smul, smul_smul]
    congr 1
    ring
  refine ⟨hshift hfs h1 hFb, hshift hbs h2 hBb, hshift' hfs rfl hterm'.isL2Bounded,
      hshift' hbs rfl hterm'.isL2Bounded_adjoint, fun ε ψ ↦ ?_, fun ε ψ ↦ ?_⟩
  · rw [happ h0.nonneg hfb h1, extendL2_smul hfb]
    rfl
  · have h3 : (𝐒).fermionHopping τ (.backward e (.nil _)) = (-c₁) • (hb * SJ * SA) := by
      have h4 := congrArg (· * SA) hback
      simp only [smul_mul_assoc] at h4
      rw [h2, h4]
    have h5 : s • (c₁ * sσ * -u A) • (hb * SJ) = (-c₁ * sσ) • (hb * SJ) := by
      rw [smul_smul, hsA]
      congr 1
      linear_combination -(c₁ * sσ) * huA2
    rw [happ (by positivity) hbb h3, h5, extendL2_smul hbb]
    rfl

/-- **The hopping terms of fermions are dressed**, for one choice of the constants
(`LGT.YangMills.MatterSites.exists_isDressed_hopping_of_agree`). -/
theorem exists_isDressed_hopping {Γ : Lattice P F} {σ : P → ℂ} (hσ : ∀ x, σ x * σ x = 1)
    {pos : E ⊕ V → P} {f₀ : κ → ℕ}
    (hU : IsUnitaryLink b f₀ (linkU D) (linkUrev D)) {e : E} (he : Λ.src e ≠ Λ.dst e)
    {R : Finset F} (hR : IsEdgeOf Γ Λ pos e R) :
    ∃ c c' : ℂ, c * c = 1 ∧ c' * c' = 1 ∧
      IsDressed Γ (positionParity κ σ pos q) R (R.biUnion Γ.dressing)
        ((𝐒).fermionHopping τ (.forward e (.nil _))) ((𝐒).fermionHopping τ (.backward e (.nil _)))
        (c • ((𝐒).hopping (.forward e (.nil _)) * (𝐒).jwStringOn τ (hopString Λ pos e)))
        (c' • ((𝐒).hopping (.backward e (.nil _)) * (𝐒).jwStringOn τ (hopString Λ pos e))) ∧
      IsSiteTerm (fun a : κ × m ↦ f₀ a.1)
        (hopSites Λ e ∪ (hopString Λ pos e).map Function.Embedding.inr)
        (c • ((𝐒).hopping (.forward e (.nil _)) * (𝐒).jwStringOn τ (hopString Λ pos e)))
        (c' • ((𝐒).hopping (.backward e (.nil _)) * (𝐒).jwStringOn τ (hopString Λ pos e)))
        (Fintype.card n) (Fintype.card n * Fintype.card n) := by
  obtain ⟨c, c', h1, h2, h3, h4⟩ := exists_isDressed_hopping_of_agree hF hσ hU he hR
  exact ⟨c, c', h1, h2, h3 σ hσ fun _ _ _ ↦ rfl, h4⟩

end MatterSites

end YangMills

end LGT

end
