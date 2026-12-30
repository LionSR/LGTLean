/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.GaugeMatterAlgebra
import Mathlib.Logic.Equiv.Option

/-!
# Contractions of lines and matter fields

A product of entries of closed lines with insertions of electric fields and of components of
transported matter fields is contracted along a matching of its indices with each other and with
determinant tensors. The lines that close among themselves give Wilson loops, the others are
absorbed by the matter fields that they are contracted with; the matter fields are then paired to
strings or attached to junctions. The factors do not commute, but their order matters only by a
sign and terms with fewer fields. So the contraction is a polynomial in the loops, strings and
junctions up to terms with fewer fields (`LGT.GaugeMatterFields.sum_intertwiner_smul_factor_mem`).
-/

open Matrix

noncomputable section

namespace LGT

/-- The type `Option α ⊕ β` as `Option (α ⊕ β)`. -/
def optionSum (α β : Type*) : Option α ⊕ β ≃ Option (α ⊕ β) where
  toFun := Sum.elim (Option.map Sum.inl) (some ∘ Sum.inr)
  invFun := fun o ↦ o.elim (Sum.inl none) (Sum.map some id)
  left_inv := by rintro ((_ | a) | b) <;> rfl
  right_inv := by rintro (_ | (a | b)) <;> rfl

theorem sumElim_eq_optionSum {α β γ : Type*} (x₀ : γ) (x : α → γ) (c : β → γ)
    (j : Option α ⊕ β) :
    Sum.elim (fun o : Option α ↦ o.elim x₀ x) c j = (optionSum α β j).elim x₀ (Sum.elim x c) := by
  rcases j with (_ | a) | b <;> rfl

/-- The contraction of a tensor with a junction. -/
theorem sum_junction_smul {Ω I J 𝓜 : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [AddCommGroup 𝓜] [Module ℂ 𝓜] {k : ℕ}
    (σ : I ≃ J ⊕ (Fin k × Ω)) (t : (I → Ω) → (J → Ω) → 𝓜) :
    ∑ x : J → Ω, ∑ y : I → Ω, junction σ y x • t y x =
      ∑ x : J → Ω, ∑ e : Fin k × Ω → Ω, detTensors e • t (Sum.elim x e ∘ σ) x := by
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [junction, Matrix.of_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have : ∀ y : I → Ω, (∀ i, y i = Sum.elim x e (σ i)) ↔ y = Sum.elim x e ∘ σ := fun y ↦
    funext_iff.symm
  simp [this]

namespace GaugeMatterFields

variable {G : Type*} [Group G] {N : ℕ} {D : G →* Matrix (Fin N) (Fin N) ℂ}
  {V E : Type*} {Λ : Lattice V E} {F M 𝓐 : Type*} [Ring 𝓐] [Algebra ℂ 𝓐]
  (S : GaugeMatterFields D Λ F M 𝓐)

/-! ### Contraction of the closed lines -/

/-- The factors of a contraction: the entries `(x_i, y_i)` of matrices `K_i`, other operators
`v_α`, and components `y_β` of multiplets `u_β`. -/
def factor {L A C : Type} (K : L → Matrix (Fin N) (Fin N) 𝓐) (v : A → 𝓐) (u : C → Fin N → 𝓐)
    (x : L → Fin N) (y : L ⊕ C → Fin N) : L ⊕ (A ⊕ C) → 𝓐 :=
  Sum.elim (fun i ↦ K i (x i) (y (.inl i))) (Sum.elim v fun β ↦ u β (y (.inr β)))

private theorem absorb_line {Cl : ℕ → Matrix (Fin N) (Fin N) 𝓐 → Prop} {Q : ℕ → (Fin N → 𝓐) → Prop}
    (hmul : ∀ {d d' K K'}, Cl d K → Cl d' K' → ∃ K'', Cl (d + d') K'' ∧
      ∀ a b, (K * K') a b - K'' a b ∈ S.fewer (d + d'))
    (hdress : ∀ {d d' u K}, Q d u → Cl d' K → ∃ u', Q (d + d') u' ∧
      ∀ z, ∑ x, u x * K x z - u' z ∈ S.fewer (d + d'))
    {α A C R : Type} (v : (R → Fin N) → A → 𝓐) (dA : A → ℕ)
    (τ : Option (α ⊕ C) ≃ Option (α ⊕ R)) {t₀ : α ⊕ C} (ht₀ : τ (some t₀) = none)
    (dL : Option α → ℕ) (K : Option α → Matrix (Fin N) (Fin N) 𝓐) (dC : C → ℕ)
    (u : C → Fin N → 𝓐) (hK : ∀ i, Cl (dL i) (K i)) (hu : ∀ β, Q (dC β) (u β)) :
    let σ₀ := Equiv.removeNone τ
    let ι : α ⊕ (A ⊕ C) → Option α ⊕ (A ⊕ C) := Sum.map some id
    let f : Fin N → (α → Fin N) × (R → Fin N) → Option α ⊕ (A ⊕ C) → 𝓐 := fun x₀ t ↦
      factor K (v t.2) u (fun o ↦ o.elim x₀ t.1)
        (fun j ↦ (τ (optionSum α C j)).elim x₀ (Sum.elim t.1 t.2))
    let deg : Option α ⊕ (A ⊕ C) → ℕ := Sum.elim dL (Sum.elim dA dC)
    let i₀ : α ⊕ (A ⊕ C) := Sum.map id Sum.inr t₀
    ∃ (dL' : α → ℕ) (K' : α → Matrix (Fin N) (Fin N) 𝓐) (dC' : C → ℕ)
      (u' : C → Fin N → 𝓐), (∀ i, Cl (dL' i) (K' i)) ∧ (∀ β, Q (dC' β) (u' β)) ∧
      (∀ i, i ≠ i₀ → ∀ x₀ t, f x₀ t (ι i) =
        factor K' (v t.2) u' t.1 (Sum.elim t.1 t.2 ∘ σ₀) i) ∧
      (∀ i, i ≠ i₀ → Sum.elim dL' (Sum.elim dA dC') i = deg (ι i)) ∧
      Sum.elim dL' (Sum.elim dA dC') i₀ = deg (ι i₀) + dL none ∧
      ∀ t : (α → Fin N) × (R → Fin N), ∑ x₀, f x₀ t (ι i₀) * f x₀ t (.inl none) -
        factor K' (v t.2) u' t.1 (Sum.elim t.1 t.2 ∘ σ₀) i₀ ∈
          S.fewer (deg (ι i₀) + dL none) := by
  classical
  intro σ₀ ι f deg i₀
  have hne : ∀ t, t ≠ t₀ → τ (some t) = some (σ₀ t) := fun t ht ↦
    (Equiv.removeNone_some τ (Option.ne_none_iff_exists'.mp fun h ↦ ht (by
      simpa using τ.injective (h.trans ht₀.symm)))).symm
  have hσ₀ : τ none = some (σ₀ t₀) := (Equiv.removeNone_none τ ht₀).symm
  have hnone : ∀ x₀ t, f x₀ t (.inl none) = K none x₀ (Sum.elim t.1 t.2 (σ₀ t₀)) :=
    fun x₀ t ↦ by
      change K none x₀ ((τ none).elim _ _) = _
      rw [hσ₀]
      rfl
  have hl1 : ∀ x₀ t i, (.inl i : α ⊕ C) ≠ t₀ → f x₀ t (ι (.inl i)) =
      K (some i) (t.1 i) (Sum.elim t.1 t.2 (σ₀ (.inl i))) := fun x₀ t i hi ↦ by
    change K _ _ ((τ (some (.inl i))).elim _ _) = _
    rw [hne _ hi]
    rfl
  have hl2 : ∀ x₀ t i, (.inr i : α ⊕ C) ≠ t₀ → f x₀ t (ι (.inr (.inr i))) =
      u i (Sum.elim t.1 t.2 (σ₀ (.inr i))) := fun x₀ t i hi ↦ by
    change u _ ((τ (some (.inr i))).elim _ _) = _
    rw [hne _ hi]
    rfl
  rcases t₀ with a | β₀
  · obtain ⟨K₁, h₁, h₂⟩ := hmul (hK (some a)) (hK none)
    refine ⟨Function.update (dL ∘ some) a (dL (some a) + dL none),
      Function.update (K ∘ some) a K₁, dC, u, fun i ↦ ?_, hu, ?_, ?_, by simp [i₀, deg, ι],
      fun t ↦ ?_⟩
    · by_cases hi : i = a
      · subst hi
        simpa using h₁
      · simpa [Function.update_of_ne hi] using hK (some i)
    · rintro (i | i | i) hi x₀ t
      · have hi' : i ≠ a := fun h ↦ hi (by rw [h]; rfl)
        rw [hl1 _ _ _ (by simpa using hi')]
        simp [factor, Function.update_of_ne hi']
      · rfl
      · rw [hl2 _ _ _ (by simp)]
        rfl
    · rintro (i | i | i) hi
      · have hi' : i ≠ a := fun h ↦ hi (by rw [h]; rfl)
        simp [Function.update_of_ne hi', deg, ι]
      · rfl
      · rfl
    · have h4 : ∀ x₀, f x₀ t (ι i₀) = K (some a) (t.1 a) x₀ := fun x₀ ↦ by
        change K _ _ ((τ (some (.inl a))).elim _ _) = _
        rw [ht₀]
        rfl
      simp only [h4, hnone]
      have h5 := h₂ (t.1 a) (Sum.elim t.1 t.2 (σ₀ (.inl a)))
      rw [Matrix.mul_apply] at h5
      change _ - Function.update (K ∘ some) a K₁ a _ _ ∈ _
      rw [Function.update_self]
      exact h5
  · obtain ⟨u₁, h₁, h₂⟩ := hdress (hu β₀) (hK none)
    refine ⟨dL ∘ some, K ∘ some, Function.update dC β₀ (dC β₀ + dL none),
      Function.update u β₀ u₁, fun i ↦ hK _, fun i ↦ ?_, ?_, ?_, Function.update_self _ _ _,
      fun t ↦ ?_⟩
    · by_cases hi : i = β₀
      · subst hi
        simpa using h₁
      · rw [Function.update_of_ne hi, Function.update_of_ne hi]
        exact hu i
    · rintro (i | i | i) hi x₀ t
      · rw [hl1 _ _ _ (by simp)]
        rfl
      · rfl
      · have hi' : i ≠ β₀ := fun h ↦ hi (by rw [h]; rfl)
        rw [hl2 _ _ _ (by simpa using hi')]
        simp [factor, Function.update_of_ne hi']
    · rintro (i | i | i) hi
      · rfl
      · rfl
      · exact Function.update_of_ne (fun h ↦ hi (by rw [h]; rfl)) _ _
    · have h4 : ∀ x₀, f x₀ t (ι i₀) = u β₀ x₀ := fun x₀ ↦ by
        change u _ ((τ (some (.inr β₀))).elim _ _) = _
        rw [ht₀]
        rfl
      simp only [h4, hnone]
      change _ - Function.update u β₀ u₁ β₀ _ ∈ _
      rw [Function.update_self]
      exact h₂ (Sum.elim t.1 t.2 (σ₀ (.inr β₀)))

private theorem sum_factor_mem_order {Cl : ℕ → Matrix (Fin N) (Fin N) 𝓐 → Prop}
    {Q : ℕ → (Fin N → 𝓐) → Prop}
    (hCl : ∀ {d K}, Cl d K → ∀ a b, K a b ∈ S.part false d)
    (hQ : ∀ {d u}, Q d u → ∀ a, u a ∈ S.part true d)
    {A C R L : Type} [Fintype R] [DecidableEq R] [Fintype (L → Fin N)] (w : (R → Fin N) → ℂ)
    {pA : A → Bool} {dA : A → ℕ} {v : (R → Fin N) → A → 𝓐}
    (hv : ∀ c α, v c α ∈ S.part (pA α) (dA α))
    (σ : L ⊕ C ≃ L ⊕ R) (dL : L → ℕ) (K : L → Matrix (Fin N) (Fin N) 𝓐)
    (dC : C → ℕ) (u : C → Fin N → 𝓐) (hK : ∀ i, Cl (dL i) (K i)) (hu : ∀ β, Q (dC β) (u β))
    (l₀ : List (L ⊕ (A ⊕ C))) (h₀ : l₀.Nodup) (h₀' : ∀ i, i ∈ l₀)
    (h : ∑ t : (L → Fin N) × (R → Fin N),
      w t.2 • (l₀.map (factor K (v t.2) u t.1 (Sum.elim t.1 t.2 ∘ σ))).prod ∈
        S.closed (l₀.map (Sum.elim dL (Sum.elim dA dC))).sum)
    (l : List (L ⊕ (A ⊕ C))) (hl : l.Nodup) (hl' : ∀ i, i ∈ l) :
    ∑ t : (L → Fin N) × (R → Fin N),
      w t.2 • (l.map (factor K (v t.2) u t.1 (Sum.elim t.1 t.2 ∘ σ))).prod ∈
        S.closed (l.map (Sum.elim dL (Sum.elim dA dC))).sum := by
  refine S.sum_prod_mem_closed_of_perm (Sum.elim (fun _ ↦ false) (Sum.elim pA fun _ ↦ true)) _
    ((List.perm_ext_iff_of_nodup hl h₀).mpr fun i ↦ iff_of_true (hl' i) (h₀' i))
    (fun t : (L → Fin N) × (R → Fin N) ↦ w t.2) ?_ h
  rintro t (i | α | β)
  · exact hCl (hK i) _ _
  · exact hv _ α
  · exact hQ (hu β) _

private theorem sum_factor_option_eq {α A C R : Type} [Fintype α] [DecidableEq α]
    [Fintype R] [DecidableEq R]
    (w : (R → Fin N) → ℂ) (v : (R → Fin N) → A → 𝓐)
    (σ : Option α ⊕ C ≃ Option α ⊕ R) (K : Option α → Matrix (Fin N) (Fin N) 𝓐)
    (u : C → Fin N → 𝓐) (l : List (Option α ⊕ (A ⊕ C))) :
    let τ : Option (α ⊕ C) ≃ Option (α ⊕ R) :=
      ((optionSum α C).symm.trans σ).trans (optionSum α R)
    ∑ t : (Option α → Fin N) × (R → Fin N),
      w t.2 • (l.map (factor K (v t.2) u t.1 (Sum.elim t.1 t.2 ∘ σ))).prod =
        ∑ t : (α → Fin N) × (R → Fin N), ∑ x₀, w t.2 • (l.map (factor K (v t.2) u
          (fun o ↦ o.elim x₀ t.1)
          (fun j ↦ (τ (optionSum α C j)).elim x₀ (Sum.elim t.1 t.2)))).prod := by
  intro τ
  have hτ : ∀ j, optionSum α R (σ j) = τ (optionSum α C j) := fun j ↦ by simp [τ]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type,
    ← (Equiv.piOptionEquivProd (β := fun _ : Option α ↦ Fin N)).symm.sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun x₀ _ ↦ ?_
  have hc : (Equiv.piOptionEquivProd (β := fun _ : Option α ↦ Fin N)).symm (x₀, x) =
      fun o : Option α ↦ o.elim x₀ x := by
    funext j
    cases j <;> rfl
  rw [hc]
  congr 4
  funext j
  rw [Function.comp_apply, sumElim_eq_optionSum, hτ]

/-- **Closed lines contracted with each other and with matter fields.** The column indices of the
lines `K_i` and the indices of the multiplets `u_β` are matched by `σ` with the row indices of the
lines and with free indices `c`. If the contractions without lines are polynomials in the loops,
strings and junctions, up to terms with fewer fields, then this holds for all of them. -/
theorem sum_factor_mem {Cl : ℕ → Matrix (Fin N) (Fin N) 𝓐 → Prop} {Q : ℕ → (Fin N → 𝓐) → Prop}
    (hCl : ∀ {d K}, Cl d K → ∀ a b, K a b ∈ S.part false d)
    (hQ : ∀ {d u}, Q d u → ∀ a, u a ∈ S.part true d)
    (hmul : ∀ {d d' K K'}, Cl d K → Cl d' K' → ∃ K'', Cl (d + d') K'' ∧
      ∀ a b, (K * K') a b - K'' a b ∈ S.fewer (d + d'))
    (htr : ∀ {d K}, Cl d K → K.trace ∈ S.closed d)
    (hdress : ∀ {d d' u K}, Q d u → Cl d' K → ∃ u', Q (d + d') u' ∧
      ∀ z, ∑ x, u x * K x z - u' z ∈ S.fewer (d + d'))
    {A C R : Type} [Finite A] [Finite C] [Fintype R] [DecidableEq R] (w : (R → Fin N) → ℂ)
    {pA : A → Bool} {dA : A → ℕ} {v : (R → Fin N) → A → 𝓐}
    (hv : ∀ c α, v c α ∈ S.part (pA α) (dA α))
    (hbase : ∀ (σ : C ≃ R) (d : C → ℕ) (u : C → Fin N → 𝓐), (∀ β, Q (d β) (u β)) →
      ∀ l : List (A ⊕ C), l.Nodup → (∀ i, i ∈ l) →
        ∑ c, w c • (l.map (Sum.elim (v c) fun β ↦ u β (c (σ β)))).prod ∈
          S.closed (l.map (Sum.elim dA d)).sum)
    (L : Type) [Fintype L] [DecidableEq L] (σ : L ⊕ C ≃ L ⊕ R) (dL : L → ℕ)
    (K : L → Matrix (Fin N) (Fin N) 𝓐) (dC : C → ℕ) (u : C → Fin N → 𝓐)
    (hK : ∀ i, Cl (dL i) (K i)) (hu : ∀ β, Q (dC β) (u β)) (l : List (L ⊕ (A ⊕ C)))
    (hl : l.Nodup) (hl' : ∀ i, i ∈ l) :
    ∑ t : (L → Fin N) × (R → Fin N),
      w t.2 • (l.map (factor K (v t.2) u t.1 (Sum.elim t.1 t.2 ∘ σ))).prod ∈
        S.closed (l.map (Sum.elim dL (Sum.elim dA dC))).sum := by
  classical
  have := Fintype.ofFinite A
  have := Fintype.ofFinite C
  revert σ dL K dC u l
  suffices H : ∀ (_ : Fintype (L → Fin N)) (σ : L ⊕ C ≃ L ⊕ R) (dL : L → ℕ)
      (K : L → Matrix (Fin N) (Fin N) 𝓐) (dC : C → ℕ) (u : C → Fin N → 𝓐),
      (∀ i, Cl (dL i) (K i)) → (∀ β, Q (dC β) (u β)) → ∀ l : List (L ⊕ (A ⊕ C)),
      l.Nodup → (∀ i, i ∈ l) → ∑ t : (L → Fin N) × (R → Fin N),
        w t.2 • (l.map (factor K (v t.2) u t.1 (Sum.elim t.1 t.2 ∘ σ))).prod ∈
          S.closed (l.map (Sum.elim dL (Sum.elim dA dC))).sum from
    fun σ dL K dC u hK hu l hl hl' ↦ by convert H _ σ dL K dC u hK hu l hl hl'
  refine Fintype.induction_empty_option (P := fun L _ ↦ ∀ (_ : Fintype (L → Fin N))
    (σ : L ⊕ C ≃ L ⊕ R) (dL : L → ℕ)
      (K : L → Matrix (Fin N) (Fin N) 𝓐) (dC : C → ℕ) (u : C → Fin N → 𝓐),
      (∀ i, Cl (dL i) (K i)) → (∀ β, Q (dC β) (u β)) → ∀ l : List (L ⊕ (A ⊕ C)),
      l.Nodup → (∀ i, i ∈ l) → ∑ t : (L → Fin N) × (R → Fin N),
        w t.2 • (l.map (factor K (v t.2) u t.1 (Sum.elim t.1 t.2 ∘ σ))).prod ∈
          S.closed (l.map (Sum.elim dL (Sum.elim dA dC))).sum) ?_ ?_ ?_ L
  · intro α β _ e ih _ σ dL K dC u hK hu l hl hl'
    let := Fintype.ofEquiv β e.symm
    let ε : β ⊕ (A ⊕ C) ≃ α ⊕ (A ⊕ C) := Equiv.sumCongr e.symm (Equiv.refl _)
    have h := ih inferInstance (((Equiv.sumCongr e (Equiv.refl C)).trans σ).trans
      (Equiv.sumCongr e.symm (Equiv.refl R))) (dL ∘ e) (K ∘ e) dC u (fun a ↦ hK _) hu (l.map ε)
      (hl.map ε.injective) (fun a ↦ List.mem_map.mpr ⟨ε.symm a, hl' _, by simp⟩)
    convert h using 1
    · rw [List.map_map]
      congr 3
      funext i
      rcases i with i | i <;> simp [ε]
    · refine ((Equiv.prodCongr (Equiv.arrowCongr e (Equiv.refl (Fin N)))
        (Equiv.refl (R → Fin N))).sum_comp _).symm.trans (Finset.sum_congr rfl fun t _ ↦ ?_)
      rw [List.map_map]
      refine congrArg (fun X ↦ w t.2 • X) (congrArg List.prod (List.map_congr_left fun i _ ↦ ?_))
      have hx : ∀ j : β ⊕ R, Sum.elim (t.1 ∘ e.symm) t.2 j =
          Sum.elim t.1 t.2 (Sum.map e.symm id j) := by
        rintro (j | j) <;> rfl
      rcases i with i | i | i <;> simp [ε, factor, hx, Equiv.arrowCongr]
  · intro _ σ dL K dC u hK hu l hl hl'
    let ε : PEmpty.{1} ⊕ (A ⊕ C) ≃ A ⊕ C := Equiv.emptySum _ _
    have h := hbase (((Equiv.emptySum PEmpty C).symm.trans σ).trans (Equiv.emptySum PEmpty R)) dC u
      hu (l.map ε) (hl.map ε.injective) (fun a ↦ List.mem_map.mpr ⟨ε.symm a, hl' _, by simp⟩)
    have hx : ∀ (x : PEmpty.{1} → Fin N) (c : R → Fin N) (j : PEmpty.{1} ⊕ R),
        Sum.elim x c j = c (Equiv.emptySum PEmpty R j) :=
      fun _ _ j ↦ match j with | .inl j => j.elim | .inr _ => rfl
    convert h using 1
    · rw [List.map_map]; congr 3
      exact funext fun i ↦ match i with | .inl i => i.elim | .inr _ => rfl
    · rw [Fintype.sum_prod_type, Fintype.sum_unique]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [List.map_map]; congr 3; funext i; rcases i with i | i | i
      · exact i.elim
      · rfl
      · simp only [factor, Function.comp_apply, hx]; rfl
  · intro α _ ih _ σ dL K dC u hK hu
    let τ : Option (α ⊕ C) ≃ Option (α ⊕ R) :=
      ((optionSum α C).symm.trans σ).trans (optionSum α R)
    let σ₀ := Equiv.removeNone τ
    let ι : α ⊕ (A ⊕ C) → Option α ⊕ (A ⊕ C) := Sum.map some id
    have hι : Function.Injective ι := Sum.map_injective.mpr
      ⟨Option.some_injective _, Function.injective_id⟩
    let f : Fin N → (α → Fin N) × (R → Fin N) → Option α ⊕ (A ⊕ C) → 𝓐 := fun x₀ t ↦
      factor K (v t.2) u (fun o ↦ o.elim x₀ t.1)
        (fun j ↦ (τ (optionSum α C j)).elim x₀ (Sum.elim t.1 t.2))
    have hsum : ∀ l : List (Option α ⊕ (A ⊕ C)), ∑ t : (Option α → Fin N) × (R → Fin N),
        w t.2 • (l.map (factor K (v t.2) u t.1 (Sum.elim t.1 t.2 ∘ σ))).prod =
          ∑ t : (α → Fin N) × (R → Fin N), ∑ x₀, w t.2 • (l.map (f x₀ t)).prod :=
      fun l ↦ by convert sum_factor_option_eq w v σ K u l
    let deg : Option α ⊕ (A ⊕ C) → ℕ := Sum.elim dL (Sum.elim dA dC)
    have hf : ∀ x₀ t i, f x₀ t i ∈ S.fewer (deg i + 1) := by
      rintro x₀ t (i | i | i)
      · exact S.part_le_fewer _ _ (hCl (hK i) _ _)
      · exact S.part_le_fewer _ _ (hv _ i)
      · exact S.part_le_fewer _ _ (hQ (hu i) _)
    by_cases h₀ : τ none = none
    · -- the line `none` closes
      have hσ : ∀ t, τ (some t) = some (σ₀ t) := fun t ↦
        (Equiv.removeNone_some τ (Option.ne_none_iff_exists'.mp fun h ↦ by
          simpa using τ.injective (h.trans h₀.symm))).symm
      have h1 := ih inferInstance σ₀ (dL ∘ some) (K ∘ some) dC u (fun a ↦ hK _) hu
        Finset.univ.toList (Finset.nodup_toList _) (by simp)
      refine fun l hl hl' ↦ sum_factor_mem_order S hCl hQ w hv σ dL K dC u hK hu
        (.inl none :: Finset.univ.toList.map ι)
        (List.nodup_cons.mpr ⟨by simp [ι], (Finset.nodup_toList _).map hι⟩)
        (fun o ↦ by rcases o with (_ | o) | o <;> simp [ι]) ?_ l hl hl'
      have h2 := S.mul_mem_closed (htr (hK none)) h1
      convert h2 using 1
      · simp only [List.map_cons, List.sum_cons, List.map_map, Sum.elim_inl]
        congr 4
        funext i
        rcases i with i | i <;> rfl
      · rw [hsum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hr : ∀ x₀, f x₀ t ∘ ι = factor (K ∘ some) (v t.2) u t.1 (Sum.elim t.1 t.2 ∘ σ₀) :=
          fun x₀ ↦ funext fun i ↦ by
            rcases i with i | i | i
            · change K _ _ ((τ (some (.inl i))).elim _ _) = _; rw [hσ]; rfl
            · rfl
            · change u _ ((τ (some (.inr i))).elim _ _) = _; rw [hσ]; rfl
        have h3 : ∀ x₀, f x₀ t (.inl none) = K none x₀ x₀ := fun x₀ ↦ by
          change K none x₀ ((τ none).elim _ _) = _; rw [h₀]; rfl
        simp only [List.map_cons, List.prod_cons, List.map_map, hr, h3]
        rw [← Finset.smul_sum, ← Finset.sum_mul, mul_smul_comm]
        rfl
    · -- the line `none` is absorbed by the factor of `t₀`
      obtain ⟨t₀, ht₀⟩ : ∃ t, τ (some t) = none := by
        obtain ⟨j, hj⟩ := τ.surjective none
        cases j with
        | none => exact absurd hj h₀
        | some t => exact ⟨t, hj⟩
      let i₀ : α ⊕ (A ⊕ C) := Sum.map id Sum.inr t₀
      obtain ⟨dL', K', dC', u', hK', hu', hoff, hdoff, hd, hon⟩ :=
        absorb_line S hmul hdress v dA τ ht₀ dL K dC u hK hu
      let r : List (α ⊕ (A ⊕ C)) := (Finset.univ.erase i₀).toList
      have hr : ∀ i ∈ r, i ≠ i₀ := fun i hi ↦ by simpa [r] using hi
      have hmem : ∀ i, i = i₀ ∨ i ∈ r := fun i ↦ by
        by_cases hi : i = i₀ <;> simp [r, hi]
      have h1 := ih inferInstance σ₀ dL' K' dC' u' hK' hu' (i₀ :: r)
        (List.nodup_cons.mpr ⟨by simp [r], Finset.nodup_toList _⟩)
        (fun i ↦ List.mem_cons.mpr (hmem i))
      refine fun l hl hl' ↦ sum_factor_mem_order S hCl hQ w hv σ dL K dC u hK hu
        (ι i₀ :: .inl none :: r.map ι)
        (List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨by simp [ι],
          (Finset.nodup_toList _).map hι⟩⟩) (fun o ↦ ?_) ?_ l hl hl'
      · simp only [List.mem_cons, List.mem_map, not_or, not_exists, not_and]
        exact ⟨by rcases t₀ with t₀ | t₀ <;> simp [i₀, ι], fun i hi h ↦ hr i hi (hι h)⟩
      · have : ∀ i, ι i ∈ ι i₀ :: .inl none :: r.map ι := fun i ↦ by
          rcases hmem i with rfl | hi
          · simp
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hi))
        rcases o with (_ | o) | o
        · simp
        · exact this (.inl o)
        · exact this (.inr o)
      have hdeg : ((ι i₀ :: .inl none :: r.map ι).map deg).sum =
          deg (ι i₀) + dL none + (r.map (deg ∘ ι)).sum := by
        simp only [List.map_cons, List.sum_cons, List.map_map, ← add_assoc]
        rfl
      have hdeg' : ((i₀ :: r).map (Sum.elim dL' (Sum.elim dA dC'))).sum =
          deg (ι i₀) + dL none + (r.map (deg ∘ ι)).sum := by
        rw [List.map_cons, List.sum_cons, hd]
        congr 2
        exact List.map_congr_left fun i hi ↦ hdoff i (hr i hi)
      change _ ∈ S.closed ((ι i₀ :: .inl none :: r.map ι).map deg).sum
      rw [hdeg'] at h1
      rw [hdeg, hsum]
      refine S.mem_closed_of_sub_mem ?_ h1
      rw [← Finset.sum_sub_distrib]
      refine sum_mem fun t _ ↦ ?_
      have hrest : ∀ x₀, (r.map (f x₀ t ∘ ι)) =
          r.map (factor K' (v t.2) u' t.1 (Sum.elim t.1 t.2 ∘ σ₀)) := fun x₀ ↦
        List.map_congr_left fun i hi ↦ hoff i (hr i hi) x₀ t
      simp only [List.map_cons, List.prod_cons, List.map_map, hrest, ← mul_assoc]
      rw [← Finset.smul_sum, ← Finset.sum_mul, ← smul_sub, ← sub_mul]
      refine Submodule.smul_mem _ _ (S.mul_mem_fewer (j := (r.map (deg ∘ ι)).sum + 1)
        (by dsimp only [deg, ι, i₀] at *; omega) (hon t) ?_)
      rcases isEmpty_or_nonempty (Fin N) with hN | ⟨⟨x₀⟩⟩
      · rcases hmem i₀ with _ | _
        all_goals
          rcases ht : t₀ with a | β₀
          · exact hN.elim (t.1 a)
          · exact hN.elim (Sum.elim t.1 t.2 (σ₀ t₀))
      · rw [← hrest x₀]
        exact S.list_prod_mem_fewer (fun i ↦ hf x₀ t (ι i)) r

/-! ### Pairs and junctions of matter fields -/

/-- **Matter fields paired with each other and attached to determinant tensors.** The fields
`u_α`, `α ∈ A`, are paired with fields `u_β`, `β ∈ C`, and the other `β` are attached to `k`
determinant tensors, as the matching `σ` says. -/
theorem sum_pairs_mem {P Q : ℕ → (Fin N → 𝓐) → Prop}
    (hP : ∀ {d u}, P d u → ∀ a, u a ∈ S.part true d)
    (hQ : ∀ {d u}, Q d u → ∀ a, u a ∈ S.part true d)
    (hpair : ∀ {d d' u u'}, P d u → Q d' u' → ∑ a, u a * u' a ∈ S.closed (d + d'))
    (hjunc : ∀ {d : Fin N → ℕ} {u : Fin N → Fin N → 𝓐}, (∀ i, Q (d i) (u i)) →
      junction u ∈ S.closed (∑ i, d i))
    {A C : Type} [Fintype A] [DecidableEq A] [Finite C] {k : ℕ} {dA : A → ℕ}
    {uA : A → Fin N → 𝓐}
    (hA : ∀ α, P (dA α) (uA α)) (σ : C ≃ A ⊕ (Fin k × Fin N)) (dC : C → ℕ) (uC : C → Fin N → 𝓐)
    (hC : ∀ β, Q (dC β) (uC β)) (l : List (A ⊕ C)) (hl : l.Nodup) (hl' : ∀ i, i ∈ l) :
    ∑ c : A ⊕ (Fin k × Fin N) → Fin N, detTensors (c ∘ .inr) •
      (l.map (Sum.elim (fun α ↦ uA α (c (.inl α))) fun β ↦ uC β (c (σ β)))).prod ∈
        S.closed (l.map (Sum.elim dA dC)).sum := by
  classical
  have := Fintype.ofFinite C
  let en : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  let l₂ : List (A ⊕ C) := (List.ofFn fun i ↦
      [Sum.inl (en.symm i), .inr (σ.symm (.inl (en.symm i)))]).flatten ++
    (List.ofFn fun j : Fin k ↦ List.ofFn fun i : Fin N ↦ Sum.inr (σ.symm (.inr (j, i)))).flatten
  have hmem : ∀ x : A ⊕ C, x ∈ l₂ := by
    have hpl : ∀ α, Sum.inl α ∈ l₂ ∧ Sum.inr (σ.symm (.inl α)) ∈ l₂ := fun α ↦ by
      constructor <;> exact List.mem_append_left _
        (List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨en α, rfl⟩, by simp⟩)
    rintro (α | β)
    · exact (hpl α).1
    · obtain ⟨t, rfl⟩ := σ.symm.surjective β
      rcases t with α | ⟨j, i⟩
      · exact (hpl α).2
      · exact List.mem_append_right _ (List.mem_flatten.mpr
          ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, List.mem_ofFn.mpr ⟨i, rfl⟩⟩)
  have hperm : l.Perm l₂ := by
    refine (hl.subperm fun x _ ↦ hmem x).perm_of_length_le ?_
    have h1 : l.length = Fintype.card (A ⊕ C) := by
      rw [← List.toFinset_card_of_nodup hl, ← Finset.card_univ]
      exact congrArg _ (Finset.ext fun x ↦ by simp [hl' x])
    have h2 := Fintype.card_congr σ
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod] at h1 h2
    simp only [l₂, List.length_append, List.length_flatten, List.map_ofFn, List.sum_ofFn,
      Function.comp_def, List.length_ofFn, List.length_cons, List.length_nil, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  refine S.sum_prod_mem_closed_of_perm (fun _ ↦ true) (Sum.elim dA dC) hperm
    (fun c : A ⊕ (Fin k × Fin N) → Fin N ↦ detTensors (c ∘ .inr)) ?_ ?_
  · rintro c (α | β)
    · exact hP (hA α) _
    · exact hQ (hC β) _
  -- in this order the contraction is a product of pairs and junctions
  let q : Fin (Fintype.card A) → 𝓐 := fun i ↦
    ∑ a, uA (en.symm i) a * uC (σ.symm (.inl (en.symm i))) a
  let r : Fin k → 𝓐 := fun j ↦ junction fun i ↦ uC (σ.symm (.inr (j, i)))
  have hfac : ∑ c : A ⊕ (Fin k × Fin N) → Fin N, detTensors (c ∘ .inr) •
      (l₂.map (Sum.elim (fun α ↦ uA α (c (.inl α))) fun β ↦ uC β (c (σ β)))).prod =
        ((List.finRange _).map q).prod * ((List.finRange _).map r).prod := by
    rw [← (Equiv.sumArrowEquivProdArrow A (Fin k × Fin N) (Fin N)).symm.sum_comp,
      Fintype.sum_prod_type]
    have h1 : ∀ (a : A → Fin N) (e : Fin k × Fin N → Fin N),
        (l₂.map (Sum.elim (fun α ↦ uA α (a α)) fun β ↦ uC β (Sum.elim a e (σ β)))).prod =
        (List.ofFn fun i ↦ uA (en.symm i) (a (en.symm i)) *
            uC (σ.symm (.inl (en.symm i))) (a (en.symm i))).prod *
        (List.ofFn fun j ↦ (List.ofFn fun i ↦ uC (σ.symm (.inr (j, i))) (e (j, i))).prod).prod :=
      fun a e ↦ by
        rw [List.map_append, List.prod_append, List.map_flatten, List.map_flatten,
          List.prod_flatten, List.prod_flatten]
        simp only [List.map_ofFn, Function.comp_def]
        congr 3
        · funext i
          simp
        · funext j
          simp
    refine (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun e _ ↦
      congrArg (fun X ↦ detTensors e • X) (h1 a e)).trans ?_
    simp only [← mul_smul_comm, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← List.ofFn_eq_map, ← List.ofFn_eq_map]
    congr 1
    · rw [← (Equiv.arrowCongr en.symm (Equiv.refl (Fin N))).sum_comp]
      simp only [Equiv.arrowCongr, Equiv.coe_fn_mk, Function.comp_apply, Equiv.symm_symm,
        Equiv.apply_symm_apply, Equiv.refl_apply]
      exact ((MultilinearMap.mkPiAlgebraFin ℂ (Fintype.card A) 𝓐).map_sum
        (fun i a ↦ uA (en.symm i) a * uC (σ.symm (.inl (en.symm i))) a)).symm
    · rw [← (Equiv.curry (Fin k) (Fin N) (Fin N)).symm.sum_comp]
      refine Eq.trans ?_ ((MultilinearMap.mkPiAlgebraFin ℂ k 𝓐).map_sum
        (fun j (e : Fin N → Fin N) ↦ detTensor e •
          (List.ofFn fun i ↦ uC (σ.symm (.inr (j, i))) (e i)).prod)).symm
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [MultilinearMap.map_smul_univ]
      rfl
  rw [hfac]
  convert S.mul_mem_closed
    (S.list_prod_mem_closed (fun i ↦ hpair (hA (en.symm i)) (hC (σ.symm (.inl (en.symm i)))))
      (List.finRange _))
    (S.list_prod_mem_closed (fun j ↦ hjunc fun i ↦ hC (σ.symm (.inr (j, i)))) (List.finRange k))
    using 2
  simp only [l₂, List.map_append, List.sum_append, List.map_flatten, List.sum_flatten,
    List.map_ofFn, Function.comp_def, ← List.ofFn_eq_map, List.sum_ofFn]
  simp

/-! ### Contraction of closed lines and matter fields at a vertex -/

/-- The entries of a line. -/
theorem _root_.LGT.ElectricFields.Line.entry_mem_part {x y : V} (K : S.Line x y) (a b : Fin N) :
    K.toMatrix a b ∈ S.part false K.degree :=
  K.entry_mem_filt a b

theorem annihilation_mem_part {r : V} (f : M) (K : S.Line r (S.mloc f)) (a : Fin N) :
    S.annihilation f K a ∈ S.part true (K.degree + 1) :=
  sum_mem fun b _ ↦ Submodule.subset_span ⟨_, K.entry_mem_filt a b, _, S.ψ_mem_components f b, rfl⟩

theorem creation_mem_part {r : V} (f : M) (K : S.Line (S.mloc f) r) (b : Fin N) :
    S.creation f K b ∈ S.part true (K.degree + 1) :=
  sum_mem fun a _ ↦ Submodule.subset_span ⟨_, K.entry_mem_filt a b, _, S.ψdag_mem_components f a,
    rfl⟩

theorem trace_mem_closed {x : V} (K : S.Line x x) : K.toMatrix.trace ∈ S.closed K.degree :=
  Submodule.mem_sup_left ⟨Algebra.subset_adjoin (.inl (.inl (.inl ⟨x, K, rfl⟩))),
    sum_mem fun a _ ↦ S.filt_le_fewer _ (K.entry_mem_filt a a)⟩

theorem sum_creation_mul_annihilation_mem {r : V} {f f' : M} (K : S.Line (S.mloc f) r)
    (K' : S.Line r (S.mloc f')) :
    ∑ a, S.creation f K a * S.annihilation f' K' a ∈
      S.closed (K.degree + 1 + (K'.degree + 1)) := by
  refine Submodule.mem_sup_left ⟨?_, sum_mem fun a _ ↦ S.mul_mem_fewer (by omega)
    (S.part_le_fewer _ _ (S.creation_mem_part f K a))
    (S.part_le_fewer _ _ (S.annihilation_mem_part f' K' a))⟩
  obtain ⟨K'', h, -⟩ := K.exists_append K'
  refine Algebra.subset_adjoin (.inl (.inl (.inr ⟨f, f', K'', ?_⟩)))
  simp only [creation, annihilation, string, h, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [mul_assoc, ← mul_assoc (S.ψdag f b), ← (S.commute_of_mem_filt (K'.entry_mem_filt a c)
    (S.ψdag_mem_components f b)).eq]
  simp only [mul_assoc]

theorem sum_annihilation_mul_creation_mem {r : V} {f f' : M} (K : S.Line r (S.mloc f))
    (K' : S.Line (S.mloc f') r) :
    ∑ a, S.annihilation f K a * S.creation f' K' a ∈
      S.closed (K.degree + 1 + (K'.degree + 1)) := by
  refine S.mem_closed_of_sub_mem (Y := S.sgn • ∑ a, S.creation f' K' a * S.annihilation f K a) ?_
    (Submodule.smul_mem _ _ (by
      rw [add_comm (K.degree + 1)]; exact S.sum_creation_mul_annihilation_mem K' K))
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  exact sum_mem fun a _ ↦ S.exchange_mem_fewer (p := true) (q := true)
    (S.annihilation_mem_part f K a) (S.creation_mem_part f' K' a)

theorem junction_mem_fewer {d : Fin N → ℕ} {u : Fin N → Fin N → 𝓐}
    (hu : ∀ i a, u i a ∈ S.part true (d i)) : junction u ∈ S.fewer (∑ i, d i + 1) := by
  refine sum_mem fun e _ ↦ Submodule.smul_mem _ _ ?_
  have := S.list_prod_mem_fewer (v := fun i ↦ u i (e i))
    (fun i ↦ S.part_le_fewer _ _ (hu i (e i))) (List.finRange N)
  rwa [← List.ofFn_eq_map, ← List.ofFn_eq_map, List.sum_ofFn] at this

/-- The closed lines at `r`. -/
def IsLineAt (r : V) (d : ℕ) (X : Matrix (Fin N) (Fin N) 𝓐) : Prop :=
  ∃ K : S.Line r r, K.degree = d ∧ X = K.toMatrix

/-- The annihilation multiplets transported to `r`. -/
def IsAnnihilationAt (r : V) (d : ℕ) (u : Fin N → 𝓐) : Prop :=
  ∃ (f : M) (K : S.Line r (S.mloc f)), K.degree + 1 = d ∧ u = S.annihilation f K

/-- The creation multiplets transported to `r`. -/
def IsCreationAt (r : V) (d : ℕ) (u : Fin N → 𝓐) : Prop :=
  ∃ (f : M) (K : S.Line (S.mloc f) r), K.degree + 1 = d ∧ u = S.creation f K

variable {S}

theorem IsLineAt.mem_part {r : V} {d : ℕ} {X : Matrix (Fin N) (Fin N) 𝓐} (h : S.IsLineAt r d X)
    (a b : Fin N) : X a b ∈ S.part false d := by
  obtain ⟨K, rfl, rfl⟩ := h
  exact K.entry_mem_filt a b

theorem IsAnnihilationAt.mem_part {r : V} {d : ℕ} {u : Fin N → 𝓐} (h : S.IsAnnihilationAt r d u)
    (a : Fin N) : u a ∈ S.part true d := by
  obtain ⟨f, K, rfl, rfl⟩ := h
  exact S.annihilation_mem_part f K a

theorem IsCreationAt.mem_part {r : V} {d : ℕ} {u : Fin N → 𝓐} (h : S.IsCreationAt r d u)
    (a : Fin N) : u a ∈ S.part true d := by
  obtain ⟨f, K, rfl, rfl⟩ := h
  exact S.creation_mem_part f K a

theorem junction_creation_mem {r : V} {d : Fin N → ℕ} {u : Fin N → Fin N → 𝓐}
    (hu : ∀ i, S.IsCreationAt r (d i) (u i)) : junction u ∈ S.closed (∑ i, d i) := by
  refine Submodule.mem_sup_left ⟨?_, S.junction_mem_fewer fun i ↦ (hu i).mem_part⟩
  choose f K _ h using hu
  exact Algebra.subset_adjoin (.inl (.inr ⟨r, f, K, congrArg junction (funext h)⟩))

theorem junction_annihilation_mem {r : V} {d : Fin N → ℕ} {u : Fin N → Fin N → 𝓐}
    (hu : ∀ i, S.IsAnnihilationAt r (d i) (u i)) : junction u ∈ S.closed (∑ i, d i) := by
  refine Submodule.mem_sup_left ⟨?_, S.junction_mem_fewer fun i ↦ (hu i).mem_part⟩
  choose f K _ h using hu
  exact Algebra.subset_adjoin (.inr ⟨r, f, K, congrArg junction (funext h)⟩)

/-- A contraction with a junction, first for general classes `Cl` of matrices and `P`, `Q` of
multiplets. -/
theorem sum_junction_smul_mem {Cl : ℕ → Matrix (Fin N) (Fin N) 𝓐 → Prop}
    {P Q : ℕ → (Fin N → 𝓐) → Prop} (hCl : ∀ {d K}, Cl d K → ∀ a b, K a b ∈ S.part false d)
    (hP : ∀ {d u}, P d u → ∀ a, u a ∈ S.part true d)
    (hQ : ∀ {d u}, Q d u → ∀ a, u a ∈ S.part true d)
    (hmul : ∀ {d d' K K'}, Cl d K → Cl d' K' → ∃ K'', Cl (d + d') K'' ∧
      ∀ a b, (K * K') a b - K'' a b ∈ S.fewer (d + d'))
    (htr : ∀ {d K}, Cl d K → K.trace ∈ S.closed d)
    (hdress : ∀ {d d' u K}, Q d u → Cl d' K → ∃ u', Q (d + d') u' ∧
      ∀ z, ∑ x, u x * K x z - u' z ∈ S.fewer (d + d'))
    (hpair : ∀ {d d' u u'}, P d u → Q d' u' → ∑ a, u a * u' a ∈ S.closed (d + d'))
    (hjunc : ∀ {d : Fin N → ℕ} {u : Fin N → Fin N → 𝓐}, (∀ i, Q (d i) (u i)) →
      junction u ∈ S.closed (∑ i, d i))
    {L A C : Type} [Fintype L] [Fintype A] [Fintype C]
    [DecidableEq L] [DecidableEq A] [DecidableEq C] {k : ℕ} {dL : L → ℕ}
    {K : L → Matrix (Fin N) (Fin N) 𝓐} (hK : ∀ i, Cl (dL i) (K i)) {dA : A → ℕ}
    {uA : A → Fin N → 𝓐} (hA : ∀ α, P (dA α) (uA α)) {dC : C → ℕ}
    {uC : C → Fin N → 𝓐} (hC : ∀ β, Q (dC β) (uC β))
    (σ : L ⊕ C ≃ (L ⊕ A) ⊕ (Fin k × Fin N)) {l : List (L ⊕ (A ⊕ C))} (hl : l.Nodup)
    (hl' : ∀ i, i ∈ l) :
    ∑ x : L ⊕ A → Fin N, ∑ y : L ⊕ C → Fin N, Matrix.junction σ y x •
      (l.map (factor K (fun α ↦ uA α (x (.inr α))) uC (x ∘ .inl) y)).prod ∈
        S.closed (l.map (Sum.elim dL (Sum.elim dA dC))).sum := by
  have h := S.sum_factor_mem hCl hQ hmul htr hdress
    (R := A ⊕ (Fin k × Fin N)) (fun c ↦ detTensors (c ∘ .inr)) (pA := fun _ ↦ true) (dA := dA)
    (v := fun c α ↦ uA α (c (.inl α))) (fun c α ↦ hP (hA α) _)
    (fun σ d u hu l hl hl' ↦ S.sum_pairs_mem hP hQ hpair hjunc hA σ d u hu l hl hl')
    L (σ.trans (Equiv.sumAssoc L A _)) dL K dC uC hK hC l hl hl'
  convert h using 1
  rw [sum_junction_smul σ fun y x ↦
      (l.map (factor K (fun α ↦ uA α (x (.inr α))) uC (x ∘ .inl) y)).prod,
    ← (Equiv.sumArrowEquivProdArrow L A (Fin N)).symm.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← (Equiv.sumArrowEquivProdArrow A (Fin k × Fin N) (Fin N)).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
  have hx : Sum.elim ((Equiv.sumArrowEquivProdArrow L A (Fin N)).symm (x, a)) e ∘ σ =
      Sum.elim x (Sum.elim a e) ∘ σ.trans (Equiv.sumAssoc L A _) := by
    funext j
    simp only [Function.comp_apply, Equiv.trans_apply]
    rcases σ j with (i | α) | i <;> rfl
  rw [hx]
  rfl

/-- **The contraction of closed lines and matter fields at a vertex with an intertwiner of tensor
powers of `SU(N)`** is a polynomial in the loops, strings and junctions, up to terms with fewer
fields. -/
theorem sum_intertwiner_smul_factor_mem {r : V} {L A C : Type} [Fintype L] [Fintype A]
    [Fintype C] [DecidableEq L] [DecidableEq A] [DecidableEq C] {dL : L → ℕ}
    {K : L → Matrix (Fin N) (Fin N) 𝓐} (hK : ∀ i, S.IsLineAt r (dL i) (K i)) {dA : A → ℕ}
    {uA : A → Fin N → 𝓐} (hA : ∀ α, S.IsAnnihilationAt r (dA α) (uA α)) {dC : C → ℕ}
    {uC : C → Fin N → 𝓐} (hC : ∀ β, S.IsCreationAt r (dC β) (uC β))
    {T : Matrix (L ⊕ C → Fin N) (L ⊕ A → Fin N) ℂ}
    (hT : ∀ U ∈ specialUnitaryGroup (Fin N) ℂ, piKronecker (fun _ : L ⊕ C ↦ U) * T =
      T * piKronecker fun _ : L ⊕ A ↦ U) {l : List (L ⊕ (A ⊕ C))} (hl : l.Nodup)
    (hl' : ∀ i, i ∈ l) :
    ∑ x : L ⊕ A → Fin N, ∑ y : L ⊕ C → Fin N, T y x •
      (l.map (factor K (fun α ↦ uA α (x (.inr α))) uC (x ∘ .inl) y)).prod ∈
        S.closed (l.map (Sum.elim dL (Sum.elim dA dC))).sum := by
  let Ψ : Matrix (L ⊕ C → Fin N) (L ⊕ A → Fin N) ℂ →ₗ[ℂ] 𝓐 :=
    { toFun := fun T ↦ ∑ x, ∑ y, T y x •
        (l.map (factor K (fun α ↦ uA α (x (.inr α))) uC (x ∘ .inl) y)).prod
      map_add' := fun T T' ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c T ↦ by simp [mul_smul, Finset.smul_sum] }
  change T ∈ (S.closed _).comap Ψ
  rcases le_total (Fintype.card (L ⊕ A)) (Fintype.card (L ⊕ C)) with hle | hle
  · obtain ⟨k, hk⟩ := exists_mem_span_junction hle hT
    refine Submodule.span_le.mpr ?_ hk
    rintro _ ⟨σ, rfl⟩
    refine sum_junction_smul_mem (Cl := S.IsLineAt r) (P := S.IsAnnihilationAt r)
      (Q := S.IsCreationAt r) (fun h ↦ h.mem_part) (fun h ↦ h.mem_part) (fun h ↦ h.mem_part)
      ?_ ?_ ?_ ?_ junction_creation_mem hK hA hC σ hl hl'
    · rintro _ _ _ _ ⟨K, rfl, rfl⟩ ⟨K', rfl, rfl⟩
      obtain ⟨K'', h, hd⟩ := K.exists_append K'
      exact ⟨_, ⟨K'', hd, rfl⟩, fun a b ↦ by rw [h, sub_self]; exact zero_mem _⟩
    · rintro _ _ ⟨K, rfl, rfl⟩
      exact S.trace_mem_closed K
    · rintro _ _ _ _ ⟨f, K, rfl, rfl⟩ ⟨K', rfl, rfl⟩
      obtain ⟨K'', h, hd⟩ := K.exists_append K'
      refine ⟨_, ⟨f, K'', by omega, rfl⟩, fun z ↦ ?_⟩
      convert zero_mem (S.fewer _) using 1
      rw [sub_eq_zero]
      simp only [creation, h, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      rw [mul_assoc, ← (S.commute_of_mem_filt (K'.entry_mem_filt x z)
        (S.ψdag_mem_components f a)).eq, mul_assoc]
    · rintro _ _ _ _ ⟨f, K, rfl, rfl⟩ ⟨f', K', rfl, rfl⟩
      exact S.sum_annihilation_mul_creation_mem K K'
  · -- the roles of creation and annihilation are exchanged and the lines are transposed
    obtain ⟨k, hk⟩ := exists_transpose_mem_span_junction hle hT
    change Tᵀ ∈ (S.closed _).comap (Ψ ∘ₗ (Matrix.transposeLinearEquiv _ _ ℂ ℂ).toLinearMap)
    refine Submodule.span_le.mpr ?_ hk
    rintro _ ⟨σ, rfl⟩
    let ε : L ⊕ (A ⊕ C) ≃ L ⊕ (C ⊕ A) := Equiv.sumCongr (Equiv.refl L) (Equiv.sumComm A C)
    have h := sum_junction_smul_mem (S := S) (Cl := fun d X ↦ S.IsLineAt r d Xᵀ)
      (P := S.IsCreationAt r) (Q := S.IsAnnihilationAt r) (fun h a b ↦ h.mem_part b a)
      (fun h ↦ h.mem_part) (fun h ↦ h.mem_part) ?_ ?_ ?_ ?_ junction_annihilation_mem
      (K := fun i ↦ (K i)ᵀ) hK hC hA σ (hl.map ε.injective)
      (fun i ↦ List.mem_map.mpr ⟨ε.symm i, hl' _, by simp⟩)
    · change ∑ x, ∑ y, Matrix.junction σ x y •
        (l.map (factor K (fun α ↦ uA α (x (.inr α))) uC (x ∘ .inl) y)).prod ∈
          S.closed _
      rw [Finset.sum_comm]
      convert h using 1
      · rw [List.map_map]
        congr 3
        funext i
        rcases i with i | i | i <;> rfl
      · refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
        rw [List.map_map]
        congr 3
        funext i
        rcases i with i | i | i <;> rfl
    · rintro d d' X X' ⟨K, rfl, hX⟩ ⟨K', rfl, hX'⟩
      obtain ⟨K'', h, hd⟩ := K'.exists_append K
      refine ⟨K''.toMatrixᵀ, ⟨K'', by omega, rfl⟩, fun a b ↦ ?_⟩
      rw [Matrix.transpose_apply, h, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
      refine sum_mem fun c _ ↦ S.filt_le_fewer _ ?_
      have h1 : X a c = K.toMatrix c a := congrFun (congrFun hX c) a
      have h2 : X' c b = K'.toMatrix b c := congrFun (congrFun hX' b) c
      rw [h1, h2]
      exact S.commutator_mem_filt (K.entry_mem_filt c a) (K'.entry_mem_filt b c)
    · rintro d X ⟨K, rfl, hX⟩
      rw [← trace_transpose, hX]
      exact S.trace_mem_closed K
    · rintro d d' u X ⟨f, K, rfl, rfl⟩ ⟨K', rfl, hX⟩
      obtain ⟨K'', h, hd⟩ := K'.exists_append K
      refine ⟨_, ⟨f, K'', by omega, rfl⟩, fun z ↦ ?_⟩
      have h1 : ∀ x, X x z = K'.toMatrix z x := fun x ↦ congrFun (congrFun hX z) x
      simp only [annihilation, h, h1, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine sum_mem fun b _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine sum_mem fun x _ ↦ ?_
      rw [mul_assoc, ← (S.commute_of_mem_filt (K'.entry_mem_filt z x)
        (S.ψ_mem_components f b)).eq, ← mul_assoc, ← sub_mul]
      simpa using S.mul_prod_mem_fewer (l := [S.ψ f b]) (k := K.degree + 1 + K'.degree)
        (S.commutator_mem_filt (K.entry_mem_filt x b) (K'.entry_mem_filt z x))
        (by simpa using S.ψ_mem_components f b) (by simp only [List.length_singleton]; omega)
    · rintro _ _ _ _ ⟨f, K, rfl, rfl⟩ ⟨f', K', rfl, rfl⟩
      exact S.sum_creation_mul_annihilation_mem K K'

end GaugeMatterFields

end LGT
