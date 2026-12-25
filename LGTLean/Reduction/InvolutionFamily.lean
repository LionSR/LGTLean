/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.SiteProductSymmetry

/-!
# Products of unitary operators on the sites, and more members of a local symmetry

An operator on the configurations **has unitary factors** in a set `S` of sites
(`LGT.LocalCutoff.HasUnitaryFactors`) if it is a product over the sites of unitary operators that
are one outside `S` and preserve a function `g` of the states of a site. This is closed under
products and contains the operators of single sites; a constant phase can be put into one factor.

Let a family of products of unitary operators be a symmetry of a planar Hamiltonian
(`LGT.LocalCutoff.IsUnitaryProductFamily`). Commuting involutions with unitary factors that commute
with the family and with the terms can be added to it
(`LGT.LocalCutoff.IsUnitaryProductFamily.sum_involutions`). **Their factors at a common site need
not commute**, for example `X₁ X₂` and `Z₁ Z₂` on two qubits.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.
-/

open ManyBody
open scoped lp

noncomputable section

namespace LGT

namespace LocalCutoff

variable {𝔼 κ M Y : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [AddCommGroup M] [Module ℂ M]
  (B : Module.Basis κ ℂ M)

/-- The operator `F'` is the adjoint and the inverse of `F`. -/
def IsUnitaryPair (F F' : Module.End ℂ M) : Prop :=
  IsAdjoint B F F' ∧ F' * F = 1 ∧ F * F' = 1

/-- **`X` is a product of unitary operators** `F_s` on the sites that preserve the function `g` and
are one outside `S`. -/
def HasUnitaryFactors (g : κ → Y) (S : Finset 𝔼) (X : Module.End ℂ ((𝔼 → κ) →₀ ℂ)) : Prop :=
  ∃ F F' : 𝔼 → Module.End ℂ M, IsSiteProduct B X F ∧ (∀ s, IsUnitaryPair B (F s) (F' s)) ∧
    (∀ s l l', B.repr (F s (B l')) l ≠ 0 → g l = g l') ∧ ∀ s ∉ S, F s = 1

variable {B}

theorem IsUnitaryPair.one : IsUnitaryPair B 1 1 := ⟨.one, one_mul 1, one_mul 1⟩

theorem IsUnitaryPair.mul {F F' K K' : Module.End ℂ M} (h : IsUnitaryPair B F F')
    (h' : IsUnitaryPair B K K') : IsUnitaryPair B (F * K) (K' * F') :=
  ⟨h.1.mul h'.1, by rw [mul_assoc, ← mul_assoc F', h.2.1, one_mul, h'.2.1],
    by rw [mul_assoc, ← mul_assoc K, h'.2.2, one_mul, h.2.2]⟩

theorem IsUnitaryPair.of_involution {F : Module.End ℂ M} (h : IsAdjoint B F F) (h2 : F * F = 1) :
    IsUnitaryPair B F F := ⟨h, h2, h2⟩

theorem repr_one_ne_zero {l l' : κ} (h : B.repr ((1 : Module.End ℂ M) (B l')) l ≠ 0) : l = l' := by
  classical
  rw [one_apply_eq_self, B.repr_self, Finsupp.single_apply] at h
  exact ((ite_ne_right_iff.1 h).1).symm

namespace HasUnitaryFactors

variable {g : κ → Y} {S : Finset 𝔼} {X X' : Module.End ℂ ((𝔼 → κ) →₀ ℂ)}

omit [DecidableEq 𝔼] in
theorem one : HasUnitaryFactors B g S 1 :=
  ⟨1, 1, .one, fun _ ↦ .one, fun _ _ _ h ↦ congrArg g (repr_one_ne_zero h), fun _ _ ↦ rfl⟩

omit [DecidableEq 𝔼] in
theorem mul (h : HasUnitaryFactors B g S X) (h' : HasUnitaryFactors B g S X') :
    HasUnitaryFactors B g S (X * X') := by
  classical
  obtain ⟨F, F', h1, h2, h3, h4⟩ := h
  obtain ⟨K, K', h1', h2', h3', h4'⟩ := h'
  refine ⟨F * K, K' * F', h1.mul h1', fun s ↦ (h2 s).mul (h2' s), fun s l l' h0 ↦ ?_,
    fun s hs ↦ by rw [Pi.mul_apply, h4 s hs, h4' s hs, one_mul]⟩
  have h5 := repr_apply_apply_eq_sum B (F s) (K s) l l'
    (s := (B.repr (K s (B l'))).support) fun z hz ↦ Finsupp.mem_support_iff.2 hz
  rw [Pi.mul_apply, mul_apply_eq_comp, h5] at h0
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  exact (h3 s l z (left_ne_zero_of_mul hz)).trans (h3' s z l' (right_ne_zero_of_mul hz))

/-- A unitary operator on one site. -/
theorem siteAction {s : 𝔼} (hs : s ∈ S) {K K' : Module.End ℂ M} (hK : IsUnitaryPair B K K')
    (hg : ∀ l l', B.repr (K (B l')) l ≠ 0 → g l = g l') :
    HasUnitaryFactors B g S (ManyBody.siteAction B s K) := by
  refine ⟨Pi.mulSingle s K, Pi.mulSingle s K', IsSiteProduct.siteAction s K, fun t ↦ ?_,
    fun t l l' h0 ↦ ?_, fun t ht ↦ Pi.mulSingle_eq_of_ne (fun h0 ↦ ht (by rwa [h0])) _⟩
  · by_cases ht : t = s
    · subst ht
      simpa using hK
    · rw [Pi.mulSingle_eq_of_ne ht, Pi.mulSingle_eq_of_ne ht]
      exact .one
  · by_cases ht : t = s
    · subst ht
      rw [Pi.mulSingle_eq_same] at h0
      exact hg l l' h0
    · rw [Pi.mulSingle_eq_of_ne ht] at h0
      exact congrArg g (repr_one_ne_zero h0)

/-- A sign can be put into one factor. -/
theorem smul_sign (h : HasUnitaryFactors B g S X) (hS : S.Nonempty) {c : ℂ} (hc : c * c = 1) :
    HasUnitaryFactors B g S (c • X) := by
  classical
  obtain ⟨s, hs⟩ := hS
  have hcs : star c = c := by
    rcases mul_self_eq_one_iff.1 hc with h1 | h1 <;> rw [h1] <;> simp
  have h1 : HasUnitaryFactors B g S (ManyBody.siteAction B s (c • 1)) := by
    refine siteAction hs (.of_involution ?_ (by rw [smul_mul_smul_comm, hc, one_mul, one_smul]))
      fun l l' h0 ↦ ?_
    · have h2 := (IsAdjoint.one (b := B)).smul c
      rwa [hcs] at h2
    · rw [LinearMap.smul_apply, map_smul, Finsupp.smul_apply] at h0
      exact congrArg g (repr_one_ne_zero (right_ne_zero_of_smul h0))
  have h2 := h1.mul h
  rwa [map_smul, map_one, smul_mul_assoc, one_mul] at h2

omit [DecidableEq 𝔼] in
theorem list_prod {l : List (Module.End ℂ ((𝔼 → κ) →₀ ℂ))}
    (h : ∀ X ∈ l, HasUnitaryFactors B g S X) : HasUnitaryFactors B g S l.prod := by
  induction l with
  | nil => exact .one
  | cons X l ih =>
    rw [List.prod_cons]
    exact (h X List.mem_cons_self).mul (ih fun Y hY ↦ h Y (List.mem_cons_of_mem _ hY))

omit [DecidableEq 𝔼] in
theorem noncommProd {ι : Type*} (s : Finset ι) (X : ι → Module.End ℂ ((𝔼 → κ) →₀ ℂ)) (hc)
    (h : ∀ i ∈ s, HasUnitaryFactors B g S (X i)) :
    HasUnitaryFactors B g S (s.noncommProd X hc) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty]
    exact .one
  | insert i s hi ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih _ fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

end HasUnitaryFactors

variable {P W Q : Type*} [Fintype W] [Fintype Q] {D : PlanarBounds} {Λ : Finset (ℤ × ℤ)}
  {pos : 𝔼 → ↥Λ} {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {f : κ → ℕ} {u : 𝔼 → κ → ℝ}
  {𝒜 : W → Set (Module.End ℂ ((𝔼 → κ) →₀ ℂ) × (𝔼 → Module.End ℂ M))} {Sg : W → Finset 𝔼}

/-- **Commuting involutions with unitary factors can be added to a family of symmetries.** The new
members are given with one choice of their factors and with the adjoints of these. -/
theorem IsUnitaryProductFamily.sum_involutions (h𝒜 : IsUnitaryProductFamily B D pos T f u 𝒜 Sg)
    {g : κ → Y} (hf : ∀ l l', g l = g l' → f l = f l') (hu : ∀ s l l', g l = g l' → u s l = u s l')
    {X : Q → Module.End ℂ ((𝔼 → κ) →₀ ℂ)} {S : Q → Finset 𝔼}
    (hX : ∀ q, HasUnitaryFactors B g (S q) (X q)) (hX2 : ∀ q, X q * X q = 1)
    (hc : ∀ q q', Commute (X q) (X q')) (hc𝒜 : ∀ q w, ∀ a ∈ 𝒜 w, Commute (X q) a.1)
    (hT : ∀ q p, Commute (extendL2 (configBasisL2 𝔼 κ) (X q)) (T p))
    (hS : ∀ q, (S q).Nonempty) (hR : ∀ q, ∀ e ∈ S q, ∀ e' ∈ S q,
      (planeDomainGraph Λ).edist (pos e) (pos e') ≤ D.R)
    (hn : ∀ e, (Finset.univ.filter fun w ↦ e ∈ Sg w).card +
      (Finset.univ.filter fun q ↦ e ∈ S q).card ≤ D.n) :
    ∃ 𝒳 : Q → Set (Module.End ℂ ((𝔼 → κ) →₀ ℂ) × (𝔼 → Module.End ℂ M)),
      (∀ q, (∃ a ∈ 𝒳 q, a.1 = X q) ∧ ∀ a ∈ 𝒳 q, a.1 = X q) ∧
        IsUnitaryProductFamily B D pos T f u (Sum.elim 𝒜 𝒳) (Sum.elim Sg S) := by
  choose F F' h1 h2 h3 h4 using hX
  -- the adjoints of the factors are the factors of the same operator
  have h1' : ∀ q, IsSiteProduct B (X q) (F' q) := fun q ↦ by
    have hY : ∃ Y, IsSiteProduct B Y (F' q) := by
      classical
      refine ⟨(configBasisL2 𝔼 κ).constr ℂ fun y ↦
        ∑ x ∈ Fintype.piFinset fun s ↦ (B.repr (F' q s (B (y s)))).support,
          (∏ s, B.repr (F' q s (B (y s))) (x s)) • configBasisL2 𝔼 κ x, fun x y ↦ ?_⟩
      rw [Module.Basis.constr_basis, map_sum, Finsupp.finsetSum_apply]
      simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, smul_eq_mul,
        Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
      split_ifs with hx
      · rfl
      · rw [Fintype.mem_piFinset, not_forall] at hx
        obtain ⟨s, hs⟩ := hx
        rw [Finsupp.mem_support_iff, not_not] at hs
        exact (Finset.prod_eq_zero (Finset.mem_univ s) hs).symm
    obtain ⟨Y, hY⟩ := hY
    have h5 : Y * X q = 1 := (hY.mul (h1 q)).unique (by
      rw [show F' q * F q = 1 from funext fun s ↦ (h2 q s).2.1]
      exact .one)
    have h6 : Y = X q := by
      rw [← mul_one Y, ← hX2 q, ← mul_assoc, h5, one_mul]
    rwa [h6] at hY
  have h3' : ∀ q s l l', B.repr (F' q s (B l')) l ≠ 0 → g l = g l' := fun q s l l' h0 ↦ by
    rw [← isAdjoint_iff.1 (h2 q s).1, star_ne_zero] at h0
    exact (h3 q s l' l h0).symm
  have h4' : ∀ q, ∀ s ∉ S q, F' q s = 1 := fun q s hs ↦ by
    have h5 := (h2 q s).2.1
    rwa [h4 q s hs, mul_one] at h5
  refine ⟨fun q ↦ {(X q, F q), (X q, F' q)}, fun q ↦ ⟨⟨_, .inl rfl, rfl⟩, ?_⟩, ?_⟩
  · rintro a (rfl | rfl) <;> rfl
  have hfst : ∀ q, ∀ a ∈ ({(X q, F q), (X q, F' q)} : Set _), a.1 = X q := by
    rintro q a (rfl | rfl) <;> rfl
  refine
  { product := ?_, adjoint := ?_, eq_of_ne_zero := ?_, eq_one := ?_, commute := ?_,
    commute_term := ?_, nonempty := ?_, edist_le := ?_, card_le := ?_ }
  · rintro (w | q) a ha
    · exact h𝒜.product w a ha
    · rcases ha with rfl | rfl
      exacts [h1 q, h1' q]
  · rintro (w | q) a ha
    · exact h𝒜.adjoint w a ha
    · rcases ha with rfl | rfl
      · exact ⟨_, .inr rfl, h2 q⟩
      · exact ⟨_, .inl rfl, fun s ↦ ⟨(h2 q s).1.symm, (h2 q s).2.2, (h2 q s).2.1⟩⟩
  · rintro (w | q) a ha s l l' h0
    · exact h𝒜.eq_of_ne_zero w a ha s l l' h0
    · have h5 : g l = g l' := by
        rcases ha with rfl | rfl
        exacts [h3 q s l l' h0, h3' q s l l' h0]
      exact ⟨hf _ _ h5, hu s _ _ h5⟩
  · rintro (w | q) a ha s hs
    · exact h𝒜.eq_one w a ha s hs
    · rcases ha with rfl | rfl
      exacts [h4 q s hs, h4' q s hs]
  · rintro (w | q) (w' | q') hw a ha a' ha'
    · exact h𝒜.commute w w' (fun h0 ↦ hw (by rw [h0])) a ha a' ha'
    · rw [hfst q' a' ha']
      exact (hc𝒜 q' w a ha).symm
    · rw [hfst q a ha]
      exact hc𝒜 q w' a' ha'
    · rw [hfst q a ha, hfst q' a' ha']
      exact hc q q'
  · rintro (w | q) a ha p
    · exact h𝒜.commute_term w a ha p
    · rw [hfst q a ha]
      exact hT q p
  · rintro (w | q)
    exacts [h𝒜.nonempty w, hS q]
  · rintro (w | q)
    exacts [h𝒜.edist_le w, hR q]
  · intro e
    refine le_trans (le_of_eq ?_) (hn e)
    rw [← Finset.card_disjSum]
    congr 1
    ext x
    rcases x with w | q <;> simp

end LocalCutoff

end LGT

end
