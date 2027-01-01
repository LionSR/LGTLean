/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ElementInfluence
import LGTLean.Net.GroupDuality
import LGTLean.Net.WiredComparison

/-!
# The quotient for one plaquette, and the law of the closed plaquettes with fixed links outside

The random clusters of the plaquettes and links of a box for a finite abelian group `B` with `q`
elements. A set `O` of open elements is *exact* (`LGT.CubicCells.IsExactSet`) if every chain of
plaquettes, whose boundary is in the open links, is at the closed plaquettes the surface of a
function on the cubes and the exterior. This is so without open links, and if the open links are
those that are not in the interior of a sub-box, and all plaquettes that are not in its interior are
open: free and fixed links outside.

* `LGT.CubicCells.ratio_plaq_of_reach`, `LGT.CubicCells.ratio_plaq_of_not_reach`: **for an exact
  set the quotient of the numbers of solutions with and without a plaquette `e` is `1 / q` if the
  two cubes at `e` are joined by other closed plaquettes, and `1` if not.**
* `LGT.CubicCells.groupFactor_eq_comp`: **so for fixed links outside, the closed plaquettes in the
  interior have the law of the open bonds of the Potts model with `q` colours on the cubes of the
  sub-box**, without the exterior.

This file mentions no quantum model; it belongs in QICLean.
-/

open Finset

noncomputable section

namespace LGT.CubicCells

open GroupClusters GroupChains FactorClusters Clusters RandomCluster HomogeneousClusters

variable {n : Fin 3 → ℕ} {B : Type*} [AddCommGroup B] [Finite B]

/-- Chains with their boundary in the open links are surfaces at the closed plaquettes. -/
def IsExactSet (B : Type*) [AddCommGroup B] (O : Finset (BoxPlaq n ⊕ BoxLink n)) : Prop :=
  ∀ S : BoxPlaq n → AddChar B ℂ,
    (∀ l, .inr l ∉ O → OrientedCells.boundary n (AddChar B ℂ) S l = 0) →
      ∃ g : Option (BoxCube n) → AddChar B ℂ, ∀ p, .inl p ∉ O →
        S p = OrientedCells.cubeSurface g p

omit [Finite B] in
/-- **Free links.** -/
theorem isExactSet_of_no_links {O : Finset (BoxPlaq n ⊕ BoxLink n)} (hO : ∀ l, .inr l ∉ O) :
    IsExactSet B O := fun S hS ↦ by
  obtain ⟨g, hg⟩ := (OrientedCells.boundary_eq_zero_iff S).1 (funext fun l ↦ hS l (hO l))
  exact ⟨g, fun p _ ↦ hg p⟩

omit [Finite B] in
/-- **Fixed links outside of a sub-box.** -/
theorem isExactSet_of_outside {lo hi : Fin 3 → ℕ} (hn : ∀ j, hi j ≤ n j)
    {O : Finset (BoxPlaq n ⊕ BoxLink n)} (hO : ∀ l, .inr l ∈ O → ¬InnerLink lo hi l)
    (hO' : ∀ p, .inl p ∉ O → InnerPlaq lo hi p) : IsExactSet B O := fun S hS ↦ by
  obtain ⟨g, -, -, hg⟩ := OrientedCells.exists_cubes_eq hn (S := S) fun l hl ↦
    hS l fun h ↦ hO l h hl
  exact ⟨g, fun p hp ↦ hg p (hO' p hp)⟩

/-- The solutions as an annihilator. -/
theorem mem_solutions_iff_annihilator {O : Finset (BoxPlaq n ⊕ BoxLink n)} {σ : BoxLink n → B} :
    σ ∈ solutions (constraint B) O ↔ σ ∈ annihilator (openSpan
      (OrientedCells.boundary n (AddChar B ℂ)) {p | .inl p ∈ O} {l | .inr l ∈ O}) := by
  rw [mem_annihilator_openSpan, mem_solutions]
  exact ⟨fun h ↦ ⟨fun p hp ↦ h (.inl p) hp, fun l hl ↦ h (.inr l) hl⟩,
    fun h e he ↦ by rcases e with p | l; exacts [h.1 p he, h.2 l he]⟩

omit [Finite B] in
/-- The number of the solutions with one plaquette more. -/
theorem card_solutions_insert (O : Finset (BoxPlaq n ⊕ BoxLink n)) (e : BoxPlaq n) :
    Nat.card (solutions (constraint B) O) =
      Nat.card ((solutions (constraint B) O).map (flux B e)) *
        Nat.card (solutions (constraint B) (insert (.inl e) O)) := by
  let r : solutions (constraint B) O →+ B := (flux B e).comp (solutions (constraint B) O).subtype
  have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup r.ker
  have h2 : r.range = (solutions (constraint B) O).map (flux B e) := by
    rw [AddMonoidHom.range_comp, AddSubgroup.range_subtype]
  have h3 : Nat.card r.ker = Nat.card (solutions (constraint B) (insert (.inl e) O)) := by
    refine Nat.card_congr
      { toFun := fun σ ↦ ⟨σ.val.val, mem_solutions.2 fun x hx ↦ ?_⟩
        invFun := fun σ ↦ ⟨⟨σ.val, solutions_anti _ (subset_insert _ _) σ.property⟩, ?_⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    · rcases mem_insert.1 hx with rfl | hx
      · exact AddMonoidHom.mem_ker.1 σ.property
      · exact mem_solutions.1 σ.val.property x hx
    · exact AddMonoidHom.mem_ker.2 (mem_solutions.1 σ.property (.inl e) (mem_insert_self _ _))
  rwa [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange r).toEquiv, h2, h3] at h1

theorem ratio_plaq_eq (O : Finset (BoxPlaq n ⊕ BoxLink n)) (e : BoxPlaq n) :
    ratio (groupFactor n B) (.inl e) O =
      (Nat.card ((solutions (constraint B) O).map (flux B e)) : ℝ)⁻¹ := by
  have h1 := congrArg (Nat.cast : ℕ → ℝ) (card_solutions_insert (B := B) O e)
  push_cast at h1
  have h2 : groupFactor n B O = (Nat.card ((solutions (constraint B) O).map (flux B e)) : ℝ) *
      groupFactor n B (insert (.inl e) O) := h1
  rw [ratio, h2, div_mul_cancel_right₀ ((groupFactor n B).pos _).ne']

omit [Finite B] in
/-- A function without steps at a set of plaquettes is constant on its clusters. -/
theorem eq_of_reach {A : Type*} {g : Option (BoxCube n) → A} {ω : Finset (BoxPlaq n)}
    (h : ∀ p ∈ ω, g (plaqSrc p) = g (plaqDst p)) {x y : Option (BoxCube n)}
    (hxy : Reach plaqEnds ω {x} y) : g y = g x := by
  induction hxy with
  | start hv => rw [mem_singleton.1 hv]
  | step _ he hu hv ih =>
    have h1 := h _ he
    simp only [plaqEnds, mem_insert, mem_singleton] at hu hv
    rw [← ih]
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    exacts [rfl, h1.symm, h1, rfl]

section

variable {O : Finset (BoxPlaq n ⊕ BoxLink n)} {e : BoxPlaq n} {ω : Finset (BoxPlaq n)}

/-- **The cubes at `e` are joined by other closed plaquettes.** -/
theorem ratio_plaq_of_reach (hO : IsExactSet B O) (he : .inl e ∉ O) (hω : ∀ p ∈ ω, .inl p ∉ O)
    (heω : e ∉ ω) (h : Reach plaqEnds ω {plaqSrc e} (plaqDst e)) :
    ratio (groupFactor n B) (.inl e) O = (Nat.card B : ℝ)⁻¹ := by
  classical
  have h1 : (solutions (constraint B) O).map (flux B e) = ⊤ := by
    by_contra h0
    obtain ⟨b, hb⟩ : ∃ b, b ∉ (solutions (constraint B) O).map (flux B e) := by
      by_contra h2
      push Not at h2
      exact h0 (eq_top_iff.2 fun b _ ↦ h2 b)
    -- a character that is trivial on the fluxes
    obtain ⟨ψ, hψ⟩ := AddChar.exists_apply_ne_zero.2
      (show (QuotientAddGroup.mk b : B ⧸ (solutions (constraint B) O).map (flux B e)) ≠ 0 from
        fun h ↦ hb ((QuotientAddGroup.eq_zero_iff b).1 h))
    let χ : AddChar B ℂ := ψ.compAddMonoidHom (QuotientAddGroup.mk' _)
    have hχ : ∀ σ ∈ solutions (constraint B) O, χ (flux B e σ) = 1 := fun σ hσ ↦ by
      change ψ (QuotientAddGroup.mk (flux B e σ)) = 1
      rw [(QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_map_of_mem _ hσ),
        AddChar.map_zero_eq_one]
    have h2 : OrientedCells.boundary n (AddChar B ℂ) (Pi.single e χ) ∈ openSpan
        (OrientedCells.boundary n (AddChar B ℂ)) {p | .inl p ∈ O} {l | .inr l ∈ O} := by
      by_contra h3
      obtain ⟨σ, hσ, h4⟩ := exists_eval_ne_one h3
      refine h4 ?_
      rw [eval_boundary, prod_eq_single e (fun q _ hq ↦ by rw [Pi.single_eq_of_ne hq]; rfl)
        fun h ↦ (h (mem_univ _)).elim, Pi.single_eq_same]
      exact hχ σ (mem_solutions_iff_annihilator.2 hσ)
    obtain ⟨_, ⟨S, hS, rfl⟩, c, hc, h3⟩ := AddSubgroup.mem_sup.1 h2
    obtain ⟨g, hg⟩ := hO (Pi.single e χ - S) fun l hl ↦ by
      rw [map_sub, ← h3, add_sub_cancel_left]
      exact hc l hl
    have h4 : ∀ p ∈ ω, g (plaqSrc p) = g (plaqDst p) := fun p hp ↦ by
      have h5 := hg p (hω p hp)
      have hpe : p ≠ e := fun h ↦ heω (h ▸ hp)
      rw [Pi.sub_apply, Pi.single_eq_of_ne hpe, hS p (hω p hp), sub_zero] at h5
      exact (sub_eq_zero.1 h5.symm).symm
    have h5 := hg e he
    rw [Pi.sub_apply, Pi.single_eq_same, hS e he, sub_zero, OrientedCells.cubeSurface,
      eq_of_reach h4 h, sub_self] at h5
    refine hψ ?_
    change χ b = 1
    rw [h5]
    rfl
  rw [ratio_plaq_eq, h1, AddSubgroup.card_top]

/-- **They are not joined.** `ω` contains all other closed plaquettes. -/
theorem ratio_plaq_of_not_reach (hω : ∀ p, .inl p ∉ O → p ≠ e → p ∈ ω)
    (h : ¬Reach plaqEnds ω {plaqSrc e} (plaqDst e)) :
    ratio (groupFactor n B) (.inl e) O = 1 := by
  classical
  have h1 : (solutions (constraint B) O).map (flux B e) = ⊥ := by
    refine (AddSubgroup.eq_bot_iff_forall _).2 ?_
    rintro _ ⟨σ, hσ, rfl⟩
    refine AddChar.forall_apply_eq_zero.1 fun χ ↦ ?_
    let g : Option (BoxCube n) → AddChar B ℂ := fun x ↦
      if Reach plaqEnds ω {plaqSrc e} x then 0 else χ
    have h2 := eval_boundary (OrientedCells.cubeSurface g) σ
    have h0 : OrientedCells.boundary n (AddChar B ℂ) (OrientedCells.cubeSurface g) = 0 :=
      (OrientedCells.boundary_eq_zero_iff _).2 ⟨g, fun _ ↦ rfl⟩
    rw [h0, prod_eq_single e (fun p _ hp ↦ ?_) fun h ↦ (h (mem_univ _)).elim] at h2
    · have h3 : OrientedCells.cubeSurface g e = χ := by
        change g (plaqDst e) - g (plaqSrc e) = χ
        rw [show g (plaqDst e) = χ from ite_eq_right h,
          show g (plaqSrc e) = 0 from ite_eq_left (.start (mem_singleton_self _)), sub_zero]
      rw [h3] at h2
      rw [← h2]
      simp [eval]
    · by_cases hpO : .inl p ∈ O
      · have h3 : flux B p σ = 0 := mem_solutions.1 hσ (.inl p) hpO
        rw [h3, AddChar.map_zero_eq_one]
      · have hpω := hω p hpO hp
        have h3 : Reach plaqEnds ω {plaqSrc e} (plaqSrc p) ↔
            Reach plaqEnds ω {plaqSrc e} (plaqDst p) :=
          ⟨fun h ↦ .step h hpω (by simp [plaqEnds]) (by simp [plaqEnds]),
            fun h ↦ .step h hpω (by simp [plaqEnds]) (by simp [plaqEnds])⟩
        have h4 : OrientedCells.cubeSurface g p = 0 := by
          change g (plaqDst p) - g (plaqSrc p) = 0
          simp only [g, if_congr h3 rfl rfl, sub_self]
        rw [h4]
        rfl
  rw [ratio_plaq_eq, h1, AddSubgroup.card_bot, Nat.cast_one, inv_one]

end

/-! ### The law -/

/-- The number of the functions on the cubes that are constant on the clusters. -/
def cubeCount (B : Type*) [AddCommGroup B] (ω : Finset (BoxPlaq n)) : ℕ :=
  Nat.card (comp (fun p : BoxPlaq n ↦ constOn (AddChar B ℂ) (plaqEnds p))
    (constOn (AddChar B ℂ) ∅) ω)

/-- **The factor in terms of the closed plaquettes.** `O₀` are open elements, and the plaquettes in
`ω` are closed. If all these sets are exact, the factor is `q ^ |ω|` times the number of the
functions on the cubes that are constant on the clusters of `ω`, up to a constant. -/
theorem groupFactor_eq_comp {O₀ : Finset (BoxPlaq n ⊕ BoxLink n)} (hO₀ : ∀ p, .inl p ∈ O₀)
    (ω : Finset (BoxPlaq n)) (hex : ∀ ω' ⊆ ω, IsExactSet B (O₀ \ ω'.map .inl)) :
    groupFactor n B (O₀ \ ω.map .inl) * cubeCount B (∅ : Finset (BoxPlaq n)) =
      groupFactor n B O₀ * (Nat.card B ^ #ω * cubeCount B ω) := by
  classical
  induction ω using Finset.induction_on with
  | empty => simp
  | insert e ω he ih =>
    have ih := ih fun ω' h ↦ hex ω' (h.trans (subset_insert e ω))
    have hmem : ∀ p, .inl p ∉ O₀ \ (insert e ω).map .inl ↔ p = e ∨ p ∈ ω := fun p ↦ by
      by_cases hp : p = e <;> simp [hO₀ p, hp]
    have hins : insert (.inl e) (O₀ \ (insert e ω).map .inl) = O₀ \ ω.map .inl := by
      ext (p | l)
      · by_cases hp : p = e
        · subst hp; simp [hO₀, he]
        · simp [hO₀, hp]
      · simp
    have hq : (Nat.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
    have hpos := ((groupFactor n B).pos (O₀ \ (insert e ω).map .inl)).ne'
    have hends : ∀ v, v ∈ plaqEnds e ↔ v = plaqSrc e ∨ v = plaqDst e := fun v ↦ by
      simp [plaqEnds]
    by_cases h : Reach plaqEnds ω {plaqSrc e} (plaqDst e)
    · have h1 := ratio_plaq_of_reach (B := B) (hex _ subset_rfl) ((hmem e).2 (.inl rfl))
        (fun p hp ↦ (hmem p).2 (.inr hp)) he h
      rw [ratio, hins, div_eq_iff hpos] at h1
      have h2 : cubeCount B (insert e ω) = cubeCount B ω :=
        card_comp_insert_of_reach (G := AddChar B ℂ) (B := ∅) (fun v hv ↦ (hends v).1 hv) h
      rw [h2, card_insert_of_notMem he, pow_succ]
      rw [h1] at ih
      field_simp at ih
      linear_combination ih
    · have h1 := ratio_plaq_of_not_reach (B := B) (O := O₀ \ (insert e ω).map .inl) (e := e)
        (ω := ω) (fun p hp hpe ↦ ((hmem p).1 hp).resolve_left hpe) h
      rw [ratio, hins, div_eq_one_iff_eq hpos] at h1
      have h2 : Nat.card (AddChar B ℂ) * cubeCount B (insert e ω) = cubeCount B ω :=
        card_comp_insert_of_not_reach (G := AddChar B ℂ) (B := ∅) hends h
          fun b hb ↦ (notMem_empty b hb).elim
      rw [card_char] at h2
      rw [← h1, ih, ← h2, card_insert_of_notMem he, pow_succ]
      push_cast
      ring

end LGT.CubicCells
