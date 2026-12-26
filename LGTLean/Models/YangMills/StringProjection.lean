/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.StringSpace

/-!
# A gauge-invariant local operator on a string of flux

Let `Π_X` be the projection on the states with a string of flux in the set `X` of sites
(`LGT.YangMills.MatterSites.stringProj`), and let `T` be an even operator on `X` that commutes with
the gauge transformations and preserves the idle factors.

* `LGT.YangMills.MatterSites.exists_stringProj_mul_mul`: **`Π_X T Π_X = c Π_X`.** The matrix
  elements between two strings with given colours of the vertices vanish unless the colours agree at
  the ends of the intervals of the string in `X`, and are otherwise all equal
  (`LGT.YangMills.MatterSites.exists_apply_eq`).
* `LGT.YangMills.MatterSites.isRefOn_of_isQuietOn`: let `x` be a configuration in `T Π_X ψ` in which
  the only flux in `X` is on the links of the string. Then these links carry `A`, as in the
  reference. So the representation of the string cannot change to another one, not even to one with
  the same energy.

* `LGT.YangMills.MatterSites.labels_of_sub_ne_zero`: so the configurations in `(1 - Π_X) T Π_X ψ`
  have flux in `X` outside the string, or a quark in `X`.

In all cases the state outside `X` is arbitrary.
-/

open Matrix ManyBody Module LGT.CompactGroup LGT.ProductVacuum LGT.FluxTail
open scoped TensorProduct lp InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G]
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {R : IrrepFamily G d}
  {m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)} {r : ℕ} {o : Σ J, d J × d J} {μ₀ : m} {μ : V → m}
  {A : ι} {s : Fin r → E} {p : Fin (r + 1) → V} {X : Finset (E ⊕ V)}
  {x y : E ⊕ V → (Σ J, d J × d J) × m} {δ : V → m → ℝ} {t : V → m → ℂ} {rk : V ↪ ℕ}

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
/-- The other sites are neutral at a vertex of the string. -/
theorem IsQuietOn.isNeutralAt (h : IsQuietOn o μ₀ μ s X x) (hp : IsStringPath Λ s p)
    (hO : IsTrivialIrrep R o.1)
    (hc : ∀ v g, ((matter v).charge g).val (bm (μ v)) = bm (μ v)) (i : Fin (r + 1))
    {S : Finset (E ⊕ V)}
    (hS : ∀ k : Fin r, .inl (s k) ∈ X → k.castSucc = i ∨ k.succ = i → .inl (s k) ∈ S) :
    IsNeutralAt R bm Λ matter (p i) X S x where
  link e he he' hv := by
    by_cases h1 : ∃ k, s k = e
    · obtain ⟨k, rfl⟩ := h1
      refine (he' (hS k he ?_)).elim
      rw [hp.src, hp.dst] at hv
      exact hv.imp (fun h ↦ hp.injective h) fun h ↦ hp.injective h
    · push Not at h1
      rw [h.off e he h1]
      exact hO
  matter hv g := by rw [h.site _ hv]; exact hc _ g

/-- There is one state of a link without flux. -/
private theorem eq_of_trivial (hO : IsTrivialIrrep R o.1) {z w : (Σ J, d J × d J) × m}
    (h1 : z.1.1 = o.1) (h2 : w.1.1 = o.1) (h3 : z.2 = μ₀) (h4 : w.2 = μ₀) : z = w := by
  have := hO.subsingleton
  obtain ⟨⟨J, a, q⟩, ν⟩ := z
  obtain ⟨⟨J', a', q'⟩, ν'⟩ := w
  obtain rfl : J = o.1 := h1
  obtain rfl : J' = o.1 := h2
  obtain rfl : ν = μ₀ := h3
  obtain rfl : ν' = ν := h4
  rw [Subsingleton.elim a a', Subsingleton.elim q q']

omit [∀ J, DecidableEq (d J)] [∀ J, Fintype (d J)] [DecidableEq V] [DecidableEq E] [Fintype V]
  [Fintype E] in
/-- The label of a link of the string. -/
theorem IsRefOn.exists_eq (h : IsRefOn o μ₀ μ A s X x) {k : Fin r} (hk : .inl (s k) ∈ X) :
    ∃ a q : d A, x (.inl (s k)) = (⟨A, a, q⟩, μ₀) := by
  have h1 := h.on k hk
  have h2 := h.idle _ hk
  obtain ⟨⟨⟨J, a, q⟩, ν⟩, hx⟩ : ∃ z, z = x (.inl (s k)) := ⟨_, rfl⟩
  rw [← hx] at h1 h2 ⊢
  obtain rfl : J = A := h1
  obtain rfl : ν = μ₀ := h2
  exact ⟨a, q, rfl⟩

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hM : ∀ v, IsUnitaryMatter bm (matter v))
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (hb : IsIrrepBasis R b) (hp : IsStringPath Λ s p) (hO : IsTrivialIrrep R o.1)
  (hc : ∀ v g, ((matter v).charge g).val (bm (μ v)) = bm (μ v))

local notation "𝐊" => stringSpace b bm Λ matter o μ₀ μ A s p X
local notation "𝐏" => stringProj b bm Λ matter o μ₀ μ A s p X
local notation "𝐑" => partialL2 b bm Λ matter X
local notation "𝐰" => colourConfig (A := A) μ₀ s X

include hl hr hM hb hp hO hc

/-! ### States with a string -/

/-- **The value of a state with a string does not depend on the colour of an inner vertex.** -/
theorem apply_colourConfig_update {ψ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)} (hψ : ψ ∈ 𝐊)
    (hy : IsRefOn o μ₀ μ A s X y) {k l : Fin r} (hkl : k.succ = l.castSucc)
    (hk : .inl (s k) ∈ X) (hl' : .inl (s l) ∈ X) (c : Fin (r + 1) → d A) (a : d A) :
    ψ (𝐰 y (Function.update c k.succ a)) = ψ (𝐰 y c) := by
  have hs := hp.link_injective
  have hne : s k ≠ s l := fun h ↦ by
    have h1 := hs h
    subst h1
    exact absurd hkl (Fin.castSucc_lt_succ (i := k)).ne'
  have hn : IsNeutralAt R bm Λ matter (p k.succ) X {.inl (s k), .inl (s l)} (𝐰 y c) :=
    (isRefOn_colourConfig hs hy c).toIsQuietOn.isNeutralAt hp hO hc _ fun j _ h ↦ by
      rcases h with h | h
      · rw [hkl] at h
        rw [Fin.castSucc_injective _ h]; simp
      · rw [Fin.succ_injective _ h]; simp
  obtain ⟨z, hz⟩ := (apply_pair (J := A) (K := A) hl hr hM hb hne hk hl' (hp.dst k)
    (by rw [hp.src]; exact fun h ↦ (Fin.castSucc_lt_succ (i := k)).ne (hp.injective h))
    (by rw [hp.src, hkl])
    (by rw [hp.dst, hkl]; exact fun h ↦ (Fin.castSucc_lt_succ (i := l)).ne' (hp.injective h)) hn
    (hψ.2 k l hkl hk hl')).2 (c l.succ) (c k.castSucc) μ₀ μ₀
  have key : ∀ a, ψ (𝐰 y (Function.update c k.succ a)) = z := fun a ↦ by
    rw [colourConfig_update_pair hs c hkl hk hl', hz, ite_eq_left rfl]
  rw [key, ← key (c k.succ), Function.update_eq_self]

/-- **The configurations of a state with a string** are given by the colours of the vertices. -/
theorem exists_eq_colourConfig [Nonempty (d A)] {ψ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)}
    (hψ : ψ ∈ 𝐊) (hx : ψ x ≠ 0) (hy : IsRefOn o μ₀ μ A s X y) (hxy : ∀ u ∉ X, x u = y u) :
    ∃ c, x = 𝐰 y c := by
  classical
  have hs := hp.link_injective
  have hxR := hψ.1 x hx
  choose! a q haq using fun k ↦ hxR.exists_eq (k := k)
  -- the colours agree at the inner vertices
  have hmatch : ∀ k l : Fin r, k.succ = l.castSucc → .inl (s k) ∈ X → .inl (s l) ∈ X →
      a l = q k := fun k l hkl hk hl' ↦ by
    have hne : s k ≠ s l := fun h ↦ by
      have h1 := hs h
      subst h1
      exact absurd hkl (Fin.castSucc_lt_succ (i := k)).ne'
    have hn : IsNeutralAt R bm Λ matter (p k.succ) X {.inl (s k), .inl (s l)} x :=
      hxR.toIsQuietOn.isNeutralAt hp hO hc _ fun j _ h ↦ by
        rcases h with h | h
        · rw [hkl] at h
          rw [Fin.castSucc_injective _ h]; simp
        · rw [Fin.succ_injective _ h]; simp
    obtain ⟨z, hz⟩ := (apply_pair (J := A) (K := A) hl hr hM hb hne hk hl' (hp.dst k)
      (by rw [hp.src]; exact fun h ↦ (Fin.castSucc_lt_succ (i := k)).ne (hp.injective h))
      (by rw [hp.src, hkl])
      (by rw [hp.dst, hkl]; exact fun h ↦ (Fin.castSucc_lt_succ (i := l)).ne' (hp.injective h)) hn
      (hψ.2 k l hkl hk hl')).2 (q l) (a k) μ₀ μ₀
    by_contra h0
    refine hx ?_
    have h1 := hz (a l) (q k)
    rwa [ite_eq_right h0, ← haq l hl', Function.update_eq_self, ← haq k hk,
      Function.update_eq_self] at h1
  let c : Fin (r + 1) → d A := fun i ↦
    if h : ∃ k : Fin r, k.succ = i ∧ .inl (s k) ∈ X then q h.choose
    else if h : ∃ l : Fin r, l.castSucc = i ∧ .inl (s l) ∈ X then a h.choose
    else Classical.arbitrary _
  have hc1 : ∀ k : Fin r, .inl (s k) ∈ X → c k.succ = q k := fun k hk ↦ by
    have h : ∃ k' : Fin r, k'.succ = k.succ ∧ .inl (s k') ∈ X := ⟨k, rfl, hk⟩
    refine (dite_eq_left h).trans ?_
    rw [Fin.succ_injective _ h.choose_spec.1]
  have hc2 : ∀ l : Fin r, .inl (s l) ∈ X → c l.castSucc = a l := fun l hl' ↦ by
    by_cases h1 : ∃ k : Fin r, k.succ = l.castSucc ∧ .inl (s k) ∈ X
    · obtain ⟨k, hkl, hk⟩ := h1
      rw [← hkl, hc1 k hk, hmatch k l hkl hk hl']
    · have h : ∃ l' : Fin r, l'.castSucc = l.castSucc ∧ .inl (s l') ∈ X := ⟨l, rfl, hl'⟩
      refine (dite_eq_right h1).trans ((dite_eq_left h).trans ?_)
      rw [Fin.castSucc_injective _ h.choose_spec.1]
  refine ⟨c, funext fun u ↦ ?_⟩
  by_cases hu : u ∈ X
  swap
  · rw [colourConfig_of_notMem c hu, hxy u hu]
  rcases u with e | v
  · by_cases h1 : ∃ k, s k = e
    · obtain ⟨k, rfl⟩ := h1
      rw [colourConfig_on hs c hu, hc1 k hu, hc2 k hu, haq k hu]
    · push Not at h1
      rw [colourConfig_off c fun k _ h2 ↦ h1 k (Sum.inl_injective h2).symm]
      exact eq_of_trivial hO (hxR.off e hu h1) (hy.off e hu h1) (hxR.idle e hu) (hy.idle e hu)
  · rw [hxR.site v hu]
    exact (hy.site v hu).symm

/-! ### The matrix elements -/

variable {B : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m) →L[ℂ]
  ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)}

/-- One link of the string in `X` ends at the vertex `i`, and not two. -/
def IsFreeEnd (s : Fin r → E) (X : Finset (E ⊕ V)) (i : Fin (r + 1)) : Prop :=
  ¬((∃ k : Fin r, k.succ = i ∧ .inl (s k) ∈ X) ↔ ∃ l : Fin r, l.castSucc = i ∧ .inl (s l) ∈ X)

/-- **The colours at an end**: the matrix elements of an operator that commutes with the restricted
rotations vanish for different colours, and do not depend on the common colour. -/
theorem apply_end (hB : ∀ v h, Commute B (𝐑 (Pi.mulSingle v h))) (hy : IsRefOn o μ₀ μ A s X y)
    {i : Fin (r + 1)} (hi : IsFreeEnd s X i) (c c' : Fin (r + 1) → d A) :
    (c i ≠ c' i → B (ketL2 (𝐰 y c')) (𝐰 y c) = 0) ∧ (c i = c' i → ∀ a,
      B (ketL2 (𝐰 y (Function.update c' i a))) (𝐰 y (Function.update c i a)) =
        B (ketL2 (𝐰 y c')) (𝐰 y c)) := by
  have hs := hp.link_injective
  -- the matrix elements after a change of the colour
  suffices h : ∃ z : ℂ, ∀ a a', B (ketL2 (𝐰 y (Function.update c' i a)))
      (𝐰 y (Function.update c i a')) = if a' = a then z else 0 by
    obtain ⟨z, hz⟩ := h
    have h1 := hz (c' i) (c i)
    rw [Function.update_eq_self, Function.update_eq_self] at h1
    refine ⟨fun hne ↦ by rw [h1, ite_eq_right hne], fun heq a ↦ ?_⟩
    rw [hz, h1, ite_eq_left rfl, ite_eq_left heq]
  have hq : ∀ c : Fin (r + 1) → d A, IsQuietOn o μ₀ μ s X (𝐰 y c) := fun c ↦
    (isRefOn_colourConfig hs hy c).toIsQuietOn
  by_cases hin : ∃ k : Fin r, k.succ = i ∧ .inl (s k) ∈ X
  · have hout : ¬∃ l : Fin r, l.castSucc = i ∧ .inl (s l) ∈ X := fun h ↦
      hi ⟨fun _ ↦ h, fun _ ↦ hin⟩
    obtain ⟨k, rfl, hk⟩ := hin
    push Not at hout
    have hn : ∀ c : Fin (r + 1) → d A,
        IsNeutralAt R bm Λ matter (p k.succ) X {.inl (s k)} (𝐰 y c) := fun c ↦
      (hq c).isNeutralAt hp hO hc _ fun j hj h ↦ by
        rcases h with h | h
        · exact (hout j h hj).elim
        · rw [Fin.succ_injective _ h]; simp
    obtain ⟨z, hz⟩ := apply_in (K := A) hl hr hM hb hk (hp.dst k)
      (by rw [hp.src]; exact fun h ↦ (Fin.castSucc_lt_succ (i := k)).ne (hp.injective h))
      (hn c) (hn c') (hB _) (c' k.castSucc) (c k.castSucc) μ₀ μ₀
    refine ⟨z, fun a a' ↦ ?_⟩
    rw [colourConfig_update_in hs c hk fun l h ↦ hout l h.symm,
      colourConfig_update_in hs c' hk fun l h ↦ hout l h.symm, hz]
  · obtain ⟨l, rfl, hl'⟩ : ∃ l : Fin r, l.castSucc = i ∧ .inl (s l) ∈ X := by
      by_contra h
      exact hi ⟨fun h' ↦ (hin h').elim, fun h' ↦ (h h').elim⟩
    push Not at hin
    have hn : ∀ c : Fin (r + 1) → d A,
        IsNeutralAt R bm Λ matter (p l.castSucc) X {.inl (s l)} (𝐰 y c) := fun c ↦
      (hq c).isNeutralAt hp hO hc _ fun j hj h ↦ by
        rcases h with h | h
        · rw [Fin.castSucc_injective _ h]; simp
        · exact (hin j h hj).elim
    obtain ⟨z, hz⟩ := (apply_out (J := A) (K := A) hl hr hM hb hl' (hp.src l)
      (by rw [hp.dst]; exact fun h ↦ (Fin.castSucc_lt_succ (i := l)).ne' (hp.injective h))
      (hn c) (hn c') (hB _)).2 (c' l.succ) (c l.succ) μ₀ μ₀
    refine ⟨z, fun a a' ↦ ?_⟩
    rw [colourConfig_update_out hs c hl' hin, colourConfig_update_out hs c' hl' hin, hz]

/-- **All matrix elements between strings with the same colours at the ends are equal.** -/
theorem apply_colourConfig_eq (hB : ∀ v h, Commute B (𝐑 (Pi.mulSingle v h)))
    (hBK : ∀ ψ, B ψ ∈ 𝐊) (hBK' : ∀ ψ, star B ψ ∈ 𝐊) (hy : IsRefOn o μ₀ μ A s X y)
    (c c' c₀ : Fin (r + 1) → d A) (h : ∀ i, IsFreeEnd s X i → c i = c' i) :
    B (ketL2 (𝐰 y c')) (𝐰 y c) = B (ketL2 (𝐰 y c₀)) (𝐰 y c₀) := by
  classical
  have hs := hp.link_injective
  -- the change of the colour of one vertex
  have step : ∀ (c c' : Fin (r + 1) → d A) (i : Fin (r + 1)) (a : d A),
      (IsFreeEnd s X i → c i = c' i) →
      B (ketL2 (𝐰 y (Function.update c' i a))) (𝐰 y (Function.update c i a)) =
        B (ketL2 (𝐰 y c')) (𝐰 y c) := fun c c' i a h ↦ by
    by_cases hi : IsFreeEnd s X i
    · exact (apply_end hl hr hM hb hp hO hc hB hy hi c c').2 (h hi) a
    have hi' := not_not.1 hi
    by_cases hin : ∃ k : Fin r, k.succ = i ∧ .inl (s k) ∈ X
    · obtain ⟨l, hl', hlX⟩ := hi'.1 hin
      obtain ⟨k, rfl, hk⟩ := hin
      rw [apply_colourConfig_update hl hr hM hb hp hO hc (hBK _) hy hl'.symm hk hlX]
      have h1 : ∀ z w, B (ketL2 z) w = star (star B (ketL2 w) z) := fun z w ↦ by
        rw [star_ketL2_apply, star_star]
      rw [h1, h1, apply_colourConfig_update hl hr hM hb hp hO hc (hBK' _) hy hl'.symm hk hlX]
    · have hout : ¬∃ l : Fin r, l.castSucc = i ∧ .inl (s l) ∈ X := fun h ↦ hin (hi'.2 h)
      push Not at hin hout
      rw [colourConfig_update_none hs c hin hout, colourConfig_update_none hs c' hin hout]
  have key : ∀ I : Finset (Fin (r + 1)),
      B (ketL2 (𝐰 y (I.piecewise c₀ c'))) (𝐰 y (I.piecewise c₀ c)) =
        B (ketL2 (𝐰 y c')) (𝐰 y c) := fun I ↦ by
    induction I using Finset.induction_on with
    | empty => rw [Finset.piecewise_empty, Finset.piecewise_empty]
    | insert i I hi ih =>
      rw [Finset.piecewise_insert, Finset.piecewise_insert, step _ _ i _ fun h1 ↦ ?_, ih]
      rw [Finset.piecewise_eq_of_notMem _ _ _ hi, Finset.piecewise_eq_of_notMem _ _ _ hi, h i h1]
  rw [← key Finset.univ, Finset.piecewise_univ, Finset.piecewise_univ]

variable (o μ₀ μ A s X) in
/-- The pairs of strings with the same colours at the ends. -/
def SameEnds (x y : E ⊕ V → (Σ J, d J × d J) × m) : Prop :=
  IsRefOn o μ₀ μ A s X y ∧ ∃ c c' : Fin (r + 1) → d A,
    x = colourConfig μ₀ s X y c ∧ y = colourConfig μ₀ s X y c' ∧ ∀ i, IsFreeEnd s X i → c i = c' i

open Classical in
/-- **The matrix elements of a covariant operator on `X` between states with a string.** -/
theorem exists_apply_eq [Nonempty (d A)]
    (hBX : B ∈ (evenNet (E := E) (Σ J, d J × d J) t μ₀ rk).region X)
    (hB : ∀ v h, Commute B (𝐑 (Pi.mulSingle v h)))
    (hBK : ∀ ψ, B ψ ∈ 𝐊) (hBK' : ∀ ψ, star B ψ ∈ 𝐊) :
    ∃ z : ℂ, ∀ x y, B (ketL2 y) x = if SameEnds o μ₀ μ A s X x y then z else 0 := by
  let _ := rankOrder rk
  have hs := hp.link_injective
  let c₀ : Fin (r + 1) → d A := fun _ ↦ Classical.arbitrary _
  -- the matrix elements that do not vanish
  have h0 : ∀ x y, B (ketL2 y) x ≠ 0 → SameEnds o μ₀ μ A s X x y := fun x y hxy ↦ by
    have h1 : star B (ketL2 x) y ≠ 0 := fun h ↦ hxy (by
      rw [star_ketL2_apply] at h
      exact star_eq_zero.1 h)
    have hy := (hBK' (ketL2 x)).1 y h1
    have hout : ∀ u ∉ X, x u = y u := fun u hu ↦ by_contra fun hne ↦
      hxy (apply_eq_zero_of_mem_fermionRegion hBX ⟨u, hu, hne⟩)
    obtain ⟨c, hcx⟩ := exists_eq_colourConfig hl hr hM hb hp hO hc (hBK _) hxy hy hout
    obtain ⟨c', hcy⟩ := exists_eq_colourConfig hl hr hM hb hp hO hc (hBK' _) h1 hy fun _ _ ↦ rfl
    refine ⟨hy, c, c', hcx, hcy, fun i hi ↦ ?_⟩
    by_contra hne
    refine hxy ?_
    have h2 := (apply_end hl hr hM hb hp hO hc hB hy hi c c').1 hne
    rwa [← hcx, ← hcy] at h2
  by_cases hex : ∃ y₀, IsRefOn o μ₀ μ A s X y₀
  swap
  · refine ⟨0, fun x y ↦ ?_⟩
    rw [ite_self]
    by_contra h
    exact hex ⟨y, (h0 x y h).1⟩
  obtain ⟨y₀, hy₀⟩ := hex
  refine ⟨B (ketL2 (𝐰 y₀ c₀)) (𝐰 y₀ c₀), fun x y ↦ ?_⟩
  split_ifs with h
  swap
  · by_contra h1; exact h (h0 x y h1)
  obtain ⟨hy, c, c', hx, hy', hcc⟩ := h
  have h1 := apply_colourConfig_eq hl hr hM hb hp hO hc hB hBK hBK' hy c c' c₀ hcc
  rw [← hx, ← hy'] at h1
  rw [h1]
  refine PatternGap.apply_congr_of_parity hBX (fun u hu ↦ ?_) (fun u hu ↦ ?_) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl
  all_goals
    rcases u with e | v
    · by_cases h1 : ∃ k, s k = e
      · obtain ⟨k, rfl⟩ := h1
        rw [colourConfig_on hs _ hu, colourConfig_on hs _ hu]
      · push Not at h1
        rw [colourConfig_off _ fun k _ h2 ↦ h1 k (Sum.inl_injective h2).symm,
          colourConfig_off _ fun k _ h2 ↦ h1 k (Sum.inl_injective h2).symm]
        exact eq_of_trivial hO (hy.off e hu h1) (hy₀.off e hu h1) (hy.idle e hu) (hy₀.idle e hu)
    · exact (hy.site v hu).trans (hy₀.site v hu).symm

/-! ### The conclusions -/

variable (hδ : ∀ v g ν ν', bm.repr (((matter v).charge g).val (bm ν)) ν' ≠ 0 → δ v ν' = δ v ν)
  (hμ : ∀ v ν, δ v ν = δ v (μ v) → ν = μ v)
  {T : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m) →L[ℂ] ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)}

include hδ hμ

/-- **A gauge-invariant even operator on `X` is a number on the string**: `Π_X T Π_X = c Π_X`. -/
theorem exists_stringProj_mul_mul (hT : T ∈ (evenNet (E := E) (Σ J, d J × d J) t μ₀ rk).region X)
    (hTg : ∀ v h, Commute T (𝐑 (Pi.mulSingle v h))) : ∃ z : ℂ, 𝐏 * T * 𝐏 = z • 𝐏 := by
  classical
  have := R.irreducible A
  have : Nonempty (d A) := nonempty_of_isIrreducible _ (R.irreducible A)
  have hPX := stringProj_mem_evenNet (Λ := Λ) (p := p) (A := A) (s := s) (o := o) (μ₀ := μ₀)
    (μ := μ) (X := X) (t := t) (rk := rk) hl hr hM
  have hPR := fun v (h : G) ↦
    commute_stringProj_partialL2 (Λ := Λ) (A := A) (s := s) (p := p) (o := o)
    (μ₀ := μ₀) (μ := μ) (X := X) hl hr hM hb hδ hμ (Pi.mulSingle v h)
  obtain ⟨z, hz⟩ := exists_apply_eq (B := 𝐏 * T * 𝐏) (t := t) (rk := rk) hl hr hM hb hp hO hc
    (mul_mem (mul_mem hPX hT) hPX) (fun v h ↦ ((hPR v h).mul_left (hTg v h)).mul_left (hPR v h))
    (fun ψ ↦ stringProj_mem_space (T (𝐏 ψ))) fun ψ ↦ by
      rw [star_mul, star_mul, star_stringProj, ← mul_assoc]
      exact stringProj_mem_space (star T (𝐏 ψ))
  obtain ⟨w, hw⟩ := exists_apply_eq (B := 𝐏) (t := t) (rk := rk) hl hr hM hb hp hO hc hPX hPR
    stringProj_mem_space fun ψ ↦ by rw [star_stringProj]; exact stringProj_mem_space ψ
  by_cases h0 : w = 0
  · refine ⟨0, ?_⟩
    have h1 : 𝐏 = 0 := ext_ketL2_apply fun x y ↦ by
      rw [hw, h0, ite_self]; rfl
    rw [h1, mul_zero, smul_zero]
  · refine ⟨z / w, ext_ketL2_apply fun x y ↦ ?_⟩
    change _ = z / w * 𝐏 (ketL2 y) x
    rw [hz, hw]
    split_ifs
    · rw [div_mul_cancel₀ _ h0]
    · rw [mul_zero]

omit hμ hδ in
/-- **The representation of the string does not change.** Let `T` commute with the restricted
rotations, and let `x` be a configuration in `T φ` for a state `φ` with a string in `X`. If in `x`
the only flux in `X` is on the links of the string, then they carry `A`. -/
theorem isRefOn_of_isQuietOn (hTg : ∀ v h, Commute T (𝐑 (Pi.mulSingle v h)))
    {φ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)} (hφ : φ ∈ 𝐊) (h0 : T φ x ≠ 0)
    (hx : IsQuietOn o μ₀ μ s X x) : IsRefOn o μ₀ μ A s X x := by
  classical
  refine ⟨hx, ?_⟩
  have hs := hp.link_injective
  have hfix : ∀ k l : Fin r, k.succ = l.castSucc → .inl (s k) ∈ X → .inl (s l) ∈ X → ∀ h,
      𝐑 (Pi.mulSingle (p k.succ) h) (T φ) = T φ := fun k l h1 h2 h3 h ↦ by
    rw [← mul_apply_eq_comp, ← (hTg _ h).eq, mul_apply_eq_comp, hφ.2 k l h1 h2 h3 h]
  -- the first link of an interval
  have first : ∀ k : Fin r, .inl (s k) ∈ X → (∀ k' : Fin r, k'.succ = k.castSucc →
      .inl (s k') ∉ X) → (x (.inl (s k))).1.1 = A := fun k hk hk' ↦ by
    obtain ⟨y, hy, hxy⟩ := exists_ne_zero_of_apply_ne_zero h0
    have hyR := hφ.1 y hy
    have hn : ∀ {z : E ⊕ V → (Σ J, d J × d J) × m}, IsQuietOn o μ₀ μ s X z →
        IsNeutralAt R bm Λ matter (p k.castSucc) X {.inl (s k)} z := fun hz ↦
      hz.isNeutralAt hp hO hc _ fun j hj h ↦ by
        rcases h with h | h
        · rw [Fin.castSucc_injective _ h]; simp
        · exact (hk' j h hj).elim
    by_contra hne
    obtain ⟨⟨⟨J, a, q⟩, ν⟩, hJ⟩ : ∃ z, z = x (.inl (s k)) := ⟨_, rfl⟩
    obtain ⟨a', q', hA⟩ := hyR.exists_eq hk
    rw [← hJ] at hne
    refine hxy ?_
    have h1 := (apply_out (J := J) (K := A) hl hr hM hb hk (hp.src k)
      (by rw [hp.dst]; exact fun h ↦ (Fin.castSucc_lt_succ (i := k)).ne' (hp.injective h))
      (hn hx) (hn hyR.toIsQuietOn) (hTg _)).1 hne a' q' a q μ₀ ν
    rwa [hJ, ← hA, Function.update_eq_self, Function.update_eq_self] at h1
  -- the next link
  have next : ∀ k l : Fin r, k.succ = l.castSucc → .inl (s k) ∈ X → .inl (s l) ∈ X →
      (x (.inl (s k))).1.1 = (x (.inl (s l))).1.1 := fun k l hkl hk hl' ↦ by
    have hne : s k ≠ s l := fun h ↦ by
      have h1 := hs h
      subst h1
      exact absurd hkl (Fin.castSucc_lt_succ (i := k)).ne'
    have hn : IsNeutralAt R bm Λ matter (p k.succ) X {.inl (s k), .inl (s l)} x :=
      hx.isNeutralAt hp hO hc _ fun j _ h ↦ by
        rcases h with h | h
        · rw [hkl] at h
          rw [Fin.castSucc_injective _ h]; simp
        · rw [Fin.succ_injective _ h]; simp
    by_contra hJK
    obtain ⟨⟨⟨J, a, q⟩, ν⟩, hJ⟩ : ∃ z, z = x (.inl (s k)) := ⟨_, rfl⟩
    obtain ⟨⟨⟨K, a', q'⟩, ν'⟩, hK⟩ : ∃ z, z = x (.inl (s l)) := ⟨_, rfl⟩
    rw [← hJ, ← hK] at hJK
    refine h0 ?_
    have h1 := (apply_pair (J := J) (K := K) hl hr hM hb hne hk hl' (hp.dst k)
      (by rw [hp.src]; exact fun h ↦ (Fin.castSucc_lt_succ (i := k)).ne (hp.injective h))
      (by rw [hp.src, hkl])
      (by rw [hp.dst, hkl]; exact fun h ↦ (Fin.castSucc_lt_succ (i := l)).ne' (hp.injective h)) hn
      (hfix k l hkl hk hl')).1 hJK a' q' a q ν' ν
    rwa [hK, Function.update_eq_self, hJ, Function.update_eq_self] at h1
  suffices h : ∀ (j : ℕ) (k : Fin r), (k : ℕ) = j → .inl (s k) ∈ X →
      (x (.inl (s k))).1.1 = A from fun k ↦ h _ k rfl
  intro j
  induction j with
  | zero =>
    intro k hk hkX
    refine first k hkX fun k' hk' ↦ ?_
    have := congrArg Fin.val hk'
    simp only [Fin.val_succ, Fin.val_castSucc] at this
    omega
  | succ j ih =>
    intro k hk hkX
    have hkr := k.isLt
    let k' : Fin r := ⟨j, by omega⟩
    have hkk : k'.succ = k.castSucc := Fin.ext (by simp [k', hk])
    by_cases h1 : .inl (s k') ∈ X
    · rw [← next k' k hkk h1 hkX]
      exact ih k' rfl h1
    · refine first k hkX fun k'' hk'' ↦ ?_
      rwa [show k'' = k' from Fin.succ_injective _ (hk''.trans hkk.symm)]

/-- **The change of the labels.** Let `T` be a gauge-invariant even operator on `X`, and let `x` be
a configuration in `(1 - Π_X) T Π_X ψ`. Then `T` reaches `x` from a configuration `y` with the
labels of the reference in `X`, and in `x` there is flux in `X` outside the string, or the matter or
an idle factor in `X` is not in the reference state. -/
theorem labels_of_sub_ne_zero (hTg : ∀ v h, Commute T (𝐑 (Pi.mulSingle v h)))
    {ψ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)} (h0 : ((1 - 𝐏) * T * 𝐏) ψ x ≠ 0) :
    ¬IsQuietOn o μ₀ μ s X x ∧ ∃ y, IsRefOn o μ₀ μ A s X y ∧ T (ketL2 y) x ≠ 0 := by
  have hK := stringProj_mem_space (b := b) (bm := bm) (Λ := Λ) (matter := matter) (o := o)
    (μ₀ := μ₀) (μ := μ) (A := A) (s := s) (p := p) (X := X) ψ
  set φ := T (𝐏 ψ) with hφ
  have hfix : ∀ k l : Fin r, k.succ = l.castSucc → .inl (s k) ∈ X → .inl (s l) ∈ X → ∀ h,
      𝐑 (Pi.mulSingle (p k.succ) h) φ = φ := fun k l h1 h2 h3 h ↦ by
    rw [hφ, ← mul_apply_eq_comp, ← (hTg _ h).eq, mul_apply_eq_comp, hK.2 k l h1 h2 h3 h]
  change (φ - 𝐏 φ) x ≠ 0 at h0
  rw [stringProj_eq_cut hl hr hM hb hδ hμ hfix, lp.coeFn_sub, Pi.sub_apply] at h0
  have hx : ¬IsRefOn o μ₀ μ A s X x := fun h ↦ h0 (by
    rw [cut_apply_of_mem (B := {x | IsRefOn o μ₀ μ A s X x}) h, sub_self])
  rw [cut_apply_of_notMem (B := {x | IsRefOn o μ₀ μ A s X x}) hx, sub_zero] at h0
  refine ⟨fun h ↦ hx (isRefOn_of_isQuietOn hl hr hM hb hp hO hc hTg hK h0 h), ?_⟩
  obtain ⟨y, hy, hxy⟩ := exists_ne_zero_of_apply_ne_zero h0
  exact ⟨y, hK.1 y hy, hxy⟩

end MatterSites

end YangMills

end LGT

end
