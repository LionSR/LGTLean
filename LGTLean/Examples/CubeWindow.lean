/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CubeChains
import LGTLean.Examples.TwoFieldDensity

/-!
# The density of the aligned links is not intermediate, in every dimension

The theory in two fields of a finite group on the torus `(ℤ/L)^d`, `L = 2 ℓ`, `d ≥ 2`, with both
phases allowed, confinement and the Higgs phase. Consider the cubes in one half slab. Two cubes with
a common vertex that are not off are in the same phase.

* `LGT.Hypercubic.not_window`: **if the components of the cubes that are off are small in each
  two-dimensional plane of cubes**, then the density of the aligned links is nearly zero or nearly
  one.
* `LGT.Hypercubic.sum_window_le`: **intermediate densities have at most the part
  `3 L ^ (d + 2) e^{-L/(4 N)}` of the weight of the closed histories.**
* `LGT.Hypercubic.window_le`: **the same for the square of the ground state.**

*Proof.* In one plane this is the planar argument `LGT.PlanarClusters.exists_sea`: up to a small
part the plane is in one phase. If two planes next to each other were in different phases, then some
cube of the first one would be confined and the cube next to it in the second one in the Higgs
phase, which is impossible. So all planes are in the same phase.

The exponent is proportional to `L`. For `d ≥ 3` a wall between the two phases has the area
`L ^ (d - 1)`, so an exponent proportional to this area is expected; this is not proved here.
-/

open Finset Function Filter Topology
open scoped Matrix

noncomputable section

namespace LGT.Hypercubic

open GroupElement MatterVariables ReflectedCells RandomClusters PlanarClusters

variable {d ℓ : ℕ} [NeZero ℓ]

/-! ### Planes of cubes -/

/-- The cube with the first two coordinates `p` and the other ones those of `y`. -/
def inPlane (hd : 2 ≤ d) (y : Fin d → ZMod (2 * ℓ)) (p : ZMod (2 * ℓ) × ZMod (2 * ℓ)) :
    Fin d → ZMod (2 * ℓ) :=
  fun i ↦ if i = ⟨0, by omega⟩ then p.1 else if i = ⟨1, by omega⟩ then p.2 else y i

omit [NeZero ℓ] in
/-- Two cubes of a plane in one square have a common vertex. -/
theorem exists_vertex_of_box (hd : 2 ≤ d) (y : Fin d → ZMod (2 * ℓ))
    {p a b : ZMod (2 * ℓ) × ZMod (2 * ℓ)} (ha : a ∈ box p) (hb : b ∈ box p) :
    ∃ v, VertexIn (inPlane hd y a) v ∧ VertexIn (inPlane hd y b) v := by
  have key : ∀ a ∈ box p, VertexIn (inPlane hd y a) (inPlane hd y (p.1 + 1, p.2 + 1)) :=
    fun a ha i ↦ by
      obtain ⟨m, n, hm, hn, rfl⟩ := mem_box.1 ha
      simp only [inPlane]
      split_ifs
      · interval_cases m <;> simp [Near]
      · interval_cases n <;> simp [Near]
      · exact near_self _
  exact ⟨_, key a ha, key b hb⟩

omit [NeZero ℓ] in
/-- Cubes next to each other in two planes have a common vertex. -/
theorem exists_vertex_of_unit (hd : 2 ≤ d) (y : Fin d → ZMod (2 * ℓ)) (μ : Fin d)
    (p : ZMod (2 * ℓ) × ZMod (2 * ℓ)) : ∃ v, VertexIn (inPlane hd y p) v ∧
      VertexIn (inPlane hd (y + unit (2 * ℓ) μ) p) v := by
  refine ⟨inPlane hd (y + unit (2 * ℓ) μ) p, fun i ↦ ?_, fun i ↦ near_self _⟩
  simp only [inPlane]
  split_ifs
  · exact near_self _
  · exact near_self _
  · by_cases h : i = μ
    · subst h
      simp [Near]
    · simp [Near, unit_of_ne h]

/-- Each cube is counted once for each point of a plane. -/
theorem sum_inPlane (hd : 2 ≤ d) (f : (Fin d → ZMod (2 * ℓ)) → ℕ) :
    ∑ y : Fin d → ZMod (2 * ℓ), ∑ p, f (inPlane hd y p) = (2 * ℓ) ^ 2 * ∑ b, f b := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  let F : (Fin d → ZMod (2 * ℓ)) × (ZMod (2 * ℓ) × ZMod (2 * ℓ)) →
      (Fin d → ZMod (2 * ℓ)) × (ZMod (2 * ℓ) × ZMod (2 * ℓ)) := fun x ↦
    (inPlane hd x.1 x.2, (x.1 i₀, x.1 i₁))
  have hF : Involutive F := fun ⟨y, p⟩ ↦ by
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext ?_ ?_)
    · change (if i = i₀ then y i₀ else if i = i₁ then y i₁ else
        if i = i₀ then p.1 else if i = i₁ then p.2 else y i) = y i
      split_ifs with h1 h2
      · rw [h1]
      · rw [h2]
      · rfl
    · simp [F, inPlane, i₀]
    · simp [F, inPlane, i₁]
  have h1 : ∑ x : (Fin d → ZMod (2 * ℓ)) × (ZMod (2 * ℓ) × ZMod (2 * ℓ)), f (inPlane hd x.1 x.2) =
      ∑ x : (Fin d → ZMod (2 * ℓ)) × (ZMod (2 * ℓ) × ZMod (2 * ℓ)), f x.1 :=
    hF.bijective.sum_comp fun x ↦ f x.1
  rw [← Fintype.sum_prod_type', h1, Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_prod, ZMod.card, smul_eq_mul, ← mul_sum]
  ring

/-- A property that is kept by all steps holds everywhere. -/
theorem forall_of_unit {P : (Fin d → ZMod (2 * ℓ)) → Prop}
    (h : ∀ y μ, P y → P (y + unit (2 * ℓ) μ)) {y : Fin d → ZMod (2 * ℓ)} (hy : P y)
    (y' : Fin d → ZMod (2 * ℓ)) : P y' := by
  have h1 : ∀ (n : ℕ) (y) (μ : Fin d), P y → P (y + n • unit (2 * ℓ) μ) := fun n ↦ by
    induction n with
    | zero => exact fun y μ hy ↦ by simpa using hy
    | succ n ih =>
      intro y μ hy
      rw [succ_nsmul, ← add_assoc]
      exact h _ μ (ih y μ hy)
  have h2 : ∀ S : Finset (Fin d), P (y + ∑ μ ∈ S, (y' μ - y μ).val • unit (2 * ℓ) μ) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simpa using hy
    | insert μ S hμ ih =>
      rw [sum_insert hμ, add_comm (_ • _), ← add_assoc]
      exact h1 _ _ μ ih
  convert h2 univ using 1
  funext i
  rw [Pi.add_apply, Finset.sum_apply, sum_eq_single i (fun μ _ hμ ↦ by
    simp [unit_of_ne hμ.symm]) (by simp)]
  simp

/-! ### One half slab -/

section Slab

variable {G : Type*} [Group G] {hd : 2 ≤ d} {r N : ℕ}
  {s : ℕ → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G}

open scoped Classical in
/-- The cubes of a plane that are off. -/
def offPlane (hd : 2 ≤ d) (r : ℕ) (s : ℕ → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G)
    (y : Fin d → ZMod (2 * ℓ)) : Finset (ZMod (2 * ℓ) × ZMod (2 * ℓ)) :=
  {p | IsOff (fun _ ↦ True) hd r (inPlane hd y p) s}

open scoped Classical in
/-- Nearly all cubes of a plane are in the Higgs phase, or nearly none. -/
theorem plane_pure (y : Fin d → ZMod (2 * ℓ))
    (hL : ∀ γ ∈ clusters (boxGraph (2 * ℓ)) (offPlane hd r s y), 2 * #γ < 2 * ℓ)
    (hT : 4 * N * ∑ γ ∈ clusters (boxGraph (2 * ℓ)) (offPlane hd r s y), #γ ^ 2 < (2 * ℓ) ^ 2) :
    4 * N * #(offPlane hd r s y) < (2 * ℓ) ^ 2 ∧
      (4 * N * #{p | InPhase hd r (phaseOf true) (inPlane hd y p) s} < (2 * ℓ) ^ 2 ∨
        4 * N * #{p | ¬ InPhase hd r (phaseOf true) (inPlane hd y p) s} < (2 * ℓ) ^ 2) := by
  set K := offPlane hd r s y with hK
  set κ : ZMod (2 * ℓ) × ZMod (2 * ℓ) → ZMod 2 := fun p ↦
    if InPhase hd r (phaseOf true) (inPlane hd y p) s then 1 else 0 with hκd
  have hph : ∀ p ∉ K, ∃ κ', InPhase hd r (phaseOf κ') (inPlane hd y p) s := fun p hp ↦ by
    obtain ⟨κ', -, h⟩ := exists_phaseOf fun h ↦ hp (mem_filter.2 ⟨mem_univ _, h⟩)
    exact ⟨κ', h⟩
  have hκ : ∀ p, ∀ a ∈ box p, ∀ b ∈ box p, a ∉ K → b ∉ K → κ a = κ b := fun p a ha b hb hak hbk ↦ by
    obtain ⟨v, hv, hv'⟩ := exists_vertex_of_box hd y ha hb
    obtain ⟨κ₁, h3⟩ := hph a hak
    obtain ⟨κ₂, h4⟩ := hph b hbk
    have h5 : InPhase hd r (phaseOf true) (inPlane hd y a) s ↔
        InPhase hd r (phaseOf true) (inPlane hd y b) s := by
      obtain rfl := phaseOf_eq_space h3 h4 hv hv'
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · obtain rfl := phaseOf_eq_space h h4 hv hv'
        exact h4
      · obtain rfl := phaseOf_eq_space h3 h hv hv'
        exact h3
    simp only [hκd, h5]
  obtain ⟨c, hc⟩ := exists_sea hκ hL
  set T := ∑ γ ∈ clusters (boxGraph (2 * ℓ)) K, #γ ^ 2 with hTd
  have hoff : #K ≤ T := by
    rw [← sum_card_clusters (G := boxGraph (2 * ℓ)) (K := K)]
    exact sum_le_sum fun γ _ ↦ Nat.le_self_pow two_ne_zero _
  have hlt : ∀ {n : ℕ}, n ≤ T → 4 * N * n < (2 * ℓ) ^ 2 := fun h ↦
    (Nat.mul_le_mul_left _ h).trans_lt hT
  refine ⟨hlt hoff, ?_⟩
  have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases h01 c with rfl | rfl
  · refine .inl (hlt (le_trans (card_le_card fun p hp ↦ mem_filter.2 ⟨mem_univ _, ?_⟩) hc))
    simp only [hκd, (mem_filter.1 hp).2, ite_true]
    decide
  · refine .inr (hlt (le_trans (card_le_card fun p hp ↦ mem_filter.2 ⟨mem_univ _, ?_⟩) hc))
    simp only [hκd, (mem_filter.1 hp).2, ite_false]
    decide

open scoped Classical in
/-- **Planes next to each other are in the same phase.** -/
theorem not_planes (hN : 1 ≤ N) {y y' : Fin d → ZMod (2 * ℓ)}
    (hv : ∀ p, ∃ v, VertexIn (inPlane hd y p) v ∧ VertexIn (inPlane hd y' p) v)
    (h0 : 4 * N * #(offPlane hd r s y) < (2 * ℓ) ^ 2)
    (h1 : 4 * N * #{p | InPhase hd r (phaseOf true) (inPlane hd y p) s} < (2 * ℓ) ^ 2)
    (h2 : 4 * N * #{p | ¬ InPhase hd r (phaseOf true) (inPlane hd y' p) s} < (2 * ℓ) ^ 2) :
    False := by
  have h3 : ∀ {n : ℕ}, 4 * N * n < (2 * ℓ) ^ 2 → 4 * n < (2 * ℓ) ^ 2 := fun {n} h ↦ by
    refine lt_of_le_of_lt ?_ h
    exact Nat.mul_le_mul_right _ (by omega)
  have h4 : #(offPlane hd r s y ∪
      (({p | InPhase hd r (phaseOf true) (inPlane hd y p) s} : Finset _) ∪
        ({p | ¬ InPhase hd r (phaseOf true) (inPlane hd y' p) s} : Finset _))) <
      #(univ : Finset (ZMod (2 * ℓ) × ZMod (2 * ℓ))) := by
    rw [card_univ, Fintype.card_prod, ZMod.card, ← sq]
    refine lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)) ?_
    have := h3 h0
    have := h3 h1
    have := h3 h2
    omega
  obtain ⟨p, -, hp⟩ := exists_mem_notMem_of_card_lt_card h4
  simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_not, offPlane] at hp
  obtain ⟨h5, h6, h7⟩ := hp
  obtain ⟨κ, -, h8⟩ := exists_phaseOf h5
  obtain ⟨v, hv1, hv2⟩ := hv p
  obtain rfl := phaseOf_eq_space h8 h7 hv1 hv2
  exact h6 h8

open scoped Classical in
/-- The number of the aligned links. -/
def alignedCard (U : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G) : ℕ :=
  #{e | (squares (2 * ℓ) d).Aligned e U}

open scoped Classical in
/-- The links that begin at given cubes. -/
theorem card_links_le {P : Link (2 * ℓ) d → Prop} {B : Finset (Fin d → ZMod (2 * ℓ))}
    (h : ∀ e, P e → e.1 ∈ B) : #{e | P e} ≤ d * #B := by
  refine (card_le_card (t := B ×ˢ univ) fun e he ↦ mem_product.2
    ⟨h e (mem_filter.1 he).2, mem_univ _⟩).trans (le_of_eq ?_)
  rw [card_product, card_univ, Fintype.card_fin, mul_comm]

open scoped Classical in
/-- **If the components of the cubes that are off are small in each plane, then the density of the
aligned links is not intermediate.** -/
theorem not_window (hN : 1 ≤ N)
    (hL : ∀ y, ∀ γ ∈ clusters (boxGraph (2 * ℓ)) (offPlane hd r s y), 2 * #γ < 2 * ℓ)
    (hT : ∀ y, 4 * N * ∑ γ ∈ clusters (boxGraph (2 * ℓ)) (offPlane hd r s y), #γ ^ 2 <
      (2 * ℓ) ^ 2) :
    ¬ (d * (2 * ℓ) ^ d ≤ 2 * N * alignedCard (s 0) ∧
      2 * N * alignedCard (s 0) + d * (2 * ℓ) ^ d ≤ 2 * N * (d * (2 * ℓ) ^ d)) := by
  have h1 := fun y ↦ plane_pure (N := N) (s := s) (hd := hd) y (hL y) (hT y)
  set V := (2 * ℓ) ^ d with hV
  have hℓ : 0 < 2 * ℓ := by have := NeZero.pos ℓ; omega
  have hcard : Fintype.card (Fin d → ZMod (2 * ℓ)) = V := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  -- from the planes to the torus
  have h2 : ∀ P : (Fin d → ZMod (2 * ℓ)) → Prop,
      (∀ y, 4 * N * #{p | P (inPlane hd y p)} < (2 * ℓ) ^ 2) → 4 * N * #{b | P b} < V :=
    fun P h ↦ by
      have h3 := sum_inPlane hd fun b ↦ if P b then 1 else 0
      have h4 := sum_lt_sum_of_nonempty (s := univ) univ_nonempty fun y _ ↦ h y
      simp only [← card_filter] at h3
      rw [← mul_sum, h3, sum_const, card_univ, hcard, smul_eq_mul] at h4
      have h5 : (2 * ℓ) ^ 2 * (4 * N * #{b | P b}) < (2 * ℓ) ^ 2 * V := by linarith
      exact lt_of_mul_lt_mul_left h5 (Nat.zero_le _)
  have h3 := h2 (fun b ↦ IsOff (fun _ ↦ True) hd r b s) fun y ↦ (h1 y).1
  have hal : ∀ {e : Link (2 * ℓ) d} {κ}, InPhase hd r (phaseOf κ) e.1 s →
      ((squares (2 * ℓ) d).Aligned e (s 0) ↔ κ = true) := fun {e κ} h ↦ by
    refine (aligned_iff_phase h (e := e) ⟨rfl, fun _ _ ↦ near_self _⟩ (Nat.zero_le r)).trans ?_
    cases κ <;> simp [phaseOf]
  have hE : alignedCard (s 0) + #{e | ¬ (squares (2 * ℓ) d).Aligned e (s 0)} = d * V := by
    rw [alignedCard, card_filter_add_card_filter_not, card_univ, Fintype.card_prod, hcard,
      Fintype.card_fin, mul_comm]
  have hdV : 0 < d * V := by positivity
  rintro ⟨h4, h5⟩
  by_cases h6 : ∃ y, 4 * N * #{p | InPhase hd r (phaseOf true) (inPlane hd y p) s} < (2 * ℓ) ^ 2
  · -- all planes are confined
    obtain ⟨y₀, hy₀⟩ := h6
    have h7 := forall_of_unit (P := fun y ↦
      4 * N * #{p | InPhase hd r (phaseOf true) (inPlane hd y p) s} < (2 * ℓ) ^ 2)
        (fun y μ hy ↦ (h1 _).2.resolve_right fun h ↦
          not_planes hN (exists_vertex_of_unit hd y μ) (h1 y).1 hy h) hy₀
    have h8 := h2 (fun b ↦ InPhase hd r (phaseOf true) b s) h7
    have h9 : alignedCard (s 0) ≤ d * (#{b | InPhase hd r (phaseOf true) b s} +
        #{b | IsOff (fun _ ↦ True) hd r b s}) := by
      refine (card_links_le (B := ({b | InPhase hd r (phaseOf true) b s} : Finset _) ∪
        ({b | IsOff (fun _ ↦ True) hd r b s} : Finset _)) fun e he ↦ ?_).trans
          (Nat.mul_le_mul_left _ (card_union_le _ _))
      by_cases h10 : IsOff (fun _ ↦ True) hd r e.1 s
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h10⟩)
      · obtain ⟨κ, -, h11⟩ := exists_phaseOf h10
        obtain rfl := (hal h11).1 he
        exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h11⟩)
    have h10 := Nat.mul_le_mul_left (2 * N) h9
    have h11 : d * (4 * N * #{b | InPhase hd r (phaseOf true) b s} +
        4 * N * #{b | IsOff (fun _ ↦ True) hd r b s}) < d * (V + V) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    linarith
  · push Not at h6
    have h8 : 4 * N * #{b | ¬ InPhase hd r (phaseOf true) b s} < V := by
      convert h2 (fun b ↦ ¬ InPhase hd r (phaseOf true) b s) fun y ↦ ?_
      convert (h1 y).2.resolve_left (not_lt.2 (h6 y))
    have h9 : #{e | ¬ (squares (2 * ℓ) d).Aligned e (s 0)} ≤
        d * #{b | ¬ InPhase hd r (phaseOf true) b s} := by
      convert card_links_le (P := fun e ↦ ¬ (squares (2 * ℓ) d).Aligned e (s 0))
        (B := {b | ¬ InPhase hd r (phaseOf true) b s}) fun e he ↦
          mem_filter.2 ⟨mem_univ _, fun h ↦ he ((hal h).2 rfl)⟩
    have h10 := Nat.mul_le_mul_left (2 * N) h9
    have h11 : d * (4 * N * #{b | ¬ InPhase hd r (phaseOf true) b s}) < d * V :=
      Nat.mul_lt_mul_of_pos_left h8 (by omega)
    have h12 := congrArg (2 * N * ·) hE
    simp only [mul_add] at h12
    linarith

end Slab

/-! ### The weight of one plane -/

open scoped Classical in
/-- **Large components in one plane are improbable.** -/
theorem sum_bad_plane_le {Ω : Type*} [Fintype Ω] {W : Ω → ℝ} (hW : ∀ ω, 0 ≤ W ω)
    {R : Ω → Finset (ZMod (2 * ℓ) × ZMod (2 * ℓ))} {Z u : ℝ} (hZ : 0 ≤ Z) (hu : 0 ≤ u)
    (hbad : ∀ A, (∑ ω, if A ⊆ R ω then W ω else 0) ≤ Z * u ^ #A) {N : ℕ} (hN : 1 ≤ N)
    (hsmall : 2 ^ 14 * N * u ≤ 1) :
    (∑ ω, if (∀ γ ∈ clusters (boxGraph (2 * ℓ)) (R ω), 2 * #γ < 2 * ℓ) ∧
        4 * N * ∑ γ ∈ clusters (boxGraph (2 * ℓ)) (R ω), #γ ^ 2 < (2 * ℓ) ^ 2 then 0 else W ω) ≤
      3 * (2 * ℓ) ^ 2 * Real.exp (-(ℓ / (2 * N))) * Z := by
  have hdeg : ∀ v, (boxGraph (2 * ℓ)).degree v ≤ 9 := fun v ↦ by
    convert degree_boxGraph_le v
  have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  have hℓ : 0 < ℓ := NeZero.pos ℓ
  have hℓ0 : (0 : ℝ) < ℓ := Nat.cast_pos.2 hℓ
  have hN0 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  have hx : ((9 : ℕ) : ℝ) ^ 2 * u ≤ 1 / (200 * N) := by
    rw [le_div_iff₀ (by positivity)]
    push_cast
    linarith [mul_nonneg hu (by linarith : (0 : ℝ) ≤ N)]
  have hx2 : ((9 : ℕ) : ℝ) ^ 2 * u ≤ 1 / 200 :=
    hx.trans (div_le_div_of_nonneg_left one_pos.le (by norm_num) (by linarith))
  have hx0 : 0 ≤ ((9 : ℕ) : ℝ) ^ 2 * u := by positivity
  have h1 := sum_large_cluster_le (G := boxGraph (2 * ℓ)) hW hZ hu (fun A ↦ by convert hbad A)
    (fun v ↦ by convert hdeg v) (by norm_num) (by linarith) ℓ
  have h2 := sum_sq_clusters_le (G := boxGraph (2 * ℓ)) hW hZ hu (fun A ↦ by convert hbad A)
    (fun v ↦ by convert hdeg v) (by norm_num) (by nlinarith) hℓ ((2 * ℓ) ^ 2 / (4 * N))
  have hcard : (Fintype.card (ZMod (2 * ℓ) × ZMod (2 * ℓ)) : ℝ) = (2 * ℓ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card]
    push_cast
    ring
  rw [hcard] at h1 h2
  have hV : (1 : ℝ) ≤ (2 * ℓ) ^ 2 := by
    have : (1 : ℝ) ≤ ℓ := Nat.one_le_cast.2 hℓ
    nlinarith
  have h3 : ∀ ω, (if (∀ γ ∈ clusters (boxGraph (2 * ℓ)) (R ω), 2 * #γ < 2 * ℓ) ∧
      4 * N * ∑ γ ∈ clusters (boxGraph (2 * ℓ)) (R ω), #γ ^ 2 < (2 * ℓ) ^ 2 then 0 else W ω) ≤
      (if ∃ γ ∈ clusters (boxGraph (2 * ℓ)) (R ω), ℓ ≤ #γ then W ω else 0) +
      (if (∀ γ ∈ clusters (boxGraph (2 * ℓ)) (R ω), #γ ≤ ℓ) ∧ ((2 * ℓ : ℝ) ^ 2 / (4 * N)) ≤
        ∑ γ ∈ clusters (boxGraph (2 * ℓ)) (R ω), (#γ : ℝ) ^ 2 then W ω else 0) := fun ω ↦ by
    have g0 : ∀ (P : Prop) [Decidable P], 0 ≤ if P then W ω else 0 := fun P _ ↦ by
      split_ifs
      exacts [hW ω, le_rfl]
    by_cases h4 : (∀ γ ∈ clusters (boxGraph (2 * ℓ)) (R ω), 2 * #γ < 2 * ℓ) ∧
      4 * N * ∑ γ ∈ clusters (boxGraph (2 * ℓ)) (R ω), #γ ^ 2 < (2 * ℓ) ^ 2
    · rw [ite_eq_left h4]
      exact add_nonneg (g0 _) (g0 _)
    · rw [ite_eq_right h4]
      by_cases h5 : ∃ γ ∈ clusters (boxGraph (2 * ℓ)) (R ω), ℓ ≤ #γ
      · rw [ite_eq_left h5]
        exact le_add_of_nonneg_right (g0 _)
      · push Not at h5
        have h6 : (2 * ℓ) ^ 2 ≤ 4 * N * ∑ γ ∈ clusters (boxGraph (2 * ℓ)) (R ω), #γ ^ 2 :=
          not_lt.1 fun h ↦ h4 ⟨fun γ hγ ↦ by have := h5 γ hγ; omega, h⟩
        have h7 : (2 * ℓ : ℝ) ^ 2 ≤
            4 * N * ∑ γ ∈ clusters (boxGraph (2 * ℓ)) (R ω), (#γ : ℝ) ^ 2 := by exact_mod_cast h6
        have h8 : (∀ γ ∈ clusters (boxGraph (2 * ℓ)) (R ω), #γ ≤ ℓ) ∧
            ((2 * ℓ : ℝ) ^ 2 / (4 * N)) ≤
              ∑ γ ∈ clusters (boxGraph (2 * ℓ)) (R ω), (#γ : ℝ) ^ 2 :=
          ⟨fun γ hγ ↦ (h5 γ hγ).le, by
            rw [div_le_iff₀' (by positivity)]
            exact h7⟩
        rw [ite_eq_left h8]
        exact le_add_of_nonneg_left (g0 _)
  obtain ⟨h4, h5⟩ := MatterCells.window_numbers_le hℓ0 hN hx0 hx
  calc _ ≤ _ := sum_le_sum fun ω _ ↦ h3 ω
    _ ≤ 2 * (2 * ℓ) ^ 2 * Z * Real.exp (-(ℓ / (2 * N))) + Z * Real.exp (-(ℓ / (2 * N))) := by
        rw [sum_add_distrib]
        exact add_le_add (h1.trans (mul_le_mul_of_nonneg_left h4 (by positivity)))
          (h2.trans (mul_le_mul_of_nonneg_left h5 hZ))
    _ ≤ _ := by
        have h6 : 0 ≤ Z * Real.exp (-(ℓ / (2 * N))) := by positivity
        nlinarith

/-! ### The closed histories -/

variable {G : Type*} [Group G] [Fintype G]

/-- The configurations with an intermediate number `n` of the links with a property. -/
def IsIntermediate (d ℓ N n : ℕ) : Prop :=
  d * (2 * ℓ) ^ d ≤ 2 * N * n ∧ 2 * N * n + d * (2 * ℓ) ^ d ≤ 2 * N * (d * (2 * ℓ) ^ d)

open scoped Classical in
/-- **Intermediate densities are improbable** in the closed histories. -/
theorem sum_window_le {hd : 2 ≤ d} {σ a b J h u : ℝ} (hσ : 0 ≤ σ) (ha : 0 ≤ a) (hJ : 0 ≤ J)
    (hu : 0 ≤ u) {m r : ℕ} [NeZero m] [NeZero r]
    (H : OffBound G ℓ (fun _ ↦ True) hd σ a b J h u m r) {N : ℕ} (hN : 1 ≤ N)
    (hsmall : 2 ^ 14 * N * u ≤ 1) :
    (∑ g : Hist G d ℓ m r, if IsIntermediate d ℓ N (alignedCard (ReflectedCells.conf g 0)) then
      slabWeight σ a b J h g else 0) ≤
      (2 * ℓ) ^ d * (3 * (2 * ℓ) ^ 2 * Real.exp (-(ℓ / (2 * N)))) *
        ∑ g : Hist G d ℓ m r, slabWeight σ a b J h g := by
  classical
  have hW0 := fun g : Hist G d ℓ m r ↦ slabWeight_nonneg (b := b) (h := h) hσ ha hJ g
  set Z := ∑ g : Hist G d ℓ m r, slabWeight σ a b J h g with hZ
  have hZ0 : 0 ≤ Z := sum_nonneg fun g _ ↦ hW0 g
  set R : (Fin d → ZMod (2 * ℓ)) → Hist G d ℓ m r → Finset (ZMod (2 * ℓ) × ZMod (2 * ℓ)) :=
    fun y g ↦ offPlane hd r (ReflectedCells.slab g 0) y with hR
  have h0 : ∀ g : Hist G d ℓ m r, ReflectedCells.slab g 0 0 = ReflectedCells.conf g 0 := fun g ↦ by
    funext e
    simp [ReflectedCells.slab, ReflectedCells.conf]
  -- the cubes of a plane in the first slab
  have hbad : ∀ y A, (∑ g, if A ⊆ R y g then slabWeight σ a b J h g else 0) ≤ Z * u ^ #A :=
    fun y A ↦ by
      let f : ZMod (2 * ℓ) × ZMod (2 * ℓ) → SpaceTime (Fin d) ℓ m := fun p i ↦ match i with
        | none => 0
        | some i => inPlane hd y p i
      have hf : Injective f := fun p p' h ↦ by
        have h1 : inPlane hd y p ⟨0, by omega⟩ = inPlane hd y p' ⟨0, by omega⟩ :=
          congrFun h (some ⟨0, by omega⟩)
        have h2 : inPlane hd y p ⟨1, by omega⟩ = inPlane hd y p' ⟨1, by omega⟩ :=
          congrFun h (some ⟨1, by omega⟩)
        exact Prod.ext (by simpa [inPlane] using h1) (by simpa [inPlane] using h2)
      have h1 := H (A.map ⟨f, hf⟩)
      rw [card_map] at h1
      refine le_trans (le_of_eq (sum_congr rfl fun g _ ↦ ?_)) h1
      have h2 : A ⊆ R y g ↔ ∀ b ∈ A.map ⟨f, hf⟩,
          IsOff (fun _ ↦ True) hd r (space b) (ReflectedCells.slab g (b none)) := by
        refine ⟨fun h c hc ↦ ?_, fun h p hp ↦ mem_filter.2 ⟨mem_univ _, ?_⟩⟩
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 hc
          exact (mem_filter.1 (h hp)).2
        · exact h (f p) (Finset.mem_map.2 ⟨p, hp, rfl⟩)
      simp only [h2]
  have h1 := fun y ↦ sum_bad_plane_le hW0 hZ0 hu (hbad y) hN hsmall
  calc _ ≤ ∑ g, ∑ y, (if (∀ γ ∈ clusters (boxGraph (2 * ℓ)) (R y g), 2 * #γ < 2 * ℓ) ∧
        4 * N * ∑ γ ∈ clusters (boxGraph (2 * ℓ)) (R y g), #γ ^ 2 < (2 * ℓ) ^ 2 then 0 else
          slabWeight σ a b J h g) := sum_le_sum fun g _ ↦ by
        have g0 : ∀ y, 0 ≤ if (∀ γ ∈ clusters (boxGraph (2 * ℓ)) (R y g), 2 * #γ < 2 * ℓ) ∧
            4 * N * ∑ γ ∈ clusters (boxGraph (2 * ℓ)) (R y g), #γ ^ 2 < (2 * ℓ) ^ 2 then 0 else
              slabWeight σ a b J h g := fun y ↦ by
          split_ifs
          exacts [le_rfl, hW0 g]
        split_ifs with h2
        swap
        · exact sum_nonneg fun y _ ↦ g0 y
        by_contra h3
        refine not_window (s := ReflectedCells.slab g 0) (hd := hd) (r := r) hN (fun y ↦ ?_)
          (fun y ↦ ?_) (by rw [h0]; exact h2)
        all_goals
          have h4 := (single_le_sum (fun y _ ↦ g0 y) (mem_univ y)).trans_lt (not_le.1 h3)
          by_contra h5
          rw [ite_eq_right fun h ↦ h5 (by first | exact h.1 | exact h.2)] at h4
          exact lt_irrefl _ h4
    _ = ∑ y, ∑ g, _ := sum_comm
    _ ≤ ∑ _y : Fin d → ZMod (2 * ℓ), 3 * (2 * ℓ) ^ 2 * Real.exp (-(ℓ / (2 * N))) * Z :=
        sum_le_sum fun y _ ↦ h1 y
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-! ### The ground state -/

/-- The sum over the links and matter variables of a function of the links in the unitary gauge. -/
theorem sum_dress {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    (Λ : Lattice V E) (F : (E → G) → ℝ) :
    ∑ U : E ⊕ V → G, F (MatterVariables.dress Λ U) = Fintype.card (V → G) * ∑ g, F g := by
  have h1 : ∀ φ : V → G, ∑ g : E → G, F (MatterVariables.dress Λ (Sum.elim g φ)) = ∑ g, F g :=
    fun φ ↦ by
      refine Fintype.sum_equiv (Equiv.piCongrRight fun e ↦ (Equiv.mulLeft (φ (Λ.src e))⁻¹).trans
        (Equiv.mulRight (φ (Λ.dst e)))) _ _ fun g ↦ congrArg F (funext fun e ↦ ?_)
      rw [MatterVariables.dress_apply]
      rfl
  calc _ = ∑ x : (E → G) × (V → G), F (MatterVariables.dress Λ (Sum.elim x.1 x.2)) :=
        Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _ _ fun U ↦ by
          congr 2
          exact (Sum.elim_comp_inl_inr U).symm
    _ = _ := by
        rw [Fintype.sum_prod_type_right]
        simp only [h1, sum_const, card_univ, nsmul_eq_mul]

open scoped Classical in
/-- **Intermediate densities are improbable in the ground state**, for the configurations of the
links. -/
theorem window_le [DecidableEq G] {hd : 2 ≤ d} {σ a b J h u l : ℝ} (hσ : 0 < σ) (ha : 0 < a)
    (hJ : 0 < J) (hu : 0 ≤ u) (H : ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], ∀ᶠ r : ℕ in atTop, ∀ [NeZero r],
      OffBound G ℓ (fun _ ↦ True) hd σ a b J h u m r) {N : ℕ} (hN : 1 ≤ N)
    (hsmall : 2 ^ 14 * N * u ≤ 1) {Ω : (Link (2 * ℓ) d → G) → ℝ} (hΩ : ∀ g, 0 < Ω g)
    (hl : eventMatrix (hypercubicTorus (2 * ℓ) d) (hypercubicSquares (2 * ℓ) d) a b J h *ᵥ Ω =
      l • Ω) :
    ∑ g with IsIntermediate d ℓ N #{e | g e = 1}, Ω g ^ 2 ≤
      (2 * ℓ) ^ d * (3 * (2 * ℓ) ^ 2 * Real.exp (-(ℓ / (2 * N)))) * ∑ g, Ω g ^ 2 := by
  set Λ := hypercubicTorus (2 * ℓ) d with hΛ
  set ε : ℝ := (2 * ℓ) ^ d * (3 * (2 * ℓ) ^ 2 * Real.exp (-(ℓ / (2 * N)))) with hε
  set Q : (Link (2 * ℓ) d → G) → Prop := fun g ↦ IsIntermediate d ℓ N #{e | g e = 1} with hQ
  have h0 : ∀ U : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G,
      alignedCard U = #{e | MatterVariables.dress Λ U e = 1} := fun U ↦ by
    unfold alignedCard
    congr 1
    ext e
    simp only [mem_filter, mem_univ, true_and]
    exact MatterVariables.aligned_iff (Λ := hypercubicTorus (2 * ℓ) d) e U
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 H
  have h1 := CircleLaw.weight_le_of_circle
    (a := fun e : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) ↦ σ * Squares.rate a J e)
    (fun e ↦ mul_pos hσ (by rcases e with e | v; exacts [ha, hJ]))
      ((isTop_dress (hypercubicSquares (2 * ℓ) d) hΩ hl).scale σ)
        (fun U ↦ Q (MatterVariables.dress Λ U)) (m₀ := m₀) (ε := ε) fun m hm _ ↦ by
      filter_upwards [hm₀ m hm] with r hr _
      have h2 := sum_window_le hσ.le ha.le hJ.le hu hr hN hsmall
      have h4 : ∀ g : Hist G d ℓ m r, CircleLaw.law
          (fun e ↦ (r : ℝ)⁻¹ * (σ * Squares.rate a J e / Fintype.card G))
            (fun U ↦ Real.exp ((r : ℝ)⁻¹ * (σ * pot (hypercubicSquares (2 * ℓ) d) b h U))) g =
          slabWeight σ a b J h g := slabLaw_eq_slabWeight hd
      simp only [h4]
      refine le_trans (le_of_eq (sum_congr rfl fun g _ ↦ ?_)) h2
      simp only [hQ, ← h0]
      rfl
  have h2 := sum_dress Λ fun g ↦ if Q g then Ω g ^ 2 else 0
  have h3 := sum_dress Λ fun g ↦ Ω g ^ 2
  rw [h3, mul_left_comm] at h1
  rw [sum_filter]
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) h1)
    (Nat.cast_pos.2 (Fintype.card_pos (α := (Fin d → ZMod (2 * ℓ)) → G)))
  rw [← h2, sum_filter]

end LGT.Hypercubic

end
