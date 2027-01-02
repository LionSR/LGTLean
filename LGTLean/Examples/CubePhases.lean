/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CircleLaw
import LGTLean.Gauge.Lattices.HypercubicBadCubes
import LGTLean.Net.BadCells

/-!
# Coexistence of phases in every dimension, with matter

The closed histories of `LGTLean/Gauge/Lattices/HypercubicBadCubes.lean` on `(ℤ/2ℓ)^d`, with `2 ℓ`
slabs in time. A cube that is not bad in a slab is in one of three phases
(`LGT.Hypercubic.Phase`): topological order, confinement, or the Higgs phase.

* `LGT.Hypercubic.phase_eq`: **neighbours that are not bad are in the same phase**, in space because
  they have a link with its vertices in common, in time because of the configuration between them.
* `LGT.Hypercubic.separated_le`: so by Peierls' argument two cubes in the slabs, at any distance,
  are in different phases only with a small probability.
* `LGT.Hypercubic.aligned_density_le`, `LGT.Hypercubic.flat_density_le`: **the density of the
  aligned links, and that of the flat plaquettes, in space and time is nearly zero or nearly one.**
* `LGT.Hypercubic.aligned_density_kernel_le`, `LGT.Hypercubic.flat_density_kernel_le`: the same if
  the new values of the links are chosen with a kernel (`LGT.Hypercubic.IsLinkKernel`), for short
  steps.
-/

open Finset Function

noncomputable section

namespace LGT.Hypercubic

open ReflectedCells HistoryCells

/-- The phases. -/
inductive Phase
  | order
  | confined
  | higgs

section Good

variable {G : Type*} [SquareValues G] {d ℓ r : ℕ} [NeZero ℓ] {hd : 2 ≤ d}

/-- The variables of a cube that are constant in a phase. -/
def fixedVars (hd : 2 ≤ d) (b : Fin d → ZMod (2 * ℓ)) :
    Phase → Finset (Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)))
  | .order => ((cubes (2 * ℓ) hd).var b).filter fun x ↦ x.isLeft
  | .confined => ∅
  | .higgs => (cubes (2 * ℓ) hd).var b

/-- The cube is in the phase `τ` during a slab with the configurations `s 0, …, s r`. -/
def InPhase (hd : 2 ≤ d) (r : ℕ) (τ : Phase) (b : Fin d → ZMod (2 * ℓ))
    (s : ℕ → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G) : Prop :=
  LinkHistory.IsGoodCell (squares (2 * ℓ) d).bd (squares (2 * ℓ) d).Sat (cubes (2 * ℓ) hd).var
    (cubes (2 * ℓ) hd).con s b (fixedVars hd b τ) 0 r

/-- The cube is bad during a slab. -/
def BadCube (hd : 2 ≤ d) (r : ℕ) (b : Fin d → ZMod (2 * ℓ))
    (s : ℕ → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G) : Prop :=
  ReflectedCells.IsBad (squares (2 * ℓ) d).bd (squares (2 * ℓ) d).Sat (cubes (2 * ℓ) hd).var
    (cubes (2 * ℓ) hd).con (cubes (2 * ℓ) hd).kinds r b s

variable {b b' : Fin d → ZMod (2 * ℓ)} {τ τ' : Phase}
  {s s' : ℕ → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G}

theorem exists_inPhase (h : ¬ BadCube hd r b s) : ∃ τ, InPhase hd r τ b s := by
  unfold BadCube ReflectedCells.IsBad at h
  push Not at h
  obtain ⟨O, hO, -, h1⟩ := h
  rcases hO with rfl | rfl | rfl
  exacts [⟨.confined, h1⟩, ⟨.order, h1⟩, ⟨.higgs, h1⟩]

/-- A plaquette of the cube is flat except in the confined phase. -/
theorem flat_iff_phase (h : InPhase hd r τ b s) {p : Square (2 * ℓ) d} (hp : SquareIn b p) {j : ℕ}
    (hj : j ≤ r) : (squares (2 * ℓ) d).Flat p (s j) ↔ τ ≠ .confined := by
  refine ((h.1 j (Nat.zero_le j) hj).2 (.inl p) (inl_mem_con.2 hp)).trans ?_
  have h1 : ∀ i, (.inl ((squares (2 * ℓ) d).link p i) : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ))) ∈
      (cubes (2 * ℓ) hd).var b := fun i ↦ inl_mem_var.2 (linkIn_link hp i)
  have h2 : ∀ O, (squares (2 * ℓ) d).bd (.inl p) ⊆ O ↔
      ∀ i, (.inl ((squares (2 * ℓ) d).link p i) : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ))) ∈ O :=
    fun O ↦ by simp [Squares.bd, image_subset_iff]
  rw [h2]
  cases τ
  · exact iff_of_true (fun i ↦ mem_filter.2 ⟨h1 i, rfl⟩) (by simp)
  · exact iff_of_false (fun h ↦ notMem_empty _ (h 0)) (by simp)
  · exact iff_of_true h1 (by simp)

/-- A link of the cube is aligned in the Higgs phase only. -/
theorem aligned_iff_phase (h : InPhase hd r τ b s) {e : Link (2 * ℓ) d} (he : LinkIn b e) {j : ℕ}
    (hj : j ≤ r) : (squares (2 * ℓ) d).Aligned e (s j) ↔ τ = .higgs := by
  have h2 := inr_mem_con (hd := hd).2 he
  refine ((h.1 j (Nat.zero_le j) hj).2 (.inr e) h2).trans ?_
  have h3 : (.inr ((squares (2 * ℓ) d).src e) : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ))) ∈
      (squares (2 * ℓ) d).bd (.inr e) := by simp [Squares.bd]
  cases τ
  · exact iff_of_false (fun h ↦ by simpa using (mem_filter.1 (h h3)).2) (by simp)
  · exact iff_of_false (fun h ↦ notMem_empty _ (h h3)) (by simp)
  · exact iff_of_true ((cubes (2 * ℓ) hd).bd_subset b _ h2) rfl

/-- A variable of the cube has its old value at the end of the slab exactly if it is fixed. -/
theorem eq_iff_phase (h : InPhase hd r τ b s) {x : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ))}
    (hx : x ∈ (cubes (2 * ℓ) hd).var b) : s r x = s 0 x ↔ x ∈ fixedVars hd b τ :=
  ⟨fun h1 ↦ by_contra fun h2 ↦ h.2 x hx h2 h1, fun h1 ↦ (h.1 r (Nat.zero_le r) le_rfl).1 x h1⟩

/-- **Cubes with a common link are in the same phase** in a slab. -/
theorem phase_eq_space (h : InPhase hd r τ b s) (h' : InPhase hd r τ' b' s) {e : Link (2 * ℓ) d}
    (he : LinkIn b e) (he' : LinkIn b' e) : τ = τ' := by
  have v := vertexIn_src he
  have v' := vertexIn_src he'
  have k1 := (eq_iff_phase h (inl_mem_var.2 he)).symm.trans (eq_iff_phase h' (inl_mem_var.2 he'))
  have k2 := (eq_iff_phase h (inr_mem_var.2 v)).symm.trans (eq_iff_phase h' (inr_mem_var.2 v'))
  have m1 := inl_mem_var (hd := hd).2 he
  have m2 := inl_mem_var (hd := hd).2 he'
  have m3 := inr_mem_var (hd := hd).2 v
  have m4 := inr_mem_var (hd := hd).2 v'
  cases τ <;> cases τ' <;> first
    | rfl
    | simp [fixedVars, m1, m2, m3, m4] at k1 k2

/-- **A cube is in the same phase in two slabs** that follow each other. -/
theorem phase_eq_time (h : InPhase hd r τ b s) (h' : InPhase hd r τ' b s') (hs : s' 0 = s r) :
    τ = τ' := by
  obtain ⟨p, hp, i, -⟩ := exists_squareIn hd (b := b) (e := (b, ⟨0, by omega⟩))
    ⟨rfl, fun _ _ ↦ near_self _⟩
  have k1 := flat_iff_phase h hp le_rfl
  have k2 := flat_iff_phase h' hp (Nat.zero_le r)
  have k3 := aligned_iff_phase h (linkIn_link hp 0) le_rfl
  have k4 := aligned_iff_phase h' (linkIn_link hp 0) (Nat.zero_le r)
  rw [hs] at k2 k4
  have k5 := k1.symm.trans k2
  have k6 := k3.symm.trans k4
  cases τ <;> cases τ' <;> simp at k5 k6 ⊢

/-- Cubes next to each other have a link in common. -/
theorem exists_common_link (hd : 2 ≤ d) (b : Fin d → ZMod (2 * ℓ)) (μ : Fin d) :
    ∃ e, LinkIn b e ∧ LinkIn (b + unit (2 * ℓ) μ) e := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 hd
  obtain ⟨ν, hν⟩ := exists_ne μ
  refine ⟨(b + unit (2 * ℓ) μ, ν), ⟨?_, fun i _ ↦ ?_⟩, rfl, fun i _ ↦ near_self _⟩
  · simp [unit_of_ne hν]
  · by_cases h : i = μ
    · subst h
      simpa using near_add_one _
    · simpa [unit_of_ne h] using near_self _

end Good

/-! ### Cubes in the slabs -/

section Slabs

variable {G : Type*} [SquareValues G] {d ℓ r : ℕ} [NeZero ℓ] [NeZero r] {hd : 2 ≤ d}

/-- A point of the torus with one more dimension as a cube in a slab. The last coordinate is the
time. -/
def toCube (c : Fin (d + 1) → ZMod (2 * ℓ)) : SpaceTime (Fin d) ℓ ℓ
  | none => c (Fin.last d)
  | some i => c i.castSucc

omit [NeZero ℓ] in
theorem toCube_injective : Injective (toCube : (Fin (d + 1) → ZMod (2 * ℓ)) → _) :=
  fun c c' h ↦ funext fun i ↦ by
    induction i using Fin.lastCases with
    | last => exact congrFun h none
    | cast i => exact congrFun h (some i)

/-- The cube of `c` is in the phase `τ`. -/
def PhaseAt (hd : 2 ≤ d) (τ : Phase) (g : Hist G d ℓ ℓ r) (c : Fin (d + 1) → ZMod (2 * ℓ)) :
    Prop := InPhase hd r τ (space (toCube c)) (slab g (toCube c none))

/-- The cube of `c` is bad. -/
def BadAt (hd : 2 ≤ d) (g : Hist G d ℓ ℓ r) (c : Fin (d + 1) → ZMod (2 * ℓ)) : Prop :=
  BadCube hd r (space (toCube c)) (slab g (toCube c none))

theorem slab_add_one (g : Hist G d ℓ ℓ r) (n : ZMod (2 * ℓ)) : slab g (n + 1) 0 = slab g n r := by
  funext e
  simp only [slab, map_add, slabStart_one, Nat.cast_zero, add_zero]

/-- **Neighbours are in the same phase**, if both are not bad. -/
theorem phase_eq {τ τ' : Phase} {g : Hist G d ℓ ℓ r} {c : Fin (d + 1) → ZMod (2 * ℓ)}
    {k : Fin (d + 1)} (h : PhaseAt hd τ g c) (h' : PhaseAt hd τ' g (c + Pi.single k 1)) :
    τ = τ' := by
  unfold PhaseAt at h h'
  induction k using Fin.lastCases with
  | last =>
    have h1 : space (toCube (c + Pi.single (Fin.last d) 1)) = space (toCube c) :=
      funext fun i ↦ by simp [space, toCube]
    have h2 : toCube (c + Pi.single (Fin.last d) 1) none = toCube c none + 1 := by
      have h3 : (c + Pi.single (Fin.last d) 1 : Fin (d + 1) → ZMod (2 * ℓ)) (Fin.last d) =
          c (Fin.last d) + 1 := by simp
      exact h3
    rw [h1, h2] at h'
    exact phase_eq_time h h' (slab_add_one g _)
  | cast μ =>
    have h1 : space (toCube (c + Pi.single μ.castSucc 1)) =
        space (toCube c) + unit (2 * ℓ) μ := funext fun i ↦ by
      have h3 : (c + Pi.single μ.castSucc 1 : Fin (d + 1) → ZMod (2 * ℓ)) i.castSucc =
          c i.castSucc + unit (2 * ℓ) μ i := by
        by_cases hi : i = μ
        · subst hi
          simp
        · simp [unit_of_ne hi, hi]
      exact h3
    have h2 : toCube (c + Pi.single μ.castSucc 1) none = toCube c none := by
      have h3 : (c + Pi.single μ.castSucc 1 : Fin (d + 1) → ZMod (2 * ℓ)) (Fin.last d) =
          c (Fin.last d) := by simp
      exact h3
    rw [h1, h2] at h'
    obtain ⟨e, he, he'⟩ := exists_common_link hd (space (toCube c)) μ
    exact phase_eq_space h h' he he'

/-- **Between a cube in a phase and one that is not there is a bad cube.** -/
theorem bad_or (τ : Phase) (g : Hist G d ℓ ℓ r) (c : Fin (d + 1) → ZMod (2 * ℓ)) (k : Fin (d + 1))
    (h : ¬ (PhaseAt hd τ g c ↔ PhaseAt hd τ g (c + Pi.single k 1))) :
    BadAt hd g c ∨ BadAt hd g (c + Pi.single k 1) := by
  by_contra! hb
  obtain ⟨σ, h1⟩ := exists_inPhase hb.1
  obtain ⟨σ', h2⟩ := exists_inPhase hb.2
  obtain rfl := phase_eq (hd := hd) h1 h2
  refine h ⟨fun h3 ↦ ?_, fun h3 ↦ ?_⟩
  · obtain rfl := phase_eq (hd := hd) h3 h2
    exact h2
  · obtain rfl := phase_eq (hd := hd) h1 h3
    exact h1

end Slabs

/-! ### Two cubes -/

section Two

variable {G : Type*} [SquareValues G] [Fintype G] [DecidableEq G] {κ d ℓ r : ℕ} [NeZero ℓ]
  [NeZero r] {x y β η : ℝ}

/-- The weight of the constraints of a configuration. -/
def conWeight (β η : ℝ) (U : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G) : ℝ :=
  ∏ k, conFactor (squares (2 * ℓ) d).Sat (byType β η) U k

theorem conWeight_pos (hβ : 0 < β) (hη : 0 < η)
    (U : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G) : 0 < conWeight β η U :=
  prod_pos fun k _ ↦ by
    unfold conFactor
    rcases k with p | e <;> simp only [byType, Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;>
      positivity

theorem byType_nonneg {α γ : Type*} (hx : 0 ≤ x) (hy : 0 ≤ y) (u : α ⊕ γ) : 0 ≤ byType x y u := by
  rcases u with e | v
  exacts [hx, hy]

theorem histWeight_eq_law {m : ℕ} [NeZero m] (g : Hist G d ℓ m r) :
    histWeight x y β η g = CircleLaw.law (byType x y) (conWeight β η) g := by
  refine prod_congr rfl fun t _ ↦ congrArg₂ (· * ·) (prod_congr rfl fun e _ ↦ ?_) rfl
  unfold ReflectedCells.stepFactor
  congr

omit [Fintype G] in
theorem kernelWeight_eq_law {m : ℕ} [NeZero m] {K : G → G → ℝ} (g : Hist G d ℓ m r) :
    kernelWeight K x y β η g =
      CircleLaw.kernelLaw (fun u a b ↦ byType x y u * linkKernel K u a b) (conWeight β η) g := by
  refine prod_congr rfl fun t _ ↦ congrArg₂ (· * ·) (prod_congr rfl fun e _ ↦ ?_) rfl
  unfold ReflectedCells.stepFactor
  congr

/-- The constant of Peierls' argument in `d + 1` directions. -/
def peierls (d : ℕ) : ℝ := 2 + (d + 1) * (256 * Real.exp 1)

/-- **Two cubes that show different phases are improbable**, in any two slabs. The event `T` implies
that of two cubes that are not bad exactly one is in the phase `τ`. -/
theorem separated_le {hd : 2 ≤ d} {u : ℝ} {K : G → G → ℝ} (hK : ∀ a b, 0 ≤ K a b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hβ : 0 ≤ β) (hη : 0 ≤ η)
    (hu0 : 0 ≤ u) (hu : 32 * Real.exp 1 * u ≤ 1)
    (hz : 0 < ∑ g : Hist G d ℓ ℓ r, kernelWeight K x y β η g)
    (h : ∀ S : Finset (Fin (d + 1) → ZMod (2 * ℓ)),
      eventWeight (kernelWeight (d := d) (ℓ := ℓ) (m := ℓ) (r := r) K x y β η)
        {g | ∀ c ∈ S, BadAt hd g c} ≤
          (∑ g : Hist G d ℓ ℓ r, kernelWeight K x y β η g) * (u ^ 4) ^ #S)
    (τ : Phase) (c c' : Fin (d + 1) → ZMod (2 * ℓ)) (T : Set (Hist G d ℓ ℓ r))
    (hT : ∀ g ∈ T, ¬ BadAt hd g c → ¬ BadAt hd g c' →
      ¬ (PhaseAt hd τ g c ↔ PhaseAt hd τ g c')) :
    eventWeight (kernelWeight (d := d) (ℓ := ℓ) (m := ℓ) (r := r) K x y β η) T ≤
      peierls d * u * ∑ g : Hist G d ℓ ℓ r, kernelWeight K x y β η g := by
  classical
  set z := ∑ g : Hist G d ℓ ℓ r, kernelWeight K x y β η g with hzd
  set ρ : Hist G d ℓ ℓ r → ℝ := fun g ↦ z⁻¹ * kernelWeight K x y β η g with hρd
  have hρ : ∀ g, 0 ≤ ρ g := fun g ↦ mul_nonneg (inv_nonneg.2 hz.le)
    (kernelWeight_nonneg hK hx hy hβ hη g)
  have hscale : ∀ S : Set (Hist G d ℓ ℓ r),
      eventWeight ρ S = z⁻¹ * eventWeight (kernelWeight K x y β η) S := fun S ↦ by
    rw [eventWeight, eventWeight, mul_sum]
    refine sum_congr rfl fun g _ ↦ ?_
    by_cases hg : g ∈ S <;> simp [hg, hρd]
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hu1 : u ≤ 1 := by nlinarith
  have hbad : ∀ S : Finset (Fin (d + 1) → ZMod (2 * ℓ)),
      eventWeight ρ {g | ∀ c ∈ S, BadAt hd g c} ≤ u ^ (4 * #S) := fun S ↦ by
    rw [hscale, inv_mul_le_iff₀ hz, pow_mul]
    exact h S
  have hone : ∀ c, eventWeight ρ {g | BadAt hd g c} ≤ u := fun c ↦ by
    have h1 := hbad {c}
    simp only [mem_singleton, forall_eq, card_singleton, mul_one] at h1
    exact h1.trans (pow_le_of_le_one hu0 hu1 (by norm_num))
  have h3 := BadCells.separated_le hρ hbad (bad_or (hd := hd) τ) (by omega) hu0 hu c c'
  have h4 : eventWeight ρ T ≤ peierls d * u := by
    calc _ ≤ eventWeight ρ ({g | BadAt hd g c} ∪ ({g | BadAt hd g c'} ∪
          {g | ¬ (PhaseAt hd τ g c ↔ PhaseAt hd τ g c')})) := by
          refine eventWeight_mono hρ fun g hg ↦ ?_
          by_contra h5
          simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h5
          exact hT g hg h5.1 h5.2.1 h5.2.2
      _ ≤ _ := (eventWeight_union_le hρ _ _).trans
          (add_le_add_right (eventWeight_union_le hρ _ _) _)
      _ ≤ u + (u + (d + 1 : ℕ) * (256 * Real.exp 1 * u)) :=
          add_le_add (hone c) (add_le_add (hone c') h3)
      _ = _ := by rw [peierls]; push_cast; ring
  rw [hscale, inv_mul_le_iff₀ hz] at h4
  exact h4.trans_eq (mul_comm _ _)

/-- The point of the torus with a cube in space and a slab. -/
def atSlab (b : Fin d → ZMod (2 * ℓ)) (n : ZMod (2 * ℓ)) : Fin (d + 1) → ZMod (2 * ℓ) :=
  Fin.snoc (α := fun _ ↦ ZMod (2 * ℓ)) b n

omit [NeZero ℓ] in
theorem space_atSlab (b : Fin d → ZMod (2 * ℓ)) (n : ZMod (2 * ℓ)) :
    space (toCube (atSlab b n)) = b :=
  funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ ZMod (2 * ℓ)) n b i

omit [NeZero ℓ] in
theorem time_atSlab (b : Fin d → ZMod (2 * ℓ)) (n : ZMod (2 * ℓ)) :
    toCube (atSlab b n) none = n := Fin.snoc_last (α := fun _ ↦ ZMod (2 * ℓ)) n b

theorem slab_zero (g : Hist G d ℓ ℓ r) (n : ZMod (2 * ℓ)) :
    slab g n 0 = CircleLaw.conf g (slabStart ℓ r n) := by
  funext e
  simp [slab, CircleLaw.conf]

variable {A B Λ w ε z θ ξl ξv u : ℝ}

variable {n : ℕ} {K : G → G → ℝ}

/-- **The estimate of bad cubes as it is used.** -/
theorem bad_le (hn : 1 ≤ n) (hK : IsLinkKernel K n)
    (hG : SquareValues.IsBounded G κ) (hd : 2 ≤ d)
    (H : CostsFor (κ * n ^ 4) (Fintype.card G) d r x y β η A B Λ w ε z θ ξl ξv)
    (hΛ : Λ = β * B ^ 4 ∨ Λ = A ^ 4 * B ^ 4 ∨ Λ = β * η ^ 4) (hu0 : 0 ≤ u)
    (hcost : badCost (Fintype.card G) d ℓ r x y w ε z θ ≤ u ^ 4)
    (S : Finset (Fin (d + 1) → ZMod (2 * ℓ))) :
    eventWeight (kernelWeight (d := d) (ℓ := ℓ) (m := ℓ) (r := r) K x y β (η ^ linkDegree d))
        {g | ∀ c ∈ S, BadAt hd g c} ≤
      (∑ g : Hist G d ℓ ℓ r, kernelWeight K x y β (η ^ linkDegree d) g) * (u ^ 4) ^ #S := by
  classical
  have hβ := H.one_le_β
  have hη := H.one_le_η
  have hq : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hc0 : 0 ≤ badCost (Fintype.card G) d ℓ r x y w ε z θ := by
    have := H.ε_nonneg
    have := H.θ_nonneg
    have := one_pos.trans_le H.one_le_w
    unfold badCost
    positivity
  have h1 := sum_bad_kernel_le (G := G) (ℓ := ℓ) (m := ℓ) hn hK hG hd H hΛ
    (S.map ⟨toCube, toCube_injective⟩)
  rw [card_map] at h1
  refine le_trans (le_of_eq ?_) (h1.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hc0 hcost _) (sum_nonneg fun g _ ↦ kernelWeight_nonneg
      hK.nonneg H.x_nonneg H.y_nonneg (by positivity) (by positivity) g)))
  rw [eventWeight]
  refine sum_congr rfl fun g _ ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, forall_mem_map]
  refine if_congr Iff.rfl rfl rfl

/-- **The density of events that show the phase is nearly zero or nearly one.** The event `Q i`
depends on the cube `cube i`, and in a cube that is not bad it holds at the beginning of the slab
exactly in the phase `τ`, or exactly in the two others. -/
theorem density_kernel_le {ι : Type*} [Fintype ι] [Nonempty ι] (hn : 1 ≤ n) (hK : IsLinkKernel K n)
    (hG : SquareValues.IsBounded G κ)
    (hd : 2 ≤ d)
    (H : CostsFor (κ * n ^ 4) (Fintype.card G) d r x y β η A B Λ w ε z θ ξl ξv)
    (hΛ : Λ = β * B ^ 4 ∨ Λ = A ^ 4 * B ^ 4 ∨ Λ = β * η ^ 4) (hu0 : 0 ≤ u)
    (hu : 32 * Real.exp 1 * u ≤ 1)
    (hcost : badCost (Fintype.card G) d ℓ r x y w ε z θ ≤ u ^ 4)
    (hpos : CircleLaw.IsPosRate fun (u : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ))) a b ↦
      byType x y u * linkKernel K u a b)
    (Q : ι → (Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G) → Prop)
    (cube : ι → Fin d → ZMod (2 * ℓ)) (τ : Phase) (P : Phase → Prop)
    (hP : (∀ σ, P σ ↔ σ = τ) ∨ ∀ σ, P σ ↔ σ ≠ τ)
    (hQ : ∀ i σ s, InPhase hd r σ (cube i) s → (Q i (s 0) ↔ P σ)) :
    ∑ g : Hist G d ℓ ℓ r, kernelWeight K x y β (η ^ linkDegree d) g *
      (CircleLaw.density Q g * (1 - CircleLaw.density Q g)) ≤
      2 * (peierls d * u *
        ∑ g : Hist G d ℓ ℓ r, kernelWeight K x y β (η ^ linkDegree d) g) := by
  have hβ0 : 0 < β := one_pos.trans_le H.one_le_β
  have hη0 : 0 < η ^ linkDegree d := pow_pos (one_pos.trans_le H.one_le_η) _
  have hlaw : (fun g : Hist G d ℓ ℓ r ↦ kernelWeight K x y β (η ^ linkDegree d) g) =
      CircleLaw.kernelLaw (fun u a b ↦ byType x y u * linkKernel K u a b)
        (conWeight β (η ^ linkDegree d)) := funext kernelWeight_eq_law
  have hx := H.x_nonneg
  have hy := H.y_nonneg
  have hz := le_sum_kernelWeight (ℓ := ℓ) (m := ℓ) hK H hΛ
  have hz0 : 0 < ∑ g : Hist G d ℓ ℓ r, kernelWeight K x y β (η ^ linkDegree d) g := by
    refine lt_of_lt_of_le ?_ hz
    have := one_pos.trans_le H.one_le_B
    have : 0 < Λ := lt_of_lt_of_le (by positivity) H.order
    positivity
  have hs0 := (isCubeRate_kernel (ℓ := ℓ) (d := d) hx hy hK.nonneg hK.symm hK.rev).nonneg
  simp only [congrFun hlaw]
  refine CircleLaw.sum_density_le (ℓ := ℓ) (r := r) Q
    (CircleLaw.kernel_event_not_le_two hs0 hpos
      (conWeight_pos (G := G) (d := d) (ℓ := ℓ) hβ0 hη0) Q fun i i' n n' ↦ ?_)
  have hphase : ∀ σ (g : Hist G d ℓ ℓ r) b n, PhaseAt hd σ g (atSlab b n) ↔
      InPhase hd r σ b (slab g n) := fun σ g b n ↦ by
    rw [PhaseAt, space_atSlab, time_atSlab]
  have key := separated_le (hd := hd) hK.nonneg hx hy hβ0.le hη0.le hu0 hu hz0
    (bad_le hn hK hG hd H hΛ hu0 hcost) τ (atSlab (cube i) n) (atSlab (cube i') n')
    {g | Q i (CircleLaw.conf g (slabStart ℓ r n)) ∧ ¬ Q i' (CircleLaw.conf g (slabStart ℓ r n'))}
    fun g hg b1 b2 b3 ↦ ?_
  · simpa only [congrFun hlaw, hlaw] using key
  obtain ⟨σ, h1⟩ := exists_inPhase b1
  obtain ⟨σ', h2⟩ := exists_inPhase b2
  have h1 := (hphase _ _ _ _).1 h1
  have h2 := (hphase _ _ _ _).1 h2
  rw [hphase, hphase] at b3
  have hg1 : P σ := (hQ i σ _ h1).1 (by rw [slab_zero]; exact hg.1)
  have hg2 : ¬ P σ' := fun h ↦ hg.2 (by
    have := (hQ i' σ' _ h2).2 h
    rwa [slab_zero] at this)
  have hall : ∀ ρ, InPhase hd r ρ (cube i) (slab g n) → P ρ := fun ρ h ↦
    (hQ i ρ _ h).1 ((hQ i σ _ h1).2 hg1)
  have hall' : ∀ ρ, InPhase hd r ρ (cube i') (slab g n') → ¬ P ρ := fun ρ h h3 ↦
    hg2 ((hQ i' σ' _ h2).1 ((hQ i' ρ _ h).2 h3))
  rcases hP with hP | hP
  · have h3 := (hP σ).1 hg1
    subst h3
    exact hall' _ (b3.1 h1) hg1
  · have h3 : σ' = τ := by_contra fun h ↦ hg2 ((hP σ').2 h)
    subst h3
    exact hg2 (hall _ (b3.2 h2))

/-- **The density of the aligned links is nearly zero or nearly one**, for new
values of the links with a kernel. -/
theorem aligned_density_kernel_le (hn : 1 ≤ n) (hK : IsLinkKernel K n)
    (hG : SquareValues.IsBounded G κ) (hd : 2 ≤ d)
    (H : CostsFor (κ * n ^ 4) (Fintype.card G) d r x y β η A B Λ w ε z θ ξl ξv)
    (hΛ : Λ = β * B ^ 4 ∨ Λ = A ^ 4 * B ^ 4 ∨ Λ = β * η ^ 4) (hu0 : 0 ≤ u)
    (hu : 32 * Real.exp 1 * u ≤ 1)
    (hcost : badCost (Fintype.card G) d ℓ r x y w ε z θ ≤ u ^ 4)
    (hpos : CircleLaw.IsPosRate fun (u : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ))) a b ↦
      byType x y u * linkKernel K u a b) :
    ∑ g : Hist G d ℓ ℓ r, kernelWeight K x y β (η ^ linkDegree d) g *
      (CircleLaw.density (squares (2 * ℓ) d).Aligned g *
        (1 - CircleLaw.density (squares (2 * ℓ) d).Aligned g)) ≤
      2 * (peierls d * u *
        ∑ g : Hist G d ℓ ℓ r, kernelWeight K x y β (η ^ linkDegree d) g) := by
  have : Nonempty (Link (2 * ℓ) d) := ⟨(0, ⟨0, by omega⟩)⟩
  exact density_kernel_le hn hK hG hd H hΛ hu0 hu hcost hpos _ (fun e ↦ e.1) .higgs (· = .higgs)
    (.inl fun _ ↦ Iff.rfl) fun e σ s h ↦ aligned_iff_phase h ⟨rfl, fun _ _ ↦ near_self _⟩
      (Nat.zero_le r)

/-- **The density of the flat plaquettes is nearly zero or nearly one**, for new
values of the links with a kernel. -/
theorem flat_density_kernel_le (hn : 1 ≤ n) (hK : IsLinkKernel K n)
    (hG : SquareValues.IsBounded G κ) (hd : 2 ≤ d)
    (H : CostsFor (κ * n ^ 4) (Fintype.card G) d r x y β η A B Λ w ε z θ ξl ξv)
    (hΛ : Λ = β * B ^ 4 ∨ Λ = A ^ 4 * B ^ 4 ∨ Λ = β * η ^ 4) (hu0 : 0 ≤ u)
    (hu : 32 * Real.exp 1 * u ≤ 1)
    (hcost : badCost (Fintype.card G) d ℓ r x y w ε z θ ≤ u ^ 4)
    (hpos : CircleLaw.IsPosRate fun (u : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ))) a b ↦
      byType x y u * linkKernel K u a b) :
    ∑ g : Hist G d ℓ ℓ r, kernelWeight K x y β (η ^ linkDegree d) g *
      (CircleLaw.density (squares (2 * ℓ) d).Flat g *
        (1 - CircleLaw.density (squares (2 * ℓ) d).Flat g)) ≤
      2 * (peierls d * u *
        ∑ g : Hist G d ℓ ℓ r, kernelWeight K x y β (η ^ linkDegree d) g) := by
  have : Nonempty (Square (2 * ℓ) d) :=
    ⟨(0, ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.mk_lt_mk.2 one_pos⟩)⟩
  exact density_kernel_le hn hK hG hd H hΛ hu0 hu hcost hpos _ (fun p ↦ p.1) .confined
    (· ≠ .confined)
    (.inr fun _ ↦ Iff.rfl)
    fun p σ s h ↦ flat_iff_phase h ⟨rfl, rfl, fun _ _ _ ↦ near_self _⟩ (Nat.zero_le r)

theorem isPosRate_one (hx : 0 ≤ x) (hy : 0 ≤ y) : CircleLaw.IsPosRate
    fun (u : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ))) a b ↦
      byType x y u * linkKernel (fun _ _ : G ↦ (1 : ℝ)) u a b := by
  have h1 : (fun (u : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ))) a b ↦
      byType x y u * linkKernel (fun _ _ : G ↦ (1 : ℝ)) u a b) = fun u _ _ ↦ byType x y u := by
    funext u a b
    rcases u with e | v <;> exact mul_one _
  rw [h1]
  exact CircleLaw.isPosRate_const (byType_nonneg hx hy)

/-- **The density of the aligned links is nearly zero or nearly one.** -/
theorem aligned_density_le (hG : SquareValues.IsBounded G κ) (hd : 2 ≤ d)
    (H : CostsFor κ (Fintype.card G) d r x y β η A B Λ w ε z θ ξl ξv)
    (hΛ : Λ = β * B ^ 4 ∨ Λ = A ^ 4 * B ^ 4 ∨ Λ = β * η ^ 4) (hu0 : 0 ≤ u)
    (hu : 32 * Real.exp 1 * u ≤ 1)
    (hcost : badCost (Fintype.card G) d ℓ r x y w ε z θ ≤ u ^ 4) :
    ∑ g : Hist G d ℓ ℓ r, CircleLaw.law (byType x y) (conWeight β (η ^ linkDegree d)) g *
      (CircleLaw.density (squares (2 * ℓ) d).Aligned g *
        (1 - CircleLaw.density (squares (2 * ℓ) d).Aligned g)) ≤
      2 * (peierls d * u *
        ∑ g : Hist G d ℓ ℓ r, CircleLaw.law (byType x y) (conWeight β (η ^ linkDegree d)) g) := by
  have h1 := aligned_density_kernel_le le_rfl (by simpa using isLinkKernel_one) hG hd
    (by simpa using H) hΛ hu0 hu hcost (isPosRate_one H.x_nonneg H.y_nonneg)
  simpa only [kernelWeight_one, histWeight_eq_law] using h1

/-- **The density of the flat plaquettes is nearly zero or nearly one.** -/
theorem flat_density_le (hG : SquareValues.IsBounded G κ) (hd : 2 ≤ d)
    (H : CostsFor κ (Fintype.card G) d r x y β η A B Λ w ε z θ ξl ξv)
    (hΛ : Λ = β * B ^ 4 ∨ Λ = A ^ 4 * B ^ 4 ∨ Λ = β * η ^ 4) (hu0 : 0 ≤ u)
    (hu : 32 * Real.exp 1 * u ≤ 1)
    (hcost : badCost (Fintype.card G) d ℓ r x y w ε z θ ≤ u ^ 4) :
    ∑ g : Hist G d ℓ ℓ r, CircleLaw.law (byType x y) (conWeight β (η ^ linkDegree d)) g *
      (CircleLaw.density (squares (2 * ℓ) d).Flat g *
        (1 - CircleLaw.density (squares (2 * ℓ) d).Flat g)) ≤
      2 * (peierls d * u *
        ∑ g : Hist G d ℓ ℓ r, CircleLaw.law (byType x y) (conWeight β (η ^ linkDegree d)) g) := by
  have h1 := flat_density_kernel_le le_rfl (by simpa using isLinkKernel_one) hG hd
    (by simpa using H) hΛ hu0 hu hcost (isPosRate_one H.x_nonneg H.y_nonneg)
  simpa only [kernelWeight_one, histWeight_eq_law] using h1

end Two

end LGT.Hypercubic

end
