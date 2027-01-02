/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CubePhases

/-!
# Phases that are not allowed are improbable, in every dimension

Closed histories of a gauge theory with matter on `(ℤ/2ℓ)^d`, in `2 m` slabs of `r` steps, as in
`LGTLean/Gauge/Lattices/HypercubicBadCubes.lean`. Let `ok` say which of the confined phase (`false`)
and the Higgs phase (`true`) are allowed. A cube is *off* in a slab (`LGT.Hypercubic.IsOff`) if it
is in no allowed phase: it is bad, or topologically ordered, or in a phase that is not allowed.

* `LGT.Hypercubic.sum_phase_le`: **if the weight of a step is smaller in the phase `τ` than in the
  phase `τ'`, the histories for which all cubes of a set `S` are in the phase `τ` have at most the
  part `v ^ #S` of the total weight**, with a number of slabs independent of the torus.
* `LGT.Hypercubic.sum_off_le`: **then the cubes of `S` are all off at most with the part
  `(8 s) ^ #S`**, if `s ^ 4` bounds `v` for all phases that are not allowed, and the cost of a bad
  cube.

*Proof.* If all cubes are in one phase in all slabs, then the variables that are constant in this
phase never change, and each constraint holds always or never. There are `q` values of each
variable. The chessboard estimate gives the first statement. For the second one the cubes that are
off are divided into four classes, and the largest one is used.
-/

open Finset Function

noncomputable section

namespace LGT.Hypercubic

open ReflectedCells HistoryCells

variable {G : Type*} [Group G] {d ℓ m r : ℕ} [NeZero ℓ] [NeZero m] [NeZero r]

/-! ### Cubes that are off -/

/-- The phase of a regime: confinement for `false`, the Higgs phase for `true`. -/
def phaseOf (κ : Bool) : Phase := bif κ then .higgs else .confined

theorem phaseOf_injective : Injective phaseOf := fun κ κ' h ↦ by
  cases κ <;> cases κ' <;> first | rfl | cases h

/-- **The cube is off** in a slab: it is in no phase that is allowed. -/
def IsOff (ok : Bool → Prop) (hd : 2 ≤ d) (r : ℕ) (b : Fin d → ZMod (2 * ℓ))
    (s : ℕ → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G) : Prop :=
  ∀ κ, ok κ → ¬ InPhase hd r (phaseOf κ) b s

variable {ok : Bool → Prop} {hd : 2 ≤ d}

omit [NeZero r] in
/-- Whether a cube is off depends on the configurations in the slab only. -/
theorem isOff_congr {b : Fin d → ZMod (2 * ℓ)}
    {s s' : ℕ → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G} (h : ∀ j ≤ r, s j = s' j) :
    IsOff ok hd r b s ↔ IsOff ok hd r b s' := by
  have key : ∀ {s s' : ℕ → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G} (τ : Phase),
      (∀ j ≤ r, s j = s' j) → InPhase hd r τ b s → InPhase hd r τ b s' := fun τ h h1 ↦
    ⟨fun t h0 ht ↦ by rw [← h t ht, ← h 0 (Nat.zero_le r)]; exact h1.1 t h0 ht, by
      rw [← h r le_rfl, ← h 0 (Nat.zero_le r)]; exact h1.2⟩
  exact forall₂_congr fun κ _ ↦ not_congr ⟨key _ h, key _ fun j hj ↦ (h j hj).symm⟩

/-- The phases that are not allowed. -/
def IsForbidden (ok : Bool → Prop) (τ : Phase) : Prop := ∀ κ, ok κ → phaseOf κ ≠ τ

omit [NeZero r] in
theorem IsOff.bad_or_forbidden {b : Fin d → ZMod (2 * ℓ)}
    {s : ℕ → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G} (h : IsOff ok hd r b s) :
    BadCube hd r b s ∨ ∃ τ, IsForbidden ok τ ∧ InPhase hd r τ b s := by
  by_contra! h1
  obtain ⟨τ, h2⟩ := exists_inPhase h1.1
  exact h1.2 τ (fun κ hκ hτ ↦ h κ hκ (hτ ▸ h2)) h2

/-- A cube is in a phase if it is not bad for the one good kind of this phase. -/
theorem inPhase_iff {τ : Phase} {b : Fin d → ZMod (2 * ℓ)}
    {s : ℕ → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G} : InPhase hd r τ b s ↔
      ¬ ReflectedCells.IsBad (squares (2 * ℓ) d).bd (squares (2 * ℓ) d).Sat (cubes (2 * ℓ) hd).var
        (cubes (2 * ℓ) hd).con (fun b O ↦ O = fixedVars hd b τ) r b s := by
  have h0 : fixedVars hd b τ ⊆ (cubes (2 * ℓ) hd).var b := by
    cases τ
    exacts [filter_subset _ _, empty_subset _, Subset.refl _]
  unfold ReflectedCells.IsBad
  push Not
  exact ⟨fun h ↦ ⟨_, rfl, h0, h⟩, fun ⟨_, h1, _, h2⟩ ↦ by subst h1; exact h2⟩

/-- The variables of the reflected cube that are constant in a phase. -/
theorem image_fixedVars (i : Fin d) (c : ZMod (2 * ℓ)) (b : Fin d → ZMod (2 * ℓ)) (τ : Phase) :
    (fixedVars hd b τ).image (flipVar i c) = fixedVars hd (flipCube i c b) τ := by
  cases τ with
  | order =>
    ext u
    rw [image_flipVar, fixedVars, fixedVars, mem_filter, mem_filter, ← image_var b, image_flipVar]
    refine and_congr_right fun _ ↦ ?_
    rcases u with e | z <;> simp [flipVar]
  | confined => exact image_empty _
  | higgs => exact image_var b

variable [Fintype G] [DecidableEq G] {x y β η : ℝ}

variable (G ℓ) in
/-- The system with one good kind of cubes, that of the phase `τ`. -/
def phaseSystem (hd : 2 ≤ d) (τ : Phase) (hx : 0 ≤ x) (hy : 0 ≤ y) (hβ : 0 ≤ β) (hη : 0 ≤ η) :
    System (X := G) (Fin d) ℓ (squares (2 * ℓ) d).bd (squares (2 * ℓ) d).Sat
      (cubes (2 * ℓ) hd).var (cubes (2 * ℓ) hd).con (fun b O ↦ O = fixedVars hd b τ)
        (fun u _ _ ↦ byType x y u) (byType β η) :=
  let 𝒮 := system G ℓ hd hx hy hβ hη
  { 𝒮 with
    refl := fun i c ↦ { 𝒮.refl i c with
      kinds_image := fun b O hO ↦ by
        subst hO
        exact image_fixedVars i c b τ }
    cell_eq := 𝒮.cell_eq
    plane := 𝒮.plane
    rate_move := 𝒮.rate_move
    weight_cons := 𝒮.weight_cons }

/-! ### One phase everywhere -/

/-- The variables that are constant in a phase. -/
def constantVars (L d : ℕ) [NeZero L] : Phase → Finset (Link L d ⊕ (Fin d → ZMod L))
  | .order => univ.map Embedding.inl
  | .confined => ∅
  | .higgs => univ

/-- The weight of the constraints for each vertex in a phase. -/
def conPart (d : ℕ) (β η : ℝ) : Phase → ℝ
  | .order => β ^ Fintype.card (Plane d)
  | .confined => 1
  | .higgs => β ^ Fintype.card (Plane d) * η ^ d

/-- The weight of a step for each vertex in a phase, from above. -/
def upperWeight (d : ℕ) (q x y β η : ℝ) : Phase → ℝ
  | .order => conPart d β η .order * ((1 + x) ^ d * (1 + q * y))
  | .confined => conPart d β η .confined * ((1 + q * x) ^ d * (1 + q * y))
  | .higgs => conPart d β η .higgs * ((1 + x) ^ d * (1 + y))

/-- The weight of a step for each vertex in a phase, from below. -/
def lowerWeight (d : ℕ) (q x y β η : ℝ) : Phase → ℝ
  | .order => conPart d β η .order * (1 + q * y)
  | .confined => conPart d β η .confined * ((1 + q * x) ^ d * (1 + q * y))
  | .higgs => conPart d β η .higgs

theorem card_vertices (ℓ d : ℕ) [NeZero ℓ] :
    Fintype.card (Fin d → ZMod (2 * ℓ)) = (2 * ℓ) ^ d := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem card_links (ℓ d : ℕ) [NeZero ℓ] : Fintype.card (Link (2 * ℓ) d) = (2 * ℓ) ^ d * d := by
  rw [Fintype.card_prod, card_vertices, Fintype.card_fin]

theorem card_squares (ℓ d : ℕ) [NeZero ℓ] :
    Fintype.card (Square (2 * ℓ) d) = (2 * ℓ) ^ d * Fintype.card (Plane d) := by
  rw [Fintype.card_prod, card_vertices]

omit [Fintype G] [DecidableEq G] in
/-- The weight of the constraints in a configuration in which each constraint is as in `τ`. -/
theorem prod_con_phase {τ : Phase} {U : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G}
    (h1 : ∀ p, (squares (2 * ℓ) d).Flat p U ↔ τ ≠ .confined)
    (h2 : ∀ e, (squares (2 * ℓ) d).Aligned e U ↔ τ = .higgs) :
    ∏ k, conFactor (squares (2 * ℓ) d).Sat (byType β η) U k = conPart d β η τ ^ (2 * ℓ) ^ d := by
  classical
  have h3 : ∀ p, conFactor (squares (2 * ℓ) d).Sat (byType β η) U (.inl p) =
      if τ ≠ .confined then β else 1 := fun p ↦ if_congr (h1 p) rfl rfl
  have h4 : ∀ e, conFactor (squares (2 * ℓ) d).Sat (byType β η) U (.inr e) =
      if τ = .higgs then η else 1 := fun e ↦ if_congr (h2 e) rfl rfl
  rw [Fintype.prod_sum_type]
  simp only [h3, h4, prod_const, card_univ, card_links, card_squares]
  cases τ <;> simp [conPart, mul_pow, ← pow_mul, mul_comm]

omit [Fintype G] [DecidableEq G] in
/-- If all cubes are in the phase `τ` in all slabs, then its variables are constant, and the
constraints are always as in `τ`. -/
theorem phase_everywhere {τ : Phase} {g : Hist G d ℓ m r}
    (h : ∀ b : SpaceTime (Fin d) ℓ m, InPhase hd r τ (space b) (slab g (b none))) :
    (∀ u ∈ constantVars (2 * ℓ) d τ, ∀ t, g (u, t + 1) = g (u, t)) ∧
      ∀ t, (∀ p, (squares (2 * ℓ) d).Flat p (conf g t) ↔ τ ≠ .confined) ∧
        ∀ e, (squares (2 * ℓ) d).Aligned e (conf g t) ↔ τ = .higgs := by
  have key : ∀ (b : Fin d → ZMod (2 * ℓ)) n, InPhase hd r τ b (slab g n) := fun b n ↦
    h fun i ↦ match i with
      | none => n
      | some i => b i
  have hcast : ∀ (n : ZMod (2 * m)) (j : ℕ),
      slab g n j = conf g (slabStart m r n + (j : ℕ)) := fun _ _ ↦ rfl
  refine ⟨fun u hu t ↦ ?_, fun t ↦ ?_⟩ <;> obtain ⟨n, j, hj, rfl⟩ := exists_slab t
  · obtain ⟨b, hb⟩ : ∃ b, u ∈ fixedVars hd b τ := by
      cases τ with
      | order =>
        obtain ⟨e, -, rfl⟩ := mem_map.1 hu
        exact ⟨e.1, mem_filter.2 ⟨inl_mem_var.2 ⟨rfl, fun _ _ ↦ near_self _⟩, rfl⟩⟩
      | confined => exact absurd hu (notMem_empty u)
      | higgs =>
        rcases u with e | v
        exacts [⟨e.1, inl_mem_var.2 ⟨rfl, fun _ _ ↦ near_self _⟩⟩,
          ⟨v, inr_mem_var.2 fun _ ↦ near_self _⟩]
    have h1 := ((key b n).1 j (Nat.zero_le j) hj.le).1 _ hb
    have h2 := ((key b n).1 (j + 1) (Nat.zero_le _) hj).1 _ hb
    have h3 := h2.trans h1.symm
    simp only [slab, Nat.cast_add, Nat.cast_one] at h3
    rwa [← add_assoc] at h3
  · rw [← hcast]
    exact ⟨fun p ↦ flat_iff_phase (key p.1 n) ⟨rfl, rfl, fun _ _ _ ↦ near_self _⟩ hj.le,
      fun e ↦ aligned_iff_phase (key e.1 n) ⟨rfl, fun _ _ ↦ near_self _⟩ hj.le⟩

/-- The factor of the variables in a phase. -/
theorem prod_constantVars (q : ℝ) (τ : Phase) :
    conPart d β η τ ^ (2 * ℓ) ^ d * ((∏ u ∈ constantVars (2 * ℓ) d τ, (1 + byType x y u)) *
      ∏ u ∈ (constantVars (2 * ℓ) d τ)ᶜ, (1 + q * byType x y u)) =
        upperWeight d q x y β η τ ^ (2 * ℓ) ^ d := by
  have h1 : ((univ : Finset (Link (2 * ℓ) d)).map
      (Embedding.inl (β := Fin d → ZMod (2 * ℓ))))ᶜ = univ.map Embedding.inr := by
    ext u
    rcases u with e | v <;> simp
  cases τ with
  | order =>
    rw [constantVars, h1, prod_map, prod_map]
    simp only [byType, Embedding.inl_apply, Embedding.inr_apply, Sum.elim_inl, Sum.elim_inr,
      prod_const, card_univ, card_vertices, card_links, upperWeight]
    generalize (2 * ℓ) ^ d = N
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm d]
  | confined =>
    rw [constantVars, compl_empty, prod_empty, Fintype.prod_sum_type]
    simp only [byType, Sum.elim_inl, Sum.elim_inr, prod_const, card_univ, card_vertices, card_links,
      upperWeight]
    generalize (2 * ℓ) ^ d = N
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm d, one_mul]
  | higgs =>
    rw [constantVars, compl_univ, prod_empty, Fintype.prod_sum_type]
    simp only [byType, Sum.elim_inl, Sum.elim_inr, prod_const, card_univ, card_vertices, card_links,
      upperWeight]
    generalize (2 * ℓ) ^ d = N
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm d, mul_one]

theorem conPart_nonneg (hβ : 0 ≤ β) (hη : 0 ≤ η) (τ : Phase) : 0 ≤ conPart d β η τ := by
  cases τ <;> unfold conPart <;> positivity

open scoped Classical in
/-- The weight of the histories for which all cubes are in the phase `τ`. -/
theorem sum_phase_all_le (hd : 2 ≤ d) (τ : Phase) (hx : 0 ≤ x) (hy : 0 ≤ y) (hβ : 0 ≤ β)
    (hη : 0 ≤ η) :
    ∑ g : Hist G d ℓ m r, (if ∀ b : SpaceTime (Fin d) ℓ m,
      InPhase hd r τ (space b) (slab g (b none)) then histWeight x y β η g else 0) ≤
        (Fintype.card G : ℝ) ^ ((2 * ℓ) ^ d * d + (2 * ℓ) ^ d) *
          (upperWeight d (Fintype.card G) x y β η τ ^ (2 * ℓ) ^ d) ^ (2 * m * r) := by
  have h0 := sum_const_le (X := G) (m := m) (r := r) (flat := (squares (2 * ℓ) d).Sat)
    (x := byType x y) (γ := byType β η) (byType_nonneg hx hy) (byType_nonneg hβ hη)
    (constantVars (2 * ℓ) d τ) (w₀ := conPart d β η τ ^ (2 * ℓ) ^ d)
    (pow_nonneg (conPart_nonneg hβ hη τ) _)
    (Q := fun g ↦ ∀ b : SpaceTime (Fin d) ℓ m, InPhase hd r τ (space b) (slab g (b none)))
    fun g hg ↦ by
      obtain ⟨h1, h2⟩ := phase_everywhere hg
      exact ⟨h1, fun t ↦ (prod_con_phase (h2 t).1 (h2 t).2).le⟩
  refine (le_of_eq (sum_congr rfl fun g _ ↦ ?_)).trans (h0.trans (le_of_eq ?_))
  · split_ifs <;> rfl
  rw [prod_constantVars, Fintype.card_sum, card_vertices, card_links]

/-- **The weight of each phase is a lower bound** for the total weight. -/
theorem lower_le_sum (τ : Phase) (hx : 0 ≤ x) (hy : 0 ≤ y) (hβ : 1 ≤ β) (hη : 1 ≤ η) :
    (lowerWeight d (Fintype.card G) x y β η τ ^ (2 * ℓ) ^ d) ^ (2 * m * r) ≤
      ∑ g : Hist G d ℓ m r, histWeight x y β η g := by
  classical
  have hη0 := zero_le_one.trans hη
  have hβ0 := zero_le_one.trans hβ
  have hxt : ∀ u : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)), 0 ≤ byType x y u := byType_nonneg hx hy
  have hγt : ∀ k : Square (2 * ℓ) d ⊕ Link (2 * ℓ) d, 0 ≤ byType β η k := byType_nonneg hβ0 hη0
  have h1 : ((univ : Finset (Link (2 * ℓ) d)).map
      (Embedding.inl (β := Fin d → ZMod (2 * ℓ))))ᶜ = univ.map Embedding.inr := by
    ext u
    rcases u with e | v <;> simp
  have hf1 : ∀ U : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G, ∀ k,
      1 ≤ conFactor (squares (2 * ℓ) d).Sat (byType β η) U k := fun U k ↦ by
    unfold conFactor
    rcases k with p | e <;> simp only [byType, Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;>
      first | assumption | exact le_rfl
  rw [← kernelWeight_one]
  refine le_trans (le_of_eq ?_) (le_sum_weight hxt isLinkKernel_one.isStepKernel hγt
    (constantVars (2 * ℓ) d τ) (fun _ ↦ 1)
    (w₀ := conPart d β η τ ^ (2 * ℓ) ^ d) (pow_nonneg (conPart_nonneg hβ0 hη0 τ) _) fun U hU ↦ ?_)
  · congr 1
    cases τ with
    | order =>
      rw [constantVars, h1, prod_map]
      simp only [byType, Embedding.inr_apply, Sum.elim_inr, prod_const, card_univ, card_vertices,
        lowerWeight]
      rw [mul_pow]
    | confined =>
      rw [constantVars, compl_empty, Fintype.prod_sum_type]
      simp only [byType, Sum.elim_inl, Sum.elim_inr, prod_const, card_univ, card_vertices,
        card_links, lowerWeight]
      generalize (2 * ℓ) ^ d = N
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm d]
    | higgs =>
      rw [constantVars, compl_univ, prod_empty, mul_one]
      rfl
  · cases τ with
    | confined =>
      rw [conPart, one_pow]
      exact one_le_prod₀ fun k _ ↦ hf1 U k
    | order =>
      have h2 : ∀ p, conFactor (squares (2 * ℓ) d).Sat (byType β η) U (.inl p) = β := fun p ↦
        ite_eq_left (by
          have h3 : ∀ e, U (.inl e) = 1 := fun e ↦ hU _ (mem_map_of_mem _ (mem_univ e))
          simp only [Squares.Sat, Squares.flat_iff_mul, h3])
      rw [Fintype.prod_sum_type]
      simp only [h2, prod_const, card_univ, card_squares, conPart]
      rw [← pow_mul, mul_comm (Fintype.card (Plane d))]
      exact le_mul_of_one_le_right (by positivity) (one_le_prod₀ fun e _ ↦ hf1 U _)
    | higgs =>
      have h3 : ∀ u, U u = 1 := fun u ↦ hU u (mem_univ u)
      refine le_of_eq (prod_con_phase (fun p ↦ ?_) fun e ↦ ?_).symm
      · exact iff_of_true (by simp only [Squares.flat_iff_mul, h3]) (by simp)
      · exact iff_of_true (by simp only [Squares.aligned_iff_mul, h3, one_mul]) rfl

open scoped Classical in
/-- **Cubes in the phase `τ` are improbable**, if its weight is smaller than that of a phase
`τ'`. -/
theorem sum_phase_le (hd : 2 ≤ d) {τ τ' : Phase} (hx : 0 ≤ x) (hy : 0 ≤ y) (hβ : 1 ≤ β)
    (hη : 1 ≤ η) {v : ℝ} (hv : 0 ≤ v) (h : (Fintype.card G : ℝ) ^ (d + 1) *
      upperWeight d (Fintype.card G) x y β η τ ^ (2 * m * r) ≤
        v ^ (2 * m) * lowerWeight d (Fintype.card G) x y β η τ' ^ (2 * m * r))
    (S : Finset (SpaceTime (Fin d) ℓ m)) :
    ∑ g : Hist G d ℓ m r, (if ∀ b ∈ S, InPhase hd r τ (space b) (slab g (b none)) then
        histWeight x y β η g else 0) ≤
      (∑ g : Hist G d ℓ m r, histWeight x y β η g) * v ^ #S := by
  have hη0 := zero_le_one.trans hη
  have hβ0 := zero_le_one.trans hβ
  have hcard : Fintype.card (SpaceTime (Fin d) ℓ m) = (2 * ℓ) ^ d * (2 * m) := by
    have h2 := prod_spaceTime (I := Fin d) (ℓ := ℓ) (m := m) fun _ _ ↦ (2 : ℝ)
    simp only [prod_const, card_univ, ← pow_mul] at h2
    have h3 := Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h2 :
      2 ^ Fintype.card (SpaceTime (Fin d) ℓ m) = 2 ^ _)
    rw [h3, card_vertices, ZMod.card]
  have hup0 : 0 ≤ upperWeight d (Fintype.card G) x y β η τ := by
    have := conPart_nonneg (d := d) hβ0 hη0 τ
    cases τ <;> unfold upperWeight <;> positivity
  have hall : ∑ g : Hist G d ℓ m r, (if ∀ b : SpaceTime (Fin d) ℓ m,
      InPhase hd r τ (space b) (slab g (b none)) then histWeight x y β η g else 0) ≤
        (∑ g : Hist G d ℓ m r, histWeight x y β η g) *
          v ^ Fintype.card (SpaceTime (Fin d) ℓ m) := by
    have h1 := pow_le_pow_left₀ (by positivity) h ((2 * ℓ) ^ d)
    refine (sum_phase_all_le hd τ hx hy hβ0 hη0).trans ((le_of_eq_of_le ?_ h1).trans
      ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_right (lower_le_sum τ' hx hy hβ hη)
        (pow_nonneg hv _))))
    · ring
    · rw [hcard]
      ring
  have hB : ((phaseSystem G ℓ hd τ hx hy hβ0 hη0).geometry m).IsInvariant r
      fun b s ↦ InPhase hd r τ (space b) s := by
    have h1 := (phaseSystem G ℓ hd τ hx hy hβ0 hη0).isInvariant_bad (m := m) r
    have h2 := h1.comp₂ h1 fun p _ ↦ ¬ p
    have h3 : (fun (b : SpaceTime (Fin d) ℓ m) s ↦ InPhase (G := G) hd r τ (space b) s) =
        fun b s ↦ ¬ ReflectedCells.IsBad (squares (2 * ℓ) d).bd (squares (2 * ℓ) d).Sat
          (cubes (2 * ℓ) hd).var (cubes (2 * ℓ) hd).con (fun b O ↦ O = fixedVars hd b τ) r (space b)
            s := funext fun b ↦ funext fun s ↦ propext inPhase_iff
    rw [h3]
    exact h2
  exact (phaseSystem G ℓ hd τ hx hy hβ0 hη0).sum_property_le hB hv hall S

/-! ### Cubes that are off -/

/-- The classes of the cubes that are off: bad, or in one of the phases. -/
def InClass (hd : 2 ≤ d) (r : ℕ) (b : Fin d → ZMod (2 * ℓ))
    (s : ℕ → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G) : Option Phase → Prop
  | none => BadCube hd r b s
  | some τ => InPhase hd r τ b s

deriving instance DecidableEq, Fintype for Phase

omit [DecidableEq G] in
open scoped Classical in
/-- **Cubes that are in no allowed phase are improbable.** `H` are the estimates for the classes:
of bad cubes, `LGT.Hypercubic.sum_bad_le`, and of the phases that are not allowed,
`LGT.Hypercubic.sum_phase_le`. -/
theorem sum_off_le (hd : 2 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y) (hβ : 0 ≤ β) (hη : 0 ≤ η) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (H : ∀ c : Option Phase, (∀ τ, c = some τ → IsForbidden ok τ) →
      ∀ S : Finset (SpaceTime (Fin d) ℓ m),
        ∑ g : Hist G d ℓ m r, (if ∀ b ∈ S, InClass hd r (space b) (slab g (b none)) c then
            histWeight x y β η g else 0) ≤
          (∑ g : Hist G d ℓ m r, histWeight x y β η g) * (s ^ 4) ^ #S)
    (S : Finset (SpaceTime (Fin d) ℓ m)) :
    ∑ g : Hist G d ℓ m r, (if ∀ b ∈ S, IsOff ok hd r (space b) (slab g (b none)) then
        histWeight x y β η g else 0) ≤
      (∑ g : Hist G d ℓ m r, histWeight x y β η g) * (8 * s) ^ #S := by
  set Z := ∑ g : Hist G d ℓ m r, histWeight x y β η g with hZ
  have hw : ∀ g : Hist G d ℓ m r, 0 ≤ histWeight x y β η g :=
    weight_nonneg (fun u _ _ ↦ byType_nonneg hx hy u) (byType_nonneg hβ hη)
  have hZ0 : 0 ≤ Z := sum_nonneg fun g _ ↦ hw g
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [hZ]
  set C : Finset (Option Phase) := univ.filter fun c ↦ ∀ τ, c = some τ → IsForbidden ok τ with hC
  have hC4 : #C ≤ 4 := (card_le_univ _).trans (by decide)
  set F := S.powerset.filter fun A ↦ #S ≤ 4 * #A with hF
  let W : Option Phase → Finset (SpaceTime (Fin d) ℓ m) → Hist G d ℓ m r → ℝ := fun c A g ↦
    if ∀ b ∈ A, InClass hd r (space b) (slab g (b none)) c then histWeight x y β η g else 0
  have hW : ∀ c A g, 0 ≤ W c A g := fun c A g ↦ by
    simp only [W]
    split_ifs
    exacts [hw g, le_rfl]
  have h1 : ∀ g : Hist G d ℓ m r, (if ∀ b ∈ S, IsOff ok hd r (space b) (slab g (b none)) then
      histWeight x y β η g else 0) ≤ ∑ c ∈ C, ∑ A ∈ F, W c A g := fun g ↦ by
    split_ifs with h
    · -- the largest class
      have h2 : ∀ b ∈ S, ∃ c ∈ C, InClass hd r (space b) (slab g (b none)) c := fun b hb ↦ by
        rcases (h b hb).bad_or_forbidden with h3 | ⟨τ, h3, h4⟩
        · exact ⟨none, mem_filter.2 ⟨mem_univ _, by simp⟩, h3⟩
        · exact ⟨some τ, mem_filter.2 ⟨mem_univ _, fun τ' h5 ↦ Option.some_injective _ h5 ▸ h3⟩, h4⟩
      have h3 : #S ≤ ∑ c ∈ C, #(S.filter fun b ↦ InClass hd r (space b) (slab g (b none)) c) := by
        refine (card_le_card fun b hb ↦ ?_).trans card_biUnion_le
        obtain ⟨c, hc, h4⟩ := h2 b hb
        exact mem_biUnion.2 ⟨c, hc, mem_filter.2 ⟨hb, h4⟩⟩
      obtain ⟨c, hc, h4⟩ : ∃ c ∈ C,
          #S ≤ 4 * #(S.filter fun b ↦ InClass hd r (space b) (slab g (b none)) c) := by
        by_contra! h5
        have hne : C.Nonempty := by
          obtain ⟨b, hb⟩ := hS
          obtain ⟨c, hc, -⟩ := h2 b hb
          exact ⟨c, hc⟩
        have h6 := sum_lt_sum_of_nonempty hne h5
        rw [← mul_sum, sum_const, smul_eq_mul] at h6
        have h7 := Nat.mul_le_mul_right #S hC4
        omega
      refine le_trans (le_of_eq ?_) ((single_le_sum (fun A _ ↦ hW c A g) (mem_filter.2
        ⟨mem_powerset.2 (filter_subset _ S), h4⟩)).trans
          (single_le_sum (fun c _ ↦ sum_nonneg fun A _ ↦ hW c A g) hc))
      exact (ite_eq_left fun b hb ↦ (mem_filter.1 hb).2).symm
    · exact sum_nonneg fun c _ ↦ sum_nonneg fun A _ ↦ hW c A g
  have h2 : ∀ c ∈ C, ∀ A ∈ F, ∑ g, W c A g ≤ Z * s ^ #S := fun c hc A hA ↦ by
    refine (H c (mem_filter.1 hc).2 A).trans ?_
    rw [← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs0 hs1 (mem_filter.1 hA).2) hZ0
  have h3 : (#F : ℝ) ≤ 2 ^ #S := by
    have := (card_filter_le S.powerset fun A ↦ #S ≤ 4 * #A).trans_eq (card_powerset S)
    exact_mod_cast this
  have h4 : (4 : ℝ) ≤ 4 ^ #S := le_self_pow₀ (by norm_num) (card_pos.2 hS).ne'
  calc _ ≤ ∑ g, ∑ c ∈ C, ∑ A ∈ F, W c A g := sum_le_sum fun g _ ↦ h1 g
    _ = ∑ c ∈ C, ∑ A ∈ F, ∑ g, W c A g := by
        rw [sum_comm]
        exact sum_congr rfl fun c _ ↦ sum_comm
    _ ≤ ∑ _c ∈ C, ∑ _A ∈ F, Z * s ^ #S := sum_le_sum fun c hc ↦ sum_le_sum (h2 c hc)
    _ = #C * (#F * (Z * s ^ #S)) := by simp only [sum_const, nsmul_eq_mul]
    _ ≤ 4 * (2 ^ #S * (Z * s ^ #S)) := by
        have : (#C : ℝ) ≤ 4 := by exact_mod_cast hC4
        gcongr
    _ ≤ 4 ^ #S * (2 ^ #S * (Z * s ^ #S)) := by gcongr
    _ = _ := by
        rw [mul_pow, show (8 : ℝ) = 4 * 2 by norm_num, mul_pow]
        ring

end LGT.Hypercubic

end
