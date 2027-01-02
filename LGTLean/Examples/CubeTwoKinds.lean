/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CubePhases

/-!
# Topological order as an improbable phase, in every dimension

Closed histories of a gauge theory with matter on `(ℤ/2ℓ)^d`, in `2 m` slabs of `r` steps, as in
`LGTLean/Gauge/Lattices/HypercubicBadCubes.lean`. A cube is *off* in a slab
(`LGT.Hypercubic.IsOff`) if it is neither in the confined phase nor in the Higgs phase: it is bad,
or it is topologically ordered.

* `LGT.Hypercubic.sum_order_le`: **if the weight of a step is smaller for constant flat links than
  for free links, the histories for which all cubes of a set `S` are topologically ordered have at
  most the part `v ^ #S` of the total weight**, with a number of slabs independent of the torus.
* `LGT.Hypercubic.sum_off_le`: **then the cubes of `S` are all off at most with the part
  `(2 s) ^ #S`**, if `s ^ 2` bounds `v` and the cost of a bad cube.

*Proof.* If all cubes are topologically ordered in all slabs, then the links never change, all
plaquettes are flat and no link is aligned. There are `q` values of each link, and the vertices are
free. The chessboard estimate gives the first statement. For the second one a set of cubes that are
off is divided into the bad and the ordered ones, and the larger part is used.
-/

open Finset Function

noncomputable section

namespace LGT.Hypercubic

open ReflectedCells HistoryCells

variable {G : Type*} [Group G] {d ℓ m r : ℕ} [NeZero ℓ] [NeZero m] [NeZero r]

/-- **The cube is off** in a slab: neither confined nor in the Higgs phase. -/
def IsOff (hd : 2 ≤ d) (r : ℕ) (b : Fin d → ZMod (2 * ℓ))
    (s : ℕ → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G) : Prop :=
  ¬ InPhase hd r .confined b s ∧ ¬ InPhase hd r .higgs b s

omit [NeZero r] in
/-- Whether a cube is off depends on the configurations in the slab only. -/
theorem isOff_congr {hd : 2 ≤ d} {b : Fin d → ZMod (2 * ℓ)}
    {s s' : ℕ → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G} (h : ∀ j ≤ r, s j = s' j) :
    IsOff hd r b s ↔ IsOff hd r b s' := by
  have key : ∀ {s s' : ℕ → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G} (τ : Phase),
      (∀ j ≤ r, s j = s' j) → InPhase hd r τ b s → InPhase hd r τ b s' := fun τ h h1 ↦
    ⟨fun t h0 ht ↦ by rw [← h t ht, ← h 0 (Nat.zero_le r)]; exact h1.1 t h0 ht, by
      rw [← h r le_rfl, ← h 0 (Nat.zero_le r)]; exact h1.2⟩
  have h' : ∀ j ≤ r, s' j = s j := fun j hj ↦ (h j hj).symm
  exact and_congr (not_congr ⟨key _ h, key _ h'⟩) (not_congr ⟨key _ h, key _ h'⟩)

omit [NeZero r] in
theorem IsOff.bad_or_order {hd : 2 ≤ d} {b : Fin d → ZMod (2 * ℓ)}
    {s : ℕ → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G} (h : IsOff hd r b s) :
    BadCube hd r b s ∨ InPhase hd r .order b s := by
  by_contra! h1
  obtain ⟨τ, h2⟩ := exists_inPhase h1.1
  cases τ
  exacts [h1.2 h2, h.1 h2, h.2 h2]

/-- A cell is ordered if it is not bad for the one good kind of constant links. -/
theorem inPhase_order_iff {hd : 2 ≤ d} {b : Fin d → ZMod (2 * ℓ)}
    {s : ℕ → Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G} : InPhase hd r .order b s ↔
      ¬ ReflectedCells.IsBad (squares (2 * ℓ) d).bd (squares (2 * ℓ) d).Sat (cubes (2 * ℓ) hd).var
        (cubes (2 * ℓ) hd).con (fun b O ↦ O = fixedVars hd b .order) r b s := by
  unfold ReflectedCells.IsBad
  push Not
  exact ⟨fun h ↦ ⟨_, rfl, filter_subset _ _, h⟩, fun ⟨_, h1, _, h2⟩ ↦ by subst h1; exact h2⟩

variable [Fintype G] [DecidableEq G] {x y β η : ℝ}

variable (G ℓ) in
/-- The system with one good kind of cubes, that of constant links. -/
def orderSystem (hd : 2 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y) (hβ : 0 ≤ β) (hη : 0 ≤ η) :
    System (X := G) (Fin d) ℓ (squares (2 * ℓ) d).bd (squares (2 * ℓ) d).Sat
      (cubes (2 * ℓ) hd).var (cubes (2 * ℓ) hd).con (fun b O ↦ O = fixedVars hd b .order)
        (byType x y) (byType β η) :=
  let 𝒮 := system G ℓ hd hx hy hβ hη
  { 𝒮 with
    refl := fun i c ↦ { 𝒮.refl i c with
      kinds_image := fun b O hO ↦ by
        subst hO
        have h1 := (𝒮.refl i c).kinds_image b _ (.inr (.inl rfl))
        ext u
        have h2 : ∀ u, u ∈ (fixedVars hd b .order).image (𝒮.refl i c).move ↔
            u ∈ ((cubes (2 * ℓ) hd).var b).image (𝒮.refl i c).move ∧ u.isLeft = true := fun u ↦ by
          change u ∈ (fixedVars hd b .order).image (flipVar i c) ↔
            u ∈ ((cubes (2 * ℓ) hd).var b).image (flipVar i c) ∧ _
          rw [image_flipVar, image_flipVar, fixedVars, mem_filter]
          refine and_congr_right fun _ ↦ ?_
          rcases u with e | z <;> simp [flipVar]
        rw [h2]
        have h3 : ((cubes (2 * ℓ) hd).var b).image (𝒮.refl i c).move =
            (cubes (2 * ℓ) hd).var ((𝒮.refl i c).cell b) := image_var b
        rw [h3, fixedVars, mem_filter] }
    cell_eq := 𝒮.cell_eq
    plane := 𝒮.plane
    rate_move := 𝒮.rate_move
    weight_cons := 𝒮.weight_cons }

omit [Fintype G] [DecidableEq G] in
/-- The weight of the constraints in a configuration in which all plaquettes are flat and no link
is aligned. -/
theorem prod_con_order {U : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G}
    (h1 : ∀ p, (squares (2 * ℓ) d).Flat p U) (h2 : ∀ e, ¬ (squares (2 * ℓ) d).Aligned e U) :
    ∏ k, conFactor (squares (2 * ℓ) d).Sat (byType β η) U k =
      β ^ Fintype.card (Square (2 * ℓ) d) := by
  have h3 : ∀ p, conFactor (squares (2 * ℓ) d).Sat (byType β η) U (.inl p) = β := fun p ↦
    ite_eq_left (h1 p)
  have h4 : ∀ e, conFactor (squares (2 * ℓ) d).Sat (byType β η) U (.inr e) = 1 := fun e ↦
    ite_eq_right (h2 e)
  rw [Fintype.prod_sum_type]
  simp only [h3, h4, prod_const, card_univ, one_pow, mul_one]

omit [Fintype G] [DecidableEq G] in
/-- If all cubes are ordered in all slabs, then the links are constant, all plaquettes are flat and
no link is aligned. -/
theorem order_everywhere {hd : 2 ≤ d} {g : Hist G d ℓ m r}
    (h : ∀ b : SpaceTime (Fin d) ℓ m, InPhase hd r .order (space b) (slab g (b none))) :
    (∀ e t, g (.inl e, t + 1) = g (.inl e, t)) ∧
      ∀ t, (∀ p, (squares (2 * ℓ) d).Flat p (conf g t)) ∧
        ∀ e, ¬ (squares (2 * ℓ) d).Aligned e (conf g t) := by
  have key : ∀ (b : Fin d → ZMod (2 * ℓ)) n, InPhase hd r .order b (slab g n) := fun b n ↦
    h fun i ↦ match i with
      | none => n
      | some i => b i
  have hcast : ∀ (n : ZMod (2 * m)) (j : ℕ),
      slab g n j = conf g (slabStart m r n + (j : ℕ)) := fun _ _ ↦ rfl
  refine ⟨fun e t ↦ ?_, fun t ↦ ?_⟩ <;> obtain ⟨n, j, hj, rfl⟩ := exists_slab t
  · have he : (.inl e : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ))) ∈ fixedVars hd e.1 .order :=
      mem_filter.2 ⟨inl_mem_var.2 ⟨rfl, fun _ _ ↦ near_self _⟩, rfl⟩
    have h1 := ((key e.1 n).1 j (Nat.zero_le j) hj.le).1 _ he
    have h2 := ((key e.1 n).1 (j + 1) (Nat.zero_le _) hj).1 _ he
    have h3 := h2.trans h1.symm
    simp only [slab, Nat.cast_add, Nat.cast_one] at h3
    rwa [← add_assoc] at h3
  · rw [← hcast]
    exact ⟨fun p ↦ (flat_iff_phase (key p.1 n) ⟨rfl, rfl, fun _ _ _ ↦ near_self _⟩ hj.le).2
      (by simp), fun e he ↦ by
        simpa using (aligned_iff_phase (key e.1 n) ⟨rfl, fun _ _ ↦ near_self _⟩ hj.le).1 he⟩

open scoped Classical in
/-- The weight of the histories for which all cubes are ordered. -/
theorem sum_order_all_le (hd : 2 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y) (hβ : 0 ≤ β) (hη : 0 ≤ η) :
    ∑ g : Hist G d ℓ m r, (if ∀ b : SpaceTime (Fin d) ℓ m,
      InPhase hd r .order (space b) (slab g (b none)) then histWeight x y β η g else 0) ≤
        (Fintype.card G : ℝ) ^ ((2 * ℓ) ^ d * d + (2 * ℓ) ^ d) *
          (β ^ ((2 * ℓ) ^ d * Fintype.card (Plane d)) * ((1 + x) ^ ((2 * ℓ) ^ d * d) *
            (1 + Fintype.card G * y) ^ (2 * ℓ) ^ d)) ^ (2 * m * r) := by
  have hV : Fintype.card (Fin d → ZMod (2 * ℓ)) = (2 * ℓ) ^ d := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hE : Fintype.card (Link (2 * ℓ) d) = (2 * ℓ) ^ d * d := by
    rw [Fintype.card_prod, hV, Fintype.card_fin]
  have hP : Fintype.card (Square (2 * ℓ) d) = (2 * ℓ) ^ d * Fintype.card (Plane d) := by
    rw [Fintype.card_prod, hV]
  have h0 := sum_const_le (X := G) (m := m) (r := r) (flat := (squares (2 * ℓ) d).Sat)
    (x := byType x y) (γ := byType β η) (byType_nonneg hx hy) (byType_nonneg hβ hη)
    (univ.map Embedding.inl) (w₀ := β ^ Fintype.card (Square (2 * ℓ) d)) (by positivity)
    (Q := fun g ↦ ∀ b : SpaceTime (Fin d) ℓ m, InPhase hd r .order (space b) (slab g (b none)))
    fun g hg ↦ by
      obtain ⟨h1, h2⟩ := order_everywhere hg
      refine ⟨fun u hu t ↦ ?_, fun t ↦ (prod_con_order (h2 t).1 (h2 t).2).le⟩
      obtain ⟨e, -, rfl⟩ := mem_map.1 hu
      exact h1 e t
  refine (le_of_eq (sum_congr rfl fun g _ ↦ ?_)).trans (h0.trans (le_of_eq ?_))
  · split_ifs <;> rfl
  have h1 : ((univ : Finset (Link (2 * ℓ) d)).map
      (Embedding.inl (β := Fin d → ZMod (2 * ℓ))))ᶜ = univ.map Embedding.inr := by
    ext u
    rcases u with e | v <;> simp
  rw [h1, prod_map, prod_map, Fintype.card_sum, hV, hE, hP]
  simp only [byType, Embedding.inl_apply, Embedding.inr_apply, Sum.elim_inl, Sum.elim_inr,
    prod_const, card_univ, hV, hE]

open scoped Classical in
/-- **Topologically ordered cubes are improbable**, if the links have a larger weight when they are
free. -/
theorem sum_order_le (hd : 2 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y) (hβ : 1 ≤ β) (hη : 1 ≤ η) {v : ℝ}
    (hv : 0 ≤ v) (h : (Fintype.card G : ℝ) ^ (d + 1) *
      ((1 + x) ^ d * β ^ Fintype.card (Plane d)) ^ (2 * m * r) ≤
        v ^ (2 * m) * ((1 + Fintype.card G * x) ^ d) ^ (2 * m * r))
    (S : Finset (SpaceTime (Fin d) ℓ m)) :
    ∑ g : Hist G d ℓ m r, (if ∀ b ∈ S, InPhase hd r .order (space b) (slab g (b none)) then
        histWeight x y β η g else 0) ≤
      (∑ g : Hist G d ℓ m r, histWeight x y β η g) * v ^ #S := by
  set q : ℝ := (Fintype.card G : ℝ) with hq
  have hη0 := zero_le_one.trans hη
  have hβ0 := zero_le_one.trans hβ
  have hxt : ∀ u : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)), 0 ≤ byType x y u := byType_nonneg hx hy
  have hγt : ∀ k : Square (2 * ℓ) d ⊕ Link (2 * ℓ) d, 0 ≤ byType β η k := byType_nonneg hβ0 hη0
  set N := (2 * ℓ) ^ d with hN
  have hV : Fintype.card (Fin d → ZMod (2 * ℓ)) = N := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hE : Fintype.card (Link (2 * ℓ) d) = N * d := by
    rw [Fintype.card_prod, hV, Fintype.card_fin]
  have hcard : Fintype.card (SpaceTime (Fin d) ℓ m) = N * (2 * m) := by
    have h2 := prod_spaceTime (I := Fin d) (ℓ := ℓ) (m := m) fun _ _ ↦ (2 : ℝ)
    simp only [prod_const, card_univ, ← pow_mul] at h2
    have h3 := Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h2 :
      2 ^ Fintype.card (SpaceTime (Fin d) ℓ m) = 2 ^ _)
    rw [h3, hV, ZMod.card]
  -- the total weight from below
  have hlow : ((1 + q * x) ^ (N * d) * (1 + q * y) ^ N) ^ (2 * m * r) ≤
      ∑ g : Hist G d ℓ m r, histWeight x y β η g := by
    refine le_trans (le_of_eq ?_) (le_sum_weight hxt hγt ∅ (fun _ ↦ 1) (w₀ := 1) zero_le_one
      fun U _ ↦ one_le_prod₀ fun k _ ↦ ?_)
    · rw [compl_empty, Fintype.prod_sum_type]
      simp only [byType, Sum.elim_inl, Sum.elim_inr, prod_const, card_univ, hV, hE, one_mul]
      rfl
    · unfold conFactor
      rcases k with p | e <;> simp only [byType, Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;>
        first | assumption | exact le_rfl
  have hup := sum_order_all_le (G := G) (ℓ := ℓ) (m := m) (r := r) hd hx hy hβ0 hη0
  have hall : ∑ g : Hist G d ℓ m r, (if ∀ b : SpaceTime (Fin d) ℓ m,
      InPhase hd r .order (space b) (slab g (b none)) then histWeight x y β η g else 0) ≤
        (∑ g : Hist G d ℓ m r, histWeight x y β η g) *
          v ^ Fintype.card (SpaceTime (Fin d) ℓ m) := by
    have h1 := pow_le_pow_left₀ (by positivity) h N
    refine hup.trans ((le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right h1
      (by positivity : 0 ≤ ((1 + q * y) ^ N) ^ (2 * m * r)))).trans ((le_of_eq ?_).trans
        (mul_le_mul_of_nonneg_right hlow (pow_nonneg hv _))))
    · ring
    · rw [hcard]
      ring
  have hB : ((orderSystem G ℓ hd hx hy hβ0 hη0).geometry m).IsInvariant r
      fun b s ↦ InPhase hd r .order (space b) s := by
    have h1 := (orderSystem G ℓ hd hx hy hβ0 hη0).isInvariant_bad (m := m) r
    have h2 := h1.comp₂ h1 fun p _ ↦ ¬ p
    have h3 : (fun (b : SpaceTime (Fin d) ℓ m) s ↦ InPhase (G := G) hd r .order (space b) s) =
        fun b s ↦ ¬ ReflectedCells.IsBad (squares (2 * ℓ) d).bd (squares (2 * ℓ) d).Sat
          (cubes (2 * ℓ) hd).var (cubes (2 * ℓ) hd).con (fun b O ↦ O = fixedVars hd b .order) r (space b) s :=
      funext fun b ↦ funext fun s ↦ propext inPhase_order_iff
    rw [h3]
    exact h2
  exact (orderSystem G ℓ hd hx hy hβ0 hη0).sum_property_le hB hv hall S

omit [DecidableEq G] in
open scoped Classical in
/-- **Cubes that are neither confined nor in the Higgs phase are improbable.** `hbad` is the
estimate of bad cubes, `LGT.Hypercubic.sum_bad_le`, and `horder` is
`LGT.Hypercubic.sum_order_le`. -/
theorem sum_off_le (hd : 2 ≤ d) (hx : 0 ≤ x) (hy : 0 ≤ y) (hβ : 0 ≤ β) (hη : 0 ≤ η) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hbad : ∀ S : Finset (SpaceTime (Fin d) ℓ m),
      ∑ g : Hist G d ℓ m r, (if ∀ b ∈ S, BadCube hd r (space b) (slab g (b none)) then
          histWeight x y β η g else 0) ≤
        (∑ g : Hist G d ℓ m r, histWeight x y β η g) * (s ^ 2) ^ #S)
    (horder : ∀ S : Finset (SpaceTime (Fin d) ℓ m),
      ∑ g : Hist G d ℓ m r, (if ∀ b ∈ S, InPhase hd r .order (space b) (slab g (b none)) then
          histWeight x y β η g else 0) ≤
        (∑ g : Hist G d ℓ m r, histWeight x y β η g) * (s ^ 2) ^ #S)
    (S : Finset (SpaceTime (Fin d) ℓ m)) :
    ∑ g : Hist G d ℓ m r, (if ∀ b ∈ S, IsOff hd r (space b) (slab g (b none)) then
        histWeight x y β η g else 0) ≤
      (∑ g : Hist G d ℓ m r, histWeight x y β η g) * (2 * s) ^ #S := by
  set Z := ∑ g : Hist G d ℓ m r, histWeight x y β η g with hZ
  have hw : ∀ g : Hist G d ℓ m r, 0 ≤ histWeight x y β η g :=
    weight_nonneg (byType_nonneg hx hy) (byType_nonneg hβ hη)
  have hZ0 : 0 ≤ Z := sum_nonneg fun g _ ↦ hw g
  let W : Finset (SpaceTime (Fin d) ℓ m) → Hist G d ℓ m r → ℝ := fun A g ↦
    if (∀ b ∈ A, BadCube hd r (space b) (slab g (b none))) ∧
      ∀ b ∈ S \ A, InPhase hd r .order (space b) (slab g (b none)) then histWeight x y β η g else 0
  have h1 : ∀ g : Hist G d ℓ m r, (if ∀ b ∈ S, IsOff hd r (space b) (slab g (b none)) then
      histWeight x y β η g else 0) ≤ ∑ A ∈ S.powerset, W A g := fun g ↦ by
    have h2 : ∀ A ∈ S.powerset, 0 ≤ W A g := fun A _ ↦ by
      simp only [W]
      split_ifs
      exacts [hw g, le_rfl]
    split_ifs with h
    · refine le_trans (le_of_eq ?_) (single_le_sum h2 (mem_powerset.2 (filter_subset
        (fun b ↦ BadCube hd r (space b) (slab g (b none))) S)))
      simp only [W]
      refine (ite_eq_left ⟨fun b hb ↦ (mem_filter.1 hb).2, fun b hb ↦ ?_⟩).symm
      obtain ⟨hb1, hb2⟩ := mem_sdiff.1 hb
      exact (h b hb1).bad_or_order.resolve_left fun h3 ↦ hb2 (mem_filter.2 ⟨hb1, h3⟩)
    · exact sum_nonneg h2
  have h2 : ∀ A ∈ S.powerset, ∑ g, W A g ≤ Z * s ^ #S := fun A hA ↦ by
    have hA := mem_powerset.1 hA
    have h3 := card_sdiff_add_card_eq_card hA
    have h4 : ∀ n, #S ≤ 2 * n → Z * (s ^ 2) ^ n ≤ Z * s ^ #S := fun n hn ↦ by
      rw [← pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs0 hs1 hn) hZ0
    rcases le_total #(S \ A) #A with h5 | h5
    · refine (sum_le_sum fun g _ ↦ ?_).trans ((hbad A).trans (h4 _ (by omega)))
      simp only [W]
      split_ifs with h6 h7 h7
      exacts [le_rfl, (h7 h6.1).elim, hw g, le_rfl]
    · refine (sum_le_sum fun g _ ↦ ?_).trans ((horder (S \ A)).trans (h4 _ (by omega)))
      simp only [W]
      split_ifs with h6 h7 h7
      exacts [le_rfl, (h7 h6.2).elim, hw g, le_rfl]
  calc _ ≤ ∑ g, ∑ A ∈ S.powerset, W A g := sum_le_sum fun g _ ↦ h1 g
    _ = ∑ A ∈ S.powerset, ∑ g, W A g := sum_comm
    _ ≤ ∑ _A ∈ S.powerset, Z * s ^ #S := sum_le_sum h2
    _ = _ := by
        rw [sum_const, card_powerset, nsmul_eq_mul, mul_pow]
        push_cast
        ring

end LGT.Hypercubic

end
