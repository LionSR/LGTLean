/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicReflections
import LGTLean.Net.ClosedHistories

/-!
# Bad cubes in the histories of a gauge theory with matter in every dimension

On `(ℤ/2ℓ)^d`, `d ≥ 2`, take the closed histories of the links and of matter variables on the
vertices, with values in a finite group `G` with `q` elements, in `2 m` slabs of `r` steps. In each
step a link is renewed at the rate `x` and a vertex at the rate `y`; a flat plaquette has the weight
`β` and an aligned link `η ^ k`, `k = 2 (d - 1)`. Put `A ^ k = 1 + q x` and `B ^ n = 1 + q y`,
`n = 2 d (d - 1)`. In one step the three phases have for each plaquette the weights

* `β B⁴`: all links constant and flat, the vertices free;
* `A⁴ B⁴`: everything free;
* `β η⁴`: all links and vertices constant and aligned.

`LGT.Hypercubic.Costs` are the parameters of the estimate: the costs `ε` of a cube next to an end of
a run that is bound by a constraint, `w ^ r` of a cube with wrong types, `θ` of a variable without
an update, and the factors `ξ_l`, `ξ_v` by which a constraint pays for the ends of runs of its links
and vertices.

The new value of a link may have a kernel `K`, a matrix with rows of mean one. What the estimate
needs of it is `LGT.Hypercubic.CubePays`: a family of satisfied conditions pays the factors `ξ_l`,
`ξ_v` for its runs. This holds for `K = 1` (`LGT.Hypercubic.cubePays_one`) and for a kernel with
entries at most `n`, if `n κ / q` is small for the number `κ` of the values that a condition allows
(`LGT.Hypercubic.cubePays_kernel`).

`LGT.Hypercubic.sum_bad_le`: **if the largest of the three weights is a lower bound for the whole
sum, then the histories for which all cubes of a set `S` of cubes in the slabs are bad have at most
the part `u ^ #S` of the total weight**, with an explicit `u`.
-/

open Finset Function

noncomputable section

namespace LGT.Hypercubic

open ReflectedCells

variable {G : Type*} [SquareValues G] [Fintype G] [DecidableEq G] {κ d ℓ m r : ℕ} [NeZero ℓ]
  [NeZero m] [NeZero r]

/-- The number of the plaquettes at a link. -/
def linkDegree (d : ℕ) : ℕ := 2 * (d - 1)

/-- The number of the plaquettes at a vertex. -/
def vertexDegree (d : ℕ) : ℕ := 2 * (d * (d - 1))

/-- **The parameters of the estimate of bad cubes**, for values of which each constraint allows at
most `κ`. -/
structure CostsFor (κ : ℕ) (q : ℝ) (d r : ℕ) (x y β η A B Λ w ε z θ ξl ξv : ℝ) : Prop where
  x_nonneg : 0 ≤ x
  y_nonneg : 0 ≤ y
  one_le_β : 1 ≤ β
  one_le_η : 1 ≤ η
  one_le_A : 1 ≤ A
  one_le_B : 1 ≤ B
  A_pow : A ^ linkDegree d = 1 + x * q
  B_pow : B ^ vertexDegree d = 1 + y * q
  order : β * B ^ 4 ≤ Λ
  confined : A ^ 4 * B ^ 4 ≤ Λ
  higgs : β * η ^ 4 ≤ Λ
  one_le_w : 1 ≤ w
  w_le_β : (w ^ 2 ^ (d - 2)) ^ 4 ≤ β
  w_le_B : w ^ 2 ^ (d - 2) ≤ B
  ε_nonneg : 0 ≤ ε
  ε_le : ε ≤ 1
  z_nonneg : 0 ≤ z
  z_le : z ≤ 1
  ξl_nonneg : 0 ≤ ξl
  ξl_le : ξl ≤ 1
  ξv_nonneg : 0 ≤ ξv
  ξv_le : ξv ≤ 1
  /-- A flat plaquette pays for its four links. -/
  flat_pays : κ / q ≤ ξl ^ 4
  /-- An aligned link pays for the link and its two ends. -/
  aligned_pays : κ / q ≤ ξl * ξv ^ 2
  return_pays : κ / q ≤ ξv ^ 2
  cost_link : 2 ^ (2 * d + 1) * ξl ≤ (z * ε ^ 2 ^ (d - 1)) ^ 2
  cost_vertex : 2 ^ (2 * d + 1) * ξv ≤ (z * ε ^ 2 ^ d) ^ 2
  θ_nonneg : 0 ≤ θ
  θ_le : θ ≤ 1
  θ_link : ((1 + x * q) ^ r)⁻¹ ≤ θ ^ 2 ^ (d - 1)
  θ_vertex : ((1 + y * q) ^ r)⁻¹ ≤ θ ^ 2 ^ d

/-- The parameters for the values in a group, where a constraint determines each of its
variables. -/
abbrev Costs (q : ℝ) (d r : ℕ) (x y β η A B Λ w ε z θ ξl ξv : ℝ) : Prop :=
  CostsFor 1 q d r x y β η A B Λ w ε z θ ξl ξv

open scoped Classical in
/-- The number of the constraints at a variable. -/
theorem card_constraints_le (hd : 2 ≤ d) (u : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ))) :
    #(univ.filter fun k ↦ u ∈ (squares (2 * ℓ) d).bd k) ≤ 2 * d := by
  rcases u with e | v
  · have h1 : (univ.filter fun k ↦ (.inl e : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ))) ∈
        (squares (2 * ℓ) d).bd k) ⊆
          ((univ.filter fun p ↦ ∃ i, (squares (2 * ℓ) d).link p i = e).map Embedding.inl) ∪
            {.inr e} := fun k hk ↦ by
      have hk := (mem_filter.1 hk).2
      rcases k with p | e'
      · refine mem_union_left _ (mem_map.2 ⟨p, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩)
        simpa [Squares.bd] using hk
      · have : e = e' := by simpa [Squares.bd] using hk
        rw [this]
        exact mem_union_right _ (mem_singleton_self _)
    have h2 : #(univ.filter fun p ↦ ∃ i, (squares (2 * ℓ) d).link p i = e) ≤ 2 * (d - 1) := by
      rw [← (isUniform (2 * ℓ) d).link e]
      refine card_le_card_of_surjOn (fun x ↦ x.1) fun p hp ↦ ?_
      obtain ⟨i, hi⟩ := (mem_filter.1 hp).2
      exact ⟨(p, i), mem_filter.2 ⟨mem_univ _, hi⟩, rfl⟩
    have h3 := (card_le_card h1).trans (card_union_le _ _)
    rw [card_map, card_singleton] at h3
    omega
  · have h1 : (univ.filter fun k ↦ (.inr v : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ))) ∈
        (squares (2 * ℓ) d).bd k) ⊆ (univ : Finset (Fin d × Bool)).image fun x ↦
          .inr (if x.2 then v else v - unit (2 * ℓ) x.1, x.1) := fun k hk ↦ by
      have hk := (mem_filter.1 hk).2
      rcases k with p | e
      · simp [Squares.bd] at hk
      · have hk : v = e.1 ∨ v = e.1 + unit (2 * ℓ) e.2 := by
          simpa [Squares.bd, squares, unit] using hk
        rcases hk with rfl | rfl
        · exact mem_image.2 ⟨(e.2, true), mem_univ _, rfl⟩
        · exact mem_image.2 ⟨(e.2, false), mem_univ _, by simp⟩
    refine (card_le_card h1).trans (card_image_le.trans_eq ?_)
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

omit [Fintype G] [DecidableEq G] in
open scoped Classical in
theorem prod_conFactor (β η : ℝ) (U : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G) :
    ∏ k, conFactor (squares (2 * ℓ) d).Sat (byType β η) U k =
      (squares (2 * ℓ) d).weight β η U := by
  rw [Fintype.prod_sum_type]
  rfl

variable {x y β η A B Λ w ε z θ ξl ξv : ℝ}

/-- **A kernel for the new values of a link**: it is symmetric, does not change if both links are
reversed, every row has the mean one, and the entries are at most `k`. -/
structure IsLinkKernel (K : G → G → ℝ) (k : ℝ) : Prop where
  one_le : 1 ≤ k
  nonneg : ∀ a b, 0 ≤ K a b
  symm : ∀ a b, K a b = K b a
  rev : ∀ a b, K (SquareValues.rev a) (SquareValues.rev b) = K a b
  le : ∀ a b, K a b ≤ k
  sum_eq : ∀ a, ∑ b, K a b = Fintype.card G

omit [DecidableEq G] in
/-- The uniform choice of the new values. -/
theorem isLinkKernel_one : IsLinkKernel (fun _ _ : G ↦ 1) 1 :=
  ⟨le_rfl, fun _ _ ↦ zero_le_one, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ le_rfl, fun _ ↦ by simp⟩

omit [DecidableEq G] in
theorem IsLinkKernel.isStepKernel {K : G → G → ℝ} {k : ℝ} (hK : IsLinkKernel K k) {α γ : Type*} :
    RunConstraints.IsStepKernel (linkKernel K : α ⊕ γ → G → G → ℝ) k where
  one_le := hK.one_le
  nonneg u a b := by rcases u with e | v; exacts [hK.nonneg a b, zero_le_one]
  symm u a b := by rcases u with e | v; exacts [hK.symm a b, rfl]
  le u a b := by rcases u with e | v; exacts [hK.le a b, hK.one_le]
  sum_eq u a := by rcases u with e | v; exacts [hK.sum_eq a, by simp [linkKernel]]

open scoped Classical in
/-- **The plaquettes and links pay for the runs** of a history of the torus `(ℤ/2ℓ)^d` with the
costs `ξl` of a link and `ξv` of a vertex, if the new values of the links have the kernel `K`. -/
def CubePays (d ℓ r : ℕ) [NeZero ℓ] (K : G → G → ℝ) (ξl ξv : ℝ) : Prop :=
  RunConstraints.Pays (squares (2 * ℓ) d).bd (squares (2 * ℓ) d).Sat r (linkKernel K)
    (byType ξl ξv)

open scoped Classical in
theorem card_bd_le (k : Square (2 * ℓ) d ⊕ Link (2 * ℓ) d) : #((squares (2 * ℓ) d).bd k) ≤ 4 := by
  rcases k with p | e
  · exact card_image_le.trans_eq (by simp)
  · refine (card_insert_le _ _).trans ?_
    have := card_le_two (a := (.inr ((squares (2 * ℓ) d).src e) :
      Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)))) (b := .inr ((squares (2 * ℓ) d).dst e))
    omega

omit [NeZero r] in
open scoped Classical in
/-- The payment for a uniform choice of the new values. -/
theorem cubePays_one (hG : SquareValues.IsBounded G κ)
    (H : CostsFor κ (Fintype.card G) d r x y β η A B Λ w ε z θ ξl ξv) :
    CubePays (G := G) d ℓ r (fun _ _ ↦ 1) ξl ξv := by
  have h1 := RunConstraints.pays_of_count (r := r) (bd := (squares (2 * ℓ) d).bd)
    (flat := (squares (2 * ℓ) d).Sat (G := G)) (ξ := byType ξl ξv)
    (isLinkKernel_one (G := G)).isStepKernel (squares (2 * ℓ) d).sat_congr hG.one_le
    (fun k u hu U ↦ by convert (squares (2 * ℓ) d).card_sat_le hG k u hu U)
    (fun u ↦ by rcases u with e | v; exacts [H.ξl_nonneg, H.ξv_nonneg])
    (fun u ↦ by rcases u with e | v; exacts [H.ξl_le, H.ξv_le]) (fun k ↦ by
      rcases k with p | e
      · refine H.flat_pays.trans_eq ?_
        rw [Squares.bd, prod_image fun i _ j _ h ↦
          (squares (2 * ℓ) d).link_injective p (Sum.inl_injective h)]
        simp [byType]
      · refine H.aligned_pays.trans_eq ?_
        have h1 := (squares (2 * ℓ) d).src_ne_dst e
        rw [Squares.bd, prod_insert (by simp), prod_pair (by simpa using h1), sq]
        rfl) fun u ↦ by
      rcases u with e | v
      · refine H.flat_pays.trans ?_
        exact pow_le_pow_of_le_one H.ξl_nonneg H.ξl_le (by norm_num)
      · exact H.return_pays
  simp only [one_mul] at h1
  exact h1

omit [NeZero r] in
open scoped Classical in
/-- **The payment for a kernel** with the bound `n`, if a condition allows at most `κ₀` values: the
costs for `κ` values suffice if `n κ₀ / q ≤ (κ / q) ^ (8 d + 2)`. So only the product `n κ₀ / q`
enters. -/
theorem cubePays_kernel (hd : 2 ≤ d) {K : G → G → ℝ} {n : ℝ} (hK : IsLinkKernel K n) {κ₀ : ℕ}
    (hG : SquareValues.IsBounded G κ₀)
    (H : CostsFor κ (Fintype.card G) d r x y β η A B Λ w ε z θ ξl ξv)
    (hκ : n * κ₀ / Fintype.card G ≤ ((κ : ℝ) / Fintype.card G) ^ (8 * d + 2)) :
    CubePays d ℓ r K ξl ξv := by
  have h1 : (κ : ℝ) / Fintype.card G ≤ ξl := H.flat_pays.trans
    (pow_le_of_le_one H.ξl_nonneg H.ξl_le (by norm_num))
  have h2 : (κ : ℝ) / Fintype.card G ≤ ξv := H.return_pays.trans
    (pow_le_of_le_one H.ξv_nonneg H.ξv_le (by norm_num))
  refine RunConstraints.pays_of_time hK.isStepKernel (squares (2 * ℓ) d).sat_congr hG.one_le
    (fun k u hu U ↦ by convert (squares (2 * ℓ) d).card_sat_le hG k u hu U) (m := 2 * d) (v := 4)
    (fun u ↦ by convert card_constraints_le hd u) card_bd_le
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun u ↦ by rcases u with e | v; exacts [h1, h2])
    (fun u ↦ by rcases u with e | v; exacts [H.ξl_le, H.ξv_le]) ?_
  rwa [show 2 * d * 4 + 2 = 8 * d + 2 by ring]

theorem isControlled {K : G → G → ℝ} (hpay : CubePays d ℓ r K ξl ξv) (hd : 2 ≤ d)
    (H : CostsFor κ (Fintype.card G) d r x y β η A B Λ w ε z θ ξl ξv) :
    RunConstraints.IsControlled (squares (2 * ℓ) d).bd (squares (2 * ℓ) d).Sat
      (cubes (2 * ℓ) hd).var (cubes (2 * ℓ) hd).con (cubes (2 * ℓ) hd).kinds
      (fun U : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → G ↦
        ∏ k, conFactor (squares (2 * ℓ) d).Sat (byType β (η ^ linkDegree d)) U k)
      (linkKernel K) (byType (1 + x * Fintype.card G) (1 + y * Fintype.card G)) (byType ξl ξv)
      (multiplicity (2 * ℓ) d) (2 * d) r (Λ ^ Fintype.card (Square (2 * ℓ) d)) w ε z where
  steps_pos := NeZero.pos r
  one_le_D u := by
    have hx := H.x_nonneg
    have hy := H.y_nonneg
    rcases u with e | v
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_right (by positivity)
  Λ_nonneg := by
    have := H.one_le_β
    have := H.one_le_B
    exact pow_nonneg (le_trans (by positivity) H.order) _
  one_le_w := H.one_le_w
  η_nonneg := H.ε_nonneg
  η_le := H.ε_le
  z_nonneg := H.z_nonneg
  z_le := H.z_le
  card_cells u := by convert card_cubes_le hd u
  card_constraints u := by convert card_constraints_le hd u
  ξ_nonneg u := by rcases u with e | v; exacts [H.ξl_nonneg, H.ξv_nonneg]
  pays := hpay
  cost u := by rcases u with e | v; exacts [H.cost_link, H.cost_vertex]
  congr := (squares (2 * ℓ) d).sat_congr
  con_subset := (cubes (2 * ℓ) hd).bd_subset
  weight_nonneg U := by
    have h1 := H.one_le_β
    have h2 := H.one_le_η
    exact prod_nonneg fun k _ ↦ conFactor_nonneg (fun k ↦ by
      rcases k with p | e <;> simp only [byType, Sum.elim_inl, Sum.elim_inr] <;> positivity) _ k
  energy S U hS := by
    have h1 := Squares.weight_mul_le (G := G) (cubes (2 * ℓ) hd) (isUniform (2 * ℓ) d)
      (card_cubes_square_le hd) H.one_le_β H.one_le_η H.one_le_A H.one_le_B H.order H.confined
      H.higgs H.one_le_w H.w_le_β H.w_le_B S U hS
    rw [prod_conFactor]
    refine le_trans (le_of_eq ?_) h1
    congr 1
    refine prod_congr rfl fun u _ ↦ ?_
    rcases u with e | v
    · simp only [byType, Squares.rate, Sum.elim_inl, ← H.A_pow]
      rfl
    · simp only [byType, Squares.rate, Sum.elim_inr, ← H.B_pow]
      rfl

/-! ### The total weight -/

/-- The histories of the links and matter variables. -/
abbrev Hist (G : Type*) (d ℓ m r : ℕ) : Type _ :=
  History (Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ))) G m r

/-- **The weight of a history.** -/
def histWeight (x y β η : ℝ) (g : Hist G d ℓ m r) : ℝ :=
  weight (squares (2 * ℓ) d).Sat (fun u _ _ ↦ byType x y u) (byType β η) g

/-- **The weight of a history with a kernel** for the new values of the links. -/
def kernelWeight (K : G → G → ℝ) (x y β η : ℝ) (g : Hist G d ℓ m r) : ℝ :=
  weight (squares (2 * ℓ) d).Sat (fun u a b ↦ byType x y u * linkKernel K u a b) (byType β η) g

omit [Fintype G] [DecidableEq G] in
theorem kernelWeight_one : kernelWeight (G := G) (d := d) (ℓ := ℓ) (m := m) (r := r)
    (fun _ _ ↦ 1) = histWeight := by
  funext x y β η g
  rw [kernelWeight, histWeight]
  congr 1
  funext u a b
  rcases u with e | v <;> exact mul_one _

omit [Fintype G] [DecidableEq G] in
theorem kernelWeight_nonneg {K : G → G → ℝ} (hK : ∀ a b, 0 ≤ K a b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hβ : 0 ≤ β) (hη : 0 ≤ η) (g : Hist G d ℓ m r) : 0 ≤ kernelWeight K x y β η g :=
  weight_nonneg (fun u a b ↦ by
    rcases u with e | v
    exacts [mul_nonneg hx (hK a b), mul_nonneg hy zero_le_one])
    (fun k ↦ by rcases k with p | e; exacts [hβ, hη]) g

open scoped Classical in
/-- **The best of the three phases is a lower bound** for the total weight. -/
theorem le_sum_kernelWeight {K : G → G → ℝ} {k : ℝ} (hK : IsLinkKernel K k)
    (H : CostsFor κ (Fintype.card G) d r x y β η A B Λ w ε z θ ξl ξv)
    (hΛ : Λ = β * B ^ 4 ∨ Λ = A ^ 4 * B ^ 4 ∨ Λ = β * η ^ 4) :
    (Λ ^ Fintype.card (Square (2 * ℓ) d)) ^ (2 * m * r) ≤
      ∑ g : Hist G d ℓ m r, kernelWeight K x y β (η ^ linkDegree d) g := by
  have hβ := H.one_le_β
  have hη := H.one_le_η
  have hx : ∀ u : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)), 0 ≤ byType x y u := fun u ↦ by
    rcases u with e | v; exacts [H.x_nonneg, H.y_nonneg]
  have hγ : ∀ k : Square (2 * ℓ) d ⊕ Link (2 * ℓ) d, 0 ≤ byType β (η ^ linkDegree d) k := fun k ↦ by
    rcases k with p | e <;> simp only [byType, Sum.elim_inl, Sum.elim_inr] <;> positivity
  have hQ := isUniform (2 * ℓ) d
  have hone : ∀ {P : Prop} {a : ℝ}, 1 ≤ a → 1 ≤ if P then a else 1 := fun h ↦ by
    split_ifs; exacts [h, le_rfl]
  have hv : ∏ v : Fin d → ZMod (2 * ℓ), (1 + (Fintype.card G : ℝ) * y) =
      (B ^ 4) ^ Fintype.card (Square (2 * ℓ) d) := by
    rw [prod_const, card_univ, mul_comm _ y, ← H.B_pow, ← pow_mul, ← pow_mul, hQ.card_vert]
    rfl
  have hl : ∏ e : Link (2 * ℓ) d, (1 + (Fintype.card G : ℝ) * x) =
      (A ^ 4) ^ Fintype.card (Square (2 * ℓ) d) := by
    rw [prod_const, card_univ, mul_comm _ x, ← H.A_pow, ← pow_mul, ← pow_mul, hQ.card_link]
    rfl
  rcases hΛ with rfl | rfl | rfl
  · -- the links are constant
    refine le_trans (le_of_eq ?_) (le_sum_weight hx hK.isStepKernel hγ (univ.map Embedding.inl)
      (fun _ ↦ SquareValues.one)
      (w₀ := β ^ Fintype.card (Square (2 * ℓ) d)) (by positivity) fun U hU ↦ ?_)
    · have h1 : ((univ : Finset (Link (2 * ℓ) d)).map
          (Embedding.inl (β := Fin d → ZMod (2 * ℓ))))ᶜ = univ.map Embedding.inr := by
        ext u
        rcases u with e | v <;> simp
      rw [h1, prod_map]
      simp only [byType, Embedding.inr_apply, Sum.elim_inr]
      rw [hv, mul_pow]
    · rw [prod_conFactor, Squares.weight]
      have h1 : ∀ p, (squares (2 * ℓ) d).Flat p U := fun p ↦ by
        have h2 : ∀ e, U (.inl e) = SquareValues.one := fun e ↦ hU _ (mem_map_of_mem _ (mem_univ e))
        simp only [Squares.Flat, h2]
        exact SquareValues.flat_one
      refine le_trans (le_of_eq ?_) (le_mul_of_one_le_right (prod_nonneg fun p _ ↦ ?_)
        (one_le_prod₀ fun e _ ↦ hone (one_le_pow₀ hη)))
      · rw [prod_congr rfl fun p _ ↦ if_pos (h1 p), prod_const, card_univ]
      · exact zero_le_one.trans (hone hβ)
  · -- all variables are free
    refine le_trans (le_of_eq ?_) (le_sum_weight hx hK.isStepKernel hγ ∅
      (fun _ ↦ SquareValues.one) (w₀ := 1) zero_le_one
      fun U _ ↦ ?_)
    · rw [compl_empty, Fintype.prod_sum_type]
      simp only [byType, Sum.elim_inl, Sum.elim_inr]
      rw [hv, hl, one_mul, mul_pow]
    · rw [prod_conFactor, Squares.weight]
      exact one_le_mul_of_one_le_of_one_le (one_le_prod₀ fun p _ ↦ hone hβ)
        (one_le_prod₀ fun e _ ↦ hone (one_le_pow₀ hη))
  · -- all variables are constant
    refine le_trans (le_of_eq ?_) (le_sum_weight hx hK.isStepKernel hγ univ
      (fun _ ↦ SquareValues.one) (w₀ := (β * η ^ 4) ^ Fintype.card (Square (2 * ℓ) d))
        (by positivity) fun U hU ↦ ?_)
    · rw [compl_univ, prod_empty, mul_one]
    · have h2 : ∀ u, U u = SquareValues.one := fun u ↦ hU u (mem_univ u)
      rw [prod_conFactor, Squares.weight,
        prod_congr rfl fun p _ ↦ if_pos (by
          simp only [Squares.Flat, h2]
          exact SquareValues.flat_one),
        prod_congr rfl fun e _ ↦ if_pos (by
          simp only [Squares.Aligned, h2]
          exact SquareValues.aligned_one)]
      rw [prod_const, prod_const, card_univ, card_univ, mul_pow, ← pow_mul, ← pow_mul, hQ.card_link]
      rfl

open scoped Classical in
/-- The lower bound for a uniform choice of the new values. -/
theorem le_sum_histWeight (H : CostsFor κ (Fintype.card G) d r x y β η A B Λ w ε z θ ξl ξv)
    (hΛ : Λ = β * B ^ 4 ∨ Λ = A ^ 4 * B ^ 4 ∨ Λ = β * η ^ 4) :
    (Λ ^ Fintype.card (Square (2 * ℓ) d)) ^ (2 * m * r) ≤
      ∑ g : Hist G d ℓ m r, histWeight x y β (η ^ linkDegree d) g := by
  rw [← kernelWeight_one]
  exact le_sum_kernelWeight isLinkKernel_one H hΛ

/-! ### The estimate -/

/-- The number of the links and vertices of a cube. -/
def cubeSize (d : ℕ) : ℕ := d * 2 ^ (d - 1) + 2 ^ d

/-- **The cost of a bad cube.** -/
def badCost (q : ℝ) (d m r : ℕ) (x y w ε z θ : ℝ) : ℝ :=
  (2 * q) ^ ((d + 1 : ℝ) / (2 * m)) * Real.exp (2 * z * (r * (q * (d * x + y)))) *
    (ε + (w ^ r)⁻¹ + cubeSize d * θ)

/-- The values at the beginning and the choice of the places of the bound runs. -/
theorem prod_growth_le (H : CostsFor κ (Fintype.card G) d r x y β η A B Λ w ε z θ ξl ξv) :
    ∏ u : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)), (2 * (Fintype.card G : ℝ) *
      (1 + 2 * (byType (1 + x * Fintype.card G) (1 + y * Fintype.card G) u - 1) * z) ^
        (2 * m * r)) ≤
      ((2 * (Fintype.card G : ℝ)) ^ ((d + 1 : ℝ) / (2 * m)) *
        Real.exp (2 * z * (r * (Fintype.card G * (d * x + y))))) ^
          ((2 * ℓ) ^ d * (2 * m)) := by
  set q : ℝ := (Fintype.card G : ℝ) with hq
  have hq0 : 0 < q := Nat.cast_pos.2 Fintype.card_pos
  have hx := H.x_nonneg
  have hy := H.y_nonneg
  have hz := H.z_nonneg
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have hcardV : Fintype.card (Fin d → ZMod (2 * ℓ)) = (2 * ℓ) ^ d := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hcardE : Fintype.card (Link (2 * ℓ) d) = (2 * ℓ) ^ d * d := by
    rw [Fintype.card_prod, hcardV, Fintype.card_fin]
  have h1 : ∀ s : ℝ, 0 ≤ s → (1 + 2 * (1 + s * q - 1) * z) ^ (2 * m * r) ≤
      Real.exp (2 * z * (s * q) * (2 * m * r)) := fun s hs ↦ by
    have h2 : 1 + 2 * (1 + s * q - 1) * z ≤ Real.exp (2 * z * (s * q)) := by
      have := Real.add_one_le_exp (2 * z * (s * q))
      linarith
    refine (pow_le_pow_left₀ (by rw [add_sub_cancel_left]; positivity) h2 _).trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [Fintype.prod_sum_type]
  simp only [byType, Sum.elim_inl, Sum.elim_inr, prod_const, card_univ, hcardV, hcardE]
  have h3 : ∀ s : ℝ, 0 ≤ s → ∀ N : ℕ, (2 * q * (1 + 2 * (1 + s * q - 1) * z) ^ (2 * m * r)) ^ N ≤
      (2 * q * Real.exp (2 * z * (s * q) * (2 * m * r))) ^ N := fun s hs N ↦ by
    refine pow_le_pow_left₀ (mul_nonneg (by positivity) (pow_nonneg ?_ _))
      (mul_le_mul_of_nonneg_left (h1 s hs) (by positivity)) N
    rw [add_sub_cancel_left]
    positivity
  refine (mul_le_mul (h3 x hx _) (h3 y hy _) (pow_nonneg (mul_nonneg (by positivity)
    (pow_nonneg (by rw [add_sub_cancel_left]; positivity) _)) _) (by positivity)).trans_eq ?_
  have h4 : ((2 * q) ^ ((d + 1 : ℝ) / (2 * m))) ^ (2 * m) = (2 * q) ^ (d + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    push_cast
    rw [div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hm)]
    exact_mod_cast Real.rpow_natCast _ _
  have h5 : ((2 * q) ^ ((d + 1 : ℝ) / (2 * m)) *
      Real.exp (2 * z * (r * (q * (d * x + y))))) ^ (2 * m) =
      (2 * q * Real.exp (2 * z * (x * q) * (2 * m * r))) ^ d *
        (2 * q * Real.exp (2 * z * (y * q) * (2 * m * r))) := by
    have h6 : Real.exp (2 * z * (r * (q * (d * x + y)))) ^ (2 * m) =
        Real.exp (2 * z * (x * q) * (2 * m * r)) ^ d *
          Real.exp (2 * z * (y * q) * (2 * m * r)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [mul_pow, h4, h6]
    ring
  generalize 2 * q * Real.exp (2 * z * (x * q) * (2 * m * r)) = a at h5 ⊢
  generalize 2 * q * Real.exp (2 * z * (y * q) * (2 * m * r)) = b at h5 ⊢
  rw [mul_comm ((2 * ℓ) ^ d) (2 * m), pow_mul _ (2 * m), h5]
  generalize (2 * ℓ) ^ d = N
  rw [mul_pow, ← pow_mul, mul_comm d N]

open scoped Classical in
/-- **Bad cubes are improbable**: the part of the histories for which all cubes of a set `S` of
cubes in the slabs are bad is at most `u ^ #S`, `u` the cost of a bad cube. The new values of a link
have a kernel with the bound `n`. -/
theorem sum_bad_kernel_le {n : ℝ} {K : G → G → ℝ} (hK : IsLinkKernel K n)
    (hpay : CubePays d ℓ r K ξl ξv) (hd : 2 ≤ d)
    (H : CostsFor κ (Fintype.card G) d r x y β η A B Λ w ε z θ ξl ξv)
    (hΛ : Λ = β * B ^ 4 ∨ Λ = A ^ 4 * B ^ 4 ∨ Λ = β * η ^ 4)
    (S : Finset (SpaceTime (Fin d) ℓ m)) :
    ∑ g : Hist G d ℓ m r, (if ∀ b ∈ S, IsBad (squares (2 * ℓ) d).bd (squares (2 * ℓ) d).Sat
        (cubes (2 * ℓ) hd).var (cubes (2 * ℓ) hd).con (cubes (2 * ℓ) hd).kinds r (space b)
          (slab g (b none)) then kernelWeight K x y β (η ^ linkDegree d) g else 0) ≤
      (∑ g : Hist G d ℓ m r, kernelWeight K x y β (η ^ linkDegree d) g) *
        badCost (Fintype.card G) d m r x y w ε z θ ^ #S := by
  have hx := H.x_nonneg
  have hy := H.y_nonneg
  have hz := H.z_nonneg
  have hε := H.ε_nonneg
  have hθ := H.θ_nonneg
  have hw := one_pos.trans_le H.one_le_w
  have hq : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hcost : 0 ≤ badCost (Fintype.card G) d m r x y w ε z θ := by
    unfold badCost
    positivity
  have hη := H.one_le_η
  have hβ := H.one_le_β
  have hc : 0 ≤ ε + (w ^ r)⁻¹ + (cubeSize d : ℝ) * θ := by positivity
  have hs := isCubeRate_kernel (ℓ := ℓ) (d := d) hx hy hK.nonneg hK.symm hK.rev
  refine (rateSystem hd hs (zero_le_one.trans hβ)
    (pow_nonneg (zero_le_one.trans hη) (linkDegree d))).sum_bad_le hcost ?_ S
  have h1 := sum_all_bad_le (m := m) (x := byType x y)
    (fun u ↦ by rcases u with e | v; exacts [hx, hy]) hK.isStepKernel.nonneg
    (rateSystem hd hs (zero_le_one.trans hβ)
    (pow_nonneg (zero_le_one.trans hη) (linkDegree d)))
    (D := byType (1 + x * Fintype.card G) (1 + y * Fintype.card G))
    (fun u ↦ by rcases u with e | v <;> rfl) (isControlled hpay hd H) H.θ_nonneg H.θ_le
    (fun u ↦ by rcases u with e | v; exacts [H.θ_link, H.θ_vertex]) (card_var_le hd)
  refine h1.trans ?_
  have hcard : Fintype.card (SpaceTime (Fin d) ℓ m) = (2 * ℓ) ^ d * (2 * m) := by
    have h2 := prod_spaceTime (I := Fin d) (ℓ := ℓ) (m := m) fun _ _ ↦ (2 : ℝ)
    simp only [prod_const, card_univ, ← pow_mul] at h2
    have h3 := Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h2 :
      2 ^ Fintype.card (SpaceTime (Fin d) ℓ m) = 2 ^ _)
    rw [h3, Fintype.card_fun, ZMod.card, ZMod.card, Fintype.card_fin]
  have h2 := le_sum_kernelWeight (ℓ := ℓ) (m := m) hK H hΛ
  have h3 := prod_growth_le (G := G) (ℓ := ℓ) (m := m) H
  have hΛ0 : 0 ≤ Λ := le_trans (mul_nonneg (zero_le_one.trans hβ)
    (pow_nonneg (zero_le_one.trans H.one_le_B) _)) H.order
  rw [hcard, badCost, mul_pow _ (ε + (w ^ r)⁻¹ + (cubeSize d : ℝ) * θ)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul h3 h2 (pow_nonneg (pow_nonneg hΛ0 _) _)
    (by positivity)) (pow_nonneg hc _)).trans_eq ?_
  rw [mul_comm (_ ^ _ : ℝ) (∑ g, _), mul_assoc]
  rfl

open scoped Classical in
/-- **Bad cubes are improbable**, for a uniform choice of the new values. -/
theorem sum_bad_le (hG : SquareValues.IsBounded G κ) (hd : 2 ≤ d)
    (H : CostsFor κ (Fintype.card G) d r x y β η A B Λ w ε z θ ξl ξv)
    (hΛ : Λ = β * B ^ 4 ∨ Λ = A ^ 4 * B ^ 4 ∨ Λ = β * η ^ 4)
    (S : Finset (SpaceTime (Fin d) ℓ m)) :
    ∑ g : Hist G d ℓ m r, (if ∀ b ∈ S, IsBad (squares (2 * ℓ) d).bd (squares (2 * ℓ) d).Sat
        (cubes (2 * ℓ) hd).var (cubes (2 * ℓ) hd).con (cubes (2 * ℓ) hd).kinds r (space b)
          (slab g (b none)) then histWeight x y β (η ^ linkDegree d) g else 0) ≤
      (∑ g : Hist G d ℓ m r, histWeight x y β (η ^ linkDegree d) g) *
        badCost (Fintype.card G) d m r x y w ε z θ ^ #S := by
  rw [← kernelWeight_one]
  exact sum_bad_kernel_le isLinkKernel_one (cubePays_one hG H) hd H hΛ S

end LGT.Hypercubic

end
