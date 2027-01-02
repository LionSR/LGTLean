/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CubeCorner
import LGTLean.Examples.LabelEnergy
import LGTLean.Examples.LabelTiles

/-!
# The jump of the slope if the new values of the links have a kernel

Let `X` be a finite set of values of links and vertices (`LGT.SquareValues`) such that a condition
allows at most the part `κ/|X|` of the values of each variable, and let `K` be a symmetric
stochastic matrix on `X` (`LGT.Hypercubic.IsStochastic`) that does not change if both values are
reversed, with entries at most `n/|X|`. In the operator

`a Σ_e K_e + J Σ_v P_v + (b and h times the numbers of the satisfied conditions)`

the new value of a link has the law `K` of its old value, and the new value of a vertex is uniform
(`LGT.Hypercubic.squareKernels`). For a group, `K = 1/|X|` and `κ = 1` see
`LGTLean/Examples/CubeCorner.lean`.

* `LGT.Hypercubic.exists_densities_kernel`: **the densities of the aligned links and of the flat
  plaquettes in the slabs are nearly zero or nearly one** if `n κ/|X|` is small. The numbers `n` and
  `|X|` do not enter in any other way.
* `LGT.Hypercubic.exists_jump_kernel_label`, `LGT.Hypercubic.exists_jump_kernel_label_plaquette`: so
  the limit of the largest eigenvalue per vertex along any filter of sizes has one jump of its
  slope, as a function of the field `h` and as a function of the coupling `b` of the plaquettes.
* `LGT.Hypercubic.mul_top_kernel_le`: the eigenvalues on tori of different sizes.
-/

open Finset Function Filter Topology

noncomputable section

namespace LGT.Hypercubic

open CompactGroup GroupElement

variable {d : ℕ}

/-- A symmetric stochastic matrix. -/
structure IsStochastic {X : Type*} [Fintype X] (K : X → X → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ K x y
  symm : ∀ x y, K x y = K y x
  sum_eq : ∀ x, ∑ y, K x y = 1

/-- The matrices of the variables: `K` for a link and the mean for a vertex. -/
def squareKernels {X : Type*} [Fintype X] (L d : ℕ) (K : X → X → ℝ) :
    Link L d ⊕ (Fin d → ZMod L) → X → X → ℝ :=
  Sum.elim (fun _ ↦ K) fun _ _ _ ↦ (Fintype.card X : ℝ)⁻¹

section Kernels

variable {X : Type*} [Fintype X] {K : X → X → ℝ} {L : ℕ}

theorem squareKernels_pos [Nonempty X] (hK0 : ∀ x y, 0 < K x y) (u : Link L d ⊕ (Fin d → ZMod L))
    (x y : X) : 0 < squareKernels L d K u x y := by
  rcases u with e | v
  exacts [hK0 x y, inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)]

theorem IsStochastic.squareKernels_nonneg (hK : IsStochastic K) (u : Link L d ⊕ (Fin d → ZMod L))
    (x y : X) : 0 ≤ squareKernels L d K u x y := by
  rcases u with e | v
  exacts [hK.nonneg x y, inv_nonneg.2 (Nat.cast_nonneg _)]

theorem IsStochastic.squareKernels_symm (hK : IsStochastic K) (u : Link L d ⊕ (Fin d → ZMod L))
    (x y : X) : squareKernels L d K u x y = squareKernels L d K u y x := by
  rcases u with e | v
  exacts [hK.symm x y, rfl]

theorem IsStochastic.sum_squareKernels [Nonempty X] (hK : IsStochastic K)
    (u : Link L d ⊕ (Fin d → ZMod L)) (x : X) : ∑ y, squareKernels L d K u x y = 1 := by
  rcases u with e | v
  exacts [hK.sum_eq x, by simp [squareKernels]]

/-- The kernel in the normalization of the histories. -/
theorem IsStochastic.isLinkKernel [SquareValues X] (hK : IsStochastic K)
    (hr : ∀ x y, K (SquareValues.rev x) (SquareValues.rev y) = K x y) {n : ℝ} (hn : 1 ≤ n)
    (hKn : ∀ x y, K x y ≤ n / Fintype.card X) :
    IsLinkKernel (fun x y ↦ Fintype.card X * K x y) n where
  one_le := hn
  nonneg x y := mul_nonneg (Nat.cast_nonneg _) (hK.nonneg x y)
  symm x y := by rw [hK.symm]
  rev x y := by rw [hr]
  le x y := by
    have hq : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
    exact (le_div_iff₀' hq).1 (hKn x y)
  sum_eq x := by rw [← mul_sum, hK.sum_eq, mul_one]

end Kernels

section Law

variable {X : Type} [SquareValues X] [Fintype X] [DecidableEq X] {ℓ r : ℕ} [NeZero ℓ] [NeZero r]

omit [Fintype X] [DecidableEq X] in
theorem conWeight_eq_exp_label {s t : ℝ} (U : Link (2 * ℓ) d ⊕ (Fin d → ZMod (2 * ℓ)) → X) :
    conWeight (Real.exp s) (Real.exp t) U = Real.exp (s * CircleLaw.count (squares (2 * ℓ) d).Flat U
      + t * CircleLaw.count (squares (2 * ℓ) d).Aligned U) := by
  classical
  have h3 : ∀ (P : Prop) [Decidable P] (y : ℝ), (if P then Real.exp y else 1) =
      Real.exp (y * if P then 1 else 0) := fun P _ y ↦ by split_ifs <;> simp
  rw [conWeight, prod_conFactor, Squares.weight]
  simp only [h3, ← Real.exp_sum, ← Real.exp_add, ← mul_sum]
  unfold CircleLaw.count
  congr!

/-- The law of the histories in slabs of the length `τ`. -/
theorem slabKernelLaw_eq {m : ℕ} [NeZero m] (hd : 2 ≤ d) (τ a b J h : ℝ) {K : X → X → ℝ}
    (g : Hist X d ℓ m r) :
    CircleLaw.slabKernelLaw τ (Squares.rate a J) (squareKernels (2 * ℓ) d K)
      (labelPot (2 * ℓ) d b h) r g =
    kernelWeight (fun x y ↦ Fintype.card X * K x y) (τ * a / (r * Fintype.card X))
      (τ * J / (r * Fintype.card X)) (Real.exp (τ * b / r))
        (Real.exp (τ * h / (r * linkDegree d)) ^ linkDegree d) g := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
  have hq : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hk : (linkDegree d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by unfold linkDegree; omega)
  rw [kernelWeight_eq_law, CircleLaw.slabKernelLaw, ← Real.exp_natCast_mul]
  congr 1
  · funext u x y
    rcases u with e | v <;> simp only [Squares.rate, byType, linkKernel, squareKernels,
      Sum.elim_inl, Sum.elim_inr] <;> field_simp
  · funext U
    rw [conWeight_eq_exp_label, labelPot]
    congr 1
    field_simp

end Law

/-- A number `κ'` of values with the payment for a smaller part `a / q`. -/
theorem exists_allowed {N : ℕ} (hN : N ≠ 0) {q a ρ : ℝ} (hq : 0 < q) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (ha : 1 ≤ a) (h : a ≤ ρ ^ N * q) :
    ∃ κ : ℕ, a / q ≤ ((κ : ℝ) / q) ^ N ∧ (κ : ℝ) ≤ 2 * ρ * q := by
  have ha0 : 0 ≤ a / q := by positivity
  have h1 : a / q ≤ ρ ^ N := (div_le_iff₀ hq).2 h
  set t := (a / q) ^ ((N : ℝ)⁻¹) with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg ha0 _
  have htN : t ^ N = a / q := Real.rpow_inv_natCast_pow ha0 hN
  have htρ : t ≤ ρ := le_of_pow_le_pow_left₀ hN hρ.le (htN ▸ h1)
  have ht1 : 1 / q ≤ t := by
    refine le_trans ?_ (pow_le_of_le_one ht0 (htρ.trans hρ1) hN)
    rw [htN]
    exact div_le_div_of_nonneg_right ha hq.le
  refine ⟨⌈t * q⌉₊, ?_, ?_⟩
  · rw [← htN]
    exact pow_le_pow_left₀ ht0 ((le_div_iff₀ hq).2 (Nat.le_ceil _)) N
  · have h2 := (Nat.ceil_lt_add_one (mul_nonneg ht0 hq.le)).le
    have h3 := (div_le_iff₀ hq).1 ht1
    have h4 := mul_le_mul_of_nonneg_right htρ hq.le
    linarith

/-- **The densities of the aligned links and of the flat plaquettes in the slabs are nearly zero or
nearly one** if the part `κ/|X|` of the values that a condition allows is small. The new values of
the links have a stochastic matrix with entries at most `n/|X|`, and only the product `n κ/|X|`
enters. -/
theorem exists_densities_kernel (hd : 2 ≤ d) {K : ℝ} (hK : 1 ≤ K) {η : ℝ} (hη : 0 < η) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ T : ℝ, 0 < T ∧ ∀ (X : Type) [SquareValues X] [Fintype X] [DecidableEq X]
      (S : X → X → ℝ), IsStochastic S →
      (∀ x y, S (SquareValues.rev x) (SquareValues.rev y) = S x y) →
      ∀ n : ℝ, 1 ≤ n → (∀ x y, S x y ≤ n / Fintype.card X) → ∀ (κ : ℕ),
      SquareValues.IsBounded X κ → n * κ ≤ θ * Fintype.card X →
      ∀ {μ a b J h : ℝ}, 0 < μ → μ ≤ a → μ ≤ b → μ ≤ J → a ≤ K * μ → J ≤ K * μ → 0 ≤ h →
      ∀ᶠ m : ℕ in atTop, ∀ᶠ r : ℕ in atTop, ∀ [NeZero r],
        (∑ g : Hist X d (m + 1) (m + 1) r,
          CircleLaw.slabKernelLaw (T / μ) (Squares.rate a J)
            (squareKernels (2 * (m + 1)) d S) (labelPot (2 * (m + 1)) d b h) r g *
          (CircleLaw.density (squares (2 * (m + 1)) d).Aligned g *
            (1 - CircleLaw.density (squares (2 * (m + 1)) d).Aligned g)) ≤
          η ^ 2 / 2 * ∑ g : Hist X d (m + 1) (m + 1) r,
          CircleLaw.slabKernelLaw (T / μ) (Squares.rate a J)
            (squareKernels (2 * (m + 1)) d S) (labelPot (2 * (m + 1)) d b h) r g) ∧
        (∑ g : Hist X d (m + 1) (m + 1) r,
          CircleLaw.slabKernelLaw (T / μ) (Squares.rate a J)
            (squareKernels (2 * (m + 1)) d S) (labelPot (2 * (m + 1)) d b h) r g *
          (CircleLaw.density (squares (2 * (m + 1)) d).Flat g *
            (1 - CircleLaw.density (squares (2 * (m + 1)) d).Flat g)) ≤
          η ^ 2 / 2 * ∑ g : Hist X d (m + 1) (m + 1) r,
          CircleLaw.slabKernelLaw (T / μ) (Squares.rate a J)
            (squareKernels (2 * (m + 1)) d S) (labelPot (2 * (m + 1)) d b h) r g) := by
  have hp := peierls_pos d
  set u : ℝ := min (1 / (32 * Real.exp 1)) (η ^ 2 / (4 * peierls d)) with hu
  have hu0 : 0 < u := lt_min (by positivity) (by positivity)
  have hu1 : 32 * Real.exp 1 * u ≤ 1 := by
    calc _ ≤ 32 * Real.exp 1 * (1 / (32 * Real.exp 1)) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ = 1 := by field_simp
  have hu2 : 2 * (peierls d * u) ≤ η ^ 2 / 2 := by
    calc _ ≤ 2 * (peierls d * (η ^ 2 / (4 * peierls d))) := by
          gcongr
          exact min_le_right _ _
      _ = η ^ 2 / 2 := by field_simp; ring
  obtain ⟨T, hT, -, c₀, hc₀, H⟩ := exists_costsFor hd (pow_pos hu0 4) 0
  set ρ : ℝ := min 1 (c₀ / (2 * K ^ 8)) with hρ
  have hρ0 : 0 < ρ := lt_min one_pos (by positivity)
  refine ⟨ρ ^ (8 * d + 2), by positivity, T, hT,
    fun X _ _ _ S hS hSr n hn hSn κ hX hκ μ a b J h hμ ha hb hJ haK hJK hh ↦ ?_⟩
  have hq : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  have hS' := hS.isLinkKernel hSr hn hSn
  obtain ⟨κ', hκp, hκ'⟩ := exists_allowed (N := 8 * d + 2) (by omega) hq hρ0 (min_le_left _ _)
    (show 1 ≤ n * κ from one_le_mul_of_one_le_of_one_le hn (by exact_mod_cast hX.one_le)) hκ
  have hκ' : (κ' : ℝ) * K ^ 8 ≤ c₀ * Fintype.card X := by
    have h1 : 2 * ρ * K ^ 8 ≤ c₀ := by
      have h2 := (le_div_iff₀ (by positivity)).1 (min_le_right 1 (c₀ / (2 * K ^ 8)))
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hκ' (by positivity : (0 : ℝ) ≤ K ^ 8),
      mul_le_mul_of_nonneg_right h1 hq.le]
  filter_upwards [(tendsto_add_atTop_nat 1).eventually
    (H κ' (Fintype.card X) K Fintype.card_pos hK hκ' hμ ha hb hJ haK hJK hh)] with m hm
  filter_upwards [hm, eventually_ge_atTop ⌈T / μ * a⌉₊, eventually_ge_atTop ⌈T / μ * J⌉₊]
    with r hr hra hrJ _
  obtain ⟨A, B, Λ, w, ε, z, θ, ξl, ξv, H, hΛ, hcost⟩ := hr
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (NeZero.pos r)
  have hpos := CircleLaw.isPosRate_kernel (X := X) (x := byType (T / μ * a / (r * Fintype.card X))
      (T / μ * J / (r * Fintype.card X)))
    (byType_nonneg (α := Link (2 * (m + 1)) d) (γ := Fin d → ZMod (2 * (m + 1))) H.x_nonneg
      H.y_nonneg) hS'.isStepKernel.nonneg hS'.isStepKernel.symm hS'.isStepKernel.sum_eq fun u ↦ by
      have h1 : ∀ c, T / μ * c ≤ r → T / μ * c / (r * Fintype.card X) * Fintype.card X ≤ 1 :=
        fun c hc ↦ by
          rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hq.ne', div_le_one hr0]
          exact hc
      rcases u with e | v
      exacts [h1 a (Nat.ceil_le.1 hra), h1 J (Nat.ceil_le.1 hrJ)]
  have hnn : 0 ≤ ∑ g : Hist X d (m + 1) (m + 1) r,
      kernelWeight (fun x y ↦ Fintype.card X * S x y) (T / μ * a / (r * Fintype.card X))
        (T / μ * J / (r * Fintype.card X)) (Real.exp (T / μ * b / r))
          (Real.exp (T / μ * h / (r * linkDegree d)) ^ linkDegree d) g :=
    sum_nonneg fun g _ ↦ kernelWeight_nonneg hS'.nonneg H.x_nonneg H.y_nonneg
      (Real.exp_pos _).le (pow_pos (Real.exp_pos _) _).le g
  simp only [slabKernelLaw_eq hd]
  have h3 : ∀ S : ℝ, 0 ≤ S → 2 * (peierls d * u * S) ≤ η ^ 2 / 2 * S := fun S hS ↦ by
    calc _ = 2 * (peierls d * u) * S := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hu2 hS
  have h4 := cubePays_kernel (ℓ := m + 1) (r := r) hd hS' hX H hκp
  exact ⟨(aligned_density_kernel_le hS' h4 hd H hΛ hu0.le hu1 hcost hpos).trans (h3 _ hnn),
    (flat_density_kernel_le hS' h4 hd H hΛ hu0.le hu1 hcost hpos).trans (h3 _ hnn)⟩

/-- **One jump of the slope in the field** for any values, with a kernel for the links,
along any filter of sizes. -/
theorem exists_jump_kernel_label (hd : 2 ≤ d) {X : Type} [SquareValues X] [Fintype X]
    [DecidableEq X] {K : X → X → ℝ} (hK : IsStochastic K)
    {F : Filter ℕ} [F.NeBot] (hF : F ≤ atTop) {a b J η τ A B : ℝ} (ha : 0 ≤ a) (hJ : 0 ≤ J)
    (hη : 0 < η) (hη1 : η < 1 / 2) (hτ : 0 < τ) (hAB : A < B)
    (hdens : ∀ h ∈ Set.Ioo A B, ∀ᶠ m : ℕ in atTop, ∀ᶠ r : ℕ in atTop, ∀ [NeZero r],
      ∑ g : Hist X d (m + 1) (m + 1) r,
          CircleLaw.slabKernelLaw τ (Squares.rate a J)
          (squareKernels (2 * (m + 1)) d K) (labelPot (2 * (m + 1)) d b h) r g *
        (CircleLaw.density (squares (2 * (m + 1)) d).Aligned g *
          (1 - CircleLaw.density (squares (2 * (m + 1)) d).Aligned g)) ≤
        η ^ 2 / 2 * ∑ g : Hist X d (m + 1) (m + 1) r,
          CircleLaw.slabKernelLaw τ (Squares.rate a J)
          (squareKernels (2 * (m + 1)) d K) (labelPot (2 * (m + 1)) d b h) r g)
    {l : ℝ → ℕ → ℝ} (hl : ∀ h m, ∃ φ, KernelRates.IsTop (Squares.rate a J)
      (squareKernels (2 * (m + 1)) d K) (labelPot (X := X) (2 * (m + 1)) d b h) (l h m) φ)
    {t : ℝ → ℝ}
    (ht : ∀ h ∈ Set.Ioo A B,
      Tendsto (fun m : ℕ ↦ l h m / ((2 * (m + 1) : ℕ) : ℝ) ^ d) F (𝓝 (t h))) :
    ∃ c ∈ Set.Icc A B, (∀ x y, A < x → x < y → y < c → t y - t x ≤ d * η * (y - x)) ∧
      ∀ x y, c < x → x < y → y < B → d * (1 - η) * (y - x) ≤ t y - t x := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hcard := fun m : ℕ ↦ (cards_hypercubic (L := 2 * (m + 1)) hd).2.1
  obtain ⟨c, hc, h1, h2⟩ := CircleLaw.exists_jump_kernel (X := X) hF
    (ι := fun m ↦ Link (2 * (m + 1)) d)
    (V := fun m ↦ Link (2 * (m + 1)) d ⊕ (Fin d → ZMod (2 * (m + 1))))
    (fun m ↦ (squares (2 * (m + 1)) d).Aligned) (a := fun m ↦ Squares.rate a J)
    (fun m ↦ rate_nonneg ha hJ) (K := fun m ↦ squareKernels (2 * (m + 1)) d K)
    (fun m ↦ hK.squareKernels_nonneg) (fun m ↦ hK.squareKernels_symm)
    (fun m ↦ hK.sum_squareKernels)
    (fun m U ↦ b * CircleLaw.count (squares (2 * (m + 1)) d).Flat U) (κ := d + 1)
    (fun m ↦ by
      have h1 : (0 : ℝ) < Fintype.card (Link (2 * (m + 1)) d) := by rw [hcard]; positivity
      exact_mod_cast h1)
    (fun m ↦ card_variables_le hd hd1 m (hcard m)) hAB hτ hη hη1
    (fun h hh ↦ hF (hdens h hh)) (g := fun h ↦ t h / d) (l := l) hl
    (fun h hh ↦ by
      refine ((ht h hh).div_const _).congr fun m ↦ ?_
      rw [hcard, div_div, mul_comm])
  have h3 : ∀ x y, (t y / d - t x / d) * d = t y - t x := fun x y ↦ by field_simp
  refine ⟨c, hc, fun x y hx hxy hy ↦ ?_, fun x y hx hxy hy ↦ ?_⟩
  · have h4 := mul_le_mul_of_nonneg_right (h1 x y hx hxy hy) hd0.le
    rw [h3] at h4
    linarith
  · have h4 := mul_le_mul_of_nonneg_right (h2 x y hx hxy hy) hd0.le
    rw [h3] at h4
    linarith

/-- **One jump of the slope in the coupling of the plaquettes**, as
`LGT.Hypercubic.exists_jump_kernel_label`. -/
theorem exists_jump_kernel_label_plaquette (hd : 2 ≤ d) {X : Type} [SquareValues X] [Fintype X]
    [DecidableEq X] {K : X → X → ℝ} (hK : IsStochastic K)
    {F : Filter ℕ} [F.NeBot] (hF : F ≤ atTop) {a h J η τ A B : ℝ} (ha : 0 ≤ a) (hJ : 0 ≤ J)
    (hη : 0 < η) (hη1 : η < 1 / 2) (hτ : 0 < τ) (hAB : A < B)
    (hdens : ∀ b ∈ Set.Ioo A B, ∀ᶠ m : ℕ in atTop, ∀ᶠ r : ℕ in atTop, ∀ [NeZero r],
      ∑ g : Hist X d (m + 1) (m + 1) r, CircleLaw.slabKernelLaw τ (Squares.rate a J)
          (squareKernels (2 * (m + 1)) d K) (labelPot (2 * (m + 1)) d b h) r g *
        (CircleLaw.density (squares (2 * (m + 1)) d).Flat g *
          (1 - CircleLaw.density (squares (2 * (m + 1)) d).Flat g)) ≤
        η ^ 2 / 2 * ∑ g : Hist X d (m + 1) (m + 1) r, CircleLaw.slabKernelLaw τ (Squares.rate a J)
          (squareKernels (2 * (m + 1)) d K) (labelPot (2 * (m + 1)) d b h) r g)
    {l : ℝ → ℕ → ℝ} (hl : ∀ b m, ∃ φ, KernelRates.IsTop (Squares.rate a J)
      (squareKernels (2 * (m + 1)) d K) (labelPot (X := X) (2 * (m + 1)) d b h) (l b m) φ)
    {t : ℝ → ℝ} (ht : ∀ b ∈ Set.Ioo A B,
      Tendsto (fun m : ℕ ↦ l b m / ((2 * (m + 1) : ℕ) : ℝ) ^ d) F (𝓝 (t b))) :
    ∃ c ∈ Set.Icc A B,
      (∀ x y, A < x → x < y → y < c → t y - t x ≤ squaresPerVertex d * η * (y - x)) ∧
      ∀ x y, c < x → x < y → y < B → squaresPerVertex d * (1 - η) * (y - x) ≤ t y - t x := by
  have hd0 := squaresPerVertex_pos hd
  have hcard : ∀ m : ℕ, (Fintype.card (Square (2 * (m + 1)) d) : ℝ) =
      squaresPerVertex d * ((2 * (m + 1) : ℕ) : ℝ) ^ d :=
    fun m ↦ (cards_hypercubic (L := 2 * (m + 1)) hd).2.2
  have hpot : ∀ b (m : ℕ), (fun U ↦ h * CircleLaw.count (squares (2 * (m + 1)) d).Aligned U +
      b * CircleLaw.count (squares (2 * (m + 1)) d).Flat U) =
        labelPot (X := X) (2 * (m + 1)) d b h := fun b m ↦ funext fun U ↦ add_comm _ _
  obtain ⟨c, hc, h1, h2⟩ := CircleLaw.exists_jump_kernel (X := X) hF
    (ι := fun m ↦ Square (2 * (m + 1)) d)
    (V := fun m ↦ Link (2 * (m + 1)) d ⊕ (Fin d → ZMod (2 * (m + 1))))
    (fun m ↦ (squares (2 * (m + 1)) d).Flat) (a := fun m ↦ Squares.rate a J)
    (fun m ↦ rate_nonneg ha hJ) (K := fun m ↦ squareKernels (2 * (m + 1)) d K)
    (fun m ↦ hK.squareKernels_nonneg) (fun m ↦ hK.squareKernels_symm)
    (fun m ↦ hK.sum_squareKernels)
    (fun m U ↦ h * CircleLaw.count (squares (2 * (m + 1)) d).Aligned U) (κ := d + 1)
    (fun m ↦ by
      have h1 : (0 : ℝ) < Fintype.card (Square (2 * (m + 1)) d) := by rw [hcard]; positivity
      exact_mod_cast h1)
    (fun m ↦ card_variables_le hd (one_le_squaresPerVertex hd) m (hcard m)) hAB hτ hη hη1
    (fun b hb ↦ by simp only [hpot]; exact hF (hdens b hb))
    (g := fun b ↦ t b / squaresPerVertex d) (l := l) (fun b m ↦ by rw [hpot]; exact hl b m)
    (fun b hb ↦ by
      refine ((ht b hb).div_const _).congr fun m ↦ ?_
      rw [hcard, div_div, mul_comm])
  have h3 : ∀ x y, (t y / squaresPerVertex d - t x / squaresPerVertex d) *
      squaresPerVertex d = t y - t x := fun x y ↦ by
    rw [← sub_div, div_mul_cancel₀ _ hd0.ne']
  refine ⟨c, hc, fun x y hx hxy hy ↦ ?_, fun x y hx hxy hy ↦ ?_⟩
  · have h4 := mul_le_mul_of_nonneg_right (h1 x y hx hxy hy) hd0.le
    rw [h3] at h4
    linarith
  · have h4 := mul_le_mul_of_nonneg_right (h2 x y hx hxy hy) hd0.le
    rw [h3] at h4
    linarith

section Tiles

variable {X : Type} [SquareValues X]

/-- **The largest eigenvalue on a large torus** is at least that on `k^d` small ones, up to the
terms across their boundaries, for a kernel with entries `> 0`. -/
theorem mul_top_kernel_le [Fintype X] {K : X → X → ℝ} (hK : IsStochastic K)
    (hK0 : ∀ x y, 0 < K x y) (hd : 2 ≤ d) {k L M : ℕ} [Fact (1 < L)] [NeZero L] [Fact (1 < M)]
    [NeZero M] (hk0 : 0 < k) (hk : k * L ≤ M) {a b J h : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hJ : 0 < J)
    (hh : 0 ≤ h) {l l' : ℝ} {φ : (Link M d ⊕ (Fin d → ZMod M) → X) → ℝ}
    {φ' : (Link L d ⊕ (Fin d → ZMod L) → X) → ℝ}
    (hφ : KernelRates.IsTop (Squares.rate a J) (squareKernels M d K) (labelPot M d b h) l φ)
    (hφ' : KernelRates.IsTop (Squares.rate a J) (squareKernels L d K) (labelPot L d b h) l'
      φ') :
    (k : ℝ) ^ d * (l' - boundaryWeight d L b h) ≤ l := by
  classical
  have hz : ∀ {V E : Type} (u : E ⊕ V), 0 < Squares.rate a J u := fun u ↦ by
    rcases u with e | v
    exacts [ha, hJ]
  obtain ⟨l₀, φ₀, h₀⟩ := KernelRates.exists_isTop (G := X)
    (z := Squares.rate (E := Link L d) (V := Fin d → ZMod L) a J) hz hK.squareKernels_symm
    (squareKernels_pos hK0) (innerPot L b h)
  have h1 : l' - boundaryWeight d L b h ≤ l₀ := by
    refine h₀.ge_of_le_op hK.squareKernels_symm (fun x ↦ (hφ'.pos x).le)
      ⟨fun _ ↦ SquareValues.one, (hφ'.pos _).ne'⟩
      fun x ↦ ?_
    have h2 := hφ'.op_eq x
    rw [KernelRates.op] at h2 ⊢
    have h3 := mul_le_mul_of_nonneg_right (labelPot_le_innerPot hb hh x) (hφ'.pos x).le
    linarith
  have h2 := hφ.tile_le hK.squareKernels_symm hK.sum_squareKernels h₀
    (tileVar_injective (L := L) hd hk) (fun t e ↦ by rcases e with e | v <;> rfl)
    (fun t e ↦ by rcases e with e | v <;> rfl) (sum_innerPot_le hk0 hk hb hh)
  have h3 := sum_comp_le_sum (tileVar_injective (L := L) hd hk)
    (g := Squares.rate (E := Link M d) (V := Fin d → ZMod M) a J) fun u ↦ (hz u).le
  rw [Fintype.sum_prod_type] at h3
  have h4 : ∀ t : Fin d → Fin k, ∑ e, Squares.rate a J (tileVar (L := L) M (t, e)) =
      ∑ e : Link L d ⊕ (Fin d → ZMod L), Squares.rate a J e := fun t ↦
    sum_congr rfl fun e _ ↦ by rcases e with e | v <;> rfl
  rw [sum_congr rfl fun t _ ↦ h4 t, sum_const, card_univ, nsmul_eq_mul] at h3
  have h5 : (Fintype.card (Fin d → Fin k) : ℝ) = (k : ℝ) ^ d := by simp
  rw [h5] at h2 h3
  have h6 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ d)
  linarith

end Tiles

end LGT.Hypercubic

end
