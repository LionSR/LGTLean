/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.BoxDecay
import LGTLean.Net.TwoBoxes

/-!
# The toric code in two fields: one link at two times

`Z_e` at the times `0` and `T` in the state `e^{-2TH}` of the toric code in two fields.

* `LGT.Z2.tendsto_pair`: the correlation of two functions of the links at two times is a limit of
  correlations in the classical model of `LGTLean/Examples/Z2Square/ClassicalModel.lean`.
* `LGT.Z2.linkPair_sub_sq_le`: **if the estimate in one box holds, the variance of `Z_e` at the
  times `0` and `L` is at most `C e^{-c L}`.** The two boxes around the link at the two times are
  disjoint, so the correlation is at most the square of the mean with fixed links at the boundary of
  the box, and the mean is at least the one with free links.
-/

open Finset Matrix Filter
open scoped Topology Matrix.Norms.Operator

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Z2

open GroupElement LGT.Ising LGT.CubicCells LGT.SpinClusters

variable {L : ℕ} [NeZero L]

local notation "𝒞" => (ZMod L × ZMod L) × Bool → ℤˣ

/-! ### Two times -/

variable {n : ℕ}

/-- **The trace with two functions of the links at two times** as a sum over the spins of the
three-dimensional torus. -/
theorem trace_step_two_times (hL : 1 < L) (hn : 0 < n) (κ b J s : ℝ) (Ψ Φ : 𝒞 → ℝ) {k : ℕ}
    (hk : 0 < k) (hkn : k ≤ n) :
    (diagonal Ψ * (NormedSpace.exp (diagonal (diagonalPart b s)) *
      NormedSpace.exp (flipPart κ J)) ^ k * diagonal Φ *
        (NormedSpace.exp (diagonal (diagonalPart b s)) *
          NormedSpace.exp (flipPart κ J)) ^ (n + 1 - k)).trace = stepConstant L κ b J s ^ (n + 1) *
        ∑ σ, Ψ (spacePart σ 0) * Φ (spacePart σ ⟨k, by omega⟩) *
          coupledWeight (torusSet (timeSides L n))
            (cellCoupling (plaqCoupling κ b) (linkCoupling J s)) σ := by
  have h1 : ∀ g g', (NormedSpace.exp (diagonal (diagonalPart b s)) *
      NormedSpace.exp (flipPart κ J) : Matrix 𝒞 𝒞 ℝ) g g' =
        stepConstant L κ b J s * ∑ k, stepWeight κ b J s g g' k := step_apply κ b J s
  rw [trace_two_times Ψ Φ _ hk hkn]
  simp only [h1]
  rw [← Equiv.sum_comp (pathEquiv L n).symm, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_univ_sum,
    Fintype.piFinset_univ, mul_left_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  have h2 := (pathEquiv L n).apply_symm_apply (u, k)
  have h3 : spacePart ((pathEquiv L n).symm (u, k)) = u := congrArg Prod.fst h2
  have h4 : timePart ((pathEquiv L n).symm (u, k)) = k := congrArg Prod.snd h2
  rw [coupledWeight_eq_prod_step hL hn, h3, h4]

/-- The couplings with `m + 1` steps for a unit of time. -/
def fineCoupling (P Q : Type*) (κ b J s : ℝ) (m : ℕ) : (P × Fin 3) ⊕ (Q × Fin 3) → ℝ :=
  cellCoupling (plaqCoupling (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * b))
    (linkCoupling (1 / ((m : ℝ) + 1) * J) (1 / ((m : ℝ) + 1) * s))

theorem half_lt {T m : ℕ} (hT : 0 < T) : T * (m + 1) < 2 * T * (m + 1) - 1 + 1 := by
  have h1 : 0 < T * (m + 1) := by positivity
  have h2 : 2 * T * (m + 1) = T * (m + 1) + T * (m + 1) := by ring
  omega

/-- **Two times in the limit of small time steps** (Trotter): two functions of the links at the
times `0` and `T` in the state `e^{-2TH}`. -/
theorem tendsto_pair (hL : 1 < L) (κ b J : ℝ) {T : ℕ} (hT : 0 < T) (s : ℝ) (Ψ Φ : 𝒞 → ℝ) :
    Tendsto (fun m : ℕ ↦ coupledMean (torusSet (timeSides L (2 * T * (m + 1) - 1)))
      (fineCoupling _ _ κ b J s m)
      fun σ ↦ Ψ (spacePart σ 0) * Φ (spacePart σ ⟨T * (m + 1), half_lt hT⟩)) atTop
      (𝓝 ((diagonal Ψ * NormedSpace.exp ((T : ℝ) • fieldMatrix L κ b J s) * diagonal Φ *
        NormedSpace.exp ((T : ℝ) • fieldMatrix L κ b J s)).trace /
          (NormedSpace.exp ((T : ℝ) • fieldMatrix L κ b J s) *
            NormedSpace.exp ((T : ℝ) • fieldMatrix L κ b J s)).trace)) := by
  set A : Matrix 𝒞 𝒞 ℝ := diagonal (diagonalPart b s) with hA
  set B : Matrix 𝒞 𝒞 ℝ := flipPart κ J with hB
  set S : ℕ → Matrix 𝒞 𝒞 ℝ := fun m ↦ NormedSpace.exp ((1 / ((m : ℝ) + 1)) • A) *
    NormedSpace.exp ((1 / ((m : ℝ) + 1)) • B) with hS
  have hlim : Tendsto (fun m ↦ S m ^ (T * (m + 1))) atTop
      (𝓝 (NormedSpace.exp ((T : ℝ) • (A + B)))) := by
    have h1 := (tendsto_trotter_real A B).pow T
    have h2 : NormedSpace.exp (A + B) ^ T = NormedSpace.exp ((T : ℝ) • (A + B)) := by
      rw [← Matrix.exp_nsmul, Nat.cast_smul_eq_nsmul]
    rw [h2] at h1
    exact h1.congr fun m ↦ by rw [← pow_mul, mul_comm]
  -- the constant in the exponent cancels
  set c := κ * Fintype.card ((ZMod L × ZMod L) × Bool) with hc
  have hsum : fieldMatrix L κ b J s = A + B - c • (1 : Matrix 𝒞 𝒞 ℝ) := chargedMatrix_add_eq κ b J s
  have hexp : NormedSpace.exp ((T : ℝ) • fieldMatrix L κ b J s) =
      Real.exp (-(T * c)) • NormedSpace.exp ((T : ℝ) • (A + B)) := by
    have h1 : NormedSpace.exp ((-(T * c)) • (1 : Matrix 𝒞 𝒞 ℝ)) = Real.exp (-(T * c)) • 1 := by
      rw [smul_one_eq_diagonal, Matrix.exp_diagonal, smul_one_eq_diagonal]
      congr 1
      funext i
      rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]
    rw [hsum, show (T : ℝ) • (A + B - c • (1 : Matrix 𝒞 𝒞 ℝ)) =
      (T : ℝ) • (A + B) + (-(T * c)) • (1 : Matrix 𝒞 𝒞 ℝ) by module,
      Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _), h1, mul_smul_comm,
      mul_one]
  have hherm : ((2 * T : ℝ) • (A + B)).IsHermitian := by
    have h2 : (c • (1 : Matrix 𝒞 𝒞 ℝ)).IsHermitian := by
      rw [IsHermitian, conjTranspose_smul, conjTranspose_one, star_trivial]
    have h3 := (isHermitian_fieldMatrix (L := L) κ b J s).add h2
    rw [hsum, sub_add_cancel] at h3
    exact h3.smul (IsSelfAdjoint.all _)
  set X := NormedSpace.exp ((T : ℝ) • (A + B)) with hX
  have hXX : X * X = NormedSpace.exp ((2 * T : ℝ) • (A + B)) := by
    rw [hX, ← Matrix.exp_add_of_commute _ _ (Commute.refl _)]
    congr 1
    module
  have hZ : (X * X).trace ≠ 0 := by rw [hXX]; exact hherm.trace_exp_pos.ne'
  rw [hexp]
  have hE := (Real.exp_pos (-(T * c))).ne'
  have hr : (diagonal Ψ * (Real.exp (-(T * c)) • X) * diagonal Φ *
      (Real.exp (-(T * c)) • X)).trace / ((Real.exp (-(T * c)) • X) *
        (Real.exp (-(T * c)) • X)).trace = (diagonal Ψ * X * diagonal Φ * X).trace /
          (X * X).trace := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]
    rw [mul_div_mul_left _ _ hE, mul_div_mul_left _ _ hE]
  rw [hr]
  have hc1 : Continuous fun M : Matrix 𝒞 𝒞 ℝ ↦ (diagonal Ψ * M * diagonal Φ * M).trace :=
    (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_mul
      continuous_id).matrix_trace
  have hc2 : Continuous fun M : Matrix 𝒞 𝒞 ℝ ↦ (M * M).trace :=
    (continuous_id.matrix_mul continuous_id).matrix_trace
  refine (((hc1.tendsto _).comp hlim).div ((hc2.tendsto _).comp hlim) hZ).congr' ?_
  filter_upwards with m
  set δ : ℝ := 1 / ((m : ℝ) + 1) with hδ
  set n := 2 * T * (m + 1) - 1 with hn
  have hTm : 0 < T * (m + 1) := by positivity
  have h2T : 2 * T * (m + 1) = T * (m + 1) + T * (m + 1) := by ring
  have hn1 : n + 1 - T * (m + 1) = T * (m + 1) := by omega
  have hn0 : 0 < n := by omega
  have hSm : S m = NormedSpace.exp (diagonal (diagonalPart (δ * b) (δ * s))) *
      NormedSpace.exp (flipPart (δ * κ) (δ * J)) := by
    have h1 : δ • A = diagonal (diagonalPart (δ * b) (δ * s)) := by
      rw [hA, ← diagonal_smul]
      congr 1
      funext g
      simp only [Pi.smul_apply, diagonalPart, smul_eq_mul]
      ring
    have h2 : δ • B = flipPart (δ * κ) (δ * J) := by
      rw [hB, flipPart, flipPart, smul_add, smul_smul, smul_smul]
    rw [hS]
    dsimp only
    rw [h1, h2]
  have h1 := trace_step_two_times (L := L) hL hn0 (δ * κ) (δ * b) (δ * J) (δ * s) Ψ Φ hTm
    (by omega)
  have h2 := trace_step_two_times (L := L) hL hn0 (δ * κ) (δ * b) (δ * J) (δ * s) (fun _ ↦ 1)
    (fun _ ↦ 1) hTm (by omega)
  have h3 : (diagonal fun _ ↦ 1 : Matrix 𝒞 𝒞 ℝ) = 1 := diagonal_one
  rw [h3, Matrix.one_mul, Matrix.mul_one] at h2
  simp only [one_mul] at h2
  rw [hn1, ← hSm] at h1 h2
  change (diagonal Ψ * S m ^ (T * (m + 1)) * diagonal Φ * S m ^ (T * (m + 1))).trace /
    (S m ^ (T * (m + 1)) * S m ^ (T * (m + 1))).trace = _
  rw [h1, h2, mul_div_mul_left _ _ (pow_pos (stepConstant_pos _ _ _ _) _).ne']
  rfl

/-! ### Two disjoint boxes -/

/-- The correlation of two functions of the links at two times is a mean of the classical model: the
variance of `Z_e` at the times `0` and `T`. -/
def linkPair (κ b J : ℝ) (T : ℕ) (s : ℝ) (e : (ZMod L × ZMod L) × Bool) : ℝ :=
  (linkZMatrix e * NormedSpace.exp ((T : ℝ) • fieldMatrix L κ b J s) * linkZMatrix e *
    NormedSpace.exp ((T : ℝ) • fieldMatrix L κ b J s)).trace /
      (NormedSpace.exp ((T : ℝ) • fieldMatrix L κ b J s) *
        NormedSpace.exp ((T : ℝ) • fieldMatrix L κ b J s)).trace

variable {R T m : ℕ}

theorem boxSides_le (hRL : 2 * R + 1 ≤ L) (hRT : 2 * R + 1 ≤ 2 * T) (j : Fin 3) :
    boxSides R m j + 1 ≤ timeSides L (2 * T * (m + 1) - 1) j := by
  fin_cases j
  · exact hRL
  · exact hRL
  · change 2 * R * (m + 1) + 1 ≤ 2 * T * (m + 1) - 1 + 1
    have h1 := Nat.mul_le_mul_right (m + 1) hRT
    have h2 : 2 * R * (m + 1) + 1 ≤ (2 * R + 1) * (m + 1) := by
      rw [add_mul, one_mul]
      omega
    omega

/-- The corner of the box around the vertex `v` at the time `z`. -/
def boxOrigin (R m : ℕ) (v : ZMod L × ZMod L) (z : Fin (n + 1)) : TorusVertex (timeSides L n) :=
  fun j ↦ atTime v z j - ((boxCenter R m j : ℕ) : ZMod _)

/-- The boxes around a vertex at the times `0` and `T` are disjoint. -/
theorem place_ne_place (hT : 0 < T) (hRT : 2 * R < T) (v v' : ZMod L × ZMod L)
    (x y : BoxVertex (boxSides R m)) :
    place (boxOrigin (n := 2 * T * (m + 1) - 1) R m v 0) x ≠
      place (boxOrigin R m v' ⟨T * (m + 1), half_lt hT⟩) y := fun h ↦ by
  have h1 := congrFun h 2
  have hx : (x 2 : ℕ) < 2 * R * (m + 1) + 1 := (x 2).isLt
  have hy : (y 2 : ℕ) < 2 * R * (m + 1) + 1 := (y 2).isLt
  have h2 : 2 * R * (m + 1) + (m + 1) ≤ T * (m + 1) := by
    have := Nat.mul_le_mul_right (m + 1) (Nat.succ_le_of_lt hRT)
    rwa [Nat.succ_mul] at this
  have h3 : 2 * T * (m + 1) = T * (m + 1) + T * (m + 1) := by ring
  set c := ((boxCenter R m 2 : ℕ) : ZMod (2 * T * (m + 1) - 1 + 1)) with hc
  have h4 : (0 : ZMod (2 * T * (m + 1) - 1 + 1)) - c + ((x 2 : ℕ) : ZMod _) =
      ((T * (m + 1) : ℕ) : ZMod (2 * T * (m + 1) - 1 + 1)) - c + ((y 2 : ℕ) : ZMod _) := by
    have h5 : ((T * (m + 1) : ℕ) : ZMod (2 * T * (m + 1) - 1 + 1)) =
        (⟨T * (m + 1), half_lt hT⟩ : Fin (2 * T * (m + 1) - 1 + 1)) :=
      Fin.ext (Nat.mod_eq_of_lt (half_lt hT))
    rw [h5]
    exact h1
  have h5 : (((x 2 : ℕ) : ℕ) : ZMod (2 * T * (m + 1) - 1 + 1)) =
      ((T * (m + 1) + y 2 : ℕ) : ZMod _) := by
    rw [Nat.cast_add]
    linear_combination h4
  have h6 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h5
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h6
  omega

/-- **A product of spins in the box at the times `0` and `T`** has a mean of at most the square of
the mean with fixed links at the boundary of the box. -/
theorem pair_mean_le {κ b J s : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hs : 0 ≤ s)
    (hT : 0 < T) (hRL : 2 * R + 1 ≤ L) (hRT : 2 * R < T) (v : ZMod L × ZMod L)
    (A : Finset (BoxLink (boxSides R m))) :
    coupledMean (torusSet (timeSides L (2 * T * (m + 1) - 1))) (fineCoupling _ _ κ b J s m)
      (spin (A.map (linkPlace (boxSides_le hRL (by omega)) (boxOrigin R m v 0)) ∪
        A.map (linkPlace (boxSides_le hRL (by omega))
          (boxOrigin R m v ⟨T * (m + 1), half_lt hT⟩)))) ≤
      coupledMean (boxSet (boxSides R m)) (fixedCoupling (boxSides R m)
        (plaqCoupling (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * b))
        (linkCoupling (1 / ((m : ℝ) + 1) * J) (1 / ((m : ℝ) + 1) * s))) (spin A) ^ 2 := by
  have hδ : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
  have hp := plaqCoupling_mem (mul_nonneg hδ hκ) (mul_nonneg hδ hb)
  have hl := linkCoupling_mem (mul_nonneg hδ hJ) (mul_nonneg hδ hs)
  have hn := boxSides_le (L := L) (T := T) (m := m) hRL (by omega)
  have hu : ∀ (o : TorusVertex (timeSides L (2 * T * (m + 1) - 1)))
      (e : BoxPlaq (boxSides R m) ⊕ BoxLink (boxSides R m)),
      fineCoupling _ _ κ b J s m (cellPlace hn o e) ≤ fixedCoupling (boxSides R m)
        (plaqCoupling (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * b))
        (linkCoupling (1 / ((m : ℝ) + 1) * J) (1 / ((m : ℝ) + 1) * s)) e := fun o e ↦ by
    rcases e with p | l
    · exact le_rfl
    · change linkCoupling _ _ l.val.2 ≤ if IsBoundary l then 1 else linkCoupling _ _ l.val.2
      split_ifs
      exacts [(hl _).2, le_rfl]
  have hu1 : ∀ e : BoxPlaq (boxSides R m) ⊕ BoxLink (boxSides R m), fixedCoupling (boxSides R m)
        (plaqCoupling (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * b))
        (linkCoupling (1 / ((m : ℝ) + 1) * J) (1 / ((m : ℝ) + 1) * s)) e ≤ 1 := fun e ↦ by
    rcases e with p | l
    · exact (hp _).2
    · change (if IsBoundary l then 1 else linkCoupling _ _ l.val.2) ≤ 1
      split_ifs
      exacts [le_rfl, (hl _).2]
  have hout : ∀ (o : TorusVertex (timeSides L (2 * T * (m + 1) - 1)))
      (e : (TorusVertex (timeSides L (2 * T * (m + 1) - 1)) × Fin 3) ⊕
        TorusLink (timeSides L (2 * T * (m + 1) - 1))), (∀ e', cellPlace hn o e' ≠ e) →
      ∀ v', linkPlace hn o v' ∈ torusSet _ e → ∃ e', boxSet (boxSides R m) e' = {v'} ∧
        fixedCoupling (boxSides R m)
          (plaqCoupling (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * b))
          (linkCoupling (1 / ((m : ℝ) + 1) * J) (1 / ((m : ℝ) + 1) * s)) e' = 1 :=
    fun o e he v hv ↦ by
      refine ⟨.inr v, rfl, ite_eq_left ?_⟩
      rcases e with p | l
      · exact isBoundary_of_mem hn o p he v hv
      · exact (he (.inr v) (congrArg Sum.inr (mem_singleton.1 hv))).elim
  rw [sq]
  refine coupledMean_union_le (isBox hn _) (isBox hn _)
    (fun l l' h ↦ place_ne_place hT hRT v v _ _ (Prod.ext_iff.1 h).1) (fun e e' h ↦ ?_)
    (fun e ↦ by rcases e with p | l; exacts [(hp _).1, (hl _).1])
    (fun e ↦ by rcases e with p | l; exacts [(hp _).2, (hl _).2])
    (hu _) hu1 (hu _) hu1 (fun v ↦ ⟨.inr v, rfl⟩) (hout _) (hout _) A A
  rcases e with p | l <;> rcases e' with p' | l'
  · exact place_ne_place hT hRT v v _ _ (Prod.ext_iff.1 (Sum.inl_injective h)).1
  · exact Sum.inl_ne_inr h
  · exact Sum.inr_ne_inl h
  · exact place_ne_place hT hRT v v _ _ (Prod.ext_iff.1 (Sum.inr_injective h)).1

/-- **The variance of `Z_e` at two times is exponentially small.** -/
theorem linkPair_sub_sq_le {κ b J h : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hbox : HasBoxDecay κ b J h) : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L],
      L₀ ≤ L → ∀ s ∈ Set.Icc 0 h, ∀ e : (ZMod L × ZMod L) × Bool,
        linkPair κ b J L s e - linkMean κ b J (2 * L) s e ^ 2 ≤ C * Real.exp (-(c * L)) := by
  obtain ⟨C, c, hc, R₀, hbox⟩ := hbox
  refine ⟨2 * (|C| * Real.exp c), c / 2, by positivity, by linarith, 2 * R₀ + 4,
    fun L _ hL s hs e ↦ ?_⟩
  set R := (L - 1) / 2 with hR
  have hR0 : 0 < R := by omega
  have hRL : 2 * R + 1 ≤ L := by omega
  have hLR : L ≤ 2 * R + 2 := by omega
  have hL0 : 0 < L := by omega
  have h0 := tendsto_pair (L := L) (by omega) κ b J hL0 s (fun g ↦ sgnR (g e)) fun g ↦ sgnR (g e)
  have hmean := tendsto_stepMean (L := L) (by omega) κ b J (T := 2 * L) (by omega) s e
  push_cast at hmean
  refine le_of_tendsto_of_frequently (h0.sub (hmean.pow 2))
    ((hbox R hR0 (by omega) s hs e.2).mono fun m hm ↦ ?_)
  obtain ⟨h1, h2⟩ := stepMean_mem_Icc (m := m) hκ hb hJ hs.1 hR0 hRL
    (show 2 * R + 1 ≤ 2 * L by omega) e
  have h3 := pair_mean_le (m := m) hκ hb hJ hs.1 hL0 hRL (by omega) e.1 {centerLink hR0 m e.2}
  set x := coupledMean (boxSet (boxSides R m)) (freeCoupling (boxSides R m)
    (plaqCoupling (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * b))
    (linkCoupling (1 / ((m : ℝ) + 1) * J) (1 / ((m : ℝ) + 1) * s))) (spin {centerLink hR0 m e.2})
  set y := coupledMean (boxSet (boxSides R m)) (fixedCoupling (boxSides R m)
    (plaqCoupling (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * b))
    (linkCoupling (1 / ((m : ℝ) + 1) * J) (1 / ((m : ℝ) + 1) * s))) (spin {centerLink hR0 m e.2})
  have h4 : coupledMean (torusSet (timeSides L (2 * L * (m + 1) - 1))) (fineCoupling _ _ κ b J s m)
      (fun σ ↦ sgnR (spacePart σ 0 e) * sgnR (spacePart σ ⟨L * (m + 1), half_lt hL0⟩ e)) ≤
        y ^ 2 := by
    refine le_trans (le_of_eq (congrArg _ (funext fun σ ↦ ?_))) h3
    have hlink : ∀ z : Fin (2 * L * (m + 1) - 1 + 1),
        linkPlace (boxSides_le (L := L) (T := L) (m := m) hRL (by omega)) (boxOrigin R m e.1 z)
          (centerLink hR0 m e.2) = (atTime e.1 z, linkDirection e.2) := fun z ↦
      Prod.ext (funext fun j ↦ sub_add_cancel _ _) rfl
    rw [map_singleton, map_singleton, hlink, hlink, spin, prod_union, prod_singleton,
      prod_singleton]
    · rfl
    · rw [disjoint_singleton]
      intro h
      have h5 : (0 : Fin (2 * L * (m + 1) - 1 + 1)) = ⟨L * (m + 1), half_lt hL0⟩ :=
        congrFun (Prod.ext_iff.1 h).1 2
      have h6 : 0 = L * (m + 1) := congrArg Fin.val h5
      have h7 : 0 < L * (m + 1) := by positivity
      omega
  have hδ : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
  have hx0 : 0 ≤ x := coupledMean_nonneg
    (fun e ↦ by
      rcases e with p | l
      exacts [(plaqCoupling_mem (mul_nonneg hδ hκ) (mul_nonneg hδ hb) _).1,
        (linkCoupling_mem (mul_nonneg hδ hJ) (mul_nonneg hδ hs.1) _).1])
    (fun e ↦ by
      rcases e with p | l
      exacts [(plaqCoupling_mem (mul_nonneg hδ hκ) (mul_nonneg hδ hb) _).2,
        (linkCoupling_mem (mul_nonneg hδ hJ) (mul_nonneg hδ hs.1) _).2]) (isPositive_spin _)
  have hy1 : y ≤ 1 := coupledMean_spin_le_one
    (fun e ↦ by
      rcases e with p | l
      · exact (plaqCoupling_mem (mul_nonneg hδ hκ) (mul_nonneg hδ hb) _).1
      · change 0 ≤ if IsBoundary l then 1 else linkCoupling _ _ l.val.2
        split_ifs
        exacts [zero_le_one, (linkCoupling_mem (mul_nonneg hδ hJ) (mul_nonneg hδ hs.1) _).1])
    (fun e ↦ by
      rcases e with p | l
      · exact (plaqCoupling_mem (mul_nonneg hδ hκ) (mul_nonneg hδ hb) _).2
      · change (if IsBoundary l then 1 else linkCoupling _ _ l.val.2) ≤ 1
        split_ifs
        exacts [le_rfl, (linkCoupling_mem (mul_nonneg hδ hJ) (mul_nonneg hδ hs.1) _).2]) _
  have h5 : C * Real.exp (-(c * R)) ≤ |C| * Real.exp c * Real.exp (-(c / 2 * L)) := by
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg C)
    have h6 : (L : ℝ) ≤ 2 * R + 2 := by exact_mod_cast hLR
    nlinarith
  have hxy : x ≤ y := h1.trans h2
  have h6 : x ^ 2 ≤ stepMean κ b J (2 * L) m s e ^ 2 := pow_le_pow_left₀ hx0 h1 2
  have h7 : y ^ 2 - x ^ 2 ≤ 2 * (y - x) := by nlinarith
  have h8 := h4
  linarith

end LGT.Z2
