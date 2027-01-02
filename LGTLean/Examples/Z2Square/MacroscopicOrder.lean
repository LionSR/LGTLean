/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.TorusErasure
import LGTLean.Examples.Z2Square.OriginErasure
import LGTLean.Examples.Z2Square.ToricPath
import LGTLean.Examples.Z2Square.UniformRectangle
import LGTLean.Examples.Z2Square.StateSpaceOrder

/-!
# Local indistinguishability on squares of macroscopic size

Consider the toric code in two fields, `κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v - h Σ_e Z_e`,
`b, J > 0`, on the `L × L` torus. Let `l` be the number for which the `ℤ₂` gauge theory has
topological order if and only if `κ < l b / 2`, and let `κ₀ < l b / 2`. We prove that there is
`h₀ > 0` such that for all `|κ| ≤ κ₀`, `|h| ≤ h₀` and all large `L` there are four orthonormal
eigenstates `ψ_i` with energies within `e^{-gL}` of a number `E₀`, all other energies are at least
`E₀ + g`, `g > 0`, and for every `k`, all `L` larger than a number depending on `k`, every square of
side `r` with `L ≤ k (L - r)`, and every operator `O` of norm at most `B` on its links

`|⟨ψ_i, O ψ_j⟩ - z δ_{ij}| ≤ 4 B e^{-c_k L}`

with a number `z`. The condition on `r` is `r ≤ (1 - 1/k) L`, so that the square may cover any
fixed fraction less than one of the side of the torus. The rate `c_k > 0` depends on `k`, but
`h₀`, `g` and the states do not.

At zero fields the statement is exact: it is TQO-1 for the toric code, arXiv:1001.0344, §2.4
(`LGT.Z2.exists_erasure_origin`). It is carried along the straight path to `(κ, h)`, on which the
gap is uniform (`LGT.Z2.exists_uniformGappedVacua_of_criterion`), by
`LGT.eventually_exponential_erasure`. The other signs of the fields and the exchange of the two
fields follow by unitary maps.

## Main definitions

* `LGT.Z2.HasSquareBand`: four low states with the estimate on all squares.

## Main results

* `LGT.Z2.exists_macroscopic_band_of_criterion`, `LGT.Z2.exists_macroscopicLocalOrder`,
  `LGT.Z2.exists_macroscopicLocalOrder_axes`.
-/

open Matrix Finset ManyBody Filter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT.Z2

open GroupElement Ising

private theorem scale_origin {L k r : ℕ} [NeZero L] (hr : L ≤ k * (L - r)) :
    ∃ d : ℕ, r + 2 * d < L ∧ L ≤ (2 * k + 1) * (d + 1) := by
  have hr' : r < L := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h, mul_zero] at hr
    exact (NeZero.pos L).not_ge hr
  refine ⟨(L - r - 1) / 2, by omega, ?_⟩
  apply hr.trans
  have h : L - r ≤ 2 * ((L - r - 1) / 2 + 1) := by omega
  apply (Nat.mul_le_mul_left k h).trans
  nlinarith

/-- Let the finite criterion hold at `(κ₀, β)`, `κ₀ > 0`, `β < 0`, and let `J > 0`. There are
`h₀, g > 0` and rates `c_k > 0` such that for all large `L` and all `0 ≤ κ ≤ κ₀`, `0 ≤ s ≤ h₀` the
matrix of the toric code in two fields has a four-dimensional low energy space with spread
`e^{-gL}` and gap `g`, and, for `L` larger than a number depending on `k`, the means of every
Hermitian contraction on a square of side `r`, `L ≤ k (L - r)`, differ by at most `2 e^{-c_k L}`
between its unit vectors. -/
theorem exists_macroscopic_band_of_criterion {κ₀ β J : ℝ} (hκ₀ : 0 < κ₀)
    (hβ : β < 0) (hJ : 0 < J) (hcrit : HasFiniteCriterion κ₀ β) :
    ∃ h₀ > 0, ∃ g > 0, ∃ L₀ : ℕ, ∃ (c : ℕ → ℝ) (L' : ℕ → ℕ), (∀ k, 0 < c k) ∧
      ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ κ ∈ Set.Icc 0 κ₀, ∀ s ∈ Set.Icc 0 h₀,
        let H := -((fieldMatrix L κ (-(2 * β)) J s).map ((↑) : ℝ → ℂ))
        ∃ (E₀ : ℝ) (v : Fin 4 → EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → ℤˣ))
          (e : Fin 4 → ℝ), IsGappedVacua H v E₀ (Real.exp (-(g * L))) g ∧
          (∀ j, toEuclideanLin H (v j) = (e j : ℂ) • v j ∧
            E₀ ≤ e j ∧ e j ≤ E₀ + Real.exp (-(g * L))) ∧
          ∀ k, L' k ≤ L → ∀ r, L ≤ k * (L - r) → ∀ a : ZMod L × ZMod L,
            ∀ D : Finset ((ZMod L × ZMod L) × Bool), (∀ i ∈ D, InSquare a r i) →
            HasDistinguishabilityLE (Submodule.span ℂ (Set.range v))
              (supportedOperators (fun _ ↦ ℤˣ) D) (Real.exp (-(c k * L))) := by
  obtain ⟨h₀, hh₀, g, hg, L₁, hband⟩ :=
    exists_uniformGappedVacua_of_criterion hκ₀ hβ hJ hcrit
  obtain ⟨B, hB, hlocal⟩ := exists_uniform_fieldMatrix_path (-(2 * β)) J κ₀ h₀
  have he (k : ℕ) := eventually_exponential_erasure.{0, 0}
    (show 0 < 2 * k + 1 by omega) hB hg
  choose c hc hrate using he
  choose L' hL' using fun k ↦ eventually_atTop.mp (hrate k)
  obtain ⟨L₂, hwidth⟩ := eventually_atTop.mp
    ((tendsto_nat_pow_mul_exp_neg 0 hg).eventually (gt_mem_nhds hg))
  refine ⟨h₀, hh₀, g, hg, max L₁ L₂, c, L', hc, ?_⟩
  intro L _ hL κ hκ s hs
  obtain ⟨h, hh⟩ := hlocal L κ hκ s hs
  have hw : Real.exp (-(g * L)) < g := by
    simpa using hwidth L ((le_max_right _ _).trans hL)
  have hall (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ∃ (E₀ : ℝ) (v : Fin 4 → EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → ℤˣ))
        (e : Fin 4 → ℝ), IsGappedVacua (∑ i, h t i) v E₀ (Real.exp (-(g * L))) g ∧
        ∀ j, toEuclideanLin (∑ i, h t i) (v j) = (e j : ℂ) • v j ∧
          E₀ ≤ e j ∧ e j ≤ E₀ + Real.exp (-(g * L)) := by
    rw [(hh t ht).1]
    exact hband L ((le_max_left _ _).trans hL) _
      ⟨mul_nonneg ht.1 hκ.1, (mul_le_of_le_one_left hκ.1 ht.2).trans hκ.2⟩ _
      ⟨mul_nonneg ht.1 hs.1, (mul_le_of_le_one_left hs.1 ht.2).trans hs.2⟩
  choose! E v e hv heig using hall
  have P : IsTorusPath (σ := fun _ ↦ ℤˣ) h v E B (Real.exp (-(g * L))) g :=
    ⟨hB, fun t ht ↦ (hh t ht).2.1, fun t ht ↦ (hh t ht).2.2, hv,
      fun t ht j ↦ ⟨e t j, (heig t ht j).1, (heig t ht j).2.2⟩⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hv₀ := hv 0 h0
  rw [(hh 0 h0).1, zero_mul, zero_mul] at hv₀
  have hh₁ := (hh 1 h1).1
  rw [one_mul, one_mul] at hh₁
  dsimp only
  refine ⟨E 1, v 1, e 1, by rw [← hh₁]; exact hv 1 h1, by rw [← hh₁]; exact heig 1 h1, ?_⟩
  intro k hk r hr x D hD
  obtain ⟨d, hd, hkd⟩ := scale_origin hr
  obtain ⟨Y, hY, hzero⟩ := exists_erasure_neighbourhood_origin hv₀ hw x hd
  refine hL' k L hk P ?_ hzero
  intro i hi j hj
  exact hkd.trans (Nat.mul_le_mul_left _ (hY i (hD i hi) j hj))

/-- **Local indistinguishability on macroscopic squares.** There is `l > 0`, for which the `ℤ₂`
gauge theory with couplings `a > 0` and `2|β|` has topological order if and only if `a < l |β|`,
such that in this case and for every `J > 0` there are `h₀, g > 0` and rates `c_k > 0` with the
following property. For all large `L`, `0 ≤ κ ≤ a` and `|h| ≤ h₀` there are four orthonormal low
states with a gap `g` between which, for `L` larger than a number depending on `k`, every operator
of norm at most `B` on a square of side `r`, `L ≤ k (L - r)`, is a multiple of the identity up to
`4 B e^{-c_k L}`. This is the matrix element estimate in the sense of arXiv:1001.0344, §2 (TQO-1),
with an exponential error. -/
theorem exists_macroscopicLocalOrder : ∃ l : ℝ, 0 < l ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
    (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
      (a < l * |β| → ∀ J : ℝ, 0 < J → ∃ h₀ > 0, ∃ g > 0, ∃ L₀ : ℕ,
        ∃ (c : ℕ → ℝ) (L' : ℕ → ℕ), (∀ k, 0 < c k) ∧
          ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ κ ∈ Set.Icc 0 a, ∀ h : ℝ, |h| ≤ h₀ →
            ∃ ψ : Fin 4 → StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool),
              IsLowStates L κ (2 * |β|) J h 1 g g ψ ∧
              ∀ k, L' k ≤ L → ∀ r, L ≤ k * (L - r) → ∀ x : ZMod L × ZMod L,
                ∀ O ∈ squareAlgebra x r, ∀ B : ℝ, 0 ≤ B →
                  HasNormLE O B → IsNearlyScalar ψ O (B * (4 * Real.exp (-(c k * L))))) := by
  obtain ⟨l, hl, H⟩ := exists_topologicalOrder_iff
  refine ⟨l, hl, fun {a β} ha hβ ↦ ⟨(H ha hβ).1, fun h1 J hJ ↦ ?_⟩⟩
  have hcrit : HasFiniteCriterion a β :=
    hasFiniteCriterion_of_lt (fun ha hβ h2 ↦ ((H ha hβ).2.1 h2).2) ha hβ h1
  obtain ⟨h₀, hh₀, g, hg, L₀, c, L', hc, hB⟩ :=
    exists_macroscopic_band_of_criterion ha hβ hJ hcrit
  rw [abs_of_neg hβ, mul_neg]
  refine ⟨h₀, hh₀, g, hg, L₀, c, L', hc, ?_⟩
  intro L _ hL κ hκ h hh
  obtain ⟨_, v, e, hgap, heig, hvis⟩ := hB L hL κ hκ |h| ⟨abs_nonneg _, hh⟩
  have hsign : h = |h| ∨ h = -|h| := by
    rcases le_total 0 h with hp | hn
    · exact Or.inl (abs_of_nonneg hp).symm
    · right
      rw [abs_of_nonpos hn, neg_neg]
  obtain ⟨ψ, hlow, htest⟩ :=
    exists_stateSpace_order_uniform (C := 1) (c := g) hgap (by simp) heig hsign
  exact ⟨ψ, hlow, fun k hk r hr x ↦ htest (Real.exp_pos _).le (hvis k hk r hr x)⟩

/-- There are four orthonormal eigenstates with energies within `e^{-gL}` of a number `E₀`, all
other energies are at least `E₀ + g`, and for every `k` with `size k ≤ L` and every square of side
`r` with `L ≤ k (L - (r + d))` each operator of norm at most `B` on the square is a multiple of the
identity between them up to `4 B e^{-c_k L}`. The number `d` of additional lattice spacings is used
for changes of variables that enlarge squares. -/
def HasSquareBand (L : ℕ) [NeZero L] (κ b J h g : ℝ) (c : ℕ → ℝ)
    (size : ℕ → ℕ) (d : ℕ) : Prop :=
  ∃ ψ : Fin 4 → StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool),
    IsLowStates L κ b J h 1 g g ψ ∧
    ∀ k, size k ≤ L → ∀ r, L ≤ k * (L - (r + d)) → ∀ x : ZMod L × ZMod L,
      ∀ O ∈ squareAlgebra x r, ∀ B : ℝ, 0 ≤ B →
        HasNormLE O B → IsNearlyScalar ψ O (B * (4 * Real.exp (-(c k * L))))

namespace HasSquareBand

variable {L : ℕ} [NeZero L] {κ b J h g : ℝ} {c : ℕ → ℝ} {size : ℕ → ℕ} {d : ℕ}

/-- The property is invariant under the change of sign of the second field. -/
theorem neg_right (H : HasSquareBand L κ b J h g c size d) :
    HasSquareBand L κ b J (-h) g c size d := by
  obtain ⟨ψ, hlow, htest⟩ := H
  refine ⟨_, hlow.flip, fun k hk r hr x O hO B hB hn ↦ ?_⟩
  obtain ⟨P, hP, hPB, he⟩ := exists_on_square_of_generators flipLinks
    stateInner_flipLinks (flip_square_generators le_rfl) hO hn
  obtain ⟨z, hz⟩ := htest k hk r hr x P hP B hB hPB
  refine ⟨z, fun i j ↦ ?_⟩
  rw [← he, stateInner_flipLinks]
  exact hz i j

/-- The exchange of the two fields, together with that of `b` and `J`, increases `d` by at most
one. -/
theorem dual (H : HasSquareBand L κ b J h g c size d) :
    HasSquareBand L h J b κ g c size (d + 1) := by
  obtain ⟨ψ, hlow, htest⟩ := H
  refine ⟨_, hlow.map (dualEquiv L) stateInner_dualEquiv
    (twoFieldHamiltonian_dualEquiv κ b J h), fun k hk r hr x O hO B hB hn ↦ ?_⟩
  obtain ⟨P, hP, hPB, he⟩ := exists_on_square_of_generators (dualEquiv L)
    stateInner_dualEquiv dual_square_generators hO hn
  obtain ⟨z, hz⟩ := htest k hk (r + 1) (by rwa [show r + 1 + d = r + (d + 1) by omega])
    x P hP B hB hPB
  refine ⟨z, fun i j ↦ ?_⟩
  rw [← he, stateInner_dualEquiv]
  exact hz i j

omit [NeZero L] in
/-- If `L ≤ k (L - r)` and `2kd ≤ L`, then `L ≤ 2k (L - (r + d))`. -/
theorem margin {k r : ℕ} (hr : L ≤ k * (L - r)) (hd : 2 * k * d ≤ L) :
    L ≤ 2 * k * (L - (r + d)) := by
  have he : L - r ≤ L - (r + d) + d := by omega
  have hc := hr.trans (Nat.mul_le_mul_left k he)
  rw [Nat.mul_add] at hc
  nlinarith only [hc, hd]

/-- The property with a margin `d` implies the property with margin zero, with the rates `c_{2k}`
and larger thresholds for `L`. -/
theorem trim (H : HasSquareBand L κ b J h g c size d) {m : ℕ} (hm : d ≤ m) :
    HasSquareBand L κ b J h g (fun k ↦ c (2 * k))
      (fun k ↦ max (size (2 * k)) (2 * k * m)) 0 := by
  obtain ⟨ψ, hlow, htest⟩ := H
  refine ⟨ψ, hlow, fun k hk r hr ↦ htest (2 * k) (le_of_max_le_left hk) r ?_⟩
  have hd : 2 * k * d ≤ L := (Nat.mul_le_mul_left _ hm).trans (le_of_max_le_right hk)
  exact margin (d := d) hr hd

end HasSquareBand

/-- **Local indistinguishability on macroscopic squares near both axes.** Let `l` be the critical
value of the `ℤ₂` gauge theory and `0 < a < l |β|`, `J > 0`. There are `h₀, g > 0` and rates
`c_k > 0` such that for all large `L` and all real `κ, h` with `|κ| ≤ a` and `|h| ≤ h₀` the
property `HasSquareBand` holds at the couplings `(κ, 2|β|, J, h)` and at the exchanged couplings
`(h, J, 2|β|, κ)`, with the same constants. -/
theorem exists_macroscopicLocalOrder_axes : ∃ l : ℝ, 0 < l ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
    (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
      (a < l * |β| → ∀ J : ℝ, 0 < J → ∃ h₀ > 0, ∃ g > 0, ∃ L₀ : ℕ,
        ∃ (c : ℕ → ℝ) (size : ℕ → ℕ), (∀ k, 0 < c k) ∧
          ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ κ h : ℝ, |κ| ≤ a → |h| ≤ h₀ →
            HasSquareBand L κ (2 * |β|) J h g c size 0 ∧
            HasSquareBand L h J (2 * |β|) κ g c size 0) := by
  obtain ⟨l, hl, H⟩ := exists_macroscopicLocalOrder
  refine ⟨l, hl, fun ha hβ ↦ ⟨(H ha hβ).1, fun hlt J hJ ↦ ?_⟩⟩
  obtain ⟨h₀, hh₀, g, hg, L₀, c, size, hc, hband⟩ := (H ha hβ).2 hlt J hJ
  refine ⟨h₀, hh₀, g, hg, L₀, fun k ↦ c (2 * k),
    fun k ↦ max (size (2 * k)) (2 * k * 2), fun k ↦ hc _, ?_⟩
  intro L _ hL κ h hκ hh
  have H' : HasSquareBand L |κ| _ J h g c size 0 :=
    hband L hL |κ| ⟨abs_nonneg _, hκ⟩ h hh
  rcases abs_choice κ with he | he
  · rw [he] at H'
    exact ⟨H'.trim (by decide), H'.dual.trim (by decide)⟩
  · rw [he] at H'
    have hdual := H'.dual.neg_right
    rw [neg_neg] at hdual
    exact ⟨hdual.dual.trim le_rfl, hdual.trim (by decide)⟩

end LGT.Z2
