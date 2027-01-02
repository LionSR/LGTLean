/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LargeGroupLineEnds
import LGTLean.Examples.StrongFieldPlane

/-!
# Confinement and the Higgs regime: a jump on one way, smooth observables on another

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)` on all states of the
links of the torus, for a finite group with `q` elements, abelian or not. Let `m = max(b, J)`,
`a = K m` with `K > 960 e`, and

`W = {(a', h') : a', h' > 0, 480 e m < √((a' - h')² + 4 a' h' / q)}`.

For a group of large order `LGT.GroupElement.exists_smooth_path_around_jump` says that

* **on the straight segment from `(a, a/2)` to `(a, 2a)` the observables jump**: at one point `h_c`
  the densities of the plaquettes with nontrivial holonomy and of the links with `g_e ≠ 1` drop from
  at least `1 - ε` to at most `ε`;
* **on a path in `W` with the same ends no local observable jumps**: in `W` the expectation of every
  local operator in the ground state converges as the torus grows, and the limit is Lipschitz
  continuous in the fields; the two densities are Lipschitz continuous, uniformly in the size.

So the two regimes do not differ by a local observable that would have to jump between them. This is
a statement about the observables, where `LGT.GroupElement.exists_line_ends` is one about the
energy. The second part holds for every finite group
(`LGTLean/Examples/StrongFieldPlane.lean`); only the jump needs a group of large order.

**Limits.** The theorem is about expectations of local operators in the ground states of the tori.
It says nothing of loops whose size grows with the system or of static charges, and the constants
are far from optimal. The order of the group from which on the jump is proved is not given, and it
is enormous. Smaller jumps at other points of the segment, by an amount of the order `ε`, are not
excluded. The dependence in `W` is proved to be Lipschitz continuous, not analytic.
-/

open Finset Filter Topology ManyBody
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT.GroupElement

open ProductVacuum
open AbelianDuality (TorusLink)

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

omit [Group G] [DecidableEq G] in
/-- The region `W` consists of strong fields for all couplings up to `max(b, J)`. -/
theorem isStrongUpTo_of_mem_strongRegion {b J : ℝ} (hb : 0 < b) (hJ : 0 < J) {p : ℝ × ℝ}
    (hp : p ∈ strongRegion (Fintype.card G) (480 * Real.exp 1 * max b J)) :
    IsStrongUpTo G b J (2 * max b J) p where
  fst_nonneg := hp.1.le
  snd_nonneg := hp.2.1.le
  pos := mul_pos two_pos (hb.trans_le (le_max_left _ _))
  abs_b_le := by
    rw [abs_of_pos hb, mul_div_cancel_left₀ _ two_ne_zero]
    exact le_max_left _ _
  abs_J_le := by
    rw [abs_of_pos hJ, mul_div_cancel_left₀ _ two_ne_zero]
    exact le_max_right _ _
  le_gap := by linarith [hp.2.2]

/-- **The observables jump on one way from confinement to the Higgs regime, and are smooth on
another**, for every finite group of large order.

Let `K > 960 e` and `0 < ε ≤ 1/4`. There is `q₀` such that for every finite group `G` with `q ≥ q₀`
elements and all `b, J > 0` with `max(b, J) ≤ K min(b, J)` the following holds with `m = max(b, J)`,
`a = K m` and the region `W = {a', h' > 0, 480 e m < √((a' - h')² + 4 a' h' / q)}`.

* There is `h_c` with `a/2 < h_c < 2a` such that in every lowest state at `(a, h)` of a large torus
  the densities of the plaquettes with nontrivial holonomy and of the links with `g_e ≠ 1` are at
  least `1 - ε` for `h < h_c` and at most `ε` for `h > h_c`.
* The points `(a, a/2)` and `(a, 2a)` are joined by a path in `W`.
* For every `p ∈ W` the expectations of all local operators in the lowest states of the tori
  converge to numbers `ω p r A` (`LGT.GroupElement.IsPlaneMean`), and for an operator `A` on `n`
  links `|ω p' r A - ω p r A| ≤ 4 · 2^{n/2} e^{n/4} ‖A‖ |p' - p| / m`, where `|p' - p|` is the
  larger one of the changes of the two fields.
* On every torus the two densities in the lowest states at `p ∈ W` and at any other fields `p'`
  differ by at most `16 e |p' - p| / m` and `4 √2 e^{1/4} |p' - p| / m`. -/
theorem exists_smooth_path_around_jump {K ε : ℝ} (hK : 2 * (480 * Real.exp 1) < K) (hε : 0 < ε)
    (hε4 : ε ≤ 1 / 4) : ∃ q₀ : ℕ,
    ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ b J : ℝ, 0 < b → 0 < J → max b J ≤ K * min b J →
    let m := max b J
    let a := K * m
    let W := strongRegion (Fintype.card G) (480 * Real.exp 1 * m)
    (∃ h_c, a / 2 < h_c ∧ h_c < 2 * a ∧ ∀ h, 0 ≤ h → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ (E₀ : ℝ)
      (f : EuclideanSpace ℂ (TorusLink L L → G)), IsLowest a b J h E₀ f →
        (h < h_c → 1 - ε ≤ vortexDensity f ∧ 1 - ε ≤ fieldDensity f) ∧
        (h_c < h → vortexDensity f ≤ ε ∧ fieldDensity f ≤ ε)) ∧
    JoinedIn W (a, a / 2) (a, 2 * a) ∧
    (∃ ω : ℝ × ℝ → ∀ r : ℕ, Matrix (↥(planeBox r) → G) (↥(planeBox r) → G) ℂ → ℂ,
      (∀ p ∈ W, IsPlaneMean G b J p (ω p)) ∧
      ∀ p ∈ W, ∀ p' ∈ W, ∀ (r : ℕ) (A : Matrix (↥(planeBox r) → G) (↥(planeBox r) → G) ℂ)
        (s : Finset ↥(planeBox r)), A ∈ supportedOperators (fun _ : ↥(planeBox r) ↦ G) s →
          ‖ω p' r A - ω p r A‖ ≤
            4 * (√2 ^ s.card * ‖A‖ * Real.exp (s.card / 4)) * (dist p' p / m)) ∧
    ∀ p ∈ W, ∀ (p' : ℝ × ℝ) (L : ℕ) [NeZero L] (E₀ E₀' : ℝ)
      (f f' : EuclideanSpace ℂ (TorusLink L L → G)),
      IsLowest p.1 b J p.2 E₀ f → IsLowest p'.1 b J p'.2 E₀' f' →
        |vortexDensity f' - vortexDensity f| ≤ 16 * Real.exp 1 * (dist p' p / m) ∧
        |fieldDensity f' - fieldDensity f| ≤ 4 * √2 * Real.exp (1 / 4) * (dist p' p / m) := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  obtain ⟨q₀, H⟩ := exists_line_ends_of_gap (C := 480 * Real.exp 1) (by positivity)
    (by linarith) hK hε hε4
  refine ⟨q₀, fun G _ _ _ hG b J hb hJ hbJ ↦ ?_⟩
  intro m a W
  have hm : 0 < m := hb.trans_le (le_max_left _ _)
  have hW : ∀ p ∈ W, IsStrongUpTo G b J (2 * m) p := fun p hp ↦
    isStrongUpTo_of_mem_strongRegion hb hJ hp
  obtain ⟨-, -, ⟨h_c, h1, h2, -, -, h3⟩, h4, -⟩ := H G hG b J hb hJ hbJ
    (128 * Real.exp 1 * m) (by positivity) fun p hp L _ _ ↦
      hasGap_of_mem_strongRegion hb hJ ⟨hp.1, hp.2.1, lt_trans (by
        have : 0 < Real.exp 1 * m := by positivity
        linarith) hp.2.2⟩ L
  have h5 : ∀ x y : ℝ, 8 * x * (y / (2 * m)) = 4 * x * (y / m) := fun x y ↦ by
    field_simp
    ring
  refine ⟨⟨h_c, h1, h2, h3⟩, h4, ?_, fun p hp p' L _ E₀ E₀' f f' hf hf' ↦ ?_⟩
  · classical
    have h6 : ∀ p : ℝ × ℝ, ∃ ω, p ∈ W → IsPlaneMean G b J p ω := fun p ↦ by
      by_cases hp : p ∈ W
      · obtain ⟨ω, hω⟩ := (hW p hp).exists_isPlaneMean
        exact ⟨ω, fun _ ↦ hω⟩
      · exact ⟨fun _ _ ↦ 0, fun h ↦ absurd h hp⟩
    choose ω hω using h6
    refine ⟨ω, hω, fun p hp p' hp' r A s hA ↦ ?_⟩
    have h7 := (hW p hp).norm_planeMean_sub_le (hW p' hp') (hω p hp) (hω p' hp') hA
    rw [h5] at h7
    exact_mod_cast h7
  · obtain ⟨h6, h7⟩ := (hW p hp).abs_density_sub_le hf hf'
    rw [h5] at h6 h7
    have h8 : √2 ^ 4 = (4 : ℝ) := by
      rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt zero_le_two]
      norm_num
    refine ⟨h6.trans_eq ?_, h7.trans_eq ?_⟩
    · rw [localBound, h8]
      norm_num
      left
      ring
    · rw [localBound]
      norm_num
      left
      ring

end LGT.GroupElement

end
