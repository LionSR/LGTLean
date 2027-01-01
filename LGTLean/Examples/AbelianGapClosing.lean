/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianTrivialPhase
import LGTLean.Net.FirstGapFamily

/-!
# The two phases in two fields, for every finite abelian gauge group

`H(a, h) = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)` on all functions
of the configurations of the links of the `L × L` torus, for a finite abelian group `G` with
`q > 1` elements and fixed `b, J > 0` (`LGT.AbelianFields.twoFieldOperator`). This is the gauge
theory with matter in the unitary gauge: `a` is the coupling of the electric field and `h` that of
the hopping of the matter. `LGT.HasFirstGap` is the distance of the two lowest energies, with
multiplicity.

* `LGT.AbelianFields.exists_firstGap_eq`: on every connected set `S` of parameters `(a, h)` with a
  point where there are `q²` low levels and a point `(a₁, h₁)` in the strong fields, `a₁, h₁ ≥ 0`,
  `160 e max(b, J) ≤ √(2/q) √(a₁² + h₁²)`, **for every small `δ > 0` and all large `L` there is a
  point of `S` where the two lowest energies have exactly the distance `δ`**.
* `LGT.AbelianFields.exists_not_uniform`: **if `S` is compact, there is a point `r` of `S` without
  a neighbourhood in `S` on which one of the two structures, `q²` levels within `C e^{-cL}` with a
  gap `g` above them, or one ground state with a gap `g`, holds with uniform constants.**
* `LGT.AbelianFields.exists_two_phases`: **the phase diagram**: topological order near both axes up
  to the critical points, one ground state with a uniform gap in the strong fields, a region that
  contains the arc from the strong electric field to the strong second field, and the two statements
  above on the way between them.

For `G = ℤ₂` these are the theorems of `LGTLean/Examples/Z2Square/GapClosing.lean`. That the
confinement and the Higgs region are connected is due to E. Fradkin and S. H. Shenker, for the
Euclidean theory (see the note `docs/conjectures/z2_phase_diagram.md`).

*Proof.* As for `ℤ₂`: for a fixed `L` the distance of the two lowest energies is a continuous
function of `(a, h)`. It is at most `2 C e^{-cL}` at the one point and at least a constant at the
other.

**What is not proved here.** The point in the first statement may depend on `L`. The second
statement does not say that the gap closes at `r` in the limit `L → ∞`, nor that the energy of the
ground state is singular there, and nothing is said about the number of transitions.
-/

open Set Filter Topology

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality AbelianPotts GroupElement

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

/-! ### The first gap as a continuous function -/

variable (G L) in
/-- The Hamiltonian as a complex matrix. -/
def pointMatrix (a b J h : ℝ) : Matrix (TorusLink L L → G) (TorusLink L L → G) ℂ :=
  (((2 * a + b + J + 2 * h) * L ^ 2 : ℝ) : ℂ) • 1 - (fieldMatrix G L a b J h).map ((↑) : ℝ → ℂ)

theorem pointMatrix_mulVec (a b J h : ℝ) (f : (TorusLink L L → G) → ℂ) :
    (pointMatrix G L a b J h).mulVec f = twoFieldOperator G L a b J h f := by
  rw [twoFieldOperator_eq, pointMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

variable (G L) in
/-- The Hamiltonian as an endomorphism. -/
def twoFieldEnd (a b J h : ℝ) : Module.End ℂ ((TorusLink L L → G) → ℂ) :=
  (pointMatrix G L a b J h).mulVecLin

theorem twoFieldEnd_apply (a b J h : ℝ) (f : (TorusLink L L → G) → ℂ) :
    twoFieldEnd G L a b J h f = twoFieldOperator G L a b J h f := pointMatrix_mulVec a b J h f

theorem isHermitian_pointMatrix (a b J h : ℝ) : (pointMatrix G L a b J h).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  have h1 := (isHermitian_fieldMatrix (G := G) (L := L) a b J h).apply i j
  rw [star_trivial] at h1
  simp only [pointMatrix, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, h1, smul_eq_mul,
    Matrix.one_apply, eq_comm (a := i), star_sub, star_mul', Complex.star_def, Complex.conj_ofReal]
  split_ifs <;> simp

theorem continuous_pointMatrix (b J : ℝ) :
    Continuous fun p : ℝ × ℝ ↦ pointMatrix G L p.1 b J p.2 := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [pointMatrix, fieldMatrix, chargedMatrix, groupMatrix, Matrix.map_apply,
    Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine Continuous.sub (Continuous.mul (Complex.continuous_ofReal.comp ?_) continuous_const)
    (Complex.continuous_ofReal.comp ?_)
  all_goals fun_prop

variable (G L) in
/-- **The distance of the two lowest energies is a continuous function** of the two fields. -/
theorem exists_continuous_firstGap [Nontrivial G] (b J : ℝ) : ∃ f : ℝ × ℝ → ℝ, Continuous f ∧
    ∀ p : ℝ × ℝ, HasFirstGap ⊤ (twoFieldEnd G L p.1 b J p.2) (f p) := by
  have hF : 2 ≤ Module.finrank ℂ (EuclideanSpace ℂ (TorusLink L L → G)) := by
    rw [finrank_euclideanSpace, Fintype.card_fun]
    exact (Fintype.one_lt_card (α := G)).trans_le
      (Nat.le_self_pow (Fintype.card_ne_zero (α := TorusLink L L)) _)
  let A : ℝ × ℝ → EuclideanSpace ℂ (TorusLink L L → G) →L[ℂ]
      EuclideanSpace ℂ (TorusLink L L → G) := fun p ↦
    Matrix.toEuclideanCLM (n := TorusLink L L → G) (𝕜 := ℂ) (pointMatrix G L p.1 b J p.2)
  have hA : Continuous A := by
    have h1 : Continuous
        (Matrix.toEuclideanCLM (n := TorusLink L L → G) (𝕜 := ℂ)).toLinearEquiv.toLinearMap :=
      LinearMap.continuous_of_finiteDimensional _
    exact h1.comp (continuous_pointMatrix b J)
  refine ⟨_, continuous_level_sub hA hF, fun p ↦ ?_⟩
  have hsymm : (A p : EuclideanSpace ℂ (TorusLink L L → G) →ₗ[ℂ]
      EuclideanSpace ℂ (TorusLink L L → G)).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.2 (isHermitian_pointMatrix p.1 b J p.2)
  refine (hasFirstGap_level hsymm hF).map
    (WithLp.linearEquiv 2 ℂ ((TorusLink L L → G) → ℂ)).toLinearMap
    (LinearEquiv.injective _) ?_ fun x ↦ rfl
  rw [Submodule.map_top]
  exact LinearEquiv.range _

/-! ### The two structures -/

theorem HasOneLevel.le_firstGap {a b J h g δ : ℝ} (H : HasOneLevel G L a b J h g) (hg : 0 < g)
    (hδ : HasFirstGap ⊤ (twoFieldEnd G L a b J h) δ) : g ≤ δ := by
  obtain ⟨E₀, Ω, hΩ, hE, hgap⟩ := H
  exact hδ.ge_of_unique hg trivial hΩ ((twoFieldEnd_apply _ _ _ _ _).trans hE) fun φ _ hφ μ hμ ↦
    hgap φ hφ μ ((twoFieldEnd_apply _ _ _ _ _).symm.trans hμ)

theorem HasLowLevels.firstGap_le [Nontrivial G] {a b J h C c g δ : ℝ}
    (H : HasLowLevels G L a b J h C c g) (hg : 0 < g)
    (hδ : HasFirstGap ⊤ (twoFieldEnd G L a b J h) δ) : δ ≤ 2 * (C * Real.exp (-(c * L))) := by
  obtain ⟨E₀, E, ψ, hli, hψ, hgap⟩ := H
  have hq : 1 < Fintype.card G ^ 2 := Nat.one_lt_pow two_ne_zero Fintype.one_lt_card
  exact hδ.le_of_family hli (fun i ↦ ⟨(twoFieldEnd_apply _ _ _ _ _).trans (hψ i).1, (hψ i).2⟩) hg.le
    (fun φ hφ μ hμ ↦ hgap φ hφ μ ((twoFieldEnd_apply _ _ _ _ _).symm.trans hμ))
    (i := ⟨0, by omega⟩) (j := ⟨1, hq⟩) (by simp [Fin.ext_iff])

variable (G) in
/-- **`q²` low levels with a gap on all large tori.** -/
def HasLevelOrder (a b J h : ℝ) : Prop := ∃ C c g : ℝ, 0 < c ∧ 0 < g ∧ ∃ L₀ : ℕ,
  ∀ (L : ℕ) [NeZero L], L₀ ≤ L → HasLowLevels G L a b J h C c g

variable (G) in
/-- **The strong fields.** -/
def IsStrong (b J : ℝ) (p : ℝ × ℝ) : Prop := 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 < p.1 ^ 2 + p.2 ^ 2 ∧
  160 * Real.exp 1 * max |b| |J| ≤ √(2 / Fintype.card G) * √(p.1 ^ 2 + p.2 ^ 2)

variable (G) in
/-- The gap in the strong fields. -/
def strongGap (p : ℝ × ℝ) : ℝ := 4 / 5 * (√(2 / Fintype.card G) * √(p.1 ^ 2 + p.2 ^ 2))

theorem IsStrong.gap_pos {b J : ℝ} {p : ℝ × ℝ} (h : IsStrong G b J p) : 0 < strongGap G p := by
  have hq : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  exact mul_pos (by norm_num) (mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 h.2.2.1))

theorem IsStrong.hasOneLevel [Nontrivial G] {b J : ℝ} {p : ℝ × ℝ} (h : IsStrong G b J p) (L : ℕ)
    [NeZero L] : HasOneLevel G L p.1 b J p.2 (strongGap G p) :=
  hasOneLevel_of_strong h.1 h.2.1 h.2.2.1 h.2.2.2 L

/-! ### The paths between the phases -/

/-- **Every small distance of the two lowest energies occurs on every path** from `q²` low levels
to the strong fields, for every large `L`. -/
theorem exists_firstGap_eq [Nontrivial G] {b J : ℝ} {S : Set (ℝ × ℝ)} (hS : IsPreconnected S)
    {p q : ℝ × ℝ} (hp : p ∈ S) (hq : q ∈ S) (hord : HasLevelOrder G p.1 b J p.2)
    (hstrong : IsStrong G b J q) {δ : ℝ} (hδ : 0 < δ) (hδq : δ ≤ strongGap G q) :
    ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∃ r ∈ S, HasFirstGap ⊤ (twoFieldEnd G L r.1 b J r.2) δ := by
  obtain ⟨C, c, g, hc, hg, L₀, hord⟩ := hord
  obtain ⟨L₁, hL₁⟩ := exists_mul_exp_lt (C := C) hc (half_pos hδ)
  refine ⟨max L₀ L₁, fun L _ hL ↦ ?_⟩
  have h1 := hL₁ L ((le_max_right _ _).trans hL)
  obtain ⟨f, hf, hgap⟩ := exists_continuous_firstGap G L b J
  have h2 : f p ≤ δ := by
    have h3 := (hord L ((le_max_left _ _).trans hL)).firstGap_le hg (hgap p)
    linarith
  have h3 : δ ≤ f q := hδq.trans ((hstrong.hasOneLevel L).le_firstGap hstrong.gap_pos (hgap q))
  obtain ⟨r, hr, hrδ⟩ := hS.intermediate_value hp hq hf.continuousOn ⟨h2, h3⟩
  exact ⟨r, hr, hrδ ▸ hgap r⟩

/-- **The uniform gap structure breaks on every compact path between the phases.** See the module
docstring, also for what this does not say. -/
theorem exists_not_uniform [Nontrivial G] {b J : ℝ} {S : Set (ℝ × ℝ)} (hS : IsPreconnected S)
    (hScomp : IsCompact S) {p q : ℝ × ℝ} (hp : p ∈ S) (hq : q ∈ S)
    (hord : HasLevelOrder G p.1 b J p.2) (hstrong : IsStrong G b J q) :
    ∃ r ∈ S, ∀ (C c g : ℝ) (L₀ : ℕ), 0 < c → 0 < g → ∃ᶠ r' in 𝓝[S] r,
      ∃ (L : ℕ) (_ : NeZero L), L₀ ≤ L ∧ ¬HasLowLevels G L r'.1 b J r'.2 C c g ∧
        ¬HasOneLevel G L r'.1 b J r'.2 g := by
  by_contra hcon
  push Not at hcon
  choose! C c g L₀ hc hg hloc using hcon
  -- finitely many neighbourhoods
  obtain ⟨t, ht, hcover⟩ := hScomp.elim_nhdsWithin_subcover
    (fun r ↦ {r' | ∀ (L : ℕ) (_ : NeZero L), L₀ r ≤ L →
      ¬HasLowLevels G L r'.1 b J r'.2 (C r) (c r) (g r) → HasOneLevel G L r'.1 b J r'.2 (g r)})
    fun r hr ↦ hloc r hr
  obtain ⟨δ, hδ1, hδ0, hδq⟩ : ∃ δ : ℝ, (∀ r ∈ t, δ < g r) ∧ 0 < δ ∧ δ ≤ strongGap G q := by
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ r ∈ t, δ < g r := (eventually_all_finset t).2 fun r hr ↦
      nhdsWithin_le_nhds (gt_mem_nhds (hg r (ht r hr)))
    have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
    have h3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ strongGap G q :=
      nhdsWithin_le_nhds (ge_mem_nhds hstrong.gap_pos)
    exact (h1.and (h2.and h3)).exists
  obtain ⟨L₁, hL₁⟩ := exists_firstGap_eq hS hp hq hord hstrong hδ0 hδq
  have h2 : ∀ᶠ L : ℕ in atTop, ∀ r ∈ t, L₀ r ≤ L ∧ C r * Real.exp (-(c r * L)) < δ / 2 :=
    (eventually_all_finset t).2 fun r hr ↦ (eventually_ge_atTop _).and
      (eventually_atTop.2 (exists_mul_exp_lt (hc r (ht r hr)) (half_pos hδ0)))
  obtain ⟨L, h2, hL, hL1⟩ := (h2.and ((eventually_ge_atTop L₁).and (eventually_ge_atTop 1))).exists
  have hL0 : NeZero L := ⟨by omega⟩
  obtain ⟨r', hr', hgap⟩ := hL₁ L hL
  obtain ⟨r, hr, h3⟩ := mem_iUnion₂.1 (hcover hr')
  obtain ⟨h4, h5⟩ := h2 r hr
  by_cases h6 : HasLowLevels G L r'.1 b J r'.2 (C r) (c r) (g r)
  · have h7 := h6.firstGap_le (hg r (ht r hr)) hgap
    linarith
  · have h7 := (h3 L hL0 h4 h6).le_firstGap (hg r (ht r hr)) hgap
    linarith [hδ1 r hr]

/-! ### The phase diagram -/

/-- **The confinement and the Higgs region are connected**: the quarter circle from the strong
electric field to the strong second field is in the strong fields, with one constant for the gap. -/
theorem isStrong_arc {b J r : ℝ} (hr : 0 < r)
    (hstrong : 160 * Real.exp 1 * max |b| |J| ≤ √(2 / Fintype.card G) * r) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (Real.pi / 2)) : IsStrong G b J (r * Real.cos t, r * Real.sin t) ∧
      strongGap G (r * Real.cos t, r * Real.sin t) = 4 / 5 * (√(2 / Fintype.card G) * r) := by
  have h1 : (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq t
  have h2 : √((r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2) = r := by rw [h1, Real.sqrt_sq hr.le]
  refine ⟨⟨mul_nonneg hr.le (Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩),
    mul_nonneg hr.le (Real.sin_nonneg_of_mem_Icc ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩),
    by dsimp only; rw [h1]; positivity, by dsimp only; rwa [h2]⟩, ?_⟩
  rw [strongGap]
  dsimp only
  rw [h2]

variable (G) in
/-- **The two phases of the gauge theory with matter in the unitary gauge, for every finite abelian
gauge group.** There is a number `λ > 0`, the critical ratio of the topological order at `h = 0`,
such that for all `b, J > 0`:

1. topological order near the axis `h = 0` up to `λ b`: for `a' < λ b` there are constants for all
   `0 < a ≤ a'`, `0 ≤ h ≤ h₀` (`LGT.AbelianFields.HasOrderedLevels`);
2. the same near the axis `a = 0` up to `λ J`;
3. in the strong fields one ground state with the gap `(4/5) √(2/q) √(a² + h²)` on every torus;
4. the strong fields contain the quarter circles `a = r cos t`, `h = r sin t`, `0 ≤ t ≤ π/2`, from
   the strong electric field to the strong second field, with one constant for the gap;
5. on every connected set that joins `q²` low levels with the strong fields, every small distance
   of the two lowest energies occurs, for every large `L`;
6. on every compact connected set of this kind there is a point near which neither structure holds
   with uniform constants. -/
theorem exists_two_phases [Nontrivial G] : ∃ lam : ℝ, 0 < lam ∧
    (∀ a b : ℝ, 0 < a → 0 < b → (a < lam * b → AbelianPotts.HasTopologicalOrder G a b) ∧
      (lam * b < a → ¬AbelianPotts.HasTopologicalOrder G a b)) ∧
    ∀ b J : ℝ, 0 < b → 0 < J →
      (∀ a' : ℝ, 0 < a' → a' < lam * b → ∃ h₀ C c g : ℝ, 0 < h₀ ∧ 0 < C ∧ 0 < c ∧ 0 < g ∧
        ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → C * Real.exp (-(c * L)) < g ∧
          ∀ a ∈ Set.Ioc 0 a', ∀ h ∈ Set.Icc 0 h₀, HasOrderedLevels G L a b J h C c g) ∧
      (∀ h' : ℝ, 0 < h' → h' < lam * J → ∃ a₀ C c g : ℝ, 0 < a₀ ∧ 0 < C ∧ 0 < c ∧ 0 < g ∧
        ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → C * Real.exp (-(c * L)) < g ∧
          ∀ h ∈ Set.Ioc 0 h', ∀ a ∈ Set.Icc 0 a₀, HasOrderedLevels G L a b J h C c g) ∧
      (∀ p : ℝ × ℝ, IsStrong G b J p → ∀ (L : ℕ) [NeZero L],
        HasOneLevel G L p.1 b J p.2 (strongGap G p)) ∧
      (∀ r : ℝ, 0 < r → 160 * Real.exp 1 * max |b| |J| ≤ √(2 / Fintype.card G) * r →
        ∀ t ∈ Set.Icc 0 (Real.pi / 2), IsStrong G b J (r * Real.cos t, r * Real.sin t) ∧
          strongGap G (r * Real.cos t, r * Real.sin t) = 4 / 5 * (√(2 / Fintype.card G) * r)) ∧
      (∀ S : Set (ℝ × ℝ), IsPreconnected S → ∀ p ∈ S, ∀ q ∈ S, HasLevelOrder G p.1 b J p.2 →
        IsStrong G b J q → ∀ δ ∈ Set.Ioc 0 (strongGap G q), ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L],
          L₀ ≤ L → ∃ r ∈ S, HasFirstGap ⊤ (twoFieldEnd G L r.1 b J r.2) δ) ∧
      ∀ S : Set (ℝ × ℝ), IsPreconnected S → IsCompact S → ∀ p ∈ S, ∀ q ∈ S,
        HasLevelOrder G p.1 b J p.2 → IsStrong G b J q →
          ∃ r ∈ S, ∀ (C c g : ℝ) (L₀ : ℕ), 0 < c → 0 < g → ∃ᶠ r' in 𝓝[S] r,
            ∃ (L : ℕ) (_ : NeZero L), L₀ ≤ L ∧ ¬HasLowLevels G L r'.1 b J r'.2 C c g ∧
              ¬HasOneLevel G L r'.1 b J r'.2 g := by
  obtain ⟨lam, hlam, h1, h2⟩ := exists_twoFieldOrder_axes G
  refine ⟨lam, hlam, h1, fun b J hb hJ ↦ ⟨(h2 b J hb hJ).1, (h2 b J hb hJ).2,
    fun p hp L _ ↦ hp.hasOneLevel L, fun r hr h t ht ↦ isStrong_arc hr h ht,
    fun S hS p hp q hq hord hstrong δ hδ ↦
      exists_firstGap_eq hS hp hq hord hstrong hδ.1 hδ.2, fun S hS hSc p hp q hq hord hstrong ↦
        exists_not_uniform hS hSc hp hq hord hstrong⟩⟩

end LGT.AbelianFields

end
