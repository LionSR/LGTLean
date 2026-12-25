/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.PathSteps
import LGTLean.Rep.PiKroneckerRepresentation
import LGTLean.Realization.CompactRegularRep
import LGTLean.Realization.CompactSchur
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Orthogonality of loops under the Haar measure

On any lattice, for a compact gauge group with the product of the Haar measures of the links, let
`χ` be the character of a continuous representation `D` without invariant vectors.

* If the path `p` follows a link `e` exactly once and the function `K` does not depend on `g_e`,
  then `∫ K χ(hol p) = 0` (`LGT.CompactGroup.integral_mul_trace_holonomy_eq_zero`). In
  particular `∫ χ(hol p) = 0`, and `χ(hol p)` is orthogonal to `χ(hol q)` and to its conjugate for
  every path `q` that does not follow `e`.
* If `D` is unitary with the scalars as its commutant and `p` follows some link exactly once,
  then `∫ |χ(hol p)|² = 1` (`LGT.CompactGroup.integral_trace_holonomy_mul_star_self`).

So the characters of a family of loops are orthonormal if, of any two of them, one follows a link
exactly once that the other does not follow. The plaquettes of a lattice are an example.

The proof translates the variable `g_e` by `h`, which preserves the measure and changes the
holonomy to `X h Y`, and averages over `h` with the orthogonality relations.

## Main results

* `LGT.CompactGroup.integral_eq_sum_of_translate` — the average over a family of
  measure-preserving maps.
* `LGT.CompactGroup.integral_mul_trace_holonomy_eq_zero`,
  `LGT.CompactGroup.integral_trace_holonomy_mul_star_self`.
-/

open Matrix MeasureTheory
open scoped Kronecker

noncomputable section

namespace LGT

namespace Lattice.Path

variable {V E : Type*} {Λ : Lattice V E} {G : Type*} [Group G]

/-- The holonomy depends only on the links that the path follows. -/
theorem holonomy_congr {g g' : E → G} : ∀ {x y : V} (p : Λ.Path x y),
    (∀ e ∈ p.linkList, g e = g' e) → p.holonomy g = p.holonomy g'
  | _, _, nil _, _ => rfl
  | _, _, forward e p, h => by
    rw [linkList_forward, List.forall_mem_cons] at h
    rw [holonomy, holonomy, h.1, holonomy_congr p h.2]
  | _, _, backward e p, h => by
    rw [linkList_backward, List.forall_mem_cons] at h
    rw [holonomy, holonomy, h.1, holonomy_congr p h.2]

/-- **A path that follows the link `e` exactly once** is a path without `e`, the link `e` in one of
the two directions, and a path without `e`. -/
theorem exists_split_of_count_eq_one [DecidableEq E] {e : E} : ∀ {x y : V} (p : Λ.Path x y),
    p.linkList.count e = 1 → ∃ (x' y' : V) (u : Λ.Path x x') (v : Λ.Path y' y),
      e ∉ u.linkList ∧ e ∉ v.linkList ∧
        ((∀ g : E → G, p.holonomy g = u.holonomy g * g e * v.holonomy g) ∨
          ∀ g : E → G, p.holonomy g = u.holonomy g * (g e)⁻¹ * v.holonomy g)
  | _, _, nil _, h => by simp at h
  | _, _, forward e' p, h => by
    rw [linkList_forward] at h
    by_cases he : e' = e
    · subst he
      rw [List.count_cons_self, Nat.add_eq_right, List.count_eq_zero] at h
      exact ⟨_, _, nil _, p, by simp, h, .inl fun g ↦ by simp [holonomy]⟩
    · rw [List.count_cons_of_ne he] at h
      obtain ⟨x', y', u, v, hu, hv, h⟩ := exists_split_of_count_eq_one p h
      refine ⟨x', y', forward e' u, v, by simp [hu, Ne.symm he], hv, ?_⟩
      exact h.imp (fun h g ↦ by rw [holonomy, holonomy, h]; group)
        fun h g ↦ by rw [holonomy, holonomy, h]; group
  | _, _, backward e' p, h => by
    rw [linkList_backward] at h
    by_cases he : e' = e
    · subst he
      rw [List.count_cons_self, Nat.add_eq_right, List.count_eq_zero] at h
      exact ⟨_, _, nil _, p, by simp, h, .inr fun g ↦ by simp [holonomy]⟩
    · rw [List.count_cons_of_ne he] at h
      obtain ⟨x', y', u, v, hu, hv, h⟩ := exists_split_of_count_eq_one p h
      refine ⟨x', y', backward e' u, v, by simp [hu, Ne.symm he], hv, ?_⟩
      exact h.imp (fun h g ↦ by rw [holonomy, holonomy, h]; group)
        fun h g ↦ by rw [holonomy, holonomy, h]; group

end Lattice.Path

namespace CompactGroup

/-- **The average over a family of measure-preserving maps**: if `Φ(T_h ω) = Σ_k f_k(h) m_k(ω)` for
all `h`, then `∫ Φ dν = Σ_k ∫ f_k dμ ∫ m_k dν`. -/
theorem integral_eq_sum_of_translate {X Ω κ : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    [Fintype κ] {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Ω} {T : X → Ω → Ω}
    (hT : ∀ h, MeasurePreserving (T h) ν ν) {Φ : Ω → ℂ} (hΦ : AEStronglyMeasurable Φ ν)
    {f : κ → X → ℂ} {m : κ → Ω → ℂ} (hf : ∀ k, Integrable (f k) μ)
    (hm : ∀ k, Integrable (m k) ν) (h : ∀ h ω, Φ (T h ω) = ∑ k, f k h * m k ω) :
    ∫ ω, Φ ω ∂ν = ∑ k, (∫ h, f k h ∂μ) * ∫ ω, m k ω ∂ν := by
  have h1 : ∀ x, ∫ ω, Φ ω ∂ν = ∑ k, f k x * ∫ ω, m k ω ∂ν := fun x ↦ by
    have h2 : ∫ ω, Φ ω ∂ν = ∫ ω, Φ (T x ω) ∂ν := by
      conv_lhs => rw [← (hT x).map_eq]
      exact integral_map (hT x).aemeasurable ((hT x).map_eq.symm ▸ hΦ)
    rw [h2]
    simp only [h]
    rw [integral_finsetSum _ fun k _ ↦ (hm k).const_mul _]
    exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  have h3 : ∫ ω, Φ ω ∂ν = ∫ x, ∑ k, f k x * ∫ ω, m k ω ∂ν ∂μ := by
    simp only [← h1, integral_const, probReal_univ, one_smul]
  rw [h3, integral_finsetSum _ fun k _ ↦ (hf k).mul_const _]
  exact Finset.sum_congr rfl fun k _ ↦ integral_mul_const _ _

/-- The product of two bounded measurable functions. -/
theorem memLp_top_mul {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {f f' : Ω → ℂ}
    (h : MemLp f ⊤ ν) (h' : MemLp f' ⊤ ν) : MemLp (fun ω ↦ f ω * f' ω) ⊤ ν :=
  MemLp.mul (p := ⊤) (q := ⊤) (r := ⊤) h h'

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ}

/-! ### Representations without invariant vectors -/

/-- **The integral of a representation without invariant vectors vanishes.** -/
theorem integral_apply_eq_zero {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (hD : Continuous D) (h0 : ∀ v : n → ℂ, (∀ g, D g *ᵥ v = v) → v = 0) (i j : n) :
    ∫ g, D g i j ∂μ = 0 := by
  have h := integral_mul_inv_of_forall_intertwine (μ := μ) (A := (1 : G →* Matrix Unit Unit ℂ))
    (B := D) continuous_const hD (fun T hT ↦ by
      have h1 : (fun i ↦ T i ()) = 0 := h0 _ fun g ↦ by
        have h2 := hT g
        rw [MonoidHom.one_apply, Matrix.mul_one] at h2
        funext i
        exact congrFun (congrFun h2 i) ()
      ext i u
      exact congrFun h1 i) i j () ()
  simpa using h

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] in
/-- A unitary representation whose commutant is the scalars, that is, an irreducible one, has no
invariant vectors if it is not trivial. -/
theorem eq_zero_of_forall_mulVec_eq (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    (hcomm : ∀ X : Matrix n n ℂ, (∀ h, D h * X = X * D h) → X ∈ Set.range (scalar n))
    (h1 : ∃ g, D g ≠ 1) (v : n → ℂ) (hv : ∀ g, D g *ᵥ v = v) : v = 0 := by
  by_contra hne
  obtain ⟨g, hg⟩ := h1
  have h2 : ∀ g, D g * vecMulVec v (star v) = vecMulVec v (star v) := fun g ↦ by
    rw [mul_vecMulVec, hv]
  have h3 : ∀ g, vecMulVec v (star v) * D g = vecMulVec v (star v) := fun g ↦ by
    have h4 : (D g)ᴴ = D g⁻¹ := by
      rw [← Matrix.mul_one (D g)ᴴ, ← map_one D, ← mul_inv_cancel g, map_mul, ← Matrix.mul_assoc]
      erw [(mem_unitaryGroup_iff'.mp (hU g)), Matrix.one_mul]
    rw [vecMulVec_mul, ← conjTranspose_conjTranspose (D g), ← star_mulVec, h4, hv]
  obtain ⟨c, hc⟩ := hcomm (vecMulVec v (star v)) fun h ↦ by rw [h2, h3]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h5 := congrFun (congrFun hc i) i
    simp only [map_zero, Matrix.zero_apply, vecMulVec_apply, Pi.star_apply] at h5
    exact hi (by simpa using h5.symm)
  have h6 := h2 g
  rw [← hc, scalar_apply, ← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one] at h6
  exact hg (smul_right_injective _ hc0 h6)

/-! ### Loops -/

variable {V E : Type*} [Fintype E] [DecidableEq E] {Λ : Lattice V E} (μ : Measure G)
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

omit [CompactSpace G] [Fintype E] [DecidableEq E] in
/-- The matrix elements of the holonomies are measurable functions of the configuration. -/
theorem measurable_holonomy_apply (hD : Continuous D) : ∀ {x y : V} (p : Λ.Path x y) (i j : n),
    Measurable fun g : E → G ↦ D (p.holonomy g) i j
  | _, _, .nil _, i, j => by
    simp only [Lattice.Path.holonomy]
    exact measurable_const
  | _, _, .forward e p, i, j => by
    simp only [Lattice.Path.holonomy, map_mul, Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ fun k _ ↦ ((hD.matrix_elem i k).measurable.comp
      (measurable_pi_apply e)).mul (measurable_holonomy_apply hD p k j)
  | _, _, .backward e p, i, j => by
    simp only [Lattice.Path.holonomy, map_mul, Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ fun k _ ↦ (((hD.comp continuous_inv).matrix_elem i
      k).measurable.comp (measurable_pi_apply e)).mul (measurable_holonomy_apply hD p k j)

omit [IsTopologicalGroup G] [BorelSpace G] [DecidableEq E] [μ.IsMulLeftInvariant] in
private theorem memLp_apply (hD : Continuous D) {φ : (E → G) → G}
    (hφ : ∀ i j, Measurable fun g ↦ D (φ g) i j) (i j : n) :
    MemLp (fun g : E → G ↦ D (φ g) i j) ⊤ (Measure.pi fun _ : E ↦ μ) := by
  obtain ⟨C, hC⟩ := (isCompact_range (hD.matrix_elem i j).norm).bddAbove
  exact MemLp.of_bound (hφ i j).aestronglyMeasurable C (.of_forall fun g ↦ hC ⟨_, rfl⟩)

omit [DecidableEq E] [μ.IsMulLeftInvariant] in
/-- The matrix elements of the holonomies are bounded measurable functions. -/
theorem memLp_holonomy_apply (hD : Continuous D) {x y : V} (p : Λ.Path x y) (i j : n) :
    MemLp (fun g : E → G ↦ D (p.holonomy g) i j) ⊤ (Measure.pi fun _ : E ↦ μ) :=
  memLp_apply μ hD (measurable_holonomy_apply hD p) i j

omit [DecidableEq E] [μ.IsMulLeftInvariant] in
theorem memLp_trace_holonomy (hD : Continuous D) {x y : V} (p : Λ.Path x y) :
    MemLp (fun g : E → G ↦ (D (p.holonomy g)).trace) ⊤ (Measure.pi fun _ : E ↦ μ) := by
  simp only [Matrix.trace, Matrix.diag_apply]
  exact memLp_finsetSum _ fun i _ ↦ memLp_holonomy_apply μ hD p i i

/-- **Translation of one link**: if the path `p` follows `e` exactly once, there are
measure-preserving maps `T_h`, which change only `g_e`, and matrices `M` of bounded functions with
`χ(hol p (T_h g)) = Σ_{ij} D(h)_{ij} M(g)_{ij}`; the transpose of `M(g)` is a value of `D`. -/
theorem exists_translate (hD : Continuous D) {x : V} (p : Λ.Path x x) {e : E}
    (he : p.linkList.count e = 1) :
    ∃ (T : G → (E → G) → E → G) (M : (E → G) → Matrix n n ℂ),
      (∀ h, MeasurePreserving (T h) (Measure.pi fun _ : E ↦ μ) (Measure.pi fun _ : E ↦ μ)) ∧
      (∀ h g, ∀ e' ≠ e, T h g e' = g e') ∧
      (∀ i j, MemLp (fun g ↦ M g i j) ⊤ (Measure.pi fun _ : E ↦ μ)) ∧
      (∀ g, ∃ y, M g = (D y)ᵀ) ∧
      ∀ h g, (D (p.holonomy (T h g))).trace = ∑ i, ∑ j, D h i j * M g i j := by
  obtain ⟨x', y', u, v, hu, hv, hp⟩ := p.exists_split_of_count_eq_one (G := G) he
  have key : ∀ (X Y h : G), (D (X * h * Y)).trace =
      ∑ i, ∑ j, D h i j * (D Y * D X)ᵀ i j := fun X Y h ↦ by
    rw [map_mul, map_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp [Matrix.trace, Matrix.mul_apply (M := D h)]
  have hmul : ∀ (f f' : (E → G) → Matrix n n ℂ),
      (∀ i j, MemLp (fun g ↦ f g i j) ⊤ (Measure.pi fun _ : E ↦ μ)) →
      (∀ i j, MemLp (fun g ↦ f' g i j) ⊤ (Measure.pi fun _ : E ↦ μ)) →
      ∀ i j, MemLp (fun g ↦ (f g * f' g) i j) ⊤ (Measure.pi fun _ : E ↦ μ) :=
    fun f f' h h' i j ↦ by
      simp only [Matrix.mul_apply]
      exact memLp_finsetSum _ fun k _ ↦ memLp_top_mul (h i k) (h' k j)
  have htr : ∀ (x y : V) (q : Λ.Path x y) (g g' : E → G), e ∉ q.linkList →
      (∀ e' ≠ e, g e' = g' e') → q.holonomy g = q.holonomy g' := fun _ _ q g g' hq h ↦
    q.holonomy_congr fun e' he' ↦ h e' fun h' ↦ hq (h' ▸ he')
  have hlink : ∀ i j, MemLp (fun g : E → G ↦ D (g e) i j) ⊤ (Measure.pi fun _ : E ↦ μ) :=
    memLp_apply μ hD fun i j ↦ (hD.matrix_elem i j).measurable.comp (measurable_pi_apply e)
  have hlink' : ∀ i j, MemLp (fun g : E → G ↦ D (g e)⁻¹ i j) ⊤ (Measure.pi fun _ : E ↦ μ) :=
    memLp_apply μ hD fun i j ↦
      ((hD.comp continuous_inv).matrix_elem i j).measurable.comp (measurable_pi_apply e)
  rcases hp with hp | hp
  · have h1 : ∀ h (g : E → G), ∀ e' ≠ e, (g * Pi.mulSingle e h : E → G) e' = g e' :=
      fun h g e' he' ↦ by simp [he']
    refine ⟨fun h g ↦ g * Pi.mulSingle e h,
      fun g ↦ (D (v.holonomy g) * D (u.holonomy g * g e))ᵀ,
      fun h ↦ measurePreserving_mul_right _ _, h1, fun i j ↦ ?_,
      fun g ↦ ⟨_, congrArg transpose (map_mul D _ _).symm⟩, fun h g ↦ ?_⟩
    · simp only [transpose_apply, map_mul]
      exact hmul _ _ (memLp_holonomy_apply μ hD v)
        (hmul _ _ (memLp_holonomy_apply μ hD u) hlink) j i
    · rw [hp, htr _ _ u _ g hu (h1 h g), htr _ _ v _ g hv (h1 h g), ← key]
      simp [mul_assoc]
  · have h1 : ∀ h (g : E → G), ∀ e' ≠ e, (Pi.mulSingle e h⁻¹ * g : E → G) e' = g e' :=
      fun h g e' he' ↦ by simp [he']
    refine ⟨fun h g ↦ Pi.mulSingle e h⁻¹ * g,
      fun g ↦ (D (v.holonomy g) * D (u.holonomy g * (g e)⁻¹))ᵀ,
      fun h ↦ measurePreserving_mul_left _ _, h1, fun i j ↦ ?_,
      fun g ↦ ⟨_, congrArg transpose (map_mul D _ _).symm⟩, fun h g ↦ ?_⟩
    · simp only [transpose_apply, map_mul]
      exact hmul _ _ (memLp_holonomy_apply μ hD v)
        (hmul _ _ (memLp_holonomy_apply μ hD u) hlink') j i
    · rw [hp, htr _ _ u _ g hu (h1 h g), htr _ _ v _ g hv (h1 h g), ← key]
      simp [mul_assoc]

/-- **A loop that follows a link once is orthogonal to the functions that do not depend on this
link**, for a representation without invariant vectors. -/
theorem integral_mul_trace_holonomy_eq_zero (hD : Continuous D)
    (h0 : ∀ v : n → ℂ, (∀ g, D g *ᵥ v = v) → v = 0) {x : V} (p : Λ.Path x x) {e : E}
    (he : p.linkList.count e = 1) {K : (E → G) → ℂ}
    (hK : MemLp K ⊤ (Measure.pi fun _ : E ↦ μ))
    (hKe : ∀ g g' : E → G, (∀ e' ≠ e, g e' = g' e') → K g = K g') :
    ∫ g, K g * (D (p.holonomy g)).trace ∂Measure.pi (fun _ : E ↦ μ) = 0 := by
  obtain ⟨T, M, hT, hTe, hM, -, h⟩ := exists_translate μ hD p he
  rw [integral_eq_sum_of_translate (μ := μ) (κ := n × n) hT
    (memLp_top_mul hK (memLp_trace_holonomy μ hD p)).aestronglyMeasurable
    (f := fun k h ↦ D h k.1 k.2) (m := fun k g ↦ K g * M g k.1 k.2)
    (fun k ↦ (hD.matrix_elem _ _).integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun k ↦ (memLp_top_mul hK (hM k.1 k.2)).integrable le_top)
    fun h' g ↦ by
      rw [hKe _ g (hTe h' g), h, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [integral_apply_eq_zero hD h0, zero_mul]

/-- The integral of a loop that follows a link exactly once vanishes. -/
theorem integral_trace_holonomy_eq_zero (hD : Continuous D)
    (h0 : ∀ v : n → ℂ, (∀ g, D g *ᵥ v = v) → v = 0) {x : V} (p : Λ.Path x x) {e : E}
    (he : p.linkList.count e = 1) :
    ∫ g, (D (p.holonomy g)).trace ∂Measure.pi (fun _ : E ↦ μ) = 0 := by
  simpa using integral_mul_trace_holonomy_eq_zero μ hD h0 p he (K := fun _ ↦ 1)
    (memLp_const 1) fun _ _ _ ↦ rfl

/-- **Two loops of which one follows a link exactly once that the other does not follow are
orthogonal.** -/
theorem integral_trace_holonomy_mul_star_eq_zero (hD : Continuous D)
    (h0 : ∀ v : n → ℂ, (∀ g, D g *ᵥ v = v) → v = 0) {x y : V} (p : Λ.Path x x)
    (q : Λ.Path y y) {e : E} (he : p.linkList.count e = 1) (hq : e ∉ q.linkList) :
    ∫ g, (D (p.holonomy g)).trace * star (D (q.holonomy g)).trace
      ∂Measure.pi (fun _ : E ↦ μ) = 0 := by
  simp only [mul_comm _ (star _)]
  refine integral_mul_trace_holonomy_eq_zero μ hD h0 p he (memLp_trace_holonomy μ hD q).star
    fun g g' h ↦ ?_
  rw [q.holonomy_congr fun e' he' ↦ h e' fun h' ↦ hq (h' ▸ he')]

/-- The same without the complex conjugation. -/
theorem integral_trace_holonomy_mul_eq_zero (hD : Continuous D)
    (h0 : ∀ v : n → ℂ, (∀ g, D g *ᵥ v = v) → v = 0) {x y : V} (p : Λ.Path x x)
    (q : Λ.Path y y) {e : E} (he : p.linkList.count e = 1) (hq : e ∉ q.linkList) :
    ∫ g, (D (p.holonomy g)).trace * (D (q.holonomy g)).trace
      ∂Measure.pi (fun _ : E ↦ μ) = 0 := by
  simp only [mul_comm _ (D (q.holonomy _)).trace]
  refine integral_mul_trace_holonomy_eq_zero μ hD h0 p he (memLp_trace_holonomy μ hD q)
    fun g g' h ↦ ?_
  rw [q.holonomy_congr fun e' he' ↦ h e' fun h' ↦ hq (h' ▸ he')]

/-- **The holonomy of a loop that follows a link exactly once is distributed by the Haar measure**:
the average of a character of the holonomy is the average of the character over the group. -/
theorem integral_trace_holonomy (hD : Continuous D) {x : V} (p : Λ.Path x x) {e : E}
    (he : p.linkList.count e = 1) :
    ∫ g, (D (p.holonomy g)).trace ∂Measure.pi (fun _ : E ↦ μ) = ∫ h, (D h).trace ∂μ := by
  obtain ⟨T, M, hT, -, hM, hMD, h⟩ := exists_translate μ hD p he
  have hi : ∀ k : n × n, Integrable (fun h ↦ D h k.1 k.2) μ := fun k ↦
    (hD.matrix_elem _ _).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hm : ∀ k : n × n, Integrable (fun g ↦ M g k.1 k.2) (Measure.pi fun _ : E ↦ μ) := fun k ↦
    (hM k.1 k.2).integrable le_top
  rw [integral_eq_sum_of_translate (μ := μ) (κ := n × n) hT
    (memLp_trace_holonomy μ hD p).aestronglyMeasurable
    (f := fun k h ↦ D h k.1 k.2) (m := fun k g ↦ M g k.1 k.2) hi hm
    fun h' g ↦ by rw [h, Fintype.sum_prod_type]]
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun k _ ↦ (hm k).const_mul _]
  have h4 : ∀ g, ∑ k : n × n, (∫ h, D h k.1 k.2 ∂μ) * M g k.1 k.2 = ∫ h, (D h).trace ∂μ :=
    fun g ↦ by
      obtain ⟨y, hy⟩ := hMD g
      simp only [hy, ← integral_mul_const]
      rw [← integral_finsetSum _ fun k _ ↦ (hi k).mul_const _,
        ← integral_mul_right_eq_self (fun h ↦ (D h).trace) y]
      refine integral_congr_ae (.of_forall fun h ↦ ?_)
      simp [Fintype.sum_prod_type, Matrix.trace, Matrix.mul_apply]
  simp only [h4, integral_const, probReal_univ, one_smul]

/-- **The character of a loop that follows a link exactly once is normalized**, for a unitary
representation whose commutant is the scalars. -/
theorem integral_trace_holonomy_mul_star_self [Nonempty n] (hD : Continuous D)
    (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    (hcomm : ∀ X : Matrix n n ℂ, (∀ h, D h * X = X * D h) → X ∈ Set.range (scalar n))
    {x : V} (p : Λ.Path x x) {e : E} (he : p.linkList.count e = 1) :
    ∫ g, (D (p.holonomy g)).trace * star (D (p.holonomy g)).trace
      ∂Measure.pi (fun _ : E ↦ μ) = 1 := by
  let R : G →* Matrix (n × n) (n × n) ℂ :=
    kroneckerHom D ((starRingEnd ℂ).mapMatrix.toMonoidHom.comp D)
  have hRc : Continuous R := continuous_matrix fun i j ↦
    (hD.matrix_elem _ _).mul (hD.matrix_elem _ _).star
  have hR : ∀ g, (R g).trace = (D g).trace * star (D g).trace := fun g ↦ by
    change (D g ⊗ₖ (D g).map (starRingEnd ℂ)).trace = _
    rw [trace_kronecker]
    simp [Matrix.trace]
  have h := integral_trace_holonomy μ hRc p he
  simp only [hR] at h
  rw [h]
  simp only [Matrix.trace, star_sum, Finset.sum_mul_sum, Matrix.diag_apply]
  have hi : ∀ i j, Integrable (fun g ↦ D g i i * star (D g j j)) μ := fun i j ↦
    ((hD.matrix_elem _ _).mul (hD.matrix_elem _ _).star).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j]
  simp only [integral_finsetSum _ fun j _ ↦ hi _ j,
    integral_mul_star_self_of_forall_commute hD hU hcomm]
  simp

/-- **The second moment of the character of a loop** that follows a link exactly once is the one of
the character. For an irreducible representation it is `1` if the character is real and `0`
otherwise. -/
theorem integral_trace_holonomy_mul_self (hD : Continuous D) {x : V} (p : Λ.Path x x) {e : E}
    (he : p.linkList.count e = 1) :
    ∫ g, (D (p.holonomy g)).trace * (D (p.holonomy g)).trace ∂Measure.pi (fun _ : E ↦ μ) =
      ∫ h, (D h).trace * (D h).trace ∂μ := by
  have hRc : Continuous (kroneckerHom D D) := continuous_matrix fun i j ↦
    (hD.matrix_elem _ _).mul (hD.matrix_elem _ _)
  simpa only [show ∀ g, (kroneckerHom D D g).trace = (D g).trace * (D g).trace from
    fun g ↦ trace_kronecker _ _] using integral_trace_holonomy μ hRc p he

end CompactGroup

end LGT

end
