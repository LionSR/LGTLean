/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MesonHopping
import LGTLean.Examples.QuarkTranslation
import LGTLean.Examples.TorusComparison
import LGTLean.Net.BlochMatrix

/-!
# The band of a particle that hops between links with a common vertex

Let `F_l`, one for each link `l` of `ℤ^d`, be vectors in the domain of the generator `H` of a
unitary group, with the scalar products `z δ_{l l'}` and the matrix elements
`z (h k(l, l') + σ δ_{l l'})` of `H - λ` up to errors `ε₁ e^{-|l - l'| / 8}` and
`ε₂ e^{-|l - l'| / 8}`, where `k(l, l')` is the number of the common vertices of the links, `2` for
`l = l'`. Let the translations by the vectors of an even coordinate sum be unitary operators that
commute with the group and permute the `F_l`. Then **the spectrum of `H` contains the interval**

`[λ + σ + 2 d h + κ, λ + σ + 4 d h - κ]`

up to an error `κ` of the order of `ε₁` and `ε₂`
(`LGT.YangMills.MatterSites.mem_spectrumSet_of_linkHopping`).

*Proof.* The matrix `k` is `Bᵀ B` for the incidence matrix `B` of vertices and links. At the
momentum zero its largest eigenvalue is `4 d`, with equal amplitudes on all links. At the momentum
`(π / 2, …, π / 2)` the sum over the neighbours of a vertex vanishes, `B Bᵀ = 2 d`, and the largest
eigenvalue is `2 d`. So the theorem on Bloch matrices applies
(`ManyBody.mem_spectrumSet_of_frameBlochMatrix`).
-/

open Filter ManyBody Topology
open scoped ComplexOrder InnerProductSpace Matrix

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

variable {d : ℕ}

/-! ### The cell -/

variable (d) in
/-- The vectors of an even coordinate sum. -/
def evenVectors : AddSubgroup (Fin d → ZMod 0) where
  carrier := {v | hypercubicParity (dvd_zero 2) v = 0}
  add_mem' {u v} hu hv := by
    change hypercubicParity _ (u + v) = 0
    rw [hypercubicParity_add, show hypercubicParity _ u = 0 from hu,
      show hypercubicParity _ v = 0 from hv, add_zero]
  zero_mem' := by simp [hypercubicParity]
  neg_mem' {v} hv := by
    change hypercubicParity _ (-v) = 0
    have h := hypercubicParity_add (dvd_zero 2) (-v) v
    rw [neg_add_cancel, show hypercubicParity _ v = 0 from hv, add_zero] at h
    rw [← h]
    simp [hypercubicParity]

/-- The sum of the coordinates. -/
def height : (Fin d → ZMod 0) →+ ℤ :=
  (∑ i, Pi.evalAddMonoidHom (fun _ : Fin d ↦ ZMod 0) i : (Fin d → ZMod 0) →+ ZMod 0)

theorem height_single (i : Fin d) : height (Pi.single i 1 : Fin d → ZMod 0) = 1 := by
  have h : (∑ i, Pi.evalAddMonoidHom (fun _ : Fin d ↦ ZMod 0) i : (Fin d → ZMod 0) →+ ZMod 0)
      (Pi.single i 1) = 1 := by
    rw [AddMonoidHom.finsetSum_apply]
    simp
  exact h

theorem hypercubicParity_eq_height (v : Fin d → ZMod 0) :
    hypercubicParity (dvd_zero 2) v = (height v : ZMod 2) := by
  have h : height v = ∑ i, (show ℤ from v i) := by
    have h1 : (∑ i, Pi.evalAddMonoidHom (fun _ : Fin d ↦ ZMod 0) i :
        (Fin d → ZMod 0) →+ ZMod 0) v = ∑ i, v i := by
      rw [AddMonoidHom.finsetSum_apply]
      rfl
    exact h1
  rw [h, hypercubicParity, Int.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ map_intCast (ZMod.castHom (dvd_zero 2) (ZMod 2)) _

variable [NeZero d]

/-- The base point of a link of the cell: the origin or its neighbour. -/
def cellBase (s : Bool) : Fin d → ZMod 0 := if s then Pi.single 0 1 else 0

/-- **The links of the cell and their translations by even vectors.** -/
def cellLink (l : (Bool × Fin d) × evenVectors d) : (Fin d → ZMod 0) × Fin d :=
  (cellBase l.1.1 + l.2.val, l.1.2)

theorem height_cellBase (s : Bool) :
    height (cellBase s : Fin d → ZMod 0) = if s then 1 else 0 := by
  cases s
  · exact map_zero _
  · exact height_single 0

omit [NeZero d] in
theorem height_even (v : evenVectors d) : (height v.val : ZMod 2) = 0 := by
  rw [← hypercubicParity_eq_height]
  exact v.property

theorem bijective_cellLink : Function.Bijective (cellLink (d := d)) := by
  have h2 : ∀ (s : Bool) (v : evenVectors d),
      (height (cellBase s + v.val) : ZMod 2) = if s then 1 else 0 := fun s v ↦ by
    rw [map_add, Int.cast_add, height_even, add_zero, height_cellBase]
    cases s <;> simp
  refine ⟨fun l l' h ↦ ?_, fun l ↦ ?_⟩
  · obtain ⟨⟨s, μ⟩, v⟩ := l
    obtain ⟨⟨s', μ'⟩, v'⟩ := l'
    obtain ⟨h1, h3⟩ := Prod.ext_iff.1 h
    change cellBase s + v.val = cellBase s' + v'.val at h1
    change μ = μ' at h3
    have h4 := (h2 s v).symm.trans ((congrArg (fun w ↦ (height w : ZMod 2)) h1).trans (h2 s' v'))
    have h5 : s = s' := by cases s <;> cases s' <;> simp_all
    subst h5 h3
    rw [Subtype.ext (add_left_cancel h1)]
  · obtain ⟨x, μ⟩ := l
    have h3 : ∀ s : Bool, (height x : ZMod 2) = (if s then 1 else 0) → x - cellBase s ∈
        evenVectors d := fun s hs ↦ by
      change hypercubicParity _ _ = 0
      rw [hypercubicParity_eq_height, map_sub, Int.cast_sub, hs, height_cellBase]
      cases s <;> simp
    have h4 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases h4 (height x : ZMod 2) with h5 | h5
    · exact ⟨((false, μ), ⟨_, h3 false (by simpa using h5)⟩),
        Prod.ext (add_sub_cancel _ _) rfl⟩
    · exact ⟨((true, μ), ⟨_, h3 true (by simpa using h5)⟩), Prod.ext (add_sub_cancel _ _) rfl⟩

/-- The end of a link of the cell in the even sublattice. -/
def evenEnd (q : Bool × Fin d) : Fin d → ZMod 0 :=
  if q.1 then Pi.single 0 1 + Pi.single q.2 1 else 0

/-- The end of a link of the cell in the odd sublattice. -/
def oddEnd (q : Bool × Fin d) : Fin d → ZMod 0 :=
  if q.1 then Pi.single 0 1 else Pi.single q.2 1

theorem height_evenEnd (q : Bool × Fin d) : height (evenEnd q) = if q.1 then 2 else 0 := by
  rw [evenEnd]
  split_ifs
  · rw [map_add, height_single, height_single]
    rfl
  · exact map_zero _

theorem height_oddEnd (q : Bool × Fin d) : height (oddEnd q) = 1 := by
  rw [oddEnd]
  split_ifs <;> exact height_single _

/-- **The number of the common vertices** of a link of the cell and of a link. -/
theorem commonEnds_cellLink (c : ZMod 2) (q q' : Bool × Fin d) (v : evenVectors d) :
    commonEnds (hypercubicTorus 0 d) (staggering (dvd_zero 2) c) (cellLink (q, 0))
      (cellLink (q', v)) = (if evenEnd q = evenEnd q' + v.val then 1 else 0) +
        if oddEnd q = oddEnd q' + v.val then 1 else 0 := by
  have hs : ∀ (q : Bool × Fin d) (v : evenVectors d),
      staggering (dvd_zero 2) c (cellLink (q, v)).1 = decide ((if q.1 then 1 else 0) = c) :=
    fun q v ↦ by
      rw [staggering, hypercubicParity_eq_height]
      change decide ((height (cellBase q.1 + v.val) : ZMod 2) = c) = _
      rw [map_add, Int.cast_add, height_even, add_zero, height_cellBase]
      cases q.1 <;> simp
  have hends : ∀ (q : Bool × Fin d) (v : evenVectors d),
      (fullEnd (hypercubicTorus 0 d) (staggering (dvd_zero 2) c) (cellLink (q, v)) =
          if c = 0 then evenEnd q + v.val else oddEnd q + v.val) ∧
        freeEnd (hypercubicTorus 0 d) (staggering (dvd_zero 2) c) (cellLink (q, v)) =
          if c = 0 then oddEnd q + v.val else evenEnd q + v.val := fun q v ↦ by
    have h4 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    obtain ⟨s, μ⟩ := q
    change (if staggering (dvd_zero 2) c (cellLink ((s, μ), v)).1 then _ else _) = _ ∧
      (if staggering (dvd_zero 2) c (cellLink ((s, μ), v)).1 then _ else _) = _
    rw [hs]
    rcases h4 c with rfl | rfl <;> cases s <;>
      simp [evenEnd, oddEnd, cellLink, cellBase, add_right_comm, add_comm (Pi.single μ 1) v.val]
  rw [commonEnds, (hends q 0).1, (hends q 0).2, (hends q' v).1, (hends q' v).2]
  have h0 : ((0 : evenVectors d) : Fin d → ZMod 0) = 0 := rfl
  by_cases hc : c = 0
  · simp only [hc, ite_true, h0, add_zero]
  · simp only [hc, ite_false, h0, add_zero]
    exact add_comm _ _

/-! ### The Bloch matrix of the second order -/

variable (d) in
/-- The momentum `(π / 2, …, π / 2)` on the even vectors. -/
def evenAngle : evenVectors d →+ ℝ :=
  (AddMonoidHom.mulLeft (Real.pi / 2)).comp
    ((Int.castAddHom ℝ).comp (height.comp (evenVectors d).subtype))

omit [NeZero d] in
theorem evenAngle_apply (v : evenVectors d) : evenAngle d v = Real.pi / 2 * height v.val := rfl

variable (d) in
/-- The matrix elements of the second order between a link of the cell and a link:
`g δ_{l l'} + h k(l, l')`. -/
def hoppingKernel (g h : ℝ) (q q' : Bool × Fin d) (v : evenVectors d) : ℂ :=
  (g : ℂ) * (if q = q' ∧ v = 0 then 1 else 0) +
    h * ((if evenEnd q = evenEnd q' + v.val then 1 else 0) +
      if oddEnd q = oddEnd q' + v.val then 1 else 0)

/-- The sign of a link of the cell at the momentum `(π / 2, …, π / 2)`. -/
def cellSign (q : Bool × Fin d) : ℝ := if q.1 then -1 else 1

omit [NeZero d] in
/-- A sum with one term. -/
theorem hasSum_ite_eq_add {x y : Fin d → ZMod 0} (hxy : x - y ∈ evenVectors d)
    (f : evenVectors d → ℂ) :
    HasSum (fun v : evenVectors d ↦ (if x = y + v.val then 1 else 0) * f v) (f ⟨x - y, hxy⟩) := by
  have h1 : ∀ v : evenVectors d, v ≠ ⟨x - y, hxy⟩ → (if x = y + v.val then 1 else 0) * f v = 0 :=
    fun v hv ↦ by
      rw [ite_eq_right, zero_mul]
      rintro rfl
      exact hv (Subtype.ext (add_sub_cancel_left _ _).symm)
  have h2 := hasSum_single (f := fun v : evenVectors d ↦ (if x = y + v.val then 1 else 0) * f v)
    ⟨x - y, hxy⟩ h1
  rwa [ite_eq_left (add_sub_cancel y x).symm, one_mul] at h2

theorem evenEnd_sub_mem (q q' : Bool × Fin d) : evenEnd q - evenEnd q' ∈ evenVectors d := by
  change hypercubicParity _ _ = 0
  rw [hypercubicParity_eq_height, map_sub, height_evenEnd, height_evenEnd]
  cases q.1 <;> cases q'.1 <;> decide

theorem oddEnd_sub_mem (q q' : Bool × Fin d) : oddEnd q - oddEnd q' ∈ evenVectors d := by
  change hypercubicParity _ _ = 0
  rw [hypercubicParity_eq_height, map_sub, height_oddEnd, height_oddEnd]
  decide

/-- **The Bloch matrix of the second order.** -/
theorem hasSum_hoppingKernel (g h s : ℝ) (q q' : Bool × Fin d) :
    HasSum (fun v ↦ hoppingKernel d g h q q' v * planeWave (evenAngle d) s v)
      (g * (if q = q' then 1 else 0) +
        h * (planeWave (evenAngle d) s ⟨_, evenEnd_sub_mem q q'⟩ +
          planeWave (evenAngle d) s ⟨_, oddEnd_sub_mem q q'⟩)) := by
  have h1 : HasSum (fun v : evenVectors d ↦ (if q = q' ∧ v = 0 then (1 : ℂ) else 0) *
      planeWave (evenAngle d) s v) (if q = q' then 1 else 0) := by
    have h2 := hasSum_single (f := fun v : evenVectors d ↦
      (if q = q' ∧ v = 0 then (1 : ℂ) else 0) * planeWave (evenAngle d) s v) 0 fun v hv ↦ by
        rw [ite_eq_right fun h' ↦ hv h'.2, zero_mul]
    simpa [planeWave] using h2
  have h2 := (h1.mul_left (g : ℂ)).add (((hasSum_ite_eq_add (evenEnd_sub_mem q q')
    (planeWave (evenAngle d) s)).add (hasSum_ite_eq_add (oddEnd_sub_mem q q')
      (planeWave (evenAngle d) s))).mul_left (h : ℂ))
  refine h2.congr_fun fun v ↦ ?_
  rw [hoppingKernel]
  ring

theorem planeWave_evenEnd (q q' : Bool × Fin d) :
    planeWave (evenAngle d) 1 ⟨_, evenEnd_sub_mem q q'⟩ = cellSign q * cellSign q' := by
  rw [planeWave, evenAngle_apply, map_sub, height_evenEnd, height_evenEnd, cellSign, cellSign]
  cases q.1 <;> cases q'.1 <;> simp

theorem planeWave_oddEnd (s : ℝ) (q q' : Bool × Fin d) :
    planeWave (evenAngle d) s ⟨_, oddEnd_sub_mem q q'⟩ = 1 := by
  rw [planeWave, evenAngle_apply, map_sub, height_oddEnd, height_oddEnd]
  simp

/-! ### The quadratic forms -/

/-- The quadratic form of a matrix of rank one. -/
theorem dotProduct_mulVec_rankOne {Q : Type*} [Fintype Q] (u : Q → ℝ) (a : Q → ℂ) :
    star a ⬝ᵥ (Matrix.of fun q q' ↦ ((u q : ℂ) * u q')) *ᵥ a =
      ((‖∑ q, (u q : ℂ) * a q‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : ((‖∑ q, (u q : ℂ) * a q‖ ^ 2 : ℝ) : ℂ) =
      (starRingEnd ℂ) (∑ q, (u q : ℂ) * a q) * ∑ q, (u q : ℂ) * a q := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  rw [h1, map_sum, Finset.sum_mul, dotProduct]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, map_mul, Complex.conj_ofReal, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q' _ ↦ ?_
  simp only [Matrix.of_apply, Pi.star_apply, Complex.star_def]
  ring

/-- The quadratic form of a matrix with small elements. -/
theorem norm_dotProduct_mulVec_le {Q : Type*} [Fintype Q] {M : Matrix Q Q ℂ} {η : ℝ}
    (hM : ∀ q q', ‖M q q'‖ ≤ η) (hη : 0 ≤ η) (a : Q → ℂ) :
    ‖star a ⬝ᵥ M *ᵥ a‖ ≤ η * (Fintype.card Q * ∑ q, ‖a q‖ ^ 2) := by
  have h1 : ‖star a ⬝ᵥ M *ᵥ a‖ ≤ ∑ q, ‖a q‖ * ∑ q', η * ‖a q'‖ := by
    refine norm_sum_le_of_le _ fun q _ ↦ ?_
    rw [norm_mul, Pi.star_apply, norm_star]
    gcongr
    refine norm_sum_le_of_le _ fun q' _ ↦ ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM q q') (norm_nonneg _)
  refine h1.trans ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun q ↦ ‖a q‖)
  rw [Finset.card_univ] at h2
  calc _ = η * (∑ q, ‖a q‖) ^ 2 := by ring
    _ ≤ _ := by gcongr

omit [NeZero d] in
/-- **The sums over the two kinds of links of the cell.** -/
theorem norm_sum_sq_add_le (a : Bool × Fin d → ℂ) :
    ‖∑ q, (cellSign q : ℂ) * a q‖ ^ 2 + ‖∑ q, ((1 : ℝ) : ℂ) * a q‖ ^ 2 ≤
      2 * d * ∑ q, ‖a q‖ ^ 2 := by
  have h1 : ∀ s : Bool, ‖∑ μ, a (s, μ)‖ ^ 2 ≤ d * ∑ μ, ‖a (s, μ)‖ ^ 2 := fun s ↦ by
    have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun μ : Fin d ↦ ‖a (s, μ)‖)
    rw [Finset.card_univ, Fintype.card_fin] at h2
    refine le_trans ?_ h2
    gcongr
    exact norm_sum_le _ _
  have h3 : ∑ q, (cellSign q : ℂ) * a q = ∑ μ, a (false, μ) - ∑ μ, a (true, μ) := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp [cellSign, Finset.sum_neg_distrib]
    ring
  have h4 : ∑ q, ((1 : ℝ) : ℂ) * a q = ∑ μ, a (false, μ) + ∑ μ, a (true, μ) := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Complex.ofReal_one, one_mul]
    exact add_comm _ _
  have h5 := parallelogram_law_with_norm ℝ (∑ μ, a (false, μ)) (∑ μ, a (true, μ))
  rw [h3, h4, Fintype.sum_prod_type, Fintype.sum_bool]
  nlinarith [h1 false, h1 true]

/-- The Bloch matrices of a kernel close to that of the second order. -/
theorem norm_frameBlochMatrix_sub_le {p : (Bool × Fin d) → (Bool × Fin d) → evenVectors d → ℂ}
    {g h η : ℝ} (hN : Summable fun v : evenVectors d ↦ Real.exp (-(1 / 8 * (cubeNorm v.val : ℝ))))
    (hp : ∀ q q' v, ‖p q q' v - hoppingKernel d g h q q' v‖ ≤
      η * Real.exp (-(1 / 8 * (cubeNorm v.val : ℝ)))) (s : ℝ) (q q' : Bool × Fin d) :
    ‖(frameBlochMatrix p (evenAngle d) s -
      frameBlochMatrix (hoppingKernel d g h) (evenAngle d) s) q q'‖ ≤
      η * ∑' v : evenVectors d, Real.exp (-(1 / 8 * (cubeNorm v.val : ℝ))) := by
  have h1 : Summable fun v ↦ (p q q' v - hoppingKernel d g h q q' v) *
      planeWave (evenAngle d) s v := Summable.of_norm_bounded (hN.mul_left η) fun v ↦ by
    rw [norm_mul, norm_planeWave, mul_one]
    exact hp q q' v
  have h2 := h1.hasSum.add (hasSum_hoppingKernel g h s q q')
  have h3 : frameBlochMatrix p (evenAngle d) s q q' =
      ∑' v, (p q q' v - hoppingKernel d g h q q' v) * planeWave (evenAngle d) s v +
        frameBlochMatrix (hoppingKernel d g h) (evenAngle d) s q q' := by
    rw [show frameBlochMatrix (hoppingKernel d g h) (evenAngle d) s q q' = _ from
      (hasSum_hoppingKernel g h s q q').tsum_eq, ← h2.tsum_eq]
    refine tsum_congr fun v ↦ ?_
    ring
  rw [Matrix.sub_apply, h3, add_sub_cancel_right, ← tsum_mul_left]
  refine tsum_of_norm_bounded (hN.mul_left η).hasSum fun v ↦ ?_
  rw [norm_mul, norm_planeWave, mul_one]
  exact hp q q' v

/-- **The form at the momentum zero**, for equal amplitudes: `2 d (g + 4 d h)`. -/
theorem form_hoppingKernel_zero (g h : ℝ) :
    star (1 : Bool × Fin d → ℂ) ⬝ᵥ frameBlochMatrix (hoppingKernel d g h) (evenAngle d) 0 *ᵥ 1 =
      ((2 * d * (g + 4 * d * h) : ℝ) : ℂ) := by
  have h1 : frameBlochMatrix (hoppingKernel d g h) (evenAngle d) 0 =
      (g : ℂ) • 1 + ((2 * h : ℝ) : ℂ) • Matrix.of fun _ _ ↦ ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) := by
    ext q q'
    refine (hasSum_hoppingKernel g h 0 q q').tsum_eq.trans ?_
    simp [planeWave, Matrix.one_apply]
    ring
  have h2 : Fintype.card (Bool × Fin d) = 2 * d := by simp
  rw [h1, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_smul, dotProduct_smul, dotProduct_mulVec_rankOne fun _ ↦ 1]
  simp [dotProduct]
  ring

/-- **The form at the momentum `(π / 2, …, π / 2)`.** -/
theorem form_hoppingKernel_one (g h : ℝ) (a : Bool × Fin d → ℂ) :
    star a ⬝ᵥ frameBlochMatrix (hoppingKernel d g h) (evenAngle d) 1 *ᵥ a =
      ((g * ∑ q, ‖a q‖ ^ 2 + h * (‖∑ q, (cellSign q : ℂ) * a q‖ ^ 2 +
        ‖∑ q, ((1 : ℝ) : ℂ) * a q‖ ^ 2) : ℝ) : ℂ) := by
  have h1 : frameBlochMatrix (hoppingKernel d g h) (evenAngle d) 1 =
      (g : ℂ) • 1 + (h : ℂ) • ((Matrix.of fun q q' ↦ ((cellSign q : ℂ) * cellSign q')) +
        Matrix.of fun _ _ ↦ ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) := by
    ext q q'
    refine (hasSum_hoppingKernel g h 1 q q').tsum_eq.trans ?_
    rw [planeWave_evenEnd, planeWave_oddEnd]
    simp [Matrix.one_apply, mul_add]
  have h2 : star a ⬝ᵥ a = ((∑ q, ‖a q‖ ^ 2 : ℝ) : ℂ) := by
    rw [dotProduct, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq]
  rw [h1, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_smul, dotProduct_smul, Matrix.one_mulVec, h2, Matrix.add_mulVec, dotProduct_add,
    dotProduct_mulVec_rankOne, dotProduct_mulVec_rankOne fun _ ↦ 1]
  push_cast
  simp only [smul_eq_mul]

/-! ### The frame -/

variable (d) in
/-- The sum of `e^{-|v| / 8}` over the links of `ℤ^d`. -/
def latticeLinkMass : ℝ := d * ∑' v : Fin d → ZMod 0, Real.exp (-(1 / 8 * (cubeNorm v : ℝ)))

omit [NeZero d] in
theorem latticeLinkMass_nonneg : 0 ≤ latticeLinkMass d :=
  mul_nonneg (Nat.cast_nonneg d) (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)

omit [NeZero d] in
theorem summable_exp_cubeNorm_even {ν : ℝ} (hν : 0 < ν) :
    Summable fun v : evenVectors d ↦ Real.exp (-(ν * (cubeNorm v.val : ℝ))) :=
  (summable_exp_cubeNorm hν).comp_injective Subtype.val_injective

omit [NeZero d] in
theorem mul_tsum_even_le : d * ∑' v : evenVectors d, Real.exp (-(1 / 8 * (cubeNorm v.val : ℝ))) ≤
    latticeLinkMass d := by
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
  exact (summable_exp_cubeNorm_even (by norm_num)).tsum_le_tsum_of_inj Subtype.val
    Subtype.val_injective (fun _ _ ↦ (Real.exp_pos _).le) (fun _ ↦ le_rfl)
    (summable_exp_cubeNorm (by norm_num))

omit [NeZero d] in
/-- **The lower bound of a frame** that is almost orthogonal. -/
theorem mul_sum_sq_le_norm_sum_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {F : (Fin d → ZMod 0) × Fin d → E} {z ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ l l', ‖⟪F l, F l'⟫_ℂ - if l = l' then (z : ℂ) else 0‖ ≤
      ε * Real.exp (-(1 / 8 * (cubeNorm (l'.1 - l.1) : ℝ))))
    (s : Finset ((Fin d → ZMod 0) × Fin d)) (c : (Fin d → ZMod 0) × Fin d → ℂ) :
    (z - ε * latticeLinkMass d) * ∑ l ∈ s, ‖c l‖ ^ 2 ≤ ‖∑ l ∈ s, c l • F l‖ ^ 2 := by
  classical
  set w : (Fin d → ZMod 0) × Fin d → (Fin d → ZMod 0) × Fin d → ℝ := fun l l' ↦
    Real.exp (-(1 / 8 * (cubeNorm (l'.1 - l.1) : ℝ))) with hw
  have hsym : ∀ l l', w l l' = w l' l := fun l l' ↦ by
    simp only [hw]
    rw [← neg_sub, cubeNorm_neg]
  have hrow : ∀ l, ∑ l' ∈ s, w l l' ≤ latticeLinkMass d := fun l ↦ by
    have h1 : HasSum (fun q : Fin d × (Fin d → ZMod 0) ↦ w l (q.2, q.1)) (latticeLinkMass d) := by
      have h2 := hasSum_prod_of_fintype (Q := Fin d) (Λ := Fin d → ZMod 0)
        (f := fun q ↦ w l (q.2, q.1)) (g := fun _ ↦ ∑' v : Fin d → ZMod 0,
          Real.exp (-(1 / 8 * (cubeNorm v : ℝ)))) fun _ ↦
            (Equiv.subRight l.1).hasSum_iff.2 (summable_exp_cubeNorm (by norm_num)).hasSum
      rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 : HasSum (w l) (latticeLinkMass d) :=
      (Equiv.prodComm (Fin d) (Fin d → ZMod 0)).hasSum_iff.1 h1
    exact sum_le_hasSum s (fun _ _ ↦ (Real.exp_pos _).le) h3
  have h1 : ((‖∑ l ∈ s, c l • F l‖ ^ 2 : ℝ) : ℂ) = ∑ l ∈ s, ∑ l' ∈ s,
      (starRingEnd ℂ) (c l) * c l' * ⟪F l, F l'⟫_ℂ := by
    have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ l ∈ s, c l • F l)
    push_cast
    refine h2.symm.trans ?_
    rw [sum_inner]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    rw [inner_smul_left, inner_smul_right]
    ring
  have h2 : ∑ l ∈ s, ∑ l' ∈ s, (starRingEnd ℂ) (c l) * c l' * (if l = l' then (z : ℂ) else 0) =
      ((z * ∑ l ∈ s, ‖c l‖ ^ 2 : ℝ) : ℂ) := by
    rw [Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq s l, ite_eq_left hl, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have h3 : ‖((‖∑ l ∈ s, c l • F l‖ ^ 2 - z * ∑ l ∈ s, ‖c l‖ ^ 2 : ℝ) : ℂ)‖ ≤
      ε * latticeLinkMass d * ∑ l ∈ s, ‖c l‖ ^ 2 := by
    rw [Complex.ofReal_sub, h1, ← h2, ← Finset.sum_sub_distrib]
    have h4 : ∑ l ∈ s, ∑ l' ∈ s, ‖c l‖ * ‖c l'‖ * (ε * w l l') ≤
        ∑ l ∈ s, ∑ l' ∈ s, (‖c l‖ ^ 2 / 2 * (ε * w l l') + ‖c l'‖ ^ 2 / 2 * (ε * w l' l)) := by
      refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun l' _ ↦ ?_
      rw [hsym l' l, ← add_mul]
      have h5 : 0 ≤ ε * w l l' := mul_nonneg hε (Real.exp_pos _).le
      have h6 := two_mul_le_add_sq ‖c l‖ ‖c l'‖
      exact mul_le_mul_of_nonneg_right (by linarith) h5
    have h5 : ∑ l ∈ s, ∑ l' ∈ s, ‖c l‖ ^ 2 / 2 * (ε * w l l') ≤
        ε * latticeLinkMass d * ∑ l ∈ s, ‖c l‖ ^ 2 / 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum, mul_comm]
      gcongr
      exact hrow l
    refine (norm_sum_le_of_le (f := fun l ↦ _) (n := fun l ↦ ∑ l' ∈ s, ‖c l‖ * ‖c l'‖ *
      (ε * w l l')) _ fun l _ ↦ ?_).trans (h4.trans ?_)
    · rw [← Finset.sum_sub_distrib]
      refine norm_sum_le_of_le _ fun l' _ ↦ ?_
      rw [← mul_sub, norm_mul, norm_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_left (h l l') (by positivity)
    · simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun l l' ↦ ‖c l'‖ ^ 2 / 2 * (ε * w l' l))]
      rw [← Finset.sum_div] at h5
      linarith
  rw [Complex.norm_real, Real.norm_eq_abs] at h3
  have h4 := (abs_le.1 h3).1
  linarith

/-! ### The kernel -/

/-- The decay of the kernel of the second order. -/
theorem exists_hoppingKernel_le (g h : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q q' : Bool × Fin d) v,
    ‖hoppingKernel d g h q q' v‖ ≤ C * Real.exp (-(1 / 8 * (cubeNorm v.val : ℝ))) := by
  have h1 : ∀ (x y : Fin d → ZMod 0) (v : evenVectors d), ‖(if x = y + v.val then 1 else 0 : ℂ)‖ ≤
      Real.exp (1 / 8 * (cubeNorm (x - y) : ℝ)) * Real.exp (-(1 / 8 * (cubeNorm v.val : ℝ))) :=
    fun x y v ↦ by
      rw [← Real.exp_add]
      split_ifs with hx
      · rw [hx, add_sub_cancel_left, add_neg_cancel, Real.exp_zero, norm_one]
      · rw [norm_zero]
        exact (Real.exp_pos _).le
  set A : Bool × Fin d → Bool × Fin d → ℝ := fun q q' ↦ |g| + |h| *
    (Real.exp (1 / 8 * (cubeNorm (evenEnd q - evenEnd q') : ℝ)) +
      Real.exp (1 / 8 * (cubeNorm (oddEnd q - oddEnd q') : ℝ))) with hA
  have hA0 : ∀ q q', 0 ≤ A q q' := fun q q' ↦ by positivity
  refine ⟨∑ q, ∑ q', A q q', Finset.sum_nonneg fun q _ ↦ Finset.sum_nonneg fun q' _ ↦ hA0 q q',
    fun q q' v ↦ ?_⟩
  have h2 : A q q' ≤ ∑ q, ∑ q', A q q' :=
    (Finset.single_le_sum (f := fun q' ↦ A q q') (fun q' _ ↦ hA0 q q') (Finset.mem_univ q')).trans
      (Finset.single_le_sum (f := fun q ↦ ∑ q', A q q') (fun q _ ↦ Finset.sum_nonneg fun q' _ ↦
        hA0 q q') (Finset.mem_univ q))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
  have h3 : ‖(if q = q' ∧ v = 0 then 1 else 0 : ℂ)‖ ≤
      Real.exp (-(1 / 8 * (cubeNorm v.val : ℝ))) := by
    split_ifs with hv
    · have h0 : cubeNorm (0 : Fin d → ZMod 0) = 0 :=
        Nat.le_zero.1 (cubeNorm_le_iff.2 fun i ↦ by simp)
      rw [hv.2, show ((0 : evenVectors d) : Fin d → ZMod 0) = 0 from rfl, h0]
      simp
    · rw [norm_zero]
      exact (Real.exp_pos _).le
  rw [hoppingKernel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have h4 := (norm_add_le _ _).trans (add_le_add (h1 (evenEnd q) (evenEnd q') v)
    (h1 (oddEnd q) (oddEnd q') v))
  have h5 := add_le_add (mul_le_mul_of_nonneg_left h3 (abs_nonneg g))
    (mul_le_mul_of_nonneg_left h4 (abs_nonneg h))
  refine h5.trans (le_of_eq ?_)
  rw [hA]
  ring

/-- The distance from a link of the cell to a link, and the translation. -/
theorem exp_cellBase_le (q q' : Bool × Fin d) (v : evenVectors d) :
    Real.exp (-(1 / 8 * (cubeNorm ((cellLink (q', v)).1 - (cellLink (q, 0)).1) : ℝ))) ≤
      2 * Real.exp (-(1 / 8 * (cubeNorm v.val : ℝ))) := by
  have h0 : cubeNorm (0 : Fin d → ZMod 0) = 0 := Nat.le_zero.1 (cubeNorm_le_iff.2 fun i ↦ by simp)
  have h1 : cubeNorm (Pi.single 0 1 : Fin d → ZMod 0) ≤ 1 :=
    cubeNorm_le_iff.2 fun i ↦ natAbs_valMinAbs_single_le 0 i
  have h2 : cubeNorm (cellBase q.1 - cellBase q'.1 : Fin d → ZMod 0) ≤ 1 := by
    cases q.1 <;> cases q'.1 <;> simp only [cellBase, Bool.false_eq_true, ite_false, ite_true]
    · rw [sub_zero, h0]; exact zero_le_one
    · rwa [zero_sub, cubeNorm_neg]
    · rwa [sub_zero]
    · rw [sub_self, h0]; exact zero_le_one
  have h3 := cubeNorm_add_le ((cellLink (q', v)).1 - (cellLink (q, 0)).1)
    (cellBase q.1 - cellBase q'.1)
  have h4 : (cellLink (q', v)).1 - (cellLink (q, 0)).1 + (cellBase q.1 - cellBase q'.1) =
      v.val := by
    change cellBase q'.1 + v.val - (cellBase q.1 + 0) + _ = _
    abel
  rw [h4] at h3
  have h5 : (cubeNorm v.val : ℝ) ≤
      cubeNorm ((cellLink (q', v)).1 - (cellLink (q, 0)).1) + 1 := by
    exact_mod_cast h3.trans (Nat.add_le_add_left h2 _)
  have h6 : Real.exp (1 / 8) ≤ 2 := by
    have := Real.exp_one_lt_d9
    have h7 : Real.exp (1 / 8) ^ 8 = Real.exp 1 := by
      rw [← Real.exp_natCast_mul]; norm_num
    by_contra! h8
    have h9 : (2 : ℝ) ^ 8 < Real.exp (1 / 8) ^ 8 := by gcongr
    rw [h7] at h9
    norm_num at h9
    linarith
  calc _ ≤ Real.exp (1 / 8 + -(1 / 8 * (cubeNorm v.val : ℝ))) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (1 / 8) * Real.exp (-(1 / 8 * (cubeNorm v.val : ℝ))) := Real.exp_add _ _
    _ ≤ _ := by gcongr

/-! ### The band -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The Bloch matrices of a kernel close to that of the second order, at the two momenta. -/
theorem form_signs {p : (Bool × Fin d) → (Bool × Fin d) → evenVectors d → ℂ} {g h η : ℝ}
    (hη : 0 ≤ η) (hh : 0 ≤ h)
    (hp : ∀ q q' v, ‖p q q' v - hoppingKernel d g h q q' v‖ ≤
      η * Real.exp (-(1 / 8 * (cubeNorm v.val : ℝ))))
    (h0 : 2 * η * latticeLinkMass d < g + 4 * d * h)
    (h1 : g + 2 * d * h + 2 * η * latticeLinkMass d ≤ 0) :
    0 < (star (1 : Bool × Fin d → ℂ) ⬝ᵥ frameBlochMatrix p (evenAngle d) 0 *ᵥ 1).re ∧
      ∀ a, (star a ⬝ᵥ frameBlochMatrix p (evenAngle d) 1 *ᵥ a).re ≤ 0 := by
  have hN := summable_exp_cubeNorm_even (d := d) (ν := 1 / 8) (by norm_num)
  set S := ∑' v : evenVectors d, Real.exp (-(1 / 8 * (cubeNorm v.val : ℝ))) with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hSm : d * S ≤ latticeLinkMass d := mul_tsum_even_le
  have hcard : (Fintype.card (Bool × Fin d) : ℝ) = 2 * d := by simp
  have key : ∀ (s : ℝ) (a : Bool × Fin d → ℂ),
      |(star a ⬝ᵥ frameBlochMatrix p (evenAngle d) s *ᵥ a).re -
        (star a ⬝ᵥ frameBlochMatrix (hoppingKernel d g h) (evenAngle d) s *ᵥ a).re| ≤
          2 * η * latticeLinkMass d * ∑ q, ‖a q‖ ^ 2 := fun s a ↦ by
    have h2 := norm_dotProduct_mulVec_le (norm_frameBlochMatrix_sub_le hN hp s)
      (mul_nonneg hη hS0) a
    rw [Matrix.sub_mulVec, dotProduct_sub, hcard] at h2
    rw [← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans (h2.trans ?_)
    have h3 : 0 ≤ ∑ q, ‖a q‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ by positivity
    calc η * S * (2 * d * ∑ q, ‖a q‖ ^ 2) = 2 * η * (d * S) * ∑ q, ‖a q‖ ^ 2 := by ring
      _ ≤ _ := by gcongr
  constructor
  · have h2 := (abs_le.1 (key 0 1)).1
    rw [form_hoppingKernel_zero, Complex.ofReal_re] at h2
    have h3 : ∑ q : Bool × Fin d, ‖(1 : Bool × Fin d → ℂ) q‖ ^ 2 = 2 * d := by simp
    rw [h3] at h2
    nlinarith
  · intro a
    have h2 := (abs_le.1 (key 1 a)).2
    rw [form_hoppingKernel_one, Complex.ofReal_re] at h2
    have h3 : 0 ≤ ∑ q, ‖a q‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ by positivity
    have h4 := mul_le_mul_of_nonneg_left (norm_sum_sq_add_le a) hh
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h1 h3]

omit [CompleteSpace E] in
/-- The matrix elements of `H - e` in the frame are close to those of the second order. -/
theorem norm_inner_sub_hoppingKernel_le {F Y : (Fin d → ZMod 0) × Fin d → E} {c : ZMod 2}
    {z h σ lam ε₁ ε₂ e : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (h1 : ∀ l l', ‖⟪F l, F l'⟫_ℂ - if l = l' then (z : ℂ) else 0‖ ≤
      ε₁ * Real.exp (-(1 / 8 * (cubeNorm (l'.1 - l.1) : ℝ))))
    (h2 : ∀ l l', ‖⟪F l, Y l' - (lam : ℂ) • F l'⟫_ℂ - z * (h * (commonEnds (hypercubicTorus 0 d)
        (staggering (dvd_zero 2) c) l l' : ℂ) + if l = l' then (σ : ℂ) else 0)‖ ≤
      ε₂ * Real.exp (-(1 / 8 * (cubeNorm (l'.1 - l.1) : ℝ)))) (q q' : Bool × Fin d)
    (v : evenVectors d) :
    ‖⟪F (cellLink (q, 0)), Y (cellLink (q', v)) - (e : ℂ) • F (cellLink (q', v))⟫_ℂ -
        hoppingKernel d (z * (lam + σ - e)) (z * h) q q' v‖ ≤
      2 * (ε₂ + |e - lam| * ε₁) * Real.exp (-(1 / 8 * (cubeNorm v.val : ℝ))) := by
  have hl : cellLink (q, 0) = cellLink (q', v) ↔ q = q' ∧ v = 0 := by
    rw [bijective_cellLink.1.eq_iff, Prod.mk.injEq, eq_comm (a := (0 : evenVectors d))]
  have h3 := h2 (cellLink (q, 0)) (cellLink (q', v))
  have h4 := h1 (cellLink (q, 0)) (cellLink (q', v))
  rw [commonEnds_cellLink] at h3
  simp only [hl] at h3 h4
  have h5 : ⟪F (cellLink (q, 0)), Y (cellLink (q', v)) -
      (e : ℂ) • F (cellLink (q', v))⟫_ℂ - hoppingKernel d (z * (lam + σ - e)) (z * h) q q' v =
      (⟪F (cellLink (q, 0)), Y (cellLink (q', v)) - (lam : ℂ) • F (cellLink (q', v))⟫_ℂ -
        z * (h * (((if evenEnd q = evenEnd q' + v.val then 1 else 0) +
          if oddEnd q = oddEnd q' + v.val then 1 else 0 : ℝ) : ℂ) +
            if q = q' ∧ v = 0 then (σ : ℂ) else 0)) -
      ((e - lam : ℝ) : ℂ) * (⟪F (cellLink (q, 0)), F (cellLink (q', v))⟫_ℂ -
        if q = q' ∧ v = 0 then (z : ℂ) else 0) := by
    simp only [hoppingKernel, inner_sub_right, inner_smul_right]
    split_ifs <;> push_cast <;> ring
  rw [h5]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (add_le_add h3 (mul_le_mul_of_nonneg_left h4 (abs_nonneg _))).trans ?_
  calc _ = (ε₂ + |e - lam| * ε₁) *
        Real.exp (-(1 / 8 * (cubeNorm ((cellLink (q', v)).1 - (cellLink (q, 0)).1) : ℝ))) := by
        ring
    _ ≤ (ε₂ + |e - lam| * ε₁) * (2 * Real.exp (-(1 / 8 * (cubeNorm v.val : ℝ)))) := by
        gcongr
        exact exp_cellBase_le q q' v
    _ = _ := by ring

/-- **The band of a hopping particle.** See the description of the file. The energies `e` of an
interval, of the length `2 d h` up to the errors, are in the spectrum of the generator. -/
theorem mem_spectrumSet_of_linkHopping {U : UnitaryFlow E} {F Y : (Fin d → ZMod 0) × Fin d → E}
    (hFY : ∀ l, (F l, Y l) ∈ U.generator.graph)
    (hYS : ∀ l, Y l ∈ closure (Submodule.span ℂ (Set.range F) : Set E))
    (hW : ∀ v : Fin d → ZMod 0, hypercubicParity (dvd_zero 2) v = 0 → ∃ W : E ≃ₗᵢ[ℂ] E,
      (∀ t x, W (U t x) = U t (W x)) ∧ ∀ l, W (F l) = F (torusLinkShift v l))
    {c : ZMod 2} {z h σ lam ε₁ ε₂ e : ℝ} (hz : 0 < z) (hh : 0 ≤ h) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (h1 : ∀ l l', ‖⟪F l, F l'⟫_ℂ - if l = l' then (z : ℂ) else 0‖ ≤
      ε₁ * Real.exp (-(1 / 8 * (cubeNorm (l'.1 - l.1) : ℝ))))
    (h2 : ∀ l l', ‖⟪F l, Y l' - (lam : ℂ) • F l'⟫_ℂ - z * (h * (commonEnds (hypercubicTorus 0 d)
        (staggering (dvd_zero 2) c) l l' : ℂ) + if l = l' then (σ : ℂ) else 0)‖ ≤
      ε₂ * Real.exp (-(1 / 8 * (cubeNorm (l'.1 - l.1) : ℝ))))
    (hsmall : ε₁ * latticeLinkMass d < z)
    (he₁ : 4 * (ε₂ + |e - lam| * ε₁) * latticeLinkMass d ≤ z * (e - (lam + σ + 2 * d * h)))
    (he₂ : 4 * (ε₂ + |e - lam| * ε₁) * latticeLinkMass d < z * (lam + σ + 4 * d * h - e)) :
    (e : ℂ) ∈ spectrumSet U.generator := by
  classical
  have hshift : ∀ (q : Bool × Fin d) (u v : evenVectors d),
      cellLink (q, v + u) = torusLinkShift u.val (cellLink (q, v)) := fun q u v ↦
    Prod.ext (add_assoc _ _ _).symm rfl
  -- the translations
  have hWY : ∀ (v : evenVectors d), ∃ W : E ≃ₗᵢ[ℂ] E, ∀ q u, W (F (cellLink (q, u))) =
      F (cellLink (q, u + v)) ∧ W (Y (cellLink (q, u))) = Y (cellLink (q, u + v)) := fun v ↦ by
    obtain ⟨W, hWU, hWF⟩ := hW v.val v.property
    refine ⟨W, fun q u ↦ ?_⟩
    have h3 : W (F (cellLink (q, u))) = F (cellLink (q, u + v)) := by rw [hWF, hshift]
    refine ⟨h3, ?_⟩
    have h4 := UnitaryFlow.mem_generator_graph_map (J := W.toLinearIsometry) hWU
      (hFY (cellLink (q, u)))
    exact LinearPMap.mem_graph_snd_inj _ h4 (hFY _) h3
  set p : Bool × Fin d → Bool × Fin d → evenVectors d → ℂ := fun q q' v ↦
    ⟪F (cellLink (q, 0)), Y (cellLink (q', v)) - (e : ℂ) • F (cellLink (q', v))⟫_ℂ with hp
  have hpv : ∀ q q' u v, ⟪F (cellLink (q, u)), Y (cellLink (q', v)) -
      (e : ℂ) • F (cellLink (q', v))⟫_ℂ = p q q' (v - u) := fun q q' u v ↦ by
    obtain ⟨W, hWF⟩ := hWY u
    have h3 := W.inner_map_map (F (cellLink (q, 0)))
      (Y (cellLink (q', v - u)) - (e : ℂ) • F (cellLink (q', v - u)))
    rw [map_sub, map_smul, (hWF q 0).1, (hWF q' (v - u)).1, (hWF q' (v - u)).2, zero_add,
      sub_add_cancel] at h3
    exact h3
  set η := 2 * (ε₂ + |e - lam| * ε₁) with hη
  have hη0 : 0 ≤ η := by positivity
  have hclose : ∀ q q' v, ‖p q q' v - hoppingKernel d (z * (lam + σ - e)) (z * h) q q' v‖ ≤
      η * Real.exp (-(1 / 8 * (cubeNorm v.val : ℝ))) :=
    norm_inner_sub_hoppingKernel_le hε₁ hε₂ h1 h2
  obtain ⟨C, hC, hCk⟩ := exists_hoppingKernel_le (d := d) (z * (lam + σ - e)) (z * h)
  obtain ⟨hpos, hneg⟩ := form_signs hη0 (mul_nonneg hz.le hh) hclose
    (by rw [hη]; linarith) (by rw [hη]; linarith)
  have hrange : Set.range (fun l ↦ F (cellLink l)) = Set.range F :=
    bijective_cellLink.2.range_comp F
  have hsum : ∀ (s : Finset ((Bool × Fin d) × evenVectors d)) (a : _ → ℂ),
      (√(z - ε₁ * latticeLinkMass d)) ^ 2 * ∑ l ∈ s, ‖a l‖ ^ 2 ≤
        ‖∑ l ∈ s, a l • F (cellLink l)‖ ^ 2 := fun s a ↦ by
    rw [Real.sq_sqrt (by linarith)]
    have h3 := mul_sum_sq_le_norm_sum_sq hε₁ h1 (s.map ⟨cellLink, bijective_cellLink.1⟩)
      (a ∘ (Equiv.ofBijective _ bijective_cellLink).symm)
    have h4 : ∀ l, (Equiv.ofBijective _ (bijective_cellLink (d := d))).symm (cellLink l) = l :=
      fun l ↦ (Equiv.ofBijective _ bijective_cellLink).symm_apply_apply l
    simpa only [Finset.sum_map, Function.Embedding.coeFn_mk, Function.comp_apply, h4] using h3
  set M := ∑ q, (‖F (cellLink (q, 0))‖ + ‖Y (cellLink (q, 0))‖) with hM
  have hMq : ∀ q, ‖F (cellLink (q, 0))‖ + ‖Y (cellLink (q, 0))‖ ≤ M := fun q ↦
    Finset.single_le_sum (f := fun q ↦ ‖F (cellLink (q, 0))‖ + ‖Y (cellLink (q, 0))‖)
      (fun _ _ ↦ by positivity) (Finset.mem_univ q)
  have hnorm : ∀ q v, ‖F (cellLink (q, v))‖ = ‖F (cellLink (q, 0))‖ ∧
      ‖Y (cellLink (q, v))‖ = ‖Y (cellLink (q, 0))‖ := fun q v ↦ by
    obtain ⟨W, hWF⟩ := hWY v
    have h3 := hWF q 0
    rw [zero_add] at h3
    rw [← h3.1, ← h3.2, W.norm_map, W.norm_map]
    exact ⟨rfl, rfl⟩
  refine mem_spectrumSet_of_frameBlochMatrix (Q := Bool × Fin d) (Λ := evenVectors d)
    (x := fun l ↦ F (cellLink l)) (y := fun l ↦ Y (cellLink l)) (fun l ↦ hFY _)
    (m := √(z - ε₁ * latticeLinkMass d)) (M := M) (C := η + C) (α := 1 / 8)
    (Real.sqrt_pos.2 (by linarith)) (by positivity) (by norm_num) (fun l ↦ ?_) (fun l ↦ ?_) hsum
    (fun l ↦ by rw [hrange]; exact hYS _) (N := fun v ↦ (cubeNorm v.val : ℝ))
    (fun _ ↦ Nat.cast_nonneg _) (fun v ↦ congrArg Nat.cast (cubeNorm_neg v.val))
    (fun u v ↦ by exact_mod_cast cubeNorm_add_le u.val v.val)
    (fun s hs ↦ summable_exp_cubeNorm_even hs) (p := p) hpv (fun q q' v ↦ ?_) hpos hneg
  · rw [(hnorm l.1 l.2).1]
    linarith [hMq l.1, norm_nonneg (Y (cellLink (l.1, 0)))]
  · rw [(hnorm l.1 l.2).2]
    linarith [hMq l.1, norm_nonneg (F (cellLink (l.1, 0)))]
  · have h3 := norm_add_le (p q q' v - hoppingKernel d (z * (lam + σ - e)) (z * h) q q' v)
      (hoppingKernel d (z * (lam + σ - e)) (z * h) q q' v)
    rw [sub_add_cancel] at h3
    rw [add_mul]
    exact h3.trans (add_le_add (hclose q q' v) (hCk q q' v))

end MatterSites

end YangMills

end LGT

end
