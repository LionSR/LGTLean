/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.VertexGauge
import LGTLean.Realization.VertexComparison

/-!
# The energy of charges in a gauge theory with a finite group

Setting: a finite lattice `Λ` with vertices `V` and links `E`, a finite group `G`, and complex
functions `f` of the configurations `E → G`. Let `R_v` be the mean over the gauge transformations
at the vertex `v` (`vertexAverage`), an orthogonal projection; `f` has no charge at `v` if
`R_v f = f`. The charge form is `∑_v (‖f‖² - ‖R_v f‖²)` (`chargeForm`). Let `P_e` be the mean over
the values of the link `e`, `U` a real function of the configuration, and suppose that
`a ∑_e P_e + U`, `a > 0`, has a positive gauge-invariant eigenfunction with the eigenvalue `l`.
This is the vacuum, and `l - a ∑_e P_e - U ≥ 0` is the energy above it.

The main theorem bounds the charge form by this energy: if at most `d` links meet at a vertex, no
link is a loop, and a change of one link raises `U` by at most `D`, then

`a ρ^{d-1} ∑_v (‖f‖² - ‖R_v f‖²) ≤ 2 d ⟨f, (l - a ∑_e P_e - U) f⟩`, with `ρ = (a/q) / (a/q + D)`,
`q = |G|`.

The remaining results concern the Hamiltonian `twoFieldHamiltonian` without matter hopping, which
commutes with all `R_v`. Section 1 of `docs/conjectures/toric_code_critical_point.md` uses them to
compare the energy of a state carrying charges with the physical ground energy.

## Main results

* `LGT.GroupElement.chargeForm_le_inner`, `LGT.GroupElement.card_mul_le_chargeForm`
* `LGT.GroupElement.twoFieldHamiltonian_commute_vertexAverage`
* `LGT.GroupElement.center_fixed_of_no_pair`
-/

open Finset Function
open scoped InnerProductSpace

noncomputable section

namespace LGT.GroupElement

open LinkPotential

variable {V E G : Type*} [DecidableEq V] [DecidableEq E] [Group G]
  [Fintype V] [Fintype E] [Fintype G] (Λ : Lattice V E)

local notation "𝓗" => EuclideanSpace ℂ (E → G)
local notation "T" => gaugeAct (Λ := Λ)

/-- The sum over the vertices `v`, the elements `g ∈ G` and the configurations `x` of
`|f(x) - f(g_v · x)|²`, with `g_v` the gauge transformation by `g` at `v`, is `2 |G|` times the
charge form of `f`. -/
theorem sum_sq_vertex_change (f : 𝓗) :
    ∑ v, ∑ g : G, ∑ x, ‖f x - f (T (Pi.mulSingle v g) x)‖ ^ 2 =
      2 * Fintype.card G * chargeForm Λ f := by
  classical
  rw [chargeForm, mul_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  have hnorm (g : G) : ∑ x, ‖f (T (Pi.mulSingle v g) x)‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Equiv.sum_comp (vertexPerm Λ v g) fun x ↦ ‖f x‖ ^ 2
  have hinner : ∑ g : G, ∑ x, ⟪f x, f (T (Pi.mulSingle v g) x)⟫_ℂ =
      (Fintype.card G : ℂ) * ((‖vertexAverage Λ v f‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_projection_self (isSymmetric_vertexAverage Λ v)
      (vertexAverage_vertexAverage Λ v), PiLp.inner_apply, mul_sum, sum_comm]
    refine sum_congr rfl fun x _ ↦ ?_
    have hq : (Fintype.card G : ℂ) ≠ 0 := by positivity
    simp only [vertexAverage_apply, RCLike.inner_apply, ← sum_mul]
    field_simp
  have hr := congrArg Complex.re hinner
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, Complex.natCast_re] at hr
  simp only [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, hnorm, hr, ← EuclideanSpace.norm_sq_eq, sum_const, card_univ, nsmul_eq_mul]
  ring

/-- **The charge form is bounded by the energy**, written with the real and imaginary parts of
`f`. Let no link be a loop, let at most `d` links meet at a vertex, and let `u > 0` be a
gauge-invariant eigenfunction of `a ∑_e P_e + U`, `a > 0`, with the eigenvalue `l`, where a change
of one link raises `U` by at most `D ≥ 0`. Then `a ρ^{d-1} chargeForm f` is at most `2 d` times
the sum over `Re f` and `Im f` of the quadratic form of `l - (a ∑_e P_e + U)`, with
`ρ = (a/|G|) / (a/|G| + D)`. -/
theorem chargeForm_le_of_isTop {a D l : ℝ} {U u : (E → G) → ℝ} {d : ℕ}
    (hn : ∀ e, Λ.src e ≠ Λ.dst e) (hd : ∀ v, #(Λ.linksAt v) ≤ d)
    (hu : IsTop a U l u) (ha : 0 < a) (hD : 0 ≤ D)
    (hU : ∀ x e y, U (update x e y) - U x ≤ D)
    (hfix : ∀ k x, u (T k x) = u x) (f : 𝓗) :
    a * linkRatio (Fintype.card G) a D ^ (d - 1) * chargeForm Λ f ≤
      2 * d * ((∑ x, (f x).re * (l * (f x).re - op a U (fun y ↦ (f y).re) x)) +
        ∑ x, (f x).im * (l * (f x).im - op a U (fun y ↦ (f y).im) x)) := by
  have h := add_le_add
    (vertex_change_le Λ hn hd hu ha hD hU hfix (fun x ↦ (f x).re))
    (vertex_change_le Λ hn hd hu ha hD hU hfix (fun x ↦ (f x).im))
  have hs := sum_sq_vertex_change Λ f
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    ← sq, sum_add_distrib] at hs
  rw [← mul_add, hs] at h
  have hq : (Fintype.card G : ℝ) ≠ 0 := by positivity
  have hc (z b : ℝ) :
      a / Fintype.card G * z * (2 * Fintype.card G * b) = 2 * a * z * b := by
    field_simp
  rw [hc] at h
  linarith only [h]

/-- **The charge form is bounded by the energy**: under the hypotheses of
`chargeForm_le_of_isTop`, `a ρ^{d-1} ∑_v (‖f‖² - ‖R_v f‖²) ≤ 2 d Re ⟨f, w⟩` for
`w = (l - a ∑_e P_e - U) f`. -/
theorem chargeForm_le_inner {a D l : ℝ} {U u : (E → G) → ℝ} {d : ℕ}
    (hn : ∀ e, Λ.src e ≠ Λ.dst e) (hd : ∀ v, #(Λ.linksAt v) ≤ d)
    (hu : IsTop a U l u) (ha : 0 < a) (hD : 0 ≤ D)
    (hU : ∀ x e y, U (update x e y) - U x ≤ D)
    (hfix : ∀ k x, u (T k x) = u x) (f w : 𝓗)
    (hw : ∀ x, w x = (l : ℂ) * f x -
      ((a : ℂ) * ∑ e, (((Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y, f (update x e y)
        + (U x : ℂ) * f x)) :
    a * linkRatio (Fintype.card G) a D ^ (d - 1) * chargeForm Λ f ≤
      2 * d * (⟪f, w⟫_ℂ).re := by
  refine (chargeForm_le_of_isTop Λ hn hd hu ha hD hU hfix f).trans_eq ?_
  rw [PiLp.inner_apply, Complex.re_sum, ← sum_add_distrib]
  refine congrArg (_ * ·) (sum_congr rfl fun x _ ↦ ?_)
  have hr : (w x).re = l * (f x).re - op a U (fun y ↦ (f y).re) x := by
    simp only [hw, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_sum,
      op_eq, mean]
  have hi : (w x).im = l * (f x).im - op a U (fun y ↦ (f y).im) x := by
    simp only [hw, Complex.sub_im, Complex.add_im, Complex.im_ofReal_mul, Complex.im_sum,
      op_eq, mean]
  rw [RCLike.inner_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im, hr, hi]
  ring

/-- If `R_v f = 0` for all vertices `v` in a set `s`, then the charge form of `f` is at least
`|s| ‖f‖²`. -/
theorem card_mul_le_chargeForm (f : 𝓗) (s : Finset V)
    (hs : ∀ v ∈ s, vertexAverage Λ v f = 0) : #s * ‖f‖ ^ 2 ≤ chargeForm Λ f := by
  classical
  calc
    _ = ∑ v ∈ s, (‖f‖ ^ 2 - ‖vertexAverage Λ v f‖ ^ 2) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun v hv ↦ ?_
      simp [hs v hv]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ s) fun v _ _ ↦
      sub_nonneg.mpr (norm_sq_projection_le (isSymmetric_vertexAverage Λ v)
        (vertexAverage_vertexAverage Λ v) f)

omit [Fintype V] [Fintype E] in
/-- The mean over the values of a link commutes with the mean over the gauge transformations at a
vertex, also if the link ends at this vertex. -/
theorem linkAverage_commute_vertexAverage (e : E) (v : V) :
    Commute (linkAverage (G := G) e) (vertexAverage Λ v) := by
  refine LinearMap.ext fun f ↦ PiLp.ext fun z ↦ ?_
  change linkAverage e (vertexAverage Λ v f) z = vertexAverage Λ v (linkAverage e f) z
  simp only [linkAverage_apply, vertexAverage_apply, ← mul_sum]
  rw [sum_comm]
  congr 2
  refine sum_congr rfl fun x _ ↦ ?_
  let k := (Pi.mulSingle v x : V → G)
  refine Fintype.sum_equiv ((Equiv.mulLeft (k (Λ.src e))).trans
    (Equiv.mulRight (k (Λ.dst e))⁻¹)) _ _ fun y ↦ ?_
  apply congrArg f
  funext e'
  by_cases h : e' = e
  · subst e'
    simp [gaugeAct, k]
  · simp [gaugeAct, h]

/-- With the coefficient `h = 0` of the matter term, the Hamiltonian
`twoFieldHamiltonian Λ plaq a b J 0` commutes with the projection `R_v` of every vertex. The
coefficients `a`, `b`, `J` may have any sign. -/
theorem twoFieldHamiltonian_commute_vertexAverage [DecidableEq G]
    {P : Type*} [Fintype P] (plaq : P → Σ v : V, Λ.Path v v) (a b J : ℝ) (v : V) :
    Commute (twoFieldHamiltonian (G := G) Λ plaq a b J 0) (vertexAverage Λ v) := by
  simp only [twoFieldHamiltonian, waveHamiltonian, Complex.ofReal_zero, zero_smul, add_zero]
  refine Commute.add_left (Commute.add_left (Commute.smul_left ?_ _) (Commute.smul_left ?_ _))
    (Commute.smul_left ?_ _)
  · exact Commute.sum_left _ _ _ fun e _ ↦
      (Commute.one_left _).sub_left (linkAverage_commute_vertexAverage Λ e v)
  · exact Commute.sum_left _ _ _ fun p _ ↦
      (Commute.one_left _).sub_left (QuantumDouble.face_star (plaq p).2 v)
  · exact Commute.sum_left _ _ _ fun w _ ↦
      (Commute.one_left _).sub_left (QuantumDouble.stars w v)

omit [DecidableEq E] [Fintype E] [Fintype V] in
/-- **A state without pairs of charges is invariant under central gauge transformations.** Suppose
that for all vertices `v ≠ w` the component `R_v f - f`, charged at `v`, has no charge at `w`.
Then `f(k · x) = f(x)` for every gauge transformation `k` with values in the centre of `G`. A
single charge on which the centre acts trivially is not excluded.

*Proof.* `f` is the sum of a gauge-invariant part and of the components charged at one vertex.
Each component is invariant under the gauge transformations off its vertex. A constant central
gauge transformation acts trivially on the links, so `k` can be changed to be `1` at this vertex.
-/
theorem center_fixed_of_no_pair [Finite V] [Finite E] (f : 𝓗)
    (h : ∀ v w, w ≠ v → vertexAverage Λ w (vertexAverage Λ v f - f) = vertexAverage Λ v f - f)
    (k : V → G) (hk : ∀ v g, Commute (k v) g) (x : E → G) :
    f (T k x) = f x := by
  classical
  let := Fintype.ofFinite V
  let := Fintype.ofFinite E
  let d (v : V) := vertexAverage Λ v f - f
  have hd (v : V) : d v (T k x) = d v x := by
    let j (w : V) := k w * (k v)⁻¹
    have hj : T j x = T k x := by
      funext e
      simp only [gaugeAct, j, mul_inv_rev, inv_inv, mul_assoc]
      rw [← mul_assoc (x e) (k v), ← (hk v (x e)).eq, mul_assoc (k v), inv_mul_cancel_left]
    rw [← hj]
    apply QuantumDouble.gauge_fixed (D := univ.erase v) (Λ := Λ)
    · exact fun w hw ↦ h v w (mem_erase.mp hw).1
    · simp [j]
  have h0 (v : V) : vertexAverage Λ v (f + ∑ w, d w) = f + ∑ w, d w := by
    rw [map_add, map_sum, ← add_sum_erase _ _ (mem_univ v),
      ← add_sum_erase univ d (mem_univ v)]
    have hv : vertexAverage Λ v (d v) = 0 := by
      unfold d
      rw [map_sub, vertexAverage_vertexAverage, sub_self]
    have hw : ∑ w ∈ univ.erase v, vertexAverage Λ v (d w) = ∑ w ∈ univ.erase v, d w :=
      sum_congr rfl fun w hw ↦ h w v (mem_erase.mp hw).1.symm
    rw [hv, zero_add, hw, ← add_assoc, show f + d v = vertexAverage Λ v f by simp [d]]
  have hh := QuantumDouble.gauge_fixed (Λ := Λ) (D := univ) (z := f + ∑ w, d w)
    (fun v _ ↦ h0 v) k (by simp) x
  simp only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, hd] at hh
  exact add_right_cancel hh

/-- If `f` is an eigenfunction of the Hamiltonian with `h = 0`, then its component `R_v f - f`,
charged at the vertex `v`, satisfies the same eigenvalue equation. It may be zero. -/
theorem twoFieldHamiltonian_vertex_sub [DecidableEq G] {P : Type*} [Fintype P]
    (plaq : P → Σ v : V, Λ.Path v v) {a b J : ℝ} {μ : ℂ} {f : 𝓗}
    (he : twoFieldHamiltonian Λ plaq a b J 0 f = μ • f) (v : V) :
    twoFieldHamiltonian Λ plaq a b J 0 (vertexAverage Λ v f - f) =
      μ • (vertexAverage Λ v f - f) := by
  have hc : twoFieldHamiltonian Λ plaq a b J 0 (vertexAverage Λ v f) =
      vertexAverage Λ v (twoFieldHamiltonian Λ plaq a b J 0 f) :=
    LinearMap.congr_fun (twoFieldHamiltonian_commute_vertexAverage (G := G) Λ plaq a b J v).eq f
  rw [map_sub, hc, he, map_smul, smul_sub]

end LGT.GroupElement

end
