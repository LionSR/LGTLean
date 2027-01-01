/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.VertexGauge
import LGTLean.Realization.VertexComparison

/-!
# The cost of the charges of a complex wave function

Section 1 of `docs/conjectures/toric_code_critical_point.md` compares the
energy of a state carrying charges with the physical ground energy. Here
we bound the charge form on a finite lattice in terms of the excess energy.
The coefficients of a wave function can be complex, and the vertex
averages need not act on it by scalars.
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

/-- The squared changes under all elements at all vertices give twice the
order of the group times the quadratic form of the charge projections. -/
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

/-- **Additive charge bound.** The real and imaginary parts of the wave function
give the two real quadratic forms of `l - (a ∑ P_e + U)`. The comparison depends
on the degree of the lattice and the oscillation of the potential at one link. -/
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

/-- Inner-product version of the charge bound. Here `w` is the action of the
operator at the energy measured from the positive eigenfunction. -/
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

/-- Each vertex at which the gauge average vanishes contributes the full
squared norm to the charge form. -/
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
/-- The uniform mean on a link is unchanged by translating that link on
either side. This includes a link incident to the chosen vertex. -/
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

/-- At zero matter hopping, the Hamiltonian preserves every vertex charge.
The coefficient of the star term may have either sign. -/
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
/-- A state in which no two distinct vertices can be charged at once
is invariant under all centre-valued gauge transformations. A single
charge invisible to the centre is not excluded.

Write the state as its invariant part plus the individual charges. Each
individual term is fixed off one vertex. A constant central gauge acts
trivially, so the exceptional vertex can be removed from the gauge. -/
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

/-- Each component with a charge at a specified vertex stays in the same
eigenspace. The component may vanish. -/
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
