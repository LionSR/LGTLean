/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LinkPotential

/-!
# Response of the top level to a diagonal field

For `K = a ∑ P_e + U` of `LGT.LinkPotential`, a field `F` which changes by at most `D` on
changing one link has oscillator strength at most `a |E| D² / 2` in the positive eigenvector.
`IsTop.exists_level_of_response` turns a large second difference of the largest eigenvalue
into an actual nearby eigenvalue in the same invariant subspace. Neither the eigenvalue nor
the eigenvector has to be differentiated.
-/

open Finset Function
open scoped InnerProductSpace

noncomputable section

namespace LGT.LinkPotential

variable {E G : Type*} [Fintype E] [DecidableEq E] [Fintype G]
  {a l : ℝ} {U u : (E → G) → ℝ}

/-- The operator of the link averages and potential as a real linear map. -/
def linearOp (a : ℝ) (U : (E → G) → ℝ) : Module.End ℝ (EuclideanSpace ℝ (E → G)) where
  toFun f := WithLp.toLp 2 (op a U f)
  map_add' f g := by
    ext x
    simp only [PiLp.add_apply, op, op_eq, VariableRates.mean, sum_add_distrib, mul_add]
    ring
  map_smul' c f := by
    ext x
    simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, op, op_eq, VariableRates.mean,
      ← mul_sum]
    ring

private theorem inner_linearOp (f g : EuclideanSpace ℝ (E → G)) :
    ⟪linearOp a U f, g⟫_ℝ = ∑ x, g x * op a U f x := by
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  rfl

/-- A lower bound on the Rayleigh quotient on an invariant subspace gives an eigenvalue
there at least as large. -/
private theorem exists_level (V : Submodule ℝ ((E → G) → ℝ))
    (hV : ∀ f ∈ V, op a U f ∈ V) {t : (E → G) → ℝ} (ht : t ∈ V)
    (h : l * ∑ x, t x ^ 2 < ∑ x, t x * op a U t x) :
    ∃ z > l, ∃ f ∈ V, f ≠ 0 ∧ ∀ x, op a U f x = z * f x := by
  let T := linearOp a U
  have hs : T.IsSymmetric := fun f g ↦ by
    rw [real_inner_comm (T g), inner_linearOp, inner_linearOp, sum_mul_op]
  let W := V.comap (WithLp.linearEquiv 2 ℝ ((E → G) → ℝ)).toLinearMap
  have hi : ∀ f ∈ W, T f ∈ W := fun f hf ↦ hV _ hf
  let v : W := ⟨WithLp.toLp 2 t, ht⟩
  have hv : v ≠ 0 := by
    intro he
    have ht0 : t = 0 := congrArg (fun w : W ↦ w.val.ofLp) he
    simp [ht0] at h
  have : Nontrivial W := ⟨v, 0, hv⟩
  let R := fun x : {x : W // x ≠ 0} ↦ ⟪(T.restrict hi) x, (x : W)⟫_ℝ / ‖(x : W)‖ ^ 2
  obtain ⟨f, hf, hf0⟩ :=
    (hs.restrict_invariant hi).hasEigenvalue_iSup_of_finiteDimensional.exists_hasEigenvector
  refine ⟨⨆ x, R x, ?_, f.val.ofLp, f.property, fun h0 ↦ hf0 ?_, fun x ↦ ?_⟩
  · have hb : BddAbove (Set.range R) := by
      refine ⟨‖LinearMap.toContinuousLinearMap (T.restrict hi)‖, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact (abs_le.mp ((LinearMap.toContinuousLinearMap (T.restrict hi)).rayleighQuotient_le_norm
        (x : W))).2
    refine lt_of_lt_of_le ?_ (le_ciSup hb ⟨v, hv⟩)
    change l < ⟪T (WithLp.toLp 2 t), WithLp.toLp 2 t⟫_ℝ / ‖v‖ ^ 2
    rw [lt_div_iff₀ (pow_pos (norm_pos_iff.mpr hv) 2), inner_linearOp,
      show ‖v‖ ^ 2 = ∑ x, ‖t x‖ ^ 2 from EuclideanSpace.norm_sq_eq _]
    simpa [Real.norm_eq_abs] using h
  · ext x
    exact congrFun h0 x
  · exact congrArg (fun w : W ↦ w.val x) (Module.End.mem_eigenspace_iff.mp hf)

variable [Nonempty G]

/-- A symmetry of the operator fixes the positive eigenvector. -/
theorem IsTop.perm_eq (hu : IsTop a U l u) (ha : 0 < a) (σ : Equiv.Perm (E → G))
    (hσ : ∀ f, op a U (f ∘ σ) = op a U f ∘ σ) : u ∘ σ = u := by
  obtain ⟨c, hc⟩ := hu.eq_mul ha (f := u ∘ σ) fun x ↦ by
    rw [hσ, comp_apply, show op a U u (σ x) = l * u (σ x) from hu.op_eq (σ x)]; rfl
  have h : ∑ x, (u ∘ σ) x = ∑ x, u x := Equiv.sum_comp σ u
  simp only [hc, ← mul_sum] at h
  have hs : 0 < ∑ x, u x := sum_pos (fun x _ ↦ hu.pos x) univ_nonempty
  exact funext fun x ↦ by rw [hc, (mul_eq_right₀ hs.ne').mp h, one_mul]

variable {D : ℝ} {F : (E → G) → ℝ}

/-- The contribution of a single link to the oscillator strength. Interchanging the old
and new values of that link turns the difference of the weights into a square. -/
private theorem mean_strength_le (hu : ∀ x, 0 < u x) (e : E)
    (hF : ∀ x y, (F x - F (update x e y)) ^ 2 ≤ D ^ 2) :
    ∑ x, (F x * (F x * u x) * mean e u x - (F x * u x) * mean e (F * u) x) ≤
      D ^ 2 / 2 * ∑ x, u x ^ 2 := by
  let A := fun x y ↦ F x * (F x * u x) * u y - F x * u x * (F y * u y) - D ^ 2 / 2 * u x ^ 2
  have hpair : ∀ x y, A x (update x e y) + A (update x e y) x ≤ 0 := fun x y ↦ by
    dsimp [A]
    have h := mul_le_mul_of_nonneg_right (hF x y) (mul_pos (hu x) (hu (update x e y))).le
    linarith only [h, mul_nonneg (sq_nonneg D) (sq_nonneg (u x - u (update x e y)))]
  have hs : ∑ x, ∑ y, A x (update x e y) ≤ 0 := by
    have h : ∑ x, ∑ y, (A x (update x e y) + A (update x e y) x) ≤ 0 :=
      sum_nonpos fun x _ ↦ sum_nonpos fun y _ ↦ hpair x y
    simp only [sum_add_distrib, ← VariableRates.sum_update e A] at h
    linarith
  rw [← sub_nonpos, mul_sum, ← sum_sub_distrib]
  refine le_trans (le_of_eq ?_) (mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ (Fintype.card G : ℝ)⁻¹ by positivity) hs)
  rw [mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  have hq : (Fintype.card G : ℝ) ≠ 0 := by positivity
  simp only [A, mean, Pi.mul_apply, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, ← mul_sum]
  field_simp

/-- **The sum rule for a diagonal observable.** The potential drops out and only the
oscillation of the observable under single-link updates remains. -/
theorem IsTop.strength_le (hu : IsTop a U l u) (ha : 0 ≤ a)
    (hF : ∀ x e y, (F x - F (update x e y)) ^ 2 ≤ D ^ 2) :
    l * ∑ x, (F * u) x ^ 2 - ∑ x, (F * u) x * op a U (F * u) x ≤
      a * Fintype.card E * D ^ 2 / 2 * ∑ x, u x ^ 2 := by
  calc
    _ = a * ∑ e, ∑ x, (F x * (F x * u x) * mean e u x -
        (F x * u x) * mean e (F * u) x) := by
      rw [sum_comm (s := (univ : Finset E)), mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ ↦ ?_
      have hx := hu.op_eq x
      simp only [sum_sub_distrib, ← mul_sum, Pi.mul_apply, op_eq] at hx ⊢
      linear_combination -(F x ^ 2 * u x) * hx
    _ ≤ a * ∑ _e : E, (D ^ 2 / 2 * ∑ x, u x ^ 2) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun e _ ↦
        mean_strength_le hu.pos e (fun x y ↦ hF x e y)) ha
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-- Lipschitz comparison, directly on the positive eigenvector. -/
theorem IsTop.le_add_of_le {U' v : (E → G) → ℝ} {l' c : ℝ} (hu : IsTop a U l u)
    (hv : IsTop a U' l' v) (h : ∀ x, U x - U' x ≤ c) : l ≤ l' + c := by
  refine hu.le_of_op_le hv.pos fun x ↦ ?_
  have hx := hv.op_eq x
  simp only [op_eq] at hx ⊢
  linarith only [hx, mul_le_mul_of_nonneg_right (h x) (hv.pos x).le]

private theorem IsTop.level_lt (hu : IsTop a U l u) (ha : 0 < a) {z : ℝ}
    {f : (E → G) → ℝ} (hf : f ≠ 0) (ho : ∑ x, u x * f x = 0)
    (hz : ∀ x, op a U f x = z * f x) : z < l := by
  have hle : z ≤ l := by
    obtain ⟨y, hy⟩ := Function.ne_iff.mp hf
    refine hu.ge_of_le_op (Φ := fun x ↦ |f x|) (fun x ↦ abs_nonneg _)
      ⟨y, (abs_ne_zero.mpr hy)⟩ fun x ↦ ?_
    have h : (z - U x) * f x = a * ∑ e, mean e f x := by
      have := hz x
      rw [op_eq] at this
      linarith
    rw [op_eq, ← sub_le_iff_le_add, ← sub_mul]
    refine le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)) ?_
    rw [← abs_mul, h, abs_mul, abs_of_pos ha]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun e _ ↦ ?_)) ha.le
    rw [mean, mean, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Fintype.card G : ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
  refine hle.lt_of_ne fun he ↦ hf ?_
  subst z
  obtain ⟨c, hc⟩ := hu.eq_mul ha hz
  have hs : 0 < ∑ x, u x * u x :=
    sum_pos (fun x _ ↦ mul_pos (hu.pos _) (hu.pos _)) univ_nonempty
  simp only [hc, mul_left_comm (u _) c, ← mul_sum] at ho
  exact funext fun x ↦ by rw [hc, (mul_eq_zero.mp ho).resolve_right hs.ne', zero_mul]; rfl

/-- **A large response forces a low level.** In an invariant subspace containing the
two positive vectors and the field times the first vector, a response beyond the indicated
quadratic bound forces an eigenvalue strictly between `l - g` and `l`. -/
theorem IsTop.exists_level_of_response {l' d g μ : ℝ} {v : (E → G) → ℝ}
    (hu : IsTop a U l u) (ha : 0 < a)
    (hv : IsTop a (fun x ↦ U x + d * F x) l' v)
    (hF : ∀ x e y, (F x - F (update x e y)) ^ 2 ≤ D ^ 2)
    (hμ : ∑ x, (F x - μ) * u x ^ 2 = 0)
    (V : Submodule ℝ ((E → G) → ℝ)) (hV : ∀ f ∈ V, op a U f ∈ V)
    (huV : u ∈ V) (hvV : v ∈ V) (hFV : F * u ∈ V)
    (hg : 0 < g) (hd : ∀ x, |d * F x| ≤ g / 4)
    (hbig : d ^ 2 * a * Fintype.card E * D ^ 2 < g ^ 2 * (l' - l - d * μ)) :
    ∃ z, l - g < z ∧ z < l ∧ ∃ f ∈ V, f ≠ 0 ∧ ∀ x, op a U f x = z * f x := by
  -- In the absence of such a level the gap inequality holds on the orthogonal complement.
  by_contra hn
  let W : Submodule ℝ ((E → G) → ℝ) := {
    carrier := {f | f ∈ V ∧ ∑ x, u x * f x = 0}
    zero_mem' := ⟨V.zero_mem, by simp⟩
    add_mem' := fun {f t} hf ht ↦ ⟨V.add_mem hf.1 ht.1, by
      simp only [Pi.add_apply, mul_add, sum_add_distrib, hf.2, ht.2, add_zero]⟩
    smul_mem' := fun c f hf ↦ ⟨V.smul_mem c hf.1, by
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (u _) c, ← mul_sum, hf.2, mul_zero]⟩ }
  have hgap : ∀ f ∈ W, ∑ x, f x * op a U f x ≤ (l - g) * ∑ x, f x ^ 2 := by
    intro f hf
    by_contra! h
    obtain ⟨z, hz, t, ht, ht0, he⟩ := exists_level W (fun k hk ↦
      ⟨hV k hk.1, by rw [hu.sum_mul_eq, hk.2, mul_zero]⟩) hf h
    exact hn ⟨z, hz, hu.level_lt ha ht0 ht.2 he, t, ht.1, ht0, he⟩
  let r := fun x ↦ (F x - μ) * u x
  have hr : r ∈ W := by
    refine ⟨?_, ?_⟩
    · convert V.sub_mem hFV (V.smul_mem μ huV) using 1
      ext x
      exact sub_mul _ _ _
    · refine Eq.trans (sum_congr rfl fun x _ ↦ ?_) hμ
      dsimp [r]
      ring
  have hvar : g * ∑ x, r x ^ 2 ≤ a * Fintype.card E * D ^ 2 / 2 * ∑ x, u x ^ 2 := by
    have h := hu.strength_le (F := fun x ↦ F x - μ) (D := D) ha.le fun x e y ↦ by
      rw [sub_sub_sub_cancel_right]
      exact hF x e y
    change l * ∑ x, r x ^ 2 - ∑ x, r x * op a U r x ≤ _ at h
    linarith only [h, hgap r hr]
  -- Scale v so its component along u is u itself.
  have hnorm : 0 < ∑ x, u x ^ 2 := sum_pos (fun x _ ↦ pow_pos (hu.pos x) 2) univ_nonempty
  have huv : 0 < ∑ x, u x * v x :=
    sum_pos (fun x _ ↦ mul_pos (hu.pos x) (hv.pos x)) univ_nonempty
  let c := (∑ x, u x ^ 2) / ∑ x, u x * v x
  let t := fun x ↦ c * v x - u x
  have ht : t ∈ W := by
    refine ⟨V.sub_mem (V.smul_mem c hvV) huV, ?_⟩
    simp only [t, mul_sub, mul_left_comm (u _) c, sum_sub_distrib, ← mul_sum]
    simp only [c,
      div_mul_cancel₀ _ huv.ne', sq, sub_self]
  have he : ∀ x, op a U t x = (l' - d * F x) * t x + (l' - l - d * F x) * u x := by
    intro x
    have h1 := hu.op_eq x
    have h2 := hv.op_eq x
    simp only [t, op_eq, mean, sum_sub_distrib, ← mul_sum] at h1 h2 ⊢
    linear_combination c * h2 - h1
  let R := ∑ x, r x * t x
  have hresp : (l' - l - d * μ) * ∑ x, u x ^ 2 = d * R := by
    have h := hu.sum_mul_eq t
    rw [ht.2, mul_zero] at h
    calc
      _ = ∑ x, (u x * op a U t x - (l' - d * μ) * (u x * t x) +
          d * ((F x - μ) * u x ^ 2) + d * (r x * t x)) := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [he]
        dsimp [r]
        ring
      _ = d * R := by
        simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, h, ht.2, hμ, R]
        ring
  have hl : l ≤ l' + g / 4 := hu.le_add_of_le hv fun x ↦ by linarith [(abs_le.mp (hd x)).1]
  have ht' : g / 2 * ∑ x, t x ^ 2 ≤ d * R := by
    have h : (l - g / 2) * ∑ x, t x ^ 2 + (l' - l - d * μ) * ∑ x, u x * t x - d * R ≤
        ∑ x, t x * op a U t x := by
      simp only [R, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_le_sum fun x _ ↦ ?_
      rw [he]
      dsimp [r]
      have h1 : l - g / 2 ≤ l' - d * F x := by linarith [(abs_le.mp (hd x)).2]
      linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg (t x))]
    rw [ht.2, mul_zero] at h
    linarith only [h, hgap t ht]
  -- Complete the square.
  have hsq : g * d * R ≤ g ^ 2 / 4 * ∑ x, t x ^ 2 + d ^ 2 * ∑ x, r x ^ 2 := by
    simp only [R, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun x _ ↦ by linarith only [sq_nonneg (g / 2 * t x - d * r x)]
  have hle : g * d * R ≤ 2 * d ^ 2 * ∑ x, r x ^ 2 := by
    linarith only [hsq, mul_le_mul_of_nonneg_left ht' hg.le]
  linarith only [mul_lt_mul_of_pos_right hbig hnorm, congrArg (g ^ 2 * ·) hresp,
    mul_le_mul_of_nonneg_left hle hg.le, mul_le_mul_of_nonneg_left hvar (sq_nonneg d)]

/-- A second difference on a long interval gives a point with as large a quadratic
response on arbitrarily short intervals. The linear part at that point can be prescribed
afterwards, by taking a step of the appropriate sign. -/
private theorem short_step {p : ℝ → ℝ} (hp : Continuous p) {c w κ : ℝ} (hw : 0 < w)
    (h : 2 * κ * w ^ 2 < p (c + w) + p (c - w) - 2 * p c) :
    ∃ b, |b - c| < w ∧ ∀ μ s : ℝ, 0 < s →
      ∃ d, |d| ≤ s ∧ κ * d ^ 2 < p (b + d) - p b - d * μ := by
  obtain ⟨k, hk, hk'⟩ := exists_between ((lt_div_iff₀ (by positivity : 0 < 2 * w ^ 2)).mpr
    (by linarith : κ * (2 * w ^ 2) < p (c + w) + p (c - w) - 2 * p c))
  rw [lt_div_iff₀ (by positivity)] at hk'
  let m := (p (c + w) - p (c - w)) / (2 * w)
  have hm : m * (2 * w) = p (c + w) - p (c - w) := div_mul_cancel₀ _ (by positivity)
  let q := fun x ↦ p x - m * (x - c) - k * (x - c) ^ 2
  have hc : c ∈ Set.Icc (c - w) (c + w) := ⟨by linarith, by linarith⟩
  obtain ⟨b, hb, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨c, hc⟩
    (show Continuous q by unfold q; fun_prop).continuousOn
  have hbc : q b ≤ q c := hmin hc
  have h1 : c - w < b := hb.1.lt_of_ne (by
    intro he
    rw [← he] at hbc
    dsimp [q] at hbc
    linarith only [hm, hk', hbc])
  have h2 : b < c + w := hb.2.lt_of_ne (by
    intro he
    rw [he] at hbc
    dsimp [q] at hbc
    linarith only [hm, hk', hbc])
  refine ⟨b, abs_lt.mpr ⟨by linarith, by linarith⟩, fun μ s hs ↦ ?_⟩
  let t := min s (min (b - (c - w)) (c + w - b))
  have ht : 0 < t := lt_min hs (lt_min (sub_pos.mpr h1) (sub_pos.mpr h2))
  have hts : t ≤ s := min_le_left _ _
  have ht1 : t ≤ b - (c - w) := (min_le_right _ _).trans (min_le_left _ _)
  have ht2 : t ≤ c + w - b := (min_le_right _ _).trans (min_le_right _ _)
  have h3 := mul_lt_mul_of_pos_right hk (sq_pos_of_pos ht)
  rcases le_total μ (m + 2 * k * (b - c)) with hμ | hμ
  · have hq : q b ≤ q (b + t) := hmin ⟨by linarith, by linarith⟩
    refine ⟨t, by rwa [abs_of_pos ht], ?_⟩
    dsimp [q] at hq
    linarith only [h3, hq, mul_le_mul_of_nonneg_right hμ ht.le]
  · have hq : q b ≤ q (b + -t) := hmin ⟨by linarith, by linarith⟩
    refine ⟨-t, by rwa [abs_neg, abs_of_pos ht], ?_⟩
    dsimp [q] at hq
    linarith only [h3, hq, mul_le_mul_of_nonneg_right hμ ht.le]

/-- **A finite secant test for a spectral gap.** If the centered second difference
of the positive eigenvalue is large, somewhere inside that interval there is a second
level less than `g` away, fixed by every common permutation symmetry of the family. -/
theorem exists_level_of_secants {p : ℝ → ℝ} (ha : 0 < a)
    (hp : ∀ b : ℝ, ∃ u, IsTop a (fun x ↦ b * F x) (p b) u)
    (hF : ∀ x e y, (F x - F (update x e y)) ^ 2 ≤ D ^ 2)
    {c w g : ℝ} (hw : 0 < w) (hg : 0 < g)
    (h : 2 * (a * Fintype.card E * D ^ 2) * w ^ 2 <
      g ^ 2 * (p (c + w) + p (c - w) - 2 * p c)) :
    ∃ b, |b - c| < w ∧ ∃ z, p b - g < z ∧ z < p b ∧ ∃ f : (E → G) → ℝ, f ≠ 0 ∧
      (∀ x, op a (fun y ↦ b * F y) f x = z * f x) ∧
      ∀ σ : Equiv.Perm (E → G), (∀ t : ℝ, ∀ k, op a (fun x ↦ t * F x) (k ∘ σ) =
        op a (fun x ↦ t * F x) k ∘ σ) → f ∘ σ = f := by
  choose u hu using hp
  obtain ⟨x₀, hx⟩ := Finite.exists_max fun x ↦ |F x|
  let N := |F x₀| + 1
  have hN : 0 < N := by unfold N; positivity
  have hbound : ∀ x, |F x| ≤ N := fun x ↦ (hx x).trans (by unfold N; linarith)
  have hcont : Continuous p := by
    refine (LipschitzWith.of_le_add_mul' N fun b t ↦
      (hu b).le_add_of_le (hu t) fun x ↦ ?_).continuous
    rw [← sub_mul, Real.dist_eq, mul_comm N]
    exact (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact hbound x)
  obtain ⟨b, hb, hstep⟩ := short_step (c := c) hcont hw
    (κ := a * Fintype.card E * D ^ 2 / g ^ 2) (by field_simp; linarith only [h])
  let μ := (∑ x, F x * u b x ^ 2) / ∑ x, u b x ^ 2
  have hμ : ∑ x, (F x - μ) * u b x ^ 2 = 0 := by
    have hs : 0 < ∑ x, u b x ^ 2 := sum_pos (fun x _ ↦ pow_pos ((hu b).pos x) 2) univ_nonempty
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, μ, div_mul_cancel₀ _ hs.ne', sub_self]
  obtain ⟨d, hd, hd'⟩ := hstep μ (g / 4 / N) (by positivity)
  have hdF : ∀ x, |d * F x| ≤ g / 4 := fun x ↦ by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hbound x) (abs_nonneg _)).trans ((le_div_iff₀ hN).mp hd)
  let S := fun σ : Equiv.Perm (E → G) ↦ ∀ t : ℝ, ∀ k, op a (fun x ↦ t * F x) (k ∘ σ) =
    op a (fun x ↦ t * F x) k ∘ σ
  let V : Submodule ℝ ((E → G) → ℝ) := {
    carrier := {f | ∀ σ, S σ → f ∘ σ = f}
    zero_mem' := fun _ _ ↦ rfl
    add_mem' := fun {f t} hf ht σ hσ ↦ congrArg₂ (· + ·) (hf σ hσ) (ht σ hσ)
    smul_mem' := fun r f hf σ hσ ↦ congrArg (r • ·) (hf σ hσ) }
  have huV : ∀ t, u t ∈ V := fun t σ hσ ↦ (hu t).perm_eq ha σ (hσ t)
  have hV : ∀ f ∈ V, op a (fun x ↦ b * F x) f ∈ V := fun f hf σ hσ ↦ by
    rw [← hσ b, hf σ hσ]
  have hFV : F * u b ∈ V := fun σ hσ ↦ by
    have hσF : F ∘ σ = F := by
      funext x
      have h1 := congrFun (hσ 1 (fun _ ↦ 1)) x
      simpa [op_eq, mean, comp_def] using h1.symm
    exact congrArg₂ (· * ·) hσF (huV b σ hσ)
  have hv : IsTop a (fun x ↦ b * F x + d * F x) (p (b + d)) (u (b + d)) := by
    simpa only [add_mul] using hu (b + d)
  obtain ⟨z, hz, hz', f, hf, hf0, he⟩ := (hu b).exists_level_of_response ha hv hF hμ V hV
    (huV b) (huV _) hFV hg hdF (by field_simp at hd'; linarith only [hd'])
  exact ⟨b, hb, z, hz, hz', f, hf0, he, hf⟩

end LGT.LinkPotential

end
