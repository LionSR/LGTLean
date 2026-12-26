/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FiniteKernelOrder
import LGTLean.Net.KernelTorusOrder
import LGTLean.Net.PottsCounting

/-!
# Ordered and disordered links do not coexist in a model with many colours

Let `W ≥ 0` be a reflection positive weight of spins `g_x ∈ X`, `X` finite, on the torus `(ℤ/L)^D`,
`L = 4 ℓ`, `D ≥ 2` (`LGT.IsReflectedLaw`). A cube `x + {0, 1}^D` is *mixed* if it has links with
equal and links with different spins at the ends (`LGT.Potts.IsMixedCube`). Let the configurations
for which all cubes `2 b + τ + {0, 1}^D` of one class are mixed have a probability of at most
`u^{4 · 2^D (L/2)^D}`, for every `τ`. Then, with `32 e u ≤ 1`, for all links `b` and `b'`

`P(b ordered and b' disordered) ≤ (256 e D + 2) u`

(`LGT.Potts.ordered_disordered_le`), uniformly in `L`. So up to this probability either nearly all
links are ordered or nearly all are disordered. By `LGTLean/Net/PottsCounting.lean` the hypothesis
holds for the Potts model with many colours at every temperature.

*Proof.* The chessboard estimate for cubes (`LGT.IsTorusReflectionPositive.sum_cubes_pow_le`) gives
a probability of at most `u^{4 |T|}` that all cubes of a set `T` are mixed. A cube that is not mixed
is ordered or disordered. Neighbouring cubes have a common link, so between an ordered cube and one
that is not there is a mixed cube, and Peierls' bound in the coordinate planes applies
(`LGT.sum_separated_le`).

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Function MeasureTheory

namespace LGT

namespace Potts

variable {D L : ℕ} {X : Type*} [Fintype X] [DecidableEq X]

/-! ### The law as a law of numbers -/

section Law

variable {N : ℕ} (e : X ≃ Fin (N + 1)) (c : (Fin D → ZMod L) → Bool)

/-- The configurations as numbers, reversed on one of the two sublattices. -/
def stagger : ((Fin D → ZMod L) → X) ≃ ((Fin D → ZMod L) → Fin (N + 1)) where
  toFun g x := if c x then Fin.rev (e (g x)) else e (g x)
  invFun n x := e.symm (if c x then Fin.rev (n x) else n x)
  left_inv g := by
    funext x
    cases h : c x <;> simp [h]
  right_inv n := by
    funext x
    cases h : c x <;> simp [h]

variable {c}

omit [Fintype X] [DecidableEq X] in
theorem reflectOccupation_stagger [NeZero L] (hc : ∀ x i, c (x + Pi.single i 1) = !c x) (i : Fin D)
    (k : ZMod L) (g : (Fin D → ZMod L) → X) :
    reflectOccupation i k (stagger e c g) = stagger e c (g ∘ reflectVertex i k) := by
  funext x
  change Fin.rev (stagger e c g (reflectVertex i k x)) = _
  simp only [stagger, Equiv.coe_fn_mk, colour_reflectVertex hc, comp_apply]
  cases c x <;> simp

variable [MeasurableSpace X] [MeasurableSingletonClass X] [Nonempty X]
  {W : ((Fin D → ZMod L) → X) → ℝ}

/-- The law of the numbers is reflection positive. -/
theorem isTorusReflectionPositive_stagger [NeZero L]
    (hW : IsReflectedLaw (D := D) (L := L) (ProbabilityTheory.uniformOn (Set.univ : Set X)) W)
    (hc : ∀ x i, c (x + Pi.single i 1) = !c x) :
    IsTorusReflectionPositive fun n ↦ (∑ g, W g)⁻¹ * W ((stagger e c).symm n) := by
  classical
  intro i k f hf
  obtain ⟨r, hr, h1⟩ := hW.reflection i k (fun g ↦ f (stagger e c g)) .of_discrete
    ⟨∑ n, ‖f n‖, fun g ↦ single_le_sum (f := fun n ↦ ‖f n‖) (fun _ _ ↦ norm_nonneg _)
      (mem_univ _)⟩ fun g g' h ↦ hf _ _ fun x hx ↦ by
        simp only [stagger, Equiv.coe_fn_mk, h x hx]
  rw [integral_pi_uniform] at h1
  set q : ℝ := (Fintype.card X : ℝ)⁻¹ ^ Fintype.card (Fin D → ZMod L) with hq
  have hq0 : 0 < q := pow_pos (inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)) _
  have h2 : ∑ n, (((∑ g, W g)⁻¹ * W ((stagger e c).symm n) : ℝ) : ℂ) *
      (f n * star (f (reflectOccupation i k n))) = (((∑ g, W g)⁻¹ * (q⁻¹ * r) : ℝ) : ℂ) := by
    rw [← Equiv.sum_comp (stagger e c)]
    simp only [Equiv.symm_apply_apply, reflectOccupation_stagger e hc]
    have h3 : ∑ g, (W g : ℂ) * (f (stagger e c g) *
        star (f (stagger e c (g ∘ reflectVertex i k)))) = ((q⁻¹ * r : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, ← h1, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hq0.ne', Complex.ofReal_one, one_mul]
      rfl
    rw [Complex.ofReal_mul, ← h3, mul_sum]
    exact sum_congr rfl fun g _ ↦ by push_cast; ring
  rw [h2]
  refine ⟨?_, Complex.ofReal_im _⟩
  rw [Complex.ofReal_re]
  exact mul_nonneg (inv_nonneg.2 (sum_nonneg fun g _ ↦ hW.nonneg g))
    (mul_nonneg (inv_nonneg.2 hq0.le) hr)

end Law

omit [Fintype X] in
/-- To be mixed is compatible with the reflections. -/
theorem isMixedCube_reflect (i : Fin D) (c : ZMod L) (g : (Fin D → ZMod L) → X)
    (x : Fin D → ZMod L) :
    IsMixedCube (g ∘ reflectVertex i c) x ↔ IsMixedCube g (update x i (2 * c - x i)) := by
  simp only [IsMixedCube, comp_apply, reflectVertex_add_corner]
  have key : ∀ p : (Fin D → Bool) → (Fin D → Bool) → Prop,
      (∃ (e : Fin D → Bool) (j : Fin D), p (flipAt i e) (flipAt i (flipAt j e))) ↔
        ∃ (e : Fin D → Bool) (j : Fin D), p e (flipAt j e) := fun p ↦ by
    constructor
    · rintro ⟨e, j, h⟩
      exact ⟨flipAt i e, j, by rwa [flipAt_comm]⟩
    · rintro ⟨e, j, h⟩
      exact ⟨flipAt i e, j, by rwa [flipAt_comm i j, flipAt_flipAt]⟩
  exact and_congr
    (key fun e e' ↦ g (update x i (2 * c - x i) + corner L e) =
      g (update x i (2 * c - x i) + corner L e'))
    (key fun e e' ↦ g (update x i (2 * c - x i) + corner L e) ≠
      g (update x i (2 * c - x i) + corner L e'))

section Order

variable {ℓ : ℕ} [NeZero ℓ]

variable (X) in
/-- **The hypotheses on a law**: a probability `ρ` on the configurations for which all cubes of a
set `T` are mixed with a probability of at most `u^{4 |T|}`. -/
structure HasFewMixedCubes (ρ : ((Fin D → ZMod (2 * (2 * ℓ))) → X) → ℝ) (u : ℝ) : Prop where
  nonneg : ∀ g, 0 ≤ ρ g
  sum_eq_one : ∑ g, ρ g = 1
  mixed_le : ∀ T : Finset (Fin D → ZMod (2 * (2 * ℓ))),
    eventWeight ρ {g | ∀ x ∈ T, IsMixedCube g x} ≤ u ^ (4 * #T)

/-- **The chessboard estimate** for the mixed cubes. -/
theorem hasFewMixedCubes [MeasurableSpace X] [MeasurableSingletonClass X] [Nonempty X]
    {W : ((Fin D → ZMod (2 * (2 * ℓ))) → X) → ℝ}
    (hW : IsReflectedLaw (D := D) (ProbabilityTheory.uniformOn (Set.univ : Set X)) W)
    (hW0 : 0 < ∑ g, W g) {c : (Fin D → ZMod (2 * (2 * ℓ))) → Bool}
    (hc : ∀ x i, c (x + Pi.single i 1) = !c x) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (h : ∀ τ : Fin D → Bool, eventWeight W {g | ∀ β, IsMixedCube g (cubeBase τ β)} ≤
      (u ^ (4 * 2 ^ D)) ^ ((2 * ℓ) ^ D) * ∑ g, W g) :
    HasFewMixedCubes X (fun g ↦ (∑ g, W g)⁻¹ * W g) u := by
  classical
  have hsum : ∑ g, (∑ g, W g)⁻¹ * W g = 1 := by
    rw [← mul_sum, inv_mul_cancel₀ hW0.ne']
  refine ⟨fun g ↦ mul_nonneg (inv_nonneg.2 hW0.le) (hW.nonneg g), hsum, fun T ↦ ?_⟩
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card X = N + 1 :=
    Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  let e : X ≃ Fin (N + 1) := Fintype.equivFinOfCardEq hN
  set ρ : ((Fin D → ZMod (2 * (2 * ℓ))) → Fin (N + 1)) → ℝ :=
    fun n ↦ (∑ g, W g)⁻¹ * W ((stagger e c).symm n) with hρ
  have hρ0 : ∀ n, 0 ≤ ρ n := fun n ↦ mul_nonneg (inv_nonneg.2 hW0.le) (hW.nonneg _)
  have hev : ∀ S : Set ((Fin D → ZMod (2 * (2 * ℓ))) → X),
      eventWeight ρ {n | (stagger e c).symm n ∈ S} =
        eventWeight (fun g ↦ (∑ g, W g)⁻¹ * W g) S := fun S ↦ by
    rw [eventWeight, eventWeight, ← Equiv.sum_comp (stagger e c)]
    refine sum_congr rfl fun g _ ↦ ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Equiv.symm_apply_apply, hρ]
  have hB : IsCubeCondition (N := N) (L := 2 * (2 * ℓ)) (D := D)
      fun n x ↦ IsMixedCube ((stagger e c).symm n) x := by
    refine ⟨fun n n' x hn ↦ ?_, fun i k n x ↦ ?_⟩
    · have h1 : ∀ e', (stagger e c).symm n (x + corner _ e') =
          (stagger e c).symm n' (x + corner _ e') := fun e' ↦ by
        change e.symm _ = e.symm _
        rw [hn]
      simp only [IsMixedCube, h1]
    · obtain ⟨g, rfl⟩ := (stagger e c).surjective n
      rw [reflectOccupation_stagger e hc, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact isMixedCube_reflect i k g x
  have hq0 : (0 : ℝ) ≤ u ^ (4 * 2 ^ D) := pow_nonneg hu0 _
  have h1 := (isTorusReflectionPositive_stagger e hW hc).sum_cubes_pow_le hρ0 (by
      rw [← Equiv.sum_comp (stagger e c)]
      simpa only [Equiv.symm_apply_apply] using hsum) hB hq0 (pow_le_one₀ hu0 hu1) (fun τ ↦ by
      have hcard : Fintype.card (Fin D → ZMod (2 * ℓ)) = (2 * ℓ) ^ D := by simp [ZMod.card]
      have h2 := hev {g | ∀ β, IsMixedCube g (cubeBase τ β)}
      have h3 : eventWeight (fun g ↦ (∑ g, W g)⁻¹ * W g)
          {g | ∀ β, IsMixedCube g (cubeBase τ β)} = (∑ g, W g)⁻¹ *
            eventWeight W {g | ∀ β, IsMixedCube g (cubeBase τ β)} := by
        rw [eventWeight, eventWeight, mul_sum]
        refine sum_congr rfl fun g _ ↦ ?_
        rw [Set.indicator_apply, Set.indicator_apply]
        split_ifs <;> simp
      rw [cubeWeight, hcard]
      simp only [forall_const]
      refine h2.trans_le ?_
      rw [h3, inv_mul_le_iff₀ hW0]
      exact (h τ).trans_eq (mul_comm _ _)) T
  have h2 := hev {g | ∀ x ∈ T, IsMixedCube g x}
  refine le_of_pow_le_pow_left₀ (n := 2 ^ D) (by positivity) (pow_nonneg hu0 _) ?_
  rw [← h2]
  refine h1.trans (le_of_eq ?_)
  rw [← pow_mul, ← pow_mul]
  ring_nf

/-- All links of the cube are ordered. -/
def IsOrderedCube (g : (Fin D → ZMod L) → X) (x : Fin D → ZMod L) : Prop :=
  ∀ (e : Fin D → Bool) (i : Fin D), g (x + corner L e) = g (x + corner L (flipAt i e))

omit [Fintype X] in
/-- **Between an ordered cube and one that is not there is a mixed cube.** -/
theorem isMixedCube_or_of_not_iff (hD : 2 ≤ D) {g : (Fin D → ZMod L) → X} {x : Fin D → ZMod L}
    {k : Fin D} (h : ¬ (IsOrderedCube g x ↔ IsOrderedCube g (x + Pi.single k 1))) :
    IsMixedCube g x ∨ IsMixedCube g (x + Pi.single k 1) := by
  have : Nontrivial (Fin D) := Fin.nontrivial_iff_two_le.2 hD
  obtain ⟨i, hi⟩ := exists_ne k
  by_contra! hm
  obtain ⟨h1, h2⟩ := hm
  -- a cube that is not mixed is ordered or has no ordered link
  have key : ∀ y, ¬ IsMixedCube g y → IsOrderedCube g y ∨ ∀ (e : Fin D → Bool) (i : Fin D),
      g (y + corner L e) ≠ g (y + corner L (flipAt i e)) := fun y hy ↦ by
    by_contra! h3
    obtain ⟨h4, h5⟩ := h3
    refine hy ⟨h5, ?_⟩
    simpa only [IsOrderedCube, not_forall] using h4
  -- the common link
  set e₀ : Fin D → Bool := fun _ ↦ false with he₀
  have hc : ∀ e : Fin D → Bool, e k = false →
      x + corner L (flipAt k e) = x + Pi.single k 1 + corner L e := fun e he ↦ by
    rw [corner_flipAt_of_false he]
    abel
  have h3 : flipAt i (flipAt k e₀) = flipAt k (flipAt i e₀) := flipAt_comm _ _ _
  have h4 : flipAt i e₀ k = false := by simp [flipAt, he₀, hi.symm]
  have h5 : g (x + corner L (flipAt k e₀)) = g (x + corner L (flipAt i (flipAt k e₀))) ↔
      g (x + Pi.single k 1 + corner L e₀) = g (x + Pi.single k 1 + corner L (flipAt i e₀)) := by
    rw [h3, hc _ h4, hc _ rfl]
  rcases key _ h1 with h6 | h6 <;> rcases key _ h2 with h7 | h7
  · exact h ⟨fun _ ↦ h7, fun _ ↦ h6⟩
  · exact h7 e₀ i (h5.1 (h6 (flipAt k e₀) i))
  · exact h6 (flipAt k e₀) i (h5.2 (h7 e₀ i))
  · exact h ⟨fun h8 ↦ absurd (h8 e₀ i) (h6 e₀ i), fun h8 ↦ absurd (h8 e₀ i) (h7 e₀ i)⟩

namespace HasFewMixedCubes

variable {ρ : ((Fin D → ZMod (2 * (2 * ℓ))) → X) → ℝ} {u : ℝ} (hρ : HasFewMixedCubes X ρ u)
  {A : ((Fin D → ZMod (2 * (2 * ℓ))) → X) → (Fin D → ZMod (2 * (2 * ℓ))) → Prop}
  (hA : ∀ g x k, ¬ (A g x ↔ A g (x + Pi.single k 1)) →
    IsMixedCube g x ∨ IsMixedCube g (x + Pi.single k 1))

include hρ

include hA in
/-- Many walls of a set are improbable, if every wall has a mixed cube at one of its ends. -/
theorem sum_walls_le (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {i j : Fin D} (hij : i ≠ j)
    (x : Fin D → ZMod (2 * (2 * ℓ))) (Q : Finset (PlaneLink (2 * (2 * ℓ)))) :
    eventWeight ρ {g | Q ⊆ planeWalls fun p ↦ A g (planePoint x i j p)} ≤
      (2 * u) ^ #Q := by
  classical
  -- the mixed cube at one of the ends of every link
  set pt : PlaneLink (2 * (2 * ℓ)) → Bool → (Fin D → ZMod (2 * (2 * ℓ))) :=
    fun l s ↦ planePoint x i j (if s then planeDst l else l.1) with hpt
  set F : (Q → Bool) → Set ((Fin D → ZMod (2 * (2 * ℓ))) → X) :=
    fun f ↦ {g | ∀ y ∈ univ.image fun l : Q ↦ pt l (f l), IsMixedCube g y} with hF
  have hsub : {g | Q ⊆ planeWalls fun p ↦ A g (planePoint x i j p)} ⊆ ⋃ f, F f :=
    fun g hg ↦ by
      have h1 : ∀ l : Q, ∃ s, IsMixedCube g (pt l s) := fun l ↦ by
        have h2 := mem_planeWalls.1 (hg l.2)
        rw [planePoint_planeDst x hij] at h2
        rcases hA _ _ _ h2 with h3 | h3
        · exact ⟨false, h3⟩
        · refine ⟨true, ?_⟩
          simp only [hpt, ite_true, planePoint_planeDst x hij]
          exact h3
      choose f hf using h1
      refine Set.mem_iUnion.2 ⟨f, fun y hy ↦ ?_⟩
      obtain ⟨l, -, rfl⟩ := mem_image.1 hy
      exact hf l
  have hunion : eventWeight ρ (⋃ f, F f) ≤ ∑ f, eventWeight ρ (F f) := by
    simp only [eventWeight]
    rw [sum_comm]
    refine sum_le_sum fun g _ ↦ ?_
    by_cases h : g ∈ ⋃ f, F f
    · obtain ⟨f, hf⟩ := Set.mem_iUnion.1 h
      rw [Set.indicator_of_mem h, ← Set.indicator_of_mem hf ρ]
      exact single_le_sum (f := fun f ↦ (F f).indicator ρ g)
        (fun f _ ↦ Set.indicator_nonneg (fun g _ ↦ hρ.nonneg g) _) (mem_univ f)
    · rw [Set.indicator_of_notMem h]
      exact sum_nonneg fun f _ ↦ Set.indicator_nonneg (fun g _ ↦ hρ.nonneg g) _
  have hterm : ∀ f, eventWeight ρ (F f) ≤ u ^ #Q := fun f ↦ by
    refine (hρ.mixed_le _).trans (pow_le_pow_of_le_one hu0 hu1 ?_)
    -- every vertex of the plane has four links
    have h1 := card_le_mul_card_image (univ : Finset Q) (f := fun l : Q ↦ pt l (f l)) 4
      fun y hy ↦ by
        obtain ⟨l₀, -, hl₀⟩ := mem_image.1 hy
        set p : ZMod (2 * (2 * ℓ)) × ZMod (2 * (2 * ℓ)) :=
          if f l₀ then planeDst l₀.1 else l₀.1.1 with hp
        have hyp : planePoint x i j p = y := hl₀
        refine le_trans (card_le_card_of_injOn (t := ({(p, false), (p, true),
          ((p.1 - 1, p.2), false), ((p.1, p.2 - 1), true)} : Finset (PlaneLink (2 * (2 * ℓ)))))
            (fun l ↦ l.1) (fun l hl ↦ ?_) fun l _ l' _ h ↦ Subtype.ext h) card_le_four
        have h2 : pt l (f l) = y := by simpa using hl
        rw [← hyp] at h2
        have h3 := planePoint_injective x hij h2
        obtain ⟨⟨⟨a, b⟩, s⟩, hlQ⟩ := l
        cases hfl : f ⟨((a, b), s), hlQ⟩
        · rw [hfl] at h3
          simp only [Bool.false_eq_true, ite_false] at h3
          rw [← h3]
          cases s <;> simp
        · rw [hfl] at h3
          simp only [ite_true] at h3
          rw [← h3]
          cases s <;> simp [planeDst]
    rwa [card_univ, Fintype.card_coe] at h1
  calc _ ≤ ∑ f, eventWeight ρ (F f) := (eventWeight_mono hρ.nonneg hsub).trans hunion
    _ ≤ ∑ _f : Q → Bool, u ^ #Q := sum_le_sum fun f _ ↦ hterm f
    _ = _ := by simp [mul_pow]

include hA in
/-- **Peierls' bound for two cubes** whose vertices differ in one coordinate. -/
theorem separated_le_of_update (hu0 : 0 ≤ u) (hu : 32 * Real.exp 1 * u ≤ 1)
    {i j : Fin D} (hij : i ≠ j) (x : Fin D → ZMod (2 * (2 * ℓ))) (a : ZMod (2 * (2 * ℓ))) :
    eventWeight ρ {g | ¬ (A g x ↔ A g (update x i a))} ≤
      256 * Real.exp 1 * u := by
  classical
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hu1 : u ≤ 1 := by nlinarith
  set A' : ((Fin D → ZMod (2 * (2 * ℓ))) → X) → ZMod (2 * (2 * ℓ)) × ZMod (2 * (2 * ℓ)) → Prop :=
    fun g p ↦ A g (planePoint x i j p) with hA'
  have hP : ∀ Q : Finset (PlaneLink (2 * (2 * ℓ))),
      ∑ g with Q ⊆ planeWalls (A' g), ρ g ≤ (2 * u) ^ #Q := fun Q ↦ by
    have h1 := eventWeight_eq_sum_filter ρ {g | Q ⊆ planeWalls (A' g)}
    simp only [Set.mem_ofPred_eq] at h1
    rw [← h1]
    exact hρ.sum_walls_le hA hu0 hu1 hij x Q
  have h := sum_separated_le hρ.nonneg (by positivity) (by linarith) hP (x i) (x j)
    (m := (a - x i).val) (ZMod.val_lt _).le
  have h1 := eventWeight_eq_sum_filter ρ
    {g | ¬ (A' g (x i, x j) ↔ A' g (x i + ((a - x i).val : ℕ), x j))}
  simp only [Set.mem_ofPred_eq] at h1
  rw [← h1] at h
  refine (eventWeight_mono hρ.nonneg fun g hg ↦ ?_).trans (h.trans_eq (by ring))
  have h2 : planePoint x i j (x i, x j) = x := by simp [planePoint]
  have h3 : planePoint x i j (x i + ((a - x i).val : ℕ), x j) = update x i a := by
    rw [ZMod.natCast_zmod_val, add_sub_cancel]
    funext k
    by_cases h1 : k = j
    · subst h1
      simp [planePoint, hij.symm]
    · simp [planePoint, h1]
  simpa only [hA', Set.mem_ofPred_eq, h2, h3] using hg

include hA in
/-- **Peierls' bound for any two cubes.** -/
theorem separated_le (hD : 2 ≤ D) (hu0 : 0 ≤ u) (hu : 32 * Real.exp 1 * u ≤ 1)
    (x y : Fin D → ZMod (2 * (2 * ℓ))) :
    eventWeight ρ {g | ¬ (A g x ↔ A g y)} ≤
      D * (256 * Real.exp 1 * u) := by
  have key : ∀ J : Finset (Fin D),
      eventWeight ρ {g | ¬ (A g x ↔ A g (J.piecewise y x))} ≤
        J.card * (256 * Real.exp 1 * u) := fun J ↦ by
    induction J using Finset.induction_on with
    | empty => simp [eventWeight]
    | insert i J hi ih =>
      have : Nontrivial (Fin D) := Fin.nontrivial_iff_two_le.2 hD
      obtain ⟨j, hj⟩ := exists_ne i
      have h1 := hρ.separated_le_of_update hA hu0 hu hj.symm (J.piecewise y x) (y i)
      rw [← piecewise_insert] at h1
      rw [card_insert_of_notMem hi]
      push_cast
      rw [add_mul, one_mul]
      refine le_trans ((eventWeight_mono hρ.nonneg fun g hg ↦ ?_).trans
        (eventWeight_union_le hρ.nonneg _ _)) (add_le_add ih h1)
      simp only [Set.mem_union, Set.mem_ofPred_eq] at hg ⊢
      tauto
  have h := key univ
  rwa [piecewise_univ, card_univ, Fintype.card_fin] at h

/-- A mixed cube is improbable. -/
theorem mixed_one_le (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (x : Fin D → ZMod (2 * (2 * ℓ))) :
    eventWeight ρ {g | IsMixedCube g x} ≤ u := by
  have h := hρ.mixed_le {x}
  simp only [mem_singleton, forall_eq, card_singleton, mul_one] at h
  exact h.trans (pow_le_of_le_one hu0 hu1 (by norm_num))

omit hρ [NeZero ℓ] in
/-- In a cube that is not mixed a link is ordered if and only if the cube is. -/
theorem _root_.LGT.Potts.link_iff_of_not_mixed {L : ℕ} {g : (Fin D → ZMod L) → X}
    {e : (Fin D → ZMod L) × Fin D} (h : ¬ IsMixedCube g e.1) :
    g e.1 = g (e.1 + Pi.single e.2 1) ↔ IsOrderedCube g e.1 := by
  set e₀ : Fin D → Bool := fun _ ↦ false with he₀
  have h0 : corner L e₀ = 0 := by funext i; simp [corner, he₀]
  have h1 : g (e.1 + corner L e₀) = g (e.1 + corner L (flipAt e.2 e₀)) ↔
      g e.1 = g (e.1 + Pi.single e.2 1) := by
    rw [corner_flipAt_of_false rfl, h0, zero_add, add_zero]
  constructor
  · intro h2
    by_contra h3
    refine h ⟨⟨e₀, e.2, h1.2 h2⟩, ?_⟩
    simpa only [IsOrderedCube, not_forall] using h3
  · exact fun h2 ↦ h1.1 (h2 e₀ e.2)

/-- **An ordered and a disordered link together are improbable**, at any distance. -/
theorem ordered_disordered_le (hD : 2 ≤ D) (hu0 : 0 ≤ u) (hu : 32 * Real.exp 1 * u ≤ 1)
    (e e' : (Fin D → ZMod (2 * (2 * ℓ))) × Fin D) :
    eventWeight ρ {g | e ∈ orderedLinks g ∧ e' ∉ orderedLinks g} ≤
      (256 * Real.exp 1 * D + 2) * u := by
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hu1 : u ≤ 1 := by nlinarith
  have h1 := hρ.mixed_one_le hu0 hu1 e.1
  have h2 := hρ.mixed_one_le hu0 hu1 e'.1
  have h3 := hρ.separated_le (A := IsOrderedCube) (fun _ _ _ ↦ isMixedCube_or_of_not_iff hD)
    hD hu0 hu
    e.1 e'.1
  calc _ ≤ eventWeight ρ ({g | IsMixedCube g e.1} ∪ ({g | IsMixedCube g e'.1} ∪
        {g | ¬ (IsOrderedCube g e.1 ↔ IsOrderedCube g e'.1)})) := by
        refine eventWeight_mono hρ.nonneg fun g hg ↦ ?_
        by_contra h4
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h4
        obtain ⟨h5, h6, h7⟩ := h4
        obtain ⟨h8, h9⟩ := hg
        rw [mem_orderedLinks] at h8 h9
        exact h9 ((link_iff_of_not_mixed h6).2 (h7.1 ((link_iff_of_not_mixed h5).1 h8)))
    _ ≤ _ := (eventWeight_union_le hρ.nonneg _ _).trans
        (add_le_add_right (eventWeight_union_le hρ.nonneg _ _) _)
    _ ≤ u + (u + D * (256 * Real.exp 1 * u)) := add_le_add h1 (add_le_add h2 h3)
    _ = _ := by ring

/-- **In the ordered phase the spins agree at any distance.** If a link at `x` is disordered with a
probability of at most `v`, then `g_x ≠ g_y` with a probability of at most `v + (256 e D + 1) u`. -/
theorem ne_le (hD : 2 ≤ D) (hu0 : 0 ≤ u) (hu : 32 * Real.exp 1 * u ≤ 1)
    (x y : Fin D → ZMod (2 * (2 * ℓ))) (i : Fin D) {v : ℝ}
    (hv : eventWeight ρ {g | (x, i) ∉ orderedLinks g} ≤ v) :
    eventWeight ρ {g | g x ≠ g y} ≤ v + (256 * Real.exp 1 * D + 1) * u := by
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hu1 : u ≤ 1 := by nlinarith
  -- the ordered cubes with the spin `g_x`
  have hstep : ∀ (g : (Fin D → ZMod (2 * (2 * ℓ))) → X) z k, IsOrderedCube g z →
      g z = g (z + Pi.single k 1) := fun g z k h ↦ by
    have h0 : corner (2 * (2 * ℓ)) (fun _ : Fin D ↦ false) = 0 := by funext i; simp [corner]
    have h1 := h (fun _ ↦ false) k
    rwa [corner_flipAt_of_false rfl, h0, zero_add, add_zero] at h1
  have h3 := hρ.separated_le (A := fun g z ↦ IsOrderedCube g z ∧ g z = g x) (fun g z k h ↦ by
      refine isMixedCube_or_of_not_iff hD fun h1 ↦ h ?_
      by_cases h2 : IsOrderedCube g z
      · rw [← hstep g z k h2]
        exact and_congr_left fun _ ↦ h1
      · exact ⟨fun h3 ↦ absurd h3.1 h2, fun h3 ↦ absurd (h1.2 h3.1) h2⟩) hD hu0 hu x y
  have h1 := hρ.mixed_one_le hu0 hu1 x
  calc _ ≤ eventWeight ρ ({g | (x, i) ∉ orderedLinks g} ∪ ({g | IsMixedCube g x} ∪
        {g | ¬ ((IsOrderedCube g x ∧ g x = g x) ↔ (IsOrderedCube g y ∧ g y = g x))})) := by
        refine eventWeight_mono hρ.nonneg fun g hg ↦ ?_
        by_contra h4
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h4
        obtain ⟨h5, h6, h7⟩ := h4
        have h8 := (link_iff_of_not_mixed (e := (x, i)) h6).1 (mem_orderedLinks.1 h5)
        exact hg (h7.1 ⟨h8, trivial⟩).2.symm
    _ ≤ _ := (eventWeight_union_le hρ.nonneg _ _).trans
        (add_le_add_right (eventWeight_union_le hρ.nonneg _ _) _)
    _ ≤ v + (u + D * (256 * Real.exp 1 * u)) := add_le_add hv (add_le_add h1 h3)
    _ = _ := by ring

end HasFewMixedCubes

end Order

end Potts

end LGT
