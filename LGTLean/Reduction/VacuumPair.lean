/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.VacuumParts

/-!
# Two vacua with a small difference of the energy

Let `h_b ≥ 0` be energies of the configurations, and let `a`, `q` be two configurations: `a` has the
energy zero, and `q` has inside every set `X` the energy `∑_{I_b ⊆ X} h_b(q) ≥ μ |X|`, with a small
number `μ`. In a lattice gauge theory `a` and `q` are the two fillings of the sublattices, and the
energy of `q` is a small staggered mass. `a` is the vacuum and `q` a false vacuum.

**On which sets `q` is low.** On a small set `q` is treated like a second vacuum. This is possible
if the energy increases by every local change of `q` inside the set: for example if `μ |X| ≤ J`, or,
on a lattice in `D` dimensions, if `μ |X|^{1/D} ≤ c J`, since a region with `a` inside `q` has
walls. On a large set `q` is an excited configuration like the others. The structure
`LGT.PatternGap.IsVacuumPair` contains the small sets `Sm` and the sets `Λ X` of the labels of the
low configurations inside `X`.

* `LGT.PatternGap.IsVacuumPair.lowCut_mul_lowCut`: a configuration that is low inside `Z` is low
  inside the subsets of `Z`.
* `LGT.PatternGap.IsVacuumSpace`: spaces of local operators that are constants on `a` and on `q`,
  and do not connect them unless they act on at least `n₀` sites. The two constants can differ. The
  configurations that they reach from `q` inside a small set have a large enough energy. This is
  not asked of all configurations inside the set: two large regions with `a`, joined by a path with
  `q`, can have a small energy inside a set and a large boundary outside.
* `LGT.PatternGap.IsVacuumSpace.exists_parts`: a local operator is the sum of a constant, a multiple
  `d P_q` of the projection on `q`, a remainder on at least `n₀` sites, creators and their adjoints,
  and an operator that vanishes on the low configurations.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum Filter Topology
open scoped lp

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B : Type*} [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼}
  {a q : 𝔼 → κ} {X Y Z : Finset 𝔼} {T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {J θ μ τ : ℝ}
  {𝒮 : Set (Finset 𝔼)} {Sm : Finset 𝔼 → Prop} {Λ : Finset 𝔼 → Set (B → ℝ)} {ω : B → ℝ}

/-! ### The low configurations -/

/-- **A vacuum `a` and a false vacuum `q`.** The energy of a configuration is `∑_b ω_b h_b`. The
energies vanish on `a`; on `q` they are at least `θ μ |X|` inside `X`, for the sets `X` in a class
`𝒮`, for example connected sets. `Sm` are the small sets, and `Λ X` are the labels of `a` and, if
`X` is small, of `q`. For the sets that are not in the class all labels are in `Λ X`, so that the
conditions on the energy are empty. The other configurations have an energy of at least `θ J`, and
inside a small set they differ from `q` by at least `J`. The energy of `q` inside a small set is at
most `J` if the weights are left out: with a large weight of these energies a small set can have
any number of sites. -/
structure IsVacuumPair (ω : B → ℝ) (h : B → (𝔼 → κ) → ℝ) (I : B → Finset 𝔼) (J θ μ : ℝ)
    (a q : 𝔼 → κ) (𝒮 : Set (Finset 𝔼)) (Sm : Finset 𝔼 → Prop) (Λ : Finset 𝔼 → Set (B → ℝ)) :
    Prop where
  one_le : ∀ b, 1 ≤ ω b
  nonneg : ∀ b x, 0 ≤ h b x
  zero : ∀ b, h b a = 0
  small_mono : ∀ X Z, X ⊆ Z → Sm Z → Sm X
  mem_iff : ∀ X ∈ 𝒮, ∀ l, l ∈ Λ X ↔ l = energyLabel h I X a ∨ Sm X ∧ l = energyLabel h I X q
  mem_of_notMem : ∀ X ∉ 𝒮, ∀ l, l ∈ Λ X
  ne : ∀ X ∈ 𝒮, X.Nonempty → energyLabel h I X a ≠ energyLabel h I X q
  gap : ∀ X x, energyLabel h I X x ∉ Λ X → θ * J ≤ weightedEnergy ω (energyLabel h I X x)
  gap_small : ∀ X x, Sm X → energyLabel h I X x ∉ Λ X →
    J ≤ excess ω h I q X (energyLabel h I X x)
  cap : ∀ X, Sm X → labelEnergy (energyLabel h I X q) ≤ J
  mass : ∀ X ∈ 𝒮, θ * (μ * X.card) ≤ weightedEnergy ω (energyLabel h I X q)
  mass_le : ∀ X, Sm X → X.Nonempty → μ ≤ J

namespace IsVacuumPair

variable (hp : IsVacuumPair ω h I J θ μ a q 𝒮 Sm Λ)

include hp

theorem label_zero (X : Finset 𝔼) : energyLabel h I X a = 0 := by
  funext b
  rw [energyLabel, hp.zero, ite_self]; rfl

/-- The excess from the vacuum is the energy. -/
theorem excess_eq (X : Finset 𝔼) (l : B → ℝ) : excess ω h I a X l = weightedEnergy ω l :=
  Finset.sum_congr rfl fun b _ ↦ by rw [excessAt, hp.label_zero X, Pi.zero_apply, sub_zero]

/-- The energy inside a small set without the weights. -/
theorem cap_small (X : Finset 𝔼) (hX : Sm X) (l : B → ℝ) :
    labelEnergy l ≤ excess ω h I q X l + J :=
  (labelEnergy_le_excess_add hp.one_le l).trans (add_le_add le_rfl (hp.cap X hX))

theorem mem_mono (hZ : Z ∈ 𝒮) (hXZ : X ⊆ Z) {x : 𝔼 → κ} (hx : energyLabel h I Z x ∈ Λ Z) :
    energyLabel h I X x ∈ Λ X := by
  have h1 : ∀ y, energyLabel h I Z x = energyLabel h I Z y →
      energyLabel h I X x = energyLabel h I X y := fun y hy ↦ by
    rw [← restrictLabel_comp hXZ, Function.comp, Function.comp, hy]
  by_cases hX : X ∈ 𝒮
  swap
  · exact hp.mem_of_notMem X hX _
  rcases (hp.mem_iff Z hZ _).1 hx with h2 | ⟨h2, h3⟩
  · exact (hp.mem_iff X hX _).2 (.inl (h1 a h2))
  · exact (hp.mem_iff X hX _).2 (.inr ⟨hp.small_mono X Z hXZ h2, h1 q h3⟩)

theorem mem_a (X : Finset 𝔼) {l : B → ℝ} (hl : l = energyLabel h I X a) : l ∈ Λ X := by
  by_cases hX : X ∈ 𝒮
  exacts [(hp.mem_iff X hX l).2 (.inl hl), hp.mem_of_notMem X hX l]

theorem mem_q (hS : Sm X) {l : B → ℝ} (hl : l = energyLabel h I X q) : l ∈ Λ X := by
  by_cases hX : X ∈ 𝒮
  exacts [(hp.mem_iff X hX l).2 (.inr ⟨hS, hl⟩), hp.mem_of_notMem X hX l]

/-- **Inside a small set the configurations that differ from `q` have an excess of at least
`θ μ`.** -/
theorem le_excess_of_ne (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hμ : 0 ≤ μ) (hS : X ∈ 𝒮) (hX : X.Nonempty)
    (hs : Sm X) {x : 𝔼 → κ} (hx : energyLabel h I X x ≠ energyLabel h I X q) :
    θ * μ ≤ excess ω h I q X (energyLabel h I X x) := by
  by_cases h1 : energyLabel h I X x ∈ Λ X
  · rcases (hp.mem_iff X hS _).1 h1 with h2 | ⟨-, h2⟩
    · have h3 : excess ω h I q X (energyLabel h I X x) =
          weightedEnergy ω (energyLabel h I X q) := Finset.sum_congr rfl fun b _ ↦ by
        rw [excessAt, h2, hp.label_zero X, Pi.zero_apply, zero_sub, abs_neg]
      rw [h3]
      refine le_trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hμ ?_) hθ) (hp.mass X hS)
      exact_mod_cast hX.card_pos
    · exact absurd h2 hx
  · refine le_trans ?_ (hp.gap_small X x hs h1)
    nlinarith [hp.mass_le X hs hX]

/-- For a set that is not in the class every configuration is low. -/
theorem lowCut_of_notMem (hX : X ∉ 𝒮) : lowCut h I Λ X = 1 :=
  ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun _ ↦
    lowCut_apply_of_mem (hp.mem_of_notMem X hX _) ψ)

/-- For the empty set and the sets that are not in the class every configuration is low. -/
theorem lowCut_of_or (hI : ∀ b, (I b).Nonempty) (hX : X = ∅ ∨ X ∉ 𝒮) : lowCut h I Λ X = 1 := by
  rcases hX with rfl | hX
  · refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
    refine lowCut_apply_of_mem (hp.mem_a ∅ ?_) ψ
    funext b
    have h1 : ¬I b ⊆ ∅ := fun h0 ↦ Finset.not_nonempty_empty ((hI b).mono h0)
    rw [energyLabel, energyLabel, ite_eq_right h1, ite_eq_right h1]
  · exact hp.lowCut_of_notMem hX

/-- A configuration that is low inside `Z` is low inside the subsets of `Z`. -/
theorem lowCut_mul_lowCut (hZ : Z ∈ 𝒮) (hXZ : X ⊆ Z) :
    lowCut h I Λ Z * lowCut h I Λ X = lowCut h I Λ Z := by
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
  change lowCut h I Λ Z (lowCut h I Λ X ψ) x = lowCut h I Λ Z ψ x
  by_cases hx : energyLabel h I Z x ∈ Λ Z
  · rw [lowCut_apply_of_mem hx, lowCut_apply_of_mem hx, lowCut_apply_of_mem (hp.mem_mono hZ hXZ hx)]
  · rw [lowCut_apply_of_notMem hx, lowCut_apply_of_notMem hx]

theorem lowCut_mul_eq_zero (hZ : Z ∈ 𝒮) (hXZ : X ⊆ Z) (hT : lowCut h I Λ X * T = 0) :
    lowCut h I Λ Z * T = 0 := by
  rw [← hp.lowCut_mul_lowCut hZ hXZ, mul_assoc, hT, mul_zero]

theorem lowCut_mul_vacCut : lowCut h I Λ X * vacCut h I a X = vacCut h I a X := by
  classical
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
  change lowCut h I Λ X (labelCut _ _ ψ) x = labelCut _ _ ψ x
  by_cases hx : energyLabel h I X x = energyLabel h I X a
  · exact lowCut_apply_of_mem (hp.mem_a X hx) _
  · rw [labelCut_apply, ite_eq_right hx]
    by_cases h1 : energyLabel h I X x ∈ Λ X
    · rw [lowCut_apply_of_mem h1, labelCut_apply, ite_eq_right hx]
    · exact lowCut_apply_of_notMem h1 _

theorem lowCut_mul_vacCut_small (hX : Sm X) :
    lowCut h I Λ X * vacCut h I q X = vacCut h I q X := by
  classical
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
  change lowCut h I Λ X (labelCut _ _ ψ) x = labelCut _ _ ψ x
  by_cases hx : energyLabel h I X x = energyLabel h I X q
  · exact lowCut_apply_of_mem (hp.mem_q hX hx) _
  · rw [labelCut_apply, ite_eq_right hx]
    by_cases h1 : energyLabel h I X x ∈ Λ X
    · rw [lowCut_apply_of_mem h1, labelCut_apply, ite_eq_right hx]
    · exact lowCut_apply_of_notMem h1 _

theorem vacCut_mul_vacCut_ne (hS : X ∈ 𝒮) (hX : X.Nonempty) : vacCut h I a X * vacCut h I q X = 0 :=
  labelCut_mul_of_ne (hp.ne X hS hX)

theorem vacCut_mul_vacCut_ne' (hS : X ∈ 𝒮) (hX : X.Nonempty) :
    vacCut h I q X * vacCut h I a X = 0 :=
  labelCut_mul_of_ne (hp.ne X hS hX).symm

/-- **The low configurations** inside a nonempty set are `a` and, if the set is small, `q`. -/
theorem lowCut_eq (hS : X ∈ 𝒮) (hX : X.Nonempty) [Decidable (Sm X)] :
    lowCut h I Λ X = vacCut h I a X + if Sm X then vacCut h I q X else 0 := by
  classical
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
  have hne := hp.ne X hS hX
  have h1 : (vacCut h I a X + if Sm X then vacCut h I q X else 0) ψ x =
      (if energyLabel h I X x = energyLabel h I X a then ψ x else 0) +
        if Sm X ∧ energyLabel h I X x = energyLabel h I X q then ψ x else 0 := by
    change labelCut _ _ ψ x + (if Sm X then vacCut h I q X else 0 :
      ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) ψ x = _
    rw [labelCut_apply]
    congr 1
    by_cases h2 : Sm X
    · rw [ite_eq_left h2]
      change labelCut _ _ ψ x = _
      rw [labelCut_apply]
      by_cases h3 : energyLabel h I X x = energyLabel h I X q
      · rw [ite_eq_left h3, ite_eq_left ⟨h2, h3⟩]
      · rw [ite_eq_right h3, ite_eq_right fun h4 ↦ h3 h4.2]
    · rw [ite_eq_right h2, ite_eq_right fun h4 ↦ h2 h4.1]; rfl
  rw [h1]
  by_cases hx : energyLabel h I X x ∈ Λ X
  · rw [lowCut_apply_of_mem hx]
    rcases (hp.mem_iff X hS _).1 hx with h2 | h2
    · rw [ite_eq_left h2, ite_eq_right fun h3 ↦ hne (h2.symm.trans h3.2), add_zero]
    · rw [ite_eq_right fun h3 ↦ hne (h3.symm.trans h2.2), ite_eq_left h2, zero_add]
  · rw [lowCut_apply_of_notMem hx, ite_eq_right fun h2 ↦ hx ((hp.mem_iff X hS _).2 (.inl h2)),
      ite_eq_right fun h2 ↦ hx ((hp.mem_iff X hS _).2 (.inr h2)), add_zero]

omit hp in
theorem star_lowCut : star (lowCut h I Λ X) = lowCut h I Λ X := (isSelfAdjoint_cut _).star_eq

omit hp in
theorem lowCut_mul_self : lowCut h I Λ X * lowCut h I Λ X = lowCut h I Λ X := by
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
  change lowCut h I Λ X (lowCut h I Λ X ψ) x = lowCut h I Λ X ψ x
  by_cases hx : energyLabel h I X x ∈ Λ X
  · rw [lowCut_apply_of_mem hx]
  · rw [lowCut_apply_of_notMem hx, lowCut_apply_of_notMem hx]

end IsVacuumPair

/-! ### Local operators -/

/-- **The spaces of local operators.** On `a` and on `q` a local operator is a constant. The two
constants can differ. Operators on fewer than `n₀` sites do not connect `a` and `q`. -/
structure IsVacuumSpace [Fintype 𝔼] [Fintype B] (ω : B → ℝ) (h : B → (𝔼 → κ) → ℝ)
    (I : B → Finset 𝔼) (a q : 𝔼 → κ) (𝒮 : Set (Finset 𝔼)) (Sm : Finset 𝔼 → Prop)
    (𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) (n₀ : ℕ) :
    Prop extends IsLocalSpace h I 𝒞 where
  /-- There are no operators for the sets that are not in the class. -/
  eq_zero : ∀ X ∉ 𝒮, ∀ A ∈ 𝒞 X, A = 0
  /-- The class contains the unions of its sets that meet. -/
  union_mem : ∀ X ∈ 𝒮, ∀ Y ∈ 𝒮, (X ∩ Y).Nonempty → X ∪ Y ∈ 𝒮
  /-- The products with the functions of the energies. -/
  diagonal_mul : ∀ X, ∀ A ∈ 𝒞 X, ∀ (D : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (g : (B → ℝ) → ℂ),
    (∀ ψ x, D ψ x = g (energyLabel h I X x) * ψ x) → D * A ∈ 𝒞 X
  /-- The constants on the two vacua. -/
  const : ∀ X, ∀ A ∈ 𝒞 X, IsSelfAdjoint A → ∀ p, p = a ∨ p = q → ∃ c : ℝ,
    vacCut h I p X * A * vacCut h I p X = (c : ℂ) • vacCut h I p X ∧ (c : ℂ) • 1 ∈ 𝒞 X
  /-- An operator on few sites does not connect the vacua. -/
  offdiag : ∀ X, Sm X → X.card < n₀ → ∀ A ∈ 𝒞 X, vacCut h I a X * A * vacCut h I q X = 0
  /-- **The change of the energy from `q`.** For a configuration that an operator on a small set
  reaches from `q` the change of the energy is at least half of the excess. In a lattice model all
  walls of such a configuration are inside the set. -/
  change : ∀ X, Sm X → ∀ A ∈ 𝒞 X, A * vacCut h I q X = A → ∀ ψ x, A ψ x ≠ 0 →
    energyLabel h I X x ≠ energyLabel h I X a → excess ω h I q X (energyLabel h I X x) ≤
      2 * (weightedEnergy ω (energyLabel h I X x) - weightedEnergy ω (energyLabel h I X q))

namespace IsVacuumSpace

variable [Fintype 𝔼] {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)} {n₀ : ℕ}

theorem vacCut_mul_mem (h𝒞 : IsVacuumSpace ω h I a q 𝒮 Sm 𝒞 n₀) (p : 𝔼 → κ) (hT : T ∈ 𝒞 X) :
    vacCut h I p X * T ∈ 𝒞 X := by
  classical
  refine h𝒞.diagonal_mul X T hT _ (fun l ↦ if l = energyLabel h I X p then 1 else 0) fun ψ x ↦ ?_
  rw [vacCut, labelCut_apply]
  split_ifs <;> simp

theorem mul_vacCut_mem (h𝒞 : IsVacuumSpace ω h I a q 𝒮 Sm 𝒞 n₀) (p : 𝔼 → κ) (hT : T ∈ 𝒞 X) :
    T * vacCut h I p X ∈ 𝒞 X := by
  have h1 := h𝒞.star_mem X _ (h𝒞.vacCut_mul_mem p (h𝒞.star_mem X T hT))
  rwa [star_mul, star_star, star_vacCut] at h1

theorem lowCut_mul_mem (h𝒞 : IsVacuumSpace ω h I a q 𝒮 Sm 𝒞 n₀) (hT : T ∈ 𝒞 X) :
    lowCut h I Λ X * T ∈ 𝒞 X := by
  classical
  refine h𝒞.diagonal_mul X T hT _ (fun l ↦ if l ∈ Λ X then 1 else 0) fun ψ x ↦ ?_
  split_ifs with hx
  · rw [lowCut_apply_of_mem hx, one_mul]
  · rw [lowCut_apply_of_notMem hx, zero_mul]

theorem mul_lowCut_mem (h𝒞 : IsVacuumSpace ω h I a q 𝒮 Sm 𝒞 n₀) (hT : T ∈ 𝒞 X) :
    T * lowCut h I Λ X ∈ 𝒞 X := by
  have h1 := h𝒞.star_mem X _ (h𝒞.lowCut_mul_mem (Λ := Λ) (h𝒞.star_mem X T hT))
  rwa [star_mul, star_star, IsVacuumPair.star_lowCut] at h1

omit [Fintype B] [Fintype 𝔼] in
theorem one_le_norm_vacCut (p : 𝔼 → κ) (X : Finset 𝔼) : 1 ≤ ‖vacCut h I p X‖ := by
  classical
  have h3 : vacCut h I p X (ketL2 p) = ketL2 p := lp.ext (funext fun x ↦ by
    rw [vacCut, labelCut_apply, ketL2_apply]
    by_cases hx : x = p
    · subst hx; rw [ite_eq_left rfl]
    · rw [ite_eq_right hx, ite_self])
  have h4 := (vacCut h I p X).le_opNorm (ketL2 p)
  have h5 : 0 < ‖(ketL2 p : ConfigL2 𝔼 κ)‖ := norm_pos_iff.2 fun h0 ↦ by
    have h6 := congrArg (fun ψ : ConfigL2 𝔼 κ ↦ ψ p) h0
    simp only [ketL2_apply, ite_true] at h6
    exact one_ne_zero h6
  rw [h3] at h4
  exact le_of_mul_le_mul_right (by rwa [one_mul]) h5

/-- The multiples of `1` in the space of a set that is not in the class. -/
theorem eq_zero_of_notMem (h𝒞 : IsVacuumSpace ω h I a q 𝒮 Sm 𝒞 n₀) (hX : X ∉ 𝒮) {d : ℝ}
    (hd : (d : ℂ) • 1 ∈ 𝒞 X) : d = 0 := by
  have h1 := congrArg (fun A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦ A (ketL2 a) a)
    (h𝒞.eq_zero X hX _ hd)
  change (d : ℂ) * ketL2 a a = 0 at h1
  rw [ketL2_apply, ite_eq_left rfl, mul_one] at h1
  exact_mod_cast h1

/-- The size of the constant on a vacuum of small energy. -/
theorem exists_const (h𝒞 : IsVacuumSpace ω h I a q 𝒮 Sm 𝒞 n₀) (hJ : 0 < J) (hT : T ∈ 𝒞 X)
    (hTs : IsSelfAdjoint T) (hτ : 0 ≤ τ) (hTτ : HasEnergyColumn h I J X T τ) {p : 𝔼 → κ}
    (hp : p = a ∨ p = q) (hpJ : labelEnergy (energyLabel h I X p) ≤ J) :
    ∃ c : ℝ, vacCut h I p X * T * vacCut h I p X = (c : ℂ) • vacCut h I p X ∧
      (c : ℂ) • 1 ∈ 𝒞 X ∧ |c| ≤ τ * J := by
  classical
  obtain ⟨c, hc, hcmem⟩ := h𝒞.const X T hT hTs p hp
  refine ⟨c, hc, hcmem, ?_⟩
  have h1 := norm_vacCut_mul_le (q := p) hτ hTτ hpJ
  rw [hc, norm_smul, Complex.norm_real, Real.norm_eq_abs] at h1
  have h2 := one_le_norm_vacCut (h := h) (I := I) p X
  exact (le_mul_of_one_le_right (abs_nonneg c) h2).trans h1

open Classical in
/-- **The parts of a local operator** on a nonempty set. The constant is the one of the vacuum `a`,
and on a small set the multiple `d` of the projection on `q` is the difference of the constants. On
a large set `q` is not low, and its columns are contained in `N`. -/
theorem exists_parts (h𝒞 : IsVacuumSpace ω h I a q 𝒮 Sm 𝒞 n₀)
    (hp : IsVacuumPair ω h I J θ μ a q 𝒮 Sm Λ) (hJ : 0 < J) (hS : X ∈ 𝒮) (hX : X.Nonempty)
    (hT : T ∈ 𝒞 X)
    (hTs : IsSelfAdjoint T) (hτ : 0 ≤ τ) (hTτ : HasEnergyColumn h I J X T τ) :
    ∃ (c d : ℝ) (R N : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ),
      T = (c : ℂ) • 1 + (d : ℂ) • vacCut h I q X + R + ((1 - lowCut h I Λ X) * T * lowCut h I Λ X +
        star ((1 - lowCut h I Λ X) * T * lowCut h I Λ X)) + N ∧
      vacCut h I a X * T * vacCut h I a X = (c : ℂ) • vacCut h I a X ∧
      (Sm X → vacCut h I q X * T * vacCut h I q X = ((c + d : ℝ) : ℂ) • vacCut h I q X) ∧
      (¬Sm X → d = 0) ∧ |d| ≤ 2 * τ * J ∧ (d : ℂ) • 1 ∈ 𝒞 X ∧
      (X.card < n₀ → R = 0) ∧ ‖R‖ ≤ 2 * τ * J ∧ N ∈ 𝒞 X ∧ IsSelfAdjoint N ∧
      N * lowCut h I Λ X = 0 ∧ HasEnergyColumn h I J X N (2 * τ) ∧ (¬Sm X → R = 0) ∧
      N = (1 - lowCut h I Λ X) * (T - (c : ℂ) • 1) * (1 - lowCut h I Λ X) := by
  set L := lowCut h I Λ X with hL
  set P := vacCut h I a X with hP
  set Q := vacCut h I q X with hQ
  have ha0 : labelEnergy (energyLabel h I X a) ≤ J := by
    rw [hp.label_zero, labelEnergy_zero]; exact hJ.le
  have hLs : star L = L := IsVacuumPair.star_lowCut
  have hLL : L * L = L := IsVacuumPair.lowCut_mul_self
  have hPs : star P = P := star_vacCut
  have hQs : star Q = Q := star_vacCut
  obtain ⟨c, hc, hcm, hcτ⟩ := h𝒞.exists_const hJ hT hTs hτ hTτ (.inl rfl) ha0
  -- the operator without the constant
  set N := (1 - L) * (T - (c : ℂ) • 1) * (1 - L) with hN
  have hTc : T - (c : ℂ) • 1 ∈ 𝒞 X := Submodule.sub_mem _ hT hcm
  have hNm : N ∈ 𝒞 X := by
    have h1 : (1 - L) * (T - (c : ℂ) • 1) ∈ 𝒞 X := by
      rw [sub_mul, one_mul]
      exact Submodule.sub_mem _ hTc (h𝒞.lowCut_mul_mem hTc)
    rw [hN, mul_sub, mul_one]
    exact Submodule.sub_mem _ h1 (h𝒞.mul_lowCut_mem h1)
  have hTcs : IsSelfAdjoint (T - (c : ℂ) • 1) :=
    hTs.sub (IsSelfAdjoint.smul (Complex.conj_ofReal _) (.one _))
  have hNs : IsSelfAdjoint N := by
    rw [IsSelfAdjoint, hN, star_mul, star_mul, star_sub, star_one, hLs, hTcs.star_eq, mul_assoc]
  have hNL : N * L = 0 := by
    have h1 : (1 - L) * L = 0 := by rw [sub_mul, one_mul, hLL, sub_self]
    rw [hN, mul_assoc, h1, mul_zero]
  have hTcol : HasEnergyColumn h I J X (T - (c : ℂ) • 1) (2 * τ) := by
    have h1 := HasColumn.add hTτ (HasColumn.smul (hasEnergyColumn_one hJ (h := h) (I := I)
      (X := X)) (-(c : ℂ))) fun _ ↦ zero_le_one
    rw [neg_smul, ← sub_eq_add_neg] at h1
    refine h1.mono fun l ↦ ?_
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hJ.le.trans (le_max_right _ _))
    have h2 : |c| * J⁻¹ ≤ τ := by rwa [← div_eq_mul_inv, div_le_iff₀ hJ]
    linarith
  have hNcol : HasEnergyColumn h I J X N (2 * τ) := by
    have h1 := hasColumn_sub_lowCut_mul (Λ := Λ) (fun _ ↦ zero_le_one) hTcol
    intro l F
    refine le_trans (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ zero_le_one) (h1 l F)
    have h2 : (1 - L) * labelCut (energyLabel h I X) l =
        if l ∈ Λ X then 0 else labelCut (energyLabel h I X) l := by
      have h3 := congrArg star (lowCut_mul_labelCut (h := h) (I := I) (X := X) (Λ := Λ) l)
      have h4 : star (labelCut (energyLabel h I X) l) = labelCut (energyLabel h I X) l :=
        (isSelfAdjoint_cut _).star_eq
      rw [star_mul, h4, IsVacuumPair.star_lowCut] at h3
      rw [sub_mul, one_mul, h3]
      split_ifs
      · rw [h4, sub_self]
      · rw [star_zero, sub_zero]
    rw [hN, mul_assoc, mul_assoc _ (1 - L), h2, ← mul_assoc]
    split_ifs
    · rw [mul_zero, norm_zero]; exact norm_nonneg _
    · exact le_rfl
  -- the general decomposition
  have hgen : T = L * T * L + ((1 - L) * T * L + star ((1 - L) * T * L)) + (N +
      (c : ℂ) • (1 - L)) := by
    have h1 : star ((1 - L) * T * L) = L * T * (1 - L) := by
      rw [star_mul, star_mul, star_sub, star_one, hLs, hTs.star_eq, mul_assoc]
    have h2 : (1 - L) * (1 - L) = 1 - L := by
      rw [mul_sub, mul_one, sub_mul, one_mul, hLL, sub_self, sub_zero]
    have h3 : N = (1 - L) * T * (1 - L) - (c : ℂ) • (1 - L) := by
      have h4 : (1 - L) * (T - (c : ℂ) • 1) = (1 - L) * T - (c : ℂ) • (1 - L) := by
        rw [mul_sub (1 - L), mul_smul_comm, mul_one]
      rw [hN, h4, sub_mul ((1 - L) * T), smul_mul_assoc, h2]
    rw [h1, h3]
    noncomm_ring
  have hτJ : 0 ≤ τ * J := mul_nonneg hτ hJ.le
  by_cases hSm : Sm X
  · have hqJ : labelEnergy (energyLabel h I X q) ≤ J := hp.cap X hSm
    obtain ⟨c', hc', hcm', hcτ'⟩ := h𝒞.exists_const hJ hT hTs hτ hTτ (.inr rfl) hqJ
    have hLPQ : L = P + Q := by rw [hL, hp.lowCut_eq hS hX, ite_eq_left hSm]
    set R := P * T * Q + star (P * T * Q) with hR
    have hRs : star (P * T * Q) = Q * T * P := by
      rw [star_mul, star_mul, hPs, hQs, hTs.star_eq, mul_assoc]
    refine ⟨c, c' - c, R, N, ?_, hc, fun _ ↦ by rw [add_sub_cancel]; exact hc', fun h0 ↦
      absurd hSm h0, ?_, ?_, fun hXn ↦ ?_, ?_, hNm, hNs, hNL, hNcol,
      fun h0 ↦ absurd hSm h0, rfl⟩
    · have h1 : L * T * L = (c : ℂ) • P + (c' : ℂ) • Q + R := by
        rw [hR, hRs, ← hc, ← hc', hLPQ]
        noncomm_ring
      conv_lhs => rw [hgen, h1]
      have h2 : (c : ℂ) • (1 - L) = (c : ℂ) • (1 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) -
          (c : ℂ) • P - (c : ℂ) • Q := by rw [hLPQ, smul_sub, smul_add]; abel
      rw [h2]
      push_cast
      rw [sub_smul]
      abel
    · calc |c' - c| ≤ |c'| + |c| := abs_sub _ _
        _ ≤ 2 * τ * J := by linarith
    · have h1 := Submodule.sub_mem _ hcm' hcm
      rw [← sub_smul] at h1
      push_cast
      exact h1
    · rw [hR, h𝒞.offdiag X hSm hXn T hT, star_zero, add_zero]
    · refine (norm_add_le _ _).trans ?_
      rw [norm_star]
      linarith [norm_vacCut_mul_le (q := a) hτ hTτ hqJ]
  · have hLP : L = P := by rw [hL, hp.lowCut_eq hS hX, ite_eq_right hSm, add_zero]
    refine ⟨c, 0, 0, N, ?_, hc, fun h0 ↦ absurd h0 hSm, fun _ ↦ rfl, by rw [abs_zero]; linarith,
      by simp, fun _ ↦ rfl, by rw [norm_zero]; linarith, hNm, hNs, hNL, hNcol,
      fun _ ↦ rfl, rfl⟩
    have h1 : L * T * L = (c : ℂ) • L := by rw [hLP]; exact hc
    conv_lhs => rw [hgen, h1]
    rw [smul_sub, Complex.ofReal_zero, zero_smul]
    abel

end IsVacuumSpace

end PatternGap

end LGT

end
