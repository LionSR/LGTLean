/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDStrongCoupling
import LGTLean.Examples.ReindexSpectrum
import LGTLean.Examples.StrongCouplingUntruncated
import LGTLean.Gauge.FluxTube
import LGTLean.Reduction.LinkNet
import LGTLean.Reduction.FiniteVolume

/-!
# Translation of charge sectors by an integral Coulomb field

Consider the untruncated Hamiltonian of arXiv:1503.02312v2, line 726, with the
Gauss law of lines 749–752, on a finite lattice. Translating an electric field by
an integral gradient adds the same constant to every variational level
in a fixed charge sector. The constant is the difference of the two
classical electric energies. In particular, if the electrostatic minimizer
is integral, the magnetic term makes no change to the static potential.

The identities are deductions for this Hamiltonian. They apply to arbitrary
finite graphs and to any list of closed plaquette paths.
-/

open scoped lp ComplexConjugate
open Finset

noncomputable section

namespace LGT.CompactQED

open FluxTail Compression ZNLimit

variable {V E P : Type*} [Finite V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Λ : Lattice V E} {pl : P → Σ v, Λ.Path v v} {g : ℝ}
  {φ : V → ℤ} {b w : E → ℤ}

omit [DecidableEq E] in
/-- An integral gradient is orthogonal to every neutral flux. -/
theorem sum_mul_gradient_eq_zero
    (hw : ∀ e, w e = φ (Λ.src e) - φ (Λ.dst e)) {l : E → ℤ}
    (hl : ∀ v, Λ.divergence l v = 0) : ∑ e, (l e : ℝ) * w e = 0 := by
  let := Fintype.ofFinite V
  have h : ∑ e, l e * w e = 0 := by
    simp_rw [hw]
    rw [← Lattice.sum_potential_mul_div (Λ := Λ)]
    change ∑ v, φ v * Λ.divergence l v = 0
    simp [hl]
  exact_mod_cast h

/-- The change in electric energy is constant on a sector. -/
theorem diag_add_gradient
    (hw : ∀ e, w e = φ (Λ.src e) - φ (Λ.dst e)) {l : E → ℤ}
    (hl : ∀ v, Λ.divergence l v = Λ.divergence b v) :
    (hopData Λ pl g).diag (l + w) =
      (hopData Λ pl g).diag l + ((hopData Λ pl g).diag (b + w) - (hopData Λ pl g).diag b) := by
  have h := sum_mul_gradient_eq_zero hw (l := l - b) fun v ↦ by
    rw [Lattice.divergence_sub, hl, sub_self]
  simp only [Pi.sub_apply, Int.cast_sub, sub_mul, sum_sub_distrib, sub_eq_zero] at h
  have hs (l : E → ℤ) : ∑ e, ((l e + w e : ℤ) : ℝ) ^ 2 =
      (∑ e, (l e : ℝ) ^ 2) + 2 * (∑ e, (l e : ℝ) * w e) + ∑ e, (w e : ℝ) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    push_cast
    ring
  simp only [hopData, Pi.add_apply, hs, h]
  ring

variable [Fintype P]

/-- Pull a charged wave function back by translation by an integer gradient.
The identity holds at every flux, including those outside the support. -/
theorem act_add_gradient (hw : ∀ e, w e = φ (Λ.src e) - φ (Λ.dst e))
    {y : (E → ℤ) → ℂ}
    (hy : ∀ x, (¬ ∀ v, Λ.divergence x v = Λ.divergence (b + w) v) → y x = 0)
    (l : E → ℤ) :
    (hopData Λ pl g).act y (l + w) =
      (hopData Λ pl g).act (fun x ↦ y (x + w)) l +
      (((hopData Λ pl g).diag (b + w) - (hopData Λ pl g).diag b : ℝ) : ℂ) * y (l + w) := by
  let c := (hopData Λ pl g).diag (b + w) - (hopData Λ pl g).diag b
  have hd : ((hopData Λ pl g).diag (l + w) : ℂ) * y (l + w) =
      (hopData Λ pl g).diag l * y (l + w) + (c : ℂ) * y (l + w) := by
    by_cases h : ∀ v, Λ.divergence l v = Λ.divergence b v
    · rw [diag_add_gradient hw h, Complex.ofReal_add, add_mul]
    · have h' : y (l + w) = 0 := hy _ fun hs ↦ h fun v ↦ by
        simpa [Lattice.divergence_add] using hs v
      simp [h']
  rw [HopData.act, HopData.act, hd, add_right_comm]
  refine congrArg (· + (c : ℂ) * y (l + w)) ?_
  refine congrArg (((hopData Λ pl g).diag l : ℂ) * y (l + w) + ·) ?_
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have ha (u t : E → ℤ) : Equiv.addRight u t = t + u := rfl
  simp only [hopData, Equiv.addRight_symm, ha]
  rw [add_right_comm l w, add_right_comm l w]

/-- Exact equality of quadratic forms on the finite-support core. -/
theorem form_add_gradient (hw : ∀ e, w e = φ (Λ.src e) - φ (Λ.dst e))
    {y : (E → ℤ) →₀ ℂ}
    (hy : ∀ x, (¬ ∀ v, Λ.divergence x v = Λ.divergence (b + w) v) → y x = 0) :
    (hopData Λ pl g).form y =
      (hopData Λ pl g).form (fun x ↦ y (x + w)) +
      ((hopData Λ pl g).diag (b + w) - (hopData Λ pl g).diag b) * ∑' x, ‖y x‖ ^ 2 := by
  let H := hopData Λ pl g
  let t := Equiv.addRight w
  have ht (x : E → ℤ) : t x = x + w := rfl
  have hs : ∑' x, H.diag x * ‖y x‖ ^ 2 =
      (∑' x, H.diag x * ‖y (x + w)‖ ^ 2) + (H.diag (b + w) - H.diag b) * ∑' x, ‖y x‖ ^ 2 := by
    have hu : ∑' x, H.diag x * ‖y (x + w)‖ ^ 2 =
        ∑' x, H.diag (t.symm x) * ‖y x‖ ^ 2 := by
      rw [← t.tsum_eq (fun x ↦ H.diag (t.symm x) * ‖y x‖ ^ 2)]
      simp only [Equiv.symm_apply_apply]
      rfl
    rw [hu, tsum_eq_sum (s := y.support) (fun x hx ↦ by
      simp [Finsupp.notMem_support_iff.mp hx]), tsum_eq_sum (s := y.support) (fun x hx ↦ by
      simp [Finsupp.notMem_support_iff.mp hx]), tsum_eq_sum (s := y.support) (fun x hx ↦ by
      simp [Finsupp.notMem_support_iff.mp hx]), Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hq : ∀ v, Λ.divergence x v = Λ.divergence (b + w) v :=
      by_contra fun h ↦ Finsupp.mem_support_iff.mp hx (hy x h)
    have h0 : ∀ v, Λ.divergence (t.symm x) v = Λ.divergence b v := by
      intro v
      have h := hq v
      rw [← t.apply_symm_apply x, ht, Lattice.divergence_add, Lattice.divergence_add] at h
      exact add_right_cancel h
    have he : H.diag x = H.diag (t.symm x) + (H.diag (b + w) - H.diag b) := by
      simpa only [← ht, Equiv.apply_symm_apply] using
        diag_add_gradient (g := g) (pl := pl) hw h0
    rw [he, add_mul]
  change H.form y = H.form _ + _
  rw [HopData.form, HopData.form, hs, add_right_comm]
  congr 3
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have ha (u x : E → ℤ) : Equiv.addRight u x = x + u := rfl
  simp only [H, hopData, ha]
  rw [← t.tsum_eq (fun x ↦ conj (y x) * ((-((g ^ 2)⁻¹ / 2) : ℝ) * y (x + (pl p).2.flow)))]
  simp only [ht, add_right_comm _ w]

/-- Translation by an integer gradient preserves the gap in the quadratic
form on finitely supported vectors. -/
theorem gap_translate {Ω : ℓ²(E → ℤ, ℂ)} {E₀ Δ : ℝ}
    (hw : ∀ e, w e = φ (Λ.src e) - φ (Λ.dst e))
    (h : (hopData Λ pl g).IsGappedGroundStateOn
      {l | ∀ v, Λ.divergence l v = Λ.divergence b v} Ω E₀ Δ) :
    (hopData Λ pl g).IsGappedGroundStateOn
      {x | ∀ v, Λ.divergence x v = Λ.divergence (b + w) v} (linkShift (-w) Ω)
      (E₀ + ((hopData Λ pl g).diag (b + w) - (hopData Λ pl g).diag b)) Δ := by
  let t := Equiv.addRight w
  have ht (x : E → ℤ) : t x = x + w := rfl
  have hu (x : E → ℤ) : linkShift (-w) Ω (x + w) = Ω x := by
    simp [linkShift_apply]
  have hz (x : E → ℤ) (hx : ¬ ∀ v, Λ.divergence x v = Λ.divergence (b + w) v) :
      linkShift (-w) Ω x = 0 := by
    rw [linkShift_apply]
    apply h.eq_zero
    intro hs
    exact hx fun v ↦ by
      rw [Lattice.divergence_add]
      apply sub_eq_iff_eq_add.mp
      simpa only [← sub_eq_add_neg, Lattice.divergence_sub] using hs v
  refine ⟨?_, ?_, hz, ?_⟩
  · have hs : ‖linkShift (-w) Ω‖ ^ 2 = 1 := by
      rw [← tsum_norm_sq, ← t.tsum_eq]
      simp only [ht, hu, tsum_norm_sq, h.norm_eq_one, one_pow]
    nlinarith [norm_nonneg (linkShift (-w) Ω)]
  · intro x
    obtain ⟨l, rfl⟩ := t.surjective x
    rw [ht, act_add_gradient hw hz, hu, show
      (fun z ↦ linkShift (-w) Ω (z + w)) = ⇑Ω from funext hu, h.eigen, Complex.ofReal_add,
      add_mul]
  · intro y hy hort
    let u := y.equivMapDomain t.symm
    have hu' (l : E → ℤ) : u l = y (l + w) := rfl
    have hzero : ∀ x ∉ {l | ∀ v, Λ.divergence l v = Λ.divergence b v}, u x = 0 := by
      intro l hl
      rw [hu']
      apply hy
      exact fun he ↦ hl fun v ↦ by simpa [Lattice.divergence_add] using he v
    have horth : ∑ x ∈ u.support, conj (Ω x) * u x = 0 := by
      change ∑ x ∈ y.support.map t.symm.toEmbedding, conj (Ω x) * u x = 0
      rw [Finset.sum_map]
      convert hort using 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [Equiv.coe_toEmbedding, hu', ← ht, Equiv.apply_symm_apply]
      rw [linkShift_apply]
      rfl
    have hgap := h.gap u hzero horth
    have hu₀ : (u : (E → ℤ) → ℂ) = fun l ↦ y (l + w) := funext hu'
    have hnorm : ∑' x, ‖u x‖ ^ 2 = ∑' x, ‖y x‖ ^ 2 := t.tsum_eq (fun x ↦ ‖y x‖ ^ 2)
    rw [hnorm, hu₀] at hgap
    rw [form_add_gradient hw hy, add_right_comm E₀, add_mul]
    exact add_le_add_left hgap _

/-- A sector with an integral Coulomb field inherits the whole gap of
the neutral sector. -/
theorem gap_add_gradient {Ω : ℓ²(E → ℤ, ℂ)} {E₀ Δ : ℝ}
    (hw : ∀ e, w e = φ (Λ.src e) - φ (Λ.dst e))
    (h : (hopData Λ pl g).IsGappedGroundStateOn
      {l | ∀ v, Λ.divergence l v = 0} Ω E₀ Δ) :
    (hopData Λ pl g).IsGappedGroundStateOn
      {x | ∀ v, Λ.divergence x v = Λ.divergence w v} (linkShift (-w) Ω)
      (E₀ + (hopData Λ pl g).diag w) Δ := by
  have hd : (hopData Λ pl g).diag 0 = 0 := by simp [hopData]
  simpa only [Lattice.divergence_zero, zero_add, hd, sub_zero] using
    gap_translate (pl := pl) (g := g) (b := 0) (Ω := Ω) (E₀ := E₀) (Δ := Δ) hw
      (by simpa only [Lattice.divergence_zero] using h)

section Spectrum

variable [Fintype V] {k : ℕ}

omit [Finite V] [DecidableEq E] [Fintype V] in
private theorem sector_shift (b w : E → ℤ) :
    Set.MapsTo (Equiv.addRight w)
      {l | ∀ v, Λ.divergence l v = Λ.divergence b v}
      {l | ∀ v, Λ.divergence l v = Λ.divergence (b + w) v} := by
  intro l hl v
  change Λ.divergence (l + w) v = _
  rw [Lattice.divergence_add, Lattice.divergence_add, hl v]

private theorem hamiltonian_shift (hw : ∀ e, w e = φ (Λ.src e) - φ (Λ.dst e))
    (x : (E → ℤ) →₀ ℂ) (hx : ∀ l ∉ {l | ∀ v, Λ.divergence l v = Λ.divergence b v}, x l = 0)
    (l : E → ℤ) :
    hamiltonianKS Λ pl g (x.equivMapDomain (Equiv.addRight w)) (l + w) =
      hamiltonianKS Λ pl g x l +
        (((hopData Λ pl g).diag (b + w) - (hopData Λ pl g).diag b : ℝ) : ℂ) * x l := by
  let t := Equiv.addRight w
  let y := x.equivMapDomain t
  have hy (i) : y (i + w) = x i := congrArg x (t.symm_apply_apply i)
  have hz : ∀ i, (¬ ∀ v, Λ.divergence i v = Λ.divergence (b + w) v) → y i = 0 := by
    intro i hi
    exact hx _ (fun h ↦ hi (t.apply_symm_apply i ▸ sector_shift b w h))
  rw [hamiltonianKS_apply, hamiltonianKS_apply, act_add_gradient hw hz, hy,
    show (fun i ↦ y (i + w)) = ⇑x from funext hy]

/-- Every Rayleigh bound is translated by the difference in electric
energies. This includes the case in which there are no trial spaces of
dimension `k + 1` in either sector. -/
theorem mem_minMaxBounds_add_gradient_iff (hw : ∀ e, w e = φ (Λ.src e) - φ (Λ.dst e))
    (a : ℝ) :
    a + ((hopData Λ pl g).diag (b + w) - (hopData Λ pl g).diag b) ∈
        minMaxBounds (hamiltonianKS Λ pl g)
          {l | ∀ v, Λ.divergence l v = Λ.divergence (b + w) v} k ↔
      a ∈ minMaxBounds (hamiltonianKS Λ pl g)
        {l | ∀ v, Λ.divergence l v = Λ.divergence b v} k := by
  refine ⟨fun h ↦ ?_, add_mem_minMaxBounds_of_reindex _
    (sector_shift b w) (hamiltonian_shift hw)⟩
  have hn : ∀ e, (-w) e = (-φ) (Λ.src e) - (-φ) (Λ.dst e) := by
    intro e
    simp only [Pi.neg_apply, hw]
    abel
  have h' := add_mem_minMaxBounds_of_reindex _ (sector_shift (b + w) (-w))
    (hamiltonian_shift hn) h
  rw [add_neg_cancel_right, ← neg_sub _ ((hopData Λ pl g).diag b), add_neg_cancel_right] at h'
  exact h'

/-- The translation law for the complete min–max sequence, counting
multiplicity. The nonemptiness condition states that the index exists. -/
theorem minMaxValue_add_gradient (hw : ∀ e, w e = φ (Λ.src e) - φ (Λ.dst e))
    (hne : (minMaxBounds (hamiltonianKS Λ pl g)
      {l | ∀ v, Λ.divergence l v = Λ.divergence b v} k).Nonempty) :
    minMaxValue (hamiltonianKS Λ pl g)
        {l | ∀ v, Λ.divergence l v = Λ.divergence (b + w) v} k =
      minMaxValue (hamiltonianKS Λ pl g) {l | ∀ v, Λ.divergence l v = Λ.divergence b v} k +
        ((hopData Λ pl g).diag (b + w) - (hopData Λ pl g).diag b) := by
  have hb (S : Set (E → ℤ)) : BddBelow (minMaxBounds (hamiltonianKS Λ pl g) S k) :=
    ⟨_, fun _ he ↦ StrongCoupling.neg_le_of_mem_minMaxBounds_hamiltonianKS Λ pl he⟩
  refine le_antisymm (minMaxValue_le_add_of_reindex _ (sector_shift b w)
    (hamiltonian_shift hw) hne (hb _)) ?_
  obtain ⟨a, ha⟩ := hne
  refine le_csInf ⟨_, (mem_minMaxBounds_add_gradient_iff hw a).mpr ha⟩ fun r hr ↦ ?_
  refine le_sub_iff_add_le.mp (csInf_le (hb _) ?_)
  exact (mem_minMaxBounds_add_gradient_iff hw _).mp (by rwa [sub_add_cancel])

end Spectrum

/-- Translation of the infimum in an arbitrary realized charge sector.
No assumption on a gap or on the existence of an eigenvector is needed. -/
theorem groundEnergy_add_gradient (hw : ∀ e, w e = φ (Λ.src e) - φ (Λ.dst e)) :
    (hopData Λ pl g).groundEnergy {l | ∀ v, Λ.divergence l v = Λ.divergence (b + w) v} =
      (hopData Λ pl g).groundEnergy {l | ∀ v, Λ.divergence l v = Λ.divergence b v} +
        ((hopData Λ pl g).diag (b + w) - (hopData Λ pl g).diag b) := by
  let := Fintype.ofFinite V
  have hd : ∀ l, 0 ≤ (hopData Λ pl g).diag l := fun l ↦ by
    simp only [hopData]
    positivity
  rw [← minMaxValue_zero_eq_groundEnergy (hamiltonianKS_apply Λ pl g) hd ⟨b + w, fun _ ↦ rfl⟩,
    ← minMaxValue_zero_eq_groundEnergy (hamiltonianKS_apply Λ pl g) hd ⟨b, fun _ ↦ rfl⟩]
  exact minMaxValue_add_gradient hw
    (minMaxBounds_nonempty _ (s := {b}) (by simp) (by simp))

/-- An exact static potential at every nonzero coupling. There is no magnetic
correction when the classical minimum over real fields is an integral gradient. -/
theorem groundEnergy_gradient (hg : g ≠ 0)
    (hw : ∀ e, w e = φ (Λ.src e) - φ (Λ.dst e)) :
    (hopData Λ pl g).groundEnergy {x | ∀ v, Λ.divergence x v = Λ.divergence w v} =
      (hopData Λ pl g).groundEnergy Set.univ + (hopData Λ pl g).diag w := by
  let := Fintype.ofFinite V
  have hd : (hopData Λ pl g).diag 0 = 0 := by simp [hopData]
  simpa only [zero_add, Lattice.divergence_zero, groundEnergy_gauss hg, hd, sub_zero] using
    groundEnergy_add_gradient (pl := pl) (g := g) (b := 0) hw

/-- The energy cost of static charges, measured from the unrestricted
ground energy. The physical definition concerns charges realized as
the divergence of at least one integer flux. -/
def staticPotential (Λ : Lattice V E) (pl : P → Σ v, Λ.Path v v) (g : ℝ) (q : V → ℤ) : ℝ :=
  (hopData Λ pl g).groundEnergy {l | ∀ v, Λ.divergence l v = q v} -
    (hopData Λ pl g).groundEnergy Set.univ

/-- Only the classical electric term changes when an integral
Laplacian is added to a charge pattern. -/
theorem staticPotential_add_gradient (hw : ∀ e, w e = φ (Λ.src e) - φ (Λ.dst e)) :
    staticPotential Λ pl g (Λ.divergence (b + w)) =
      staticPotential Λ pl g (Λ.divergence b) +
        ((hopData Λ pl g).diag (b + w) - (hopData Λ pl g).diag b) := by
  rw [staticPotential, staticPotential, groundEnergy_add_gradient hw]
  ring

omit [Finite V] [DecidableEq V] [Fintype P] in
private theorem diag_neg_single (e : E) :
    (hopData Λ pl g).diag (-Pi.single e (1 : ℤ)) = g ^ 2 / 2 := by
  simp only [hopData, Pi.neg_apply]
  rw [sum_eq_single e]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- The exact energy released by removing a unit of flux on a link is
the work of the background field minus the cost of the same dipole in
the vacuum. The correction is independent of the background. -/
theorem release_single_link_eq (hg : g ≠ 0)
    (hw : ∀ e, w e = φ (Λ.src e) - φ (Λ.dst e)) (e : E) :
    staticPotential Λ pl g (Λ.divergence w) -
        staticPotential Λ pl g (Λ.divergence (w - Pi.single e (1 : ℤ))) =
      g ^ 2 * w e - staticPotential Λ pl g (Λ.divergence (-Pi.single e (1 : ℤ))) := by
  let u := w - Pi.single e (1 : ℤ)
  have hs : ∑ i, (w i : ℝ) ^ 2 = (∑ i, (u i : ℝ) ^ 2) + (2 * (w e : ℝ) - 1) := by
    calc
      _ = ∑ i, ((u i : ℝ) ^ 2 + if i = e then (2 * (w e : ℝ) - 1) else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases h : i = e
        · subst i
          simp [u]
          ring
        · simp [u, h]
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  have hw' : staticPotential Λ pl g (Λ.divergence w) = (hopData Λ pl g).diag w := by
    rw [staticPotential, groundEnergy_gradient hg hw, add_sub_cancel_left]
  have h := staticPotential_add_gradient (pl := pl) (g := g) (b := -Pi.single e (1 : ℤ)) hw
  rw [add_comm (-Pi.single e (1 : ℤ)) w, ← sub_eq_add_neg, diag_neg_single] at h
  rw [hw', h]
  change g ^ 2 / 2 * (∑ i, (w i : ℝ) ^ 2) - (_ + (g ^ 2 / 2 *
    (∑ i, (u i : ℝ) ^ 2) - g ^ 2 / 2)) = _
  rw [hs]
  ring

/-- A unit violation at the two ends of a link can release an arbitrarily large
amount of energy if the initial charge pattern is an integral gradient. -/
theorem release_single_link (hg : g ≠ 0)
    (hw : ∀ e, w e = φ (Λ.src e) - φ (Λ.dst e)) (e : E) :
    (hopData Λ pl g).groundEnergy
        {x | ∀ v, Λ.divergence x v = Λ.divergence w v -
          ((if Λ.src e = v then 1 else 0) - (if Λ.dst e = v then 1 else 0))} +
        g ^ 2 / 2 * (2 * (w e : ℝ) - 1) ≤
      (hopData Λ pl g).groundEnergy {x | ∀ v, Λ.divergence x v = Λ.divergence w v} := by
  let u := w - Pi.single e (1 : ℤ)
  have hu (v : V) : Λ.divergence u v = Λ.divergence w v -
      ((if Λ.src e = v then 1 else 0) - (if Λ.dst e = v then 1 else 0)) := by
    rw [show u = w - Pi.single e (1 : ℤ) from rfl, Lattice.divergence_sub]
    rw [Lattice.divergence_single]
  have h := release_single_link_eq (pl := pl) hg hw e
  have hd := groundEnergy_charges_le (Λ := Λ) (plaq := pl) hg (l₀ := -Pi.single e (1 : ℤ))
    (q := Λ.divergence (-Pi.single e (1 : ℤ))) (fun _ ↦ rfl)
  change _ ≤ (hopData Λ pl g).groundEnergy Set.univ +
    (hopData Λ pl g).diag (-Pi.single e (1 : ℤ)) at hd
  rw [diag_neg_single] at hd
  simp only [staticPotential] at h
  simp_rw [← hu]
  dsimp only [u]
  linarith

end LGT.CompactQED
