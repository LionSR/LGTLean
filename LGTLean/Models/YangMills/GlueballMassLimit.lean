/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballIsolated

/-!
# The mass as a limit of finite-volume gaps

A limit of least excitation energies on tori is a point of the
infinite-volume spectrum by the Bloch approximation. No nonzero
spectral point can lie below it, since this would leave that point
a fixed positive distance from all the finite-volume levels along
a subnet. Thus every cluster point is the same. The argument applies
to a compact gauge group whenever the first band satisfies the
hypotheses of `exists_infinite_spectrum` and lies below the cutoff.
-/

open Filter Topology
open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D₀ : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} {hD : Continuous D₀}
  {hU : ∀ g, D₀ g ∈ Matrix.unitaryGroup n ℂ}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι'] [DecidableEq ι']
  {T : ι' → lieAlgebra D₀} {c : ℝ} {D : ℕ}
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)]
  [∀ J, DecidableEq (d J)] {R : IrrepFamily G d}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D₀)} {C : ι → ℝ}
  {o : Σ J, d J × d J}
  {hb : IsLinkBasis μ hD hU T b (fun k ↦ C k.1) o c}
  {Q : Type*} [Fintype Q] [DecidableEq Q] {dir : Q → Directions D} {ori : Q → Bool}
  {β : ℂ} {a θ K g ρ K' : ℝ} {M : (Fin D → ℂ) → Matrix Q Q ℂ}
  {I : Type*} {l : Filter I} [l.NeBot] {P : I → ℕ} [∀ i, NeZero (P i)] {m : I → ℕ}
  {Ψ : ∀ i, Fin (m i + 1) → ConfigL2 ((Fin D → ZMod (P i)) × Fin D) (Σ J, d J × d J)}
  {E : ∀ i, Fin (m i + 1) → ℝ}
  {Φ : ∀ i, (Fin D → ZMod (P i)) × Q →
    ConfigL2 ((Fin D → ZMod (P i)) × Fin D) (Σ J, d J × d J)}
  {t : ∀ i, Matrix ((Fin D → ZMod (P i)) × Q) ((Fin D → ZMod (P i)) × Q) ℂ}
  {lam : ∀ i, (Fin D → ZMod (P i)) → ℂ} {u : I → ℝ}

omit [μ.IsMulLeftInvariant] [DecidableEq ι'] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    [l.NeBot] in
/-- A limit of excitation energies in the band belongs to the spectrum
of a real-momentum Bloch matrix. -/
theorem IsLinkBasis.IsInfiniteBlochMatrix.mem_of_mapClusterPt
    (hM : hb.IsInfiniteBlochMatrix dir ori β a θ K g K' M)
    (hP : Tendsto P l atTop) (h5 : ∀ i, 5 ≤ P i)
    (h : ∀ i, hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g (Ψ i) (E i) (Φ i) (t i) (lam i))
    (hu : ∀ i, u i ∈ Set.range fun j : Fin (m i) ↦ E i j.succ - E i 0)
    {r : ℝ} (hr : MapClusterPt r l u) :
    ∃ k : Fin D → ℝ, (r : ℂ) ∈ spectrum ℂ (M fun μ ↦ k μ) := by
  by_contra! hcon
  obtain ⟨δ, hδ, L₀, hL₀⟩ := hM.exists_le_abs_energy_sub hcon
  obtain ⟨U, hU, ht⟩ := mapClusterPt_iff_ultrafilter.1 hr
  obtain ⟨i, hi, hi'⟩ := ((Metric.tendsto_nhds.1 ht δ hδ).and
    ((hP.mono_left hU).eventually (eventually_ge_atTop L₀))).exists
  obtain ⟨j, hj⟩ := hu i
  rw [Real.dist_eq, ← hj] at hi
  exact hi.not_ge (hL₀ (h5 i) hi' (h i) j)

omit [DecidableEq Q] [l.NeBot] in
/-- No nonzero spectral point can lie strictly below a cluster point
of the least excitations. -/
theorem le_of_mapClusterPt_minimum (hR : IsIrrepBasis R b) (hT : IsColourBasis T)
    (hP : Tendsto P l atTop) (h5 : ∀ i, 5 ≤ P i)
    (h : ∀ i, hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g (Ψ i) (E i) (Φ i) (t i) (lam i))
    (hs : IsUniformStrongCoupling (Fintype.card n) D c a β ρ) (hg : 0 < g)
    (hsm : K * (θ / a) * (4 * c + g) ≤ g / 2) (hKθ : K * θ < 4 * a * c)
    (hu : ∀ i, IsLeast (Set.range fun j : Fin (m i) ↦ E i j.succ - E i 0) (u i))
    (htop : ∀ i, u i ≤ (1 - K * (θ / a)) * (a * (4 * c + g)))
    {r : ℝ} (hr : MapClusterPt r l u)
    {z : ℂ} (hz : z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator) (hz0 : z ≠ 0) :
    r ≤ z.re := by
  have him := im_eq_zero_of_mem_spectrumSet
    (hb.gaugeInvariantFlow hT hs).isSelfAdjoint_generator hz
  obtain ⟨e, rfl⟩ : ∃ e : ℝ, z = e :=
    ⟨z.re, (Complex.conj_eq_iff_re.1 (Complex.conj_eq_iff_im.2 him)).symm⟩
  rw [Complex.ofReal_re]
  by_contra! he
  have he0 : e ≠ 0 := fun h ↦ hz0 (by rw [h, Complex.ofReal_zero])
  obtain ⟨U, hU, ht⟩ := mapClusterPt_iff_ultrafilter.1 hr
  let δ := min |e| ((r - e) / 2)
  have hδ : 0 < δ := lt_min (abs_pos.2 he0) (by linarith)
  have hδ' : e + δ < r := by
    have hh : δ ≤ (r - e) / 2 := min_le_right _ _
    linarith
  have hu' := ht.eventually_const_lt hδ'
  obtain ⟨i, hi⟩ := hu'.exists
  refine notMem_spectrumSet_gaugeInvariantFlow hR hT (hP.mono_left hU)
    h5 h hs hg hsm hKθ hδ ?_ (hi.le.trans (htop i)) hz
  filter_upwards [hu'] with j hj k
  refine Fin.cases ?_ (fun k ↦ ?_) k
  · rw [sub_self, zero_sub, abs_neg]
    exact min_le_left _ _
  · have hh : u j ≤ E j k.succ - E j 0 := (hu j).2 ⟨k, rfl⟩
    exact le_trans (by linarith : δ ≤ E j k.succ - E j 0 - e) (le_abs_self _)

/-- **Convergence of the finite-volume mass.** Assume the finite bands
have the stated Bloch limit, all Bloch energies occur in the physical
spectrum, and the least excitation of each torus lies below its cutoff.
Then these excitations converge to the least nonzero spectral point.
The limit is attained at a real momentum. -/
theorem IsLinkBasis.IsInfiniteBlochMatrix.exists_tendsto_mass
    (hM : hb.IsInfiniteBlochMatrix dir ori β a θ K g K' M)
    (hR : IsIrrepBasis R b) (hT : IsColourBasis T)
    (hP : Tendsto P l atTop) (h5 : ∀ i, 5 ≤ P i)
    (h : ∀ i, hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g (Ψ i) (E i) (Φ i) (t i) (lam i))
    (hs : IsUniformStrongCoupling (Fintype.card n) D c a β ρ) (hg : 0 < g)
    (hsm : K * (θ / a) * (4 * c + g) ≤ g / 2) (hKθ : K * θ < 4 * a * c)
    (hmem : ∀ k : Fin D → ℝ, ∀ z ∈ spectrum ℂ (M fun μ ↦ k μ),
      z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator)
    (hu : ∀ i, IsLeast (Set.range fun j : Fin (m i) ↦ E i j.succ - E i 0) (u i))
    (htop : ∀ i, u i ≤ (1 - K * (θ / a)) * (a * (4 * c + g))) :
    ∃ r : ℝ, 0 < r ∧ (r : ℂ) ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator ∧
      (∀ z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator, z = 0 ∨ z.im = 0 ∧ r ≤ z.re) ∧
      (∃ k : Fin D → ℝ, (r : ℂ) ∈ spectrum ℂ (M fun μ ↦ k μ)) ∧ Tendsto u l (𝓝 r) := by
  let S := Set.Icc (4 * a * c - K * θ) (4 * a * c + K * θ)
  have hc : IsCompact S := isCompact_Icc
  have he : ∀ᶠ i in l, u i ∈ S := by
    refine Eventually.of_forall fun i ↦ ?_
    obtain ⟨j, hj⟩ := (hu i).1
    rw [← hj]
    obtain ⟨h1, h2⟩ := abs_le.1 ((h i).energy j.succ (Fin.succ_ne_zero _))
    exact ⟨by linarith, by linarith⟩
  have hp : ∀ r ∈ S, 0 < r := fun r hr ↦ (sub_pos.2 hKθ).trans_le hr.1
  have hm : ∀ {r}, MapClusterPt r l u →
      ∃ k : Fin D → ℝ, (r : ℂ) ∈ spectrum ℂ (M fun μ ↦ k μ) :=
    fun hr ↦ hM.mem_of_mapClusterPt hP h5 h (fun i ↦ (hu i).1) hr
  have hmin : ∀ {r}, MapClusterPt r l u → ∀ {z},
      z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator → z ≠ 0 → r ≤ z.re :=
    fun hr _ hz hz0 ↦ le_of_mapClusterPt_minimum hR hT hP h5 h hs hg hsm hKθ hu htop hr hz hz0
  obtain ⟨r, hrS, hr⟩ := hc.exists_mapClusterPt_of_frequently he.frequently
  obtain ⟨k, hk⟩ := hm hr
  have hz := hmem k _ hk
  refine ⟨r, hp r hrS, hz, fun z hz' ↦ or_iff_not_imp_left.2 fun hz0 ↦
    ⟨im_eq_zero_of_mem_spectrumSet (hb.gaugeInvariantFlow hT hs).isSelfAdjoint_generator hz',
      hmin hr hz' hz0⟩, ⟨k, hk⟩, hc.tendsto_nhds_of_unique_mapClusterPt he ?_⟩
  intro r' hrS' hr'
  obtain ⟨k', hk'⟩ := hm hr'
  exact le_antisymm (hmin hr' hz (Complex.ofReal_ne_zero.2 (hp r hrS).ne'))
    (hmin hr (hmem k' _ hk') (Complex.ofReal_ne_zero.2 (hp r' hrS').ne'))

end LGT.YangMills
