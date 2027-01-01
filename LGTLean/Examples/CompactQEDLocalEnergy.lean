/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDUniqueLimit
import LGTLean.Reduction.VolumeEnergy

/-!
# Compact QED: the energy of a finite region in infinite volume

Let `Λ` be a lattice, possibly infinite, with every link in at most `n` plaquettes, and let `ω` be a
limit of ground states of compact QED in finite volumes `F_i` that exhaust the lattice, at any
coupling `g ≠ 0`. The fluxes are not truncated. For a finite set `F` of plaquettes on the links in
the finite set `Y`, the energy of the region in the state `ω` is

`E_ω(Y, F) = (g²/2) Σ_{e ∈ Y} ω(l_e²) + Σ_{p ∈ F} ω(h_p)`, `h_p = -(1/(2g²)) (U_p + U_p†)`,

(`LGT.CompactQED.localEnergy`), where `ω(l_e²) = sup_K ω(min(l_e², K))` because `l_e²` is not a
bounded operator (`LGT.CompactQED.meanSquareFlux`). Let `E(F)` be the ground state energy of the
finite lattice with the links `Y` and the plaquettes `F` (`LGT.CompactQED.leastEnergy`), and let the
finite set `D` contain all other plaquettes with a link in `Y`. Then

`E(F) ≤ E_ω(Y, F) ≤ E(F) + (2/g²) |D|`

(`LGT.CompactQED.groundEnergy_le_localEnergy`, `LGT.CompactQED.localEnergy_le`): **in infinite
volume a region has its least energy, up to a term for its boundary.** No gap, no strong coupling
and no uniqueness of `ω` is used.

*The argument.* The second bound holds in every finite volume
(`LGT.FluxTail.IsFinsuppFluxSystem.sum_part_le`) and passes to the limit. For the first the ground
state of `F_i` is cut to the fluxes `|l_e| ≤ M` on `Y`; the variational principle holds for the cut
state, its energy is the mean value of a bounded local observable, and `M → ∞` is taken after the
limit of infinite volume. The formulation and the constants are the library's own; that the ground
states in infinite volume minimize the energy of a region up to its boundary is standard in quantum
spin systems.

## Main definitions

* `LGT.CompactQED.localEnergy` — the energy of a region in a state of the local observables, with
  `LGT.CompactQED.meanSquareFlux` and `LGT.CompactQED.plaquetteTerm`.
* `LGT.CompactQED.leastEnergy` — the least energy of a region.

## Main results

* `LGT.CompactQED.groundEnergy_le_localEnergy`, `LGT.CompactQED.localEnergy_le` — **the energy of a
  region in infinite volume**.
* `LGT.CompactQED.meanSquareFlux_eq_of_relabelLinks` — the symmetries of a state.
-/

open Filter Finset ManyBody Topology
open scoped lp

noncomputable section

namespace LGT

namespace CompactQED

open FluxTail ManyBody.LocalNet UniformTrotter

variable {V E P : Type*} {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {g : ℝ} {n : ℕ}

/-! ### The energy of a region -/

/-- **The mean square of the flux of a link** in a state `ω` of the local observables,
`sup_K ω(min(l_e², K))`. -/
def meanSquareFlux (ω : observables E →L[ℂ] ℂ) (e : E) : ℝ :=
  ⨆ K : ℕ, (ω (truncatedSquare e K)).re

variable (Λ plaq g) in
/-- **The term `h_p = -(1/(2g²)) (U_p + U_p†)` of a plaquette**, as a local observable. -/
def plaquetteTerm (p : P) : observables E :=
  ⟨(plaquetteInteraction Λ plaq g).term p,
    mem_starQuasiLocal_of_mem_region _ ((plaquetteInteraction Λ plaq g).mem p)⟩

variable (Λ plaq g) in
/-- **The energy of a finite region** in a state `ω` of the local observables: the electric energy
of the links in `Y` and the magnetic energy of the plaquettes in `F`. -/
def localEnergy (ω : observables E →L[ℂ] ℂ) (Y : Finset E) (F : Finset P) : ℝ :=
  g ^ 2 / 2 * ∑ e ∈ Y, meanSquareFlux ω e + ∑ p ∈ F, (ω (plaquetteTerm Λ plaq g p)).re

variable (plaq g) in
/-- **The least energy of a region**: the ground state energy of compact QED on the finite lattice
with the links `Y` and the plaquettes `F`. -/
def leastEnergy (Y : Finset E) (F : Finset P) : ℝ :=
  (volumeSystem (fun z : ℤ ↦ g ^ 2 / 2 * (z : ℝ) ^ 2) ((g ^ 2)⁻¹ / 2)
    (fun p ↦ (plaq p).2.finsuppFlow) F Y).groundEnergy Set.univ

/-- The mean value of `min(l_e², K)` in a vector state. -/
theorem vectorState_truncatedSquare (ψ : ℓ²(E →₀ ℤ, ℂ)) (e : E) (K : ℕ) :
    (vectorState (observables E) ψ (truncatedSquare e K)).re =
      ∑' l : E →₀ ℤ, min ((l e : ℝ) ^ 2) K * ‖ψ l‖ ^ 2 := by
  rw [vectorState_apply]
  have h1 : inner ℂ ψ ((truncatedSquare e K : ℓ²(E →₀ ℤ, ℂ) →L[ℂ] ℓ²(E →₀ ℤ, ℂ)) ψ) =
      ((∑' l : E →₀ ℤ, min ((l e : ℝ) ^ 2) K * ‖ψ l‖ ^ 2 : ℝ) : ℂ) := by
    rw [lp.inner_eq_tsum, Complex.ofReal_tsum]
    refine tsum_congr fun x ↦ ?_
    rw [truncatedSquare, mulOp_apply, RCLike.inner_apply', mul_left_comm, Complex.conj_mul']
    push_cast
    rfl
  rw [h1, Complex.ofReal_re]

private theorem summable_truncatedSquare (ψ : ℓ²(E →₀ ℤ, ℂ)) (e : E) (K : ℕ) :
    Summable fun l : E →₀ ℤ ↦ min ((l e : ℝ) ^ 2) K * ‖ψ l‖ ^ 2 :=
  ((summable_norm_sq ψ).mul_left (K : ℝ)).of_nonneg_of_le (fun _ ↦ by positivity)
    fun _ ↦ mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)

/-- **The variational principle for a region**, for the states cut to the fluxes `|l_e| ≤ M` on its
links: with the projection `P` on these fluxes, the least energy of the region times `⟨ψ, P ψ⟩` is
at most the sum of the mean values of `(g²/2) min(l_e², M²)` and of `P h_p P`. -/
theorem groundEnergy_mul_boxProj_le {Y : Finset E} {F₁ : Finset P}
    (hY : ∀ p ∈ F₁, (plaq p).2.finsuppFlow.support ⊆ Y) (ψ : ℓ²(E →₀ ℤ, ℂ)) (M : ℕ) :
    leastEnergy plaq g Y F₁ * (vectorState (observables E) ψ (boxProj Y M)).re ≤
      g ^ 2 / 2 * ∑ e ∈ Y, (vectorState (observables E) ψ (truncatedSquare e (M ^ 2))).re +
        ∑ p ∈ F₁, (vectorState (observables E) ψ
          (boxProj Y M * plaquetteTerm Λ plaq g p * boxProj Y M)).re := by
  set S : Set (E →₀ ℤ) := fluxBox (FluxConfig.finsupp E ℤ) Y fun _ ↦ Icc (-(M : ℤ)) M with hS
  have hSM : ∀ x ∈ S, ∀ e ∈ Y, (x e : ℝ) ^ 2 ≤ ((M ^ 2 : ℕ) : ℝ) := fun x hx e he ↦ by
    have h2 : |x e| ≤ M := abs_le.2 (mem_Icc.1 (hx e he))
    have h3 : |(x e : ℝ)| ≤ M := by exact_mod_cast h2
    push_cast
    exact sq_le_sq' (abs_le.1 h3).1 (abs_le.1 h3).2
  have hsa := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (isSelfAdjoint_cut S)
  have hidem : cut S (cut S ψ) = cut S ψ := lp.ext <| funext fun x ↦ by
    by_cases hx : x ∈ S
    · rw [cut_apply_of_mem hx]
    · rw [cut_apply_of_notMem hx, cut_apply_of_notMem hx]
  have hle : ∀ e ∈ Y, ∀ x, (x e : ℝ) ^ 2 * ‖cut S ψ x‖ ^ 2 ≤
      min ((x e : ℝ) ^ 2) ((M ^ 2 : ℕ) : ℝ) * ‖ψ x‖ ^ 2 := fun e he x ↦ by
    by_cases hx : x ∈ S
    · rw [cut_apply_of_mem hx, min_eq_left (hSM x hx e he)]
    · rw [cut_apply_of_notMem hx, norm_zero, zero_pow two_ne_zero, mul_zero]
      positivity
  have hmem : Memℓp (fun x : E →₀ ℤ ↦
      ((∑ e ∈ Y, g ^ 2 / 2 * (x e : ℝ) ^ 2 : ℝ) : ℂ) * cut S ψ x) 2 := by
    refine memℓp_two_iff.2 (((summable_norm_sq ψ).mul_left
      ((∑ _e ∈ Y, g ^ 2 / 2 * (M : ℝ) ^ 2) ^ 2)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun x ↦ ?_)
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg
      (sum_nonneg fun _ _ ↦ by positivity)]
    by_cases hx : x ∈ S
    · rw [cut_apply_of_mem hx]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (sum_nonneg fun _ _ ↦ by positivity) (sum_le_sum fun e he ↦ ?_) 2) (sq_nonneg _)
      have h3 := hSM x hx e he
      push_cast at h3
      gcongr
    · rw [cut_apply_of_notMem hx, norm_zero, zero_pow two_ne_zero, mul_zero]
      positivity
  have h2 := (isFinsuppFluxSystem_hopDataFinsupp (Λ := Λ) (plaq := plaq)
    (g := g)).groundEnergy_le_sum_part (fun z ↦ by positivity) hY hmem
  have h3 : (vectorState (observables E) ψ (boxProj Y M)).re = ‖cut S ψ‖ ^ 2 := by
    have h4 := hsa ψ (cut S ψ)
    change inner ℂ (cut S ψ) _ = inner ℂ ψ (cut _ _) at h4
    rw [hidem] at h4
    change (inner ℂ ψ (cut S ψ)).re = _
    rw [← h4, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [h3]
  refine h2.trans (add_le_add ?_ (le_of_eq (sum_congr rfl fun p _ ↦ ?_)))
  · rw [mul_sum]
    refine sum_le_sum fun e he ↦ ?_
    rw [vectorState_truncatedSquare]
    simp only [mul_assoc]
    rw [tsum_mul_left]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h4 := summable_truncatedSquare ψ e (M ^ 2)
    exact (h4.of_nonneg_of_le (fun _ ↦ by positivity) (hle e he)).tsum_le_tsum (hle e he) h4
  · exact congrArg Complex.re (hsa ψ _)

private theorem tendsto_fluxTail (g : ℝ) (n k : ℕ) : Tendsto (fluxTail g n k) atTop (𝓝 0) := by
  set C := Real.exp 1 * √n / g ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  have h1 : Tendsto (fun M : ℕ ↦ C / ((M : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h2 := (h1.const_mul (2 : ℝ)).const_mul (k : ℝ)
  rw [mul_zero, mul_zero] at h2
  refine squeeze_zero' (Eventually.of_forall fun M ↦ by rw [fluxTail]; positivity)
    ((h1.eventually_le_const one_pos).mono fun M hM ↦ ?_) h2
  rw [fluxTail, ← div_div]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ zero_le_two) (Nat.cast_nonneg k)
  exact pow_le_of_le_one (by positivity) hM (by omega)

section Limit

variable {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → Finset P} {ψ : ι → ℓ²(E →₀ ℤ, ℂ)}
  {ω : observables E →L[ℂ] ℂ}
  (hlim : ∀ A, Tendsto (fun i ↦ vectorState (observables E) (ψ i) A) l (𝓝 (ω A)))

include hlim

omit [l.NeBot] in
private theorem tendsto_re (A : observables E) :
    Tendsto (fun i ↦ (vectorState (observables E) (ψ i) A).re) l (𝓝 (ω A).re) :=
  (Complex.continuous_re.tendsto _).comp (hlim A)

private theorem monotone_truncatedSquare (e : E) :
    Monotone fun K : ℕ ↦ (ω (truncatedSquare e K)).re := fun K K' hK ↦
  le_of_tendsto_of_tendsto' (tendsto_re hlim _) (tendsto_re hlim _) fun i ↦ by
    rw [vectorState_truncatedSquare, vectorState_truncatedSquare]
    exact (summable_truncatedSquare _ _ _).tsum_le_tsum (fun x ↦ mul_le_mul_of_nonneg_right
      (min_le_min_left _ (Nat.cast_le.2 hK)) (sq_nonneg _)) (summable_truncatedSquare _ _ _)

variable (hψ : ∀ i, IsVolumeGroundState plaq g (F i) (ψ i)) (hg : g ≠ 0)
  (hflow : ∀ p e, |(plaq p).2.finsuppFlow e| ≤ 1)
  (hn : ∀ e, {p | e ∈ (plaq p).2.finsuppFlow.support}.encard ≤ n) (hn0 : 0 < n)

include hψ hg hflow hn hn0

private theorem bddAbove_truncatedSquare (e : E) :
    BddAbove (Set.range fun K : ℕ ↦ (ω (truncatedSquare e K)).re) := by
  refine ⟨√n / (2 * g ^ 2), ?_⟩
  rintro _ ⟨K, rfl⟩
  exact (Complex.re_le_norm _).trans
    ((hasSmallFluxes_of_tendsto hlim hψ hg hflow hn hn0).norm_truncatedSquare_le e K)

/-- The mean values of `min(l_e², K)` converge to the mean square of the flux. -/
theorem tendsto_truncatedSquare (e : E) :
    Tendsto (fun K : ℕ ↦ (ω (truncatedSquare e K)).re) atTop (𝓝 (meanSquareFlux ω e)) :=
  tendsto_atTop_ciSup (monotone_truncatedSquare hlim e)
    (bddAbove_truncatedSquare hlim hψ hg hflow hn hn0 e)

variable {Y : Finset E} {F₁ : Finset P}
  (hY : ∀ p ∈ F₁, (plaq p).2.finsuppFlow.support ⊆ Y)

include hY

/-- **The energy of a region in infinite volume is at most its least energy plus `2/g²` for every
plaquette at the boundary.** Let `ω` be a limit of ground states of compact QED in finite volumes
that exhaust the lattice. For a finite set `F₁` of plaquettes on the links in `Y` and a finite set
`D` that contains all other plaquettes with a link in `Y`, `E_ω(Y, F₁) ≤ E(F₁) + (2/g²) |D|`. -/
theorem localEnergy_le (hF : Tendsto F l atTop) {D : Finset P}
    (hD : ∀ p, p ∉ F₁ → ¬Disjoint (plaq p).2.finsuppFlow.support Y → p ∈ D) :
    localEnergy Λ plaq g ω Y F₁ ≤ leastEnergy plaq g Y F₁ + 2 / g ^ 2 * D.card := by
  have h1 : Tendsto (fun K : ℕ ↦ g ^ 2 / 2 * ∑ e ∈ Y, (ω (truncatedSquare e K)).re +
      ∑ p ∈ F₁, (ω (plaquetteTerm Λ plaq g p)).re) atTop (𝓝 (localEnergy Λ plaq g ω Y F₁)) :=
    ((tendsto_finsetSum _ fun e _ ↦
      tendsto_truncatedSquare hlim hψ hg hflow hn hn0 e).const_mul _).add_const _
  refine le_of_tendsto' h1 fun K ↦ ?_
  have h2 := ((tendsto_finsetSum Y fun e _ ↦ tendsto_re hlim (truncatedSquare e K)).const_mul
    (g ^ 2 / 2)).add (tendsto_finsetSum F₁ fun p _ ↦ tendsto_re hlim (plaquetteTerm Λ plaq g p))
  refine le_of_tendsto h2 ((hF.eventually_ge_atTop F₁).mono fun i hi ↦ ?_)
  have h3 := (isFinsuppFluxSystem_hopDataFinsupp (Λ := Λ) (plaq := plaq) (g := g)).sum_part_le
    (Φ := plaquetteInteraction Λ plaq g) (fun _ ↦ rfl)
      (fun z hz ↦ by have := Int.cast_ne_zero (α := ℝ).2 hz; positivity) (by simp) (hψ i)
        (by positivity) hi hY (D := D) fun p _ ↦ hD p
  refine le_trans (add_le_add ?_ (le_of_eq rfl)) (h3.trans (le_of_eq ?_))
  · rw [mul_sum]
    refine sum_le_sum fun e _ ↦ ?_
    have h4 := (hψ i).summable_sq_flux hg e
    rw [vectorState_truncatedSquare]
    simp only [mul_assoc]
    rw [tsum_mul_left]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (summable_truncatedSquare _ _ _).tsum_le_tsum
      (fun x ↦ mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)) h4
  · rw [leastEnergy]
    congr 1
    field_simp
    ring

/-- **The energy of a region in infinite volume is at least its least energy.** -/
theorem groundEnergy_le_localEnergy :
    leastEnergy plaq g Y F₁ ≤ localEnergy Λ plaq g ω Y F₁ := by
  set ε := leastEnergy plaq g Y F₁ with hε
  have hsf := hasSmallFluxes_of_tendsto hlim hψ hg hflow hn hn0
  have hstate := isState_of_tendsto_vectorState hlim fun i ↦ (hψ i).norm_eq_one
  -- the variational principle for the states cut to the fluxes `|l_e| ≤ M`
  have key : ∀ M : ℕ, ε * (ω (boxProj Y M)).re ≤ g ^ 2 / 2 * ∑ e ∈ Y, meanSquareFlux ω e +
      ∑ p ∈ F₁, (ω (boxProj Y M * plaquetteTerm Λ plaq g p * boxProj Y M)).re := by
    intro M
    refine (le_of_tendsto_of_tendsto' ((tendsto_re hlim _).const_mul ε)
      (((tendsto_finsetSum _ fun e _ ↦ tendsto_re hlim _).const_mul _).add
        (tendsto_finsetSum _ fun p _ ↦ tendsto_re hlim _)) fun i ↦
          groundEnergy_mul_boxProj_le hY (ψ i) M).trans ?_
    gcongr with e he
    exact le_ciSup (bddAbove_truncatedSquare hlim hψ hg hflow hn hn0 e) (M ^ 2)
  -- the limit of large `M`
  have hM : ∀ᶠ M : ℕ in atTop, √n ≤ g ^ 2 * (M + 1) := by
    obtain ⟨M₀, hM₀⟩ := exists_nat_ge (√n / g ^ 2)
    refine (eventually_ge_atTop M₀).mono fun M h ↦ ?_
    have h1 : (M₀ : ℝ) ≤ M := by exact_mod_cast h
    rw [← div_le_iff₀' (by positivity)]
    linarith
  have ht := tendsto_fluxTail g n Y.card
  have hP : Tendsto (fun M : ℕ ↦ ω (boxProj Y M)) atTop (𝓝 1) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall
      fun _ ↦ norm_nonneg _) (hM.mono fun M h ↦ ?_) ht)
    rw [norm_sub_rev, ← hstate.map_one, ← map_sub]
    exact hsf.norm_one_sub_boxProj_le Y M h
  have hA : ∀ A, Tendsto (fun M : ℕ ↦ ω (boxProj Y M * A * boxProj Y M)) atTop (𝓝 (ω A)) := by
    intro A
    have h1 := ((Real.continuous_sqrt.tendsto _).comp ht).const_mul (2 * ‖A‖)
    rw [Real.sqrt_zero, mul_zero] at h1
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall
      fun _ ↦ norm_nonneg _) (hM.mono fun M h ↦ ?_) h1)
    rw [norm_sub_rev]
    exact hsf.norm_sub_boxProj_le Y M h A
  have h1 := ((Complex.continuous_re.tendsto _).comp hP).const_mul ε
  rw [Complex.one_re, mul_one] at h1
  exact le_of_tendsto_of_tendsto' h1 ((tendsto_finsetSum _ fun p _ ↦
    (Complex.continuous_re.tendsto _).comp (hA _)).const_add _) key

end Limit

/-! ### Symmetries -/

/-- A permutation of the links maps `min(l_e², K)` to `min(l_{σ(e)}², K)`. -/
theorem relabelLinks_truncatedSquare (σ : Equiv.Perm E) (e : E) (K : ℕ) :
    relabelLinks σ (truncatedSquare e K) = truncatedSquare (σ e) K := by
  have hG : ∀ l : E →₀ ℤ, |min ((l (σ e) : ℝ) ^ 2) K| ≤ K := fun _ ↦ by
    rw [abs_of_nonneg (by positivity)]
    exact min_le_right _ _
  refine Subtype.ext (Eq.trans (congrArg (permute (linkPerm σ)).conjStarAlgEquiv ?_)
    (conj_permute_mulOp (linkPerm σ) hG))
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun l ↦ ?_
  rw [truncatedSquare, mulOp_apply, mulOp_apply, linkPerm_apply, Equiv.symm_apply_apply]

/-- A symmetry of the lattice permutes the plaquette terms. -/
theorem IsLatticeSymmetry.relabelLinks_plaquetteTerm {σ : Equiv.Perm E} {π : Equiv.Perm P}
    (h : IsLatticeSymmetry plaq σ π) (p : P) :
    relabelLinks σ (plaquetteTerm Λ plaq g p) = plaquetteTerm Λ plaq g (π p) :=
  Subtype.ext (h.conj_term p)

/-- In a state that is invariant under a permutation `σ` of the links, `e` and `σ(e)` have the same
mean square of the flux. -/
theorem meanSquareFlux_eq_of_relabelLinks {ω : observables E →L[ℂ] ℂ} {σ : Equiv.Perm E}
    (h : ∀ A, ω (relabelLinks σ A) = ω A) (e : E) :
    meanSquareFlux ω (σ e) = meanSquareFlux ω e :=
  iSup_congr fun K ↦ by rw [← relabelLinks_truncatedSquare, h]

end CompactQED

end LGT
