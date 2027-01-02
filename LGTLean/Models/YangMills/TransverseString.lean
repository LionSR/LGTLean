/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.YangMills.AxialHeight
import LGTLean.Models.YangMills.PlaquetteCover
import LGTLean.Models.YangMills.StrongCoupling

/-!
# Quadratic confinement bound with transverse plaquette links

At least `R` excited links must cross the height cuts between the
charges. Every occupied link at constant height costs a full additional
link gap. If every nonempty plaquette has such a link, the magnetic
correction to the lower bound is quadratic even for the defining charge.

This refinement of the linear bound in `StrongCoupling` uses the actual
quark-pair Hamiltonian for any compact matrix group with the defining
Casimir equal to the link gap, and a nontrivial central phase. The
Hamiltonian convention follows arXiv:1503.02312v2, `eq:KS_Ham`, line 699,
and the electric flux argument there, lines 1127–1157.
-/

open Matrix ManyBody MeasureTheory Finset LGT.RepFunctions

noncomputable section

namespace LGT.YangMills

variable {N m : ℕ} {g2 : ℝ}

/-- Loss per unit length in units of `g²/2`. The argument `m` is half the
incidence bound, e.g. `d-1` in spatial dimension `d`. -/
def squarePackingLoss (N m : ℕ) (p C g2 : ℝ) : ℝ :=
  (32 * Real.exp 1 * N * m / g2 ^ 2) ^ 2 *
    (16 * m / p + 5 / C)

private theorem dressingError_four (N m : ℕ) (g2 : ℝ) :
    dressingError (N / g2) 4 (2 * m) = 16 * Real.exp 1 * N * m / g2 := by
  have h := linkGap_eq_excitedLinkEnergy N 0 g2 m
  rw [linkGap_eq_sub, excitedLinkEnergy] at h
  linarith only [h]

/-- Sufficient strong-coupling condition for the marked packing estimate. -/
theorem square_packing_parameters {p C : ℝ} (hC : p ≤ C)
    (hg : 0 < g2) (hs : 1024 * Real.exp 1 * N * m ^ 2 ≤ p * g2 ^ 2) :
    160 * Real.exp 1 * N * m ≤ C * g2 ^ 2 ∧
      4 * (4 : ℕ) * ((2 * m : ℕ) : ℝ) * dressingError (N / g2) 4 (2 * m) ≤ g2 / 2 * p := by
  constructor
  · have hm : (m : ℝ) ≤ m ^ 2 := by
      exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) m)
    refine le_trans ?_ (hs.trans (mul_le_mul_of_nonneg_right
      hC (sq_nonneg g2)))
    gcongr
    norm_num
  · rw [dressingError_four, ← mul_div_assoc, div_le_iff₀ hg]
    push_cast
    linarith only [hs]

theorem packingError_eq_squarePackingLoss (N m : ℕ) (p C g2 : ℝ) :
    packingError (g2 / 2 * p) (g2 / 2 * C)
      (dressingError (N / g2) 4 (2 * m)) 4 (2 * m) = g2 / 2 * squarePackingLoss N m p C g2 := by
  rw [packingError, dressingError_four, squarePackingLoss]
  push_cast
  by_cases hg : g2 = 0
  · simp [hg]
  field_simp
  ring

variable {V E : Type*} [DecidableEq E] {Λ : Lattice V E}
  {φ : V → ℤ} {x y : V} {R : ℕ}

omit [DecidableEq E] in
private theorem card_nonflat {J : Finset E}
    (hφ : ∀ e, |φ (Λ.src e) - φ (Λ.dst e)| ≤ 1) (hx : φ x = 0) (hy : φ y = R)
    (hcut : ∀ A : Set V, x ∈ A → y ∉ A → ∃ e ∈ J, (Λ.src e ∈ A ↔ Λ.dst e ∉ A)) :
    R ≤ (J.filter fun e ↦ ¬φ (Λ.src e) = φ (Λ.dst e)).card := by
  classical
  have h (i : Fin R) : (Λ.sliceLinks φ R J i).Nonempty := by
    obtain ⟨e, he, hc⟩ := hcut {v | φ v < (i.val : ℤ) + 1} (by
      change φ x < _
      omega) (by
      change ¬φ y < _
      omega)
    exact ⟨e, mem_filter.mpr ⟨he, hc⟩⟩
  choose f hf using h
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact disjoint_left.mp (Lattice.sliceLinks_disjoint hφ J i j hne)
      (hf i) (hij.symm ▸ hf j)
  have hs : (univ.image f) ⊆ J.filter fun e ↦ ¬φ (Λ.src e) = φ (Λ.dst e) := by
    intro e he
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    obtain ⟨h₁, h₂⟩ := mem_filter.mp (hf i)
    refine mem_filter.mpr ⟨h₁, fun he ↦ ?_⟩
    rw [he] at h₂
    exact iff_not_self h₂
  have hcard := card_le_card hs
  rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at hcard
  exact hcard

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G]
  {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
  [Fintype E] [DecidableEq V] [Fintype V] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra D} (hT : IsColourBasis T) {c : ℝ} (hc : HasLinkGap T c)
  {z : G} (hz : z ∈ Subgroup.center G) {ζ : ℂ} (hζ : ζ ≠ 1) (hzζ : D z = ζ • 1)

include hD hU hT hc hz hζ hzζ in
private theorem physicalLinkEnergies_quarkPair [Nonempty n] {ξ : E → ℝ}
    (hφ : ∀ e, |φ (Λ.src e) - φ (Λ.dst e)| ≤ 1) (hx : φ x = 0) (hy : φ y = R)
    (hξ : ξ ∈ physicalLinkEnergies Λ (quarkPair D x y) T) :
    c * R ≤ ∑ e ∈ univ.filter fun e ↦ ¬φ (Λ.src e) = φ (Λ.dst e), ξ e := by
  classical
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    have h : D z⁻¹ * D z = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    rw [hzζ, zero_smul, mul_zero] at h
    exact zero_ne_one h
  obtain ⟨κ, b, ev, hev, hev0, hgap⟩ := exists_spectral_basis_of_hasLinkGap hD hU hT hc
  obtain ⟨ψ, hψ, j, hj, rfl⟩ :=
    exists_repr_of_mem_physicalLinkEnergies (pairBasis n x y) hev hξ
  let J := excitedLinks E ev j.2
  let S := J.filter fun e ↦ ¬φ (Λ.src e) = φ (Λ.dst e)
  have hnonneg (e : E) : 0 ≤ ev (j.2 e) :=
    (hgap _).elim (fun h ↦ h.ge) hc.pos.le.trans
  refine le_trans (b := c * S.card) (mul_le_mul_of_nonneg_left ?_ hc.pos.le) ?_
  swap
  · rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum (g := fun e ↦ ev (j.2 e)) fun e he ↦
      (hgap _).resolve_left (mem_excitedLinks.mp (mem_filter.mp he).1)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg
      (fun e he ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩)
      (fun e _ _ ↦ hnonneg e)
  apply Nat.cast_le.mpr
  refine card_nonflat hφ hx hy ?_
  intro A hxA hyA
  have h := exists_mem_excitedLinks_cut Λ (quarkPair D x y) (pairBasis n x y) hT hev hev0 hz
    (fun v m ↦ quarkPair_charge_of_eq_smul hζ0 hzζ x y v m) A.toFinset ?_ hψ hj
  · simpa only [Set.mem_toFinset, J, excitedLinks, Function.comp_apply, mem_filter] using h
  · rw [prod_eq_single x ?_ ?_, pairColour_left]
    · exact hζ
    · intro v hv hvx
      rw [pairColour_of_ne hvx (show v ≠ y from fun h ↦ hyA (h ▸ Set.mem_toFinset.mp hv))]
      rfl
    · exact fun h ↦ absurd (Set.mem_toFinset.mpr hxA) h

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
  {P : Type*} [Fintype P] {w Δ v : ℝ} {k d : ℕ}
  {β : P → ℂ} {plaq : P → Σ z : V, Λ.Path z z}

include hD hU hT hc hz hζ hzζ

/-- **Quadratic stability of the quark potential.** No dependence of
the smallness threshold on volume or distance. The full link price
`w c` is available for the transversely excited links. -/
theorem add_dist_le_groundEnergy_quarkPair_quadratic [Nonempty n]
    (hC : ∑ i, (T i).val * (T i).val = (c : ℂ) • 1)
    (hw : 0 < w) (hxy : x ≠ y) {p : Λ.Path x y}
    (height : HasStringHeight Λ plaq x y p.length 1)
    (hp : ∀ i, (plaq i).2.links.card = (plaq i).2.length)
    (hs : IsStrongCoupling Λ (Fintype.card n) (fun _ ↦ w) plaq β c Δ v k d)
    (hsmall : 4 * k * d * dressingError v k d ≤ w * c) :
    vacuumEnergy Λ T μ (fun _ ↦ w) plaq β +
        (w * c - packingError (w * c) Δ (dressingError v k d) k d) * p.length ≤
      groundEnergy Λ (quarkPair D x y) (pairBasis n x y) μ
        (couplingHamiltonian Λ (quarkPair D x y) T (fun _ ↦ w) β plaq) := by
  classical
  obtain ⟨φ, hφ, hx, hy, htrans⟩ := height
  have hflat := htrans.resolve_left (by decide)
  let δ := packingError (w * c) Δ (dressingError v k d) k d
  have hδ : δ ≤ w * c / 2 := (hs.packingError_mem_Icc (mul_pos hw hc.pos) hsmall).2
  have hne := rayleighBounds_nonempty (pairBasis n x y) μ hD hU
    (couplingHamiltonian Λ (quarkPair D x y) T (fun _ ↦ w) β plaq) (k := 0)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (pairState_mem_physical Λ hxy p (pureVacuum_mem_physical (D := D) Λ)))
    (finrank_span_singleton (pairState_pureVacuum_ne_zero Λ hD hU hxy p))
  have hwc := mul_pos hw hc.pos
  obtain ⟨ξ, hξ, hb⟩ := exists_physicalLinkEnergies_of_cover hD hU hT hc hC hc.pos.ne' hp
    (fun e ↦ φ (Λ.src e) = φ (Λ.dst e)) hflat hs hwc (fun _ ↦ le_rfl) hsmall hne
  have he := physicalLinkEnergies_quarkPair hD hU hT hc hz hζ hzζ hφ hx hy hξ
  have hp' : 0 ≤ 1 - δ / (w * c) :=
    sub_nonneg.mpr ((div_le_one hwc).mpr (hδ.trans (half_le_self hwc.le)))
  rw [groundEnergy_eq_minMaxValue _ μ hD hU, ← le_sub_iff_add_le']
  refine le_trans ?_ hb
  rw [← mul_sum]
  refine le_trans (b := (1 - δ / (w * c)) * (w * (c * p.length))) ?_
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hw.le) hp')
  rw [← mul_assoc w c, ← mul_assoc, sub_mul (1 : ℝ), one_mul, div_mul_cancel₀ _ hwc.ne']

/-- **Static quarks on plaquettes of at most four links.** The normalized
loss per unit length is of order `g⁻⁸` for fixed incidence. This applies to
both open boxes and tori, with no girth or uniqueness hypothesis. -/
theorem groundEnergy_quarkPair_quadratic [Nonempty n]
    (hC : ∑ i, (T i).val * (T i).val = (c : ℂ) • 1)
    (hg : 0 < g2) (hxy : x ≠ y) {p : Λ.Path x y}
    (height : HasStringHeight Λ plaq x y p.length 1)
    (hp : ∀ i, (plaq i).2.links.card = (plaq i).2.length)
    (hlen : ∀ i, (plaq i).2.length ≤ 4)
    (hcard : ∀ e, (univ.filter fun i ↦ e ∈ (plaq i).2.links).card ≤ 2 * m)
    (hsmall : 1024 * Real.exp 1 * Fintype.card n * m ^ 2 ≤ c * g2 ^ 2) :
    let E₀ := groundEnergy Λ (noMatter V D) (noMatterBasis V) μ (hamiltonian Λ hT g2 plaq)
    let δ := squarePackingLoss (Fintype.card n) m c c g2
    groundEnergy Λ (quarkPair D x y) (pairBasis n x y) μ
        (staticHamiltonian Λ (quarkPair D x y) T g2 plaq) ∈
      Set.Icc (E₀ + g2 / 2 * (c - δ) * p.length) (E₀ + g2 / 2 * c * p.length) := by
  refine ⟨?_, groundEnergy_quarkPair_le_of_sum_mul_self Λ hD hU μ hT hC hg plaq hxy p
    (p.card_links_eq_length_of_shortest height.le_length)⟩
  obtain ⟨hstrong, hsmall'⟩ := square_packing_parameters le_rfl hg hsmall
  have hs := isStrongCoupling_of_length_le_four Λ (Fintype.card n) hc.pos hlen hcard hg hstrong
  have h := add_dist_le_groundEnergy_quarkPair_quadratic
    hD hU hT hc hz hζ hzζ μ hC (half_pos hg) hxy (p := p) height hp hs hsmall'
  have h₀ := minMaxValue_physical_zero_eq_of_hasLinkGap hD hU Λ μ hT hc hs
  rw [← groundEnergy_eq_minMaxValue _ _ hD hU, ← staticHamiltonian_eq_couplingHamiltonian,
    staticHamiltonian_noMatter Λ hT] at h₀
  rwa [← h₀, ← staticHamiltonian_eq_couplingHamiltonian, packingError_eq_squarePackingLoss,
    ← mul_sub] at h

end LGT.YangMills
