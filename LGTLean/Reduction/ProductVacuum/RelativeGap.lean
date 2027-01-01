/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.ExchangeDressing
import LGTLean.Reduction.ProductVacuum.OperatorNorm
import LGTLean.Reduction.ProductVacuum.Symmetry

/-!
# The gap of a product vacuum with excitations on several scales

Let `H = Σ_e ε_e + Σ_i A_i` on finitely many sites, where the energies `ε_e` vanish on the vacuum
state of the site and are at least `g_e ≥ Δ > 0` on the others. The gaps `g_e` of the sites may be
of very different sizes. A term `A_i`, local on a set `S_i` of at most `k` sites, may be large
compared with `Δ` if it is small compared with the energy that is already present on its support:
let

`‖A_i f‖ ≤ η ‖(Δ + Σ_{e ∈ S_i, x_e ≠ o_e} g_e) f‖`

in the block norm `Σ_I ‖P_I f‖_p`, and let `e η d (3 k + 4) ≤ 1`, with at most `d` terms at a site.
Then `H` has a dressed vacuum, and every other eigenvalue has real part at least
`Re E₀ + (1 - 4 e η d) M`, if the configurations of the charge of its eigenvector, other than the
vacuum, have the energy `Σ_{x_e ≠ o_e} g_e ≥ M`
(`LGT.ProductVacuum.IsRelativelyWeak.exists_isDressedVacuum`). No Hermiticity is assumed, and the
constants do not depend on the number of sites, of their states or of the terms.

For terms that are small compared with `Δ` alone this is
`LGT.ProductVacuum.IsWeakPerturbationIn.exists_isDressedVacuum`, with other constants. The vacuum
energy is analytic in the couplings of the terms
(`LGT.ProductVacuum.IsRelativelyWeak.exists_analytic_energy`). The case of two scales, light and
heavy sites, in terms of operator norms, is
`LGT.ProductVacuum.IsTwoScale.exists_isDressedVacuum`: the vacuum may be coupled to a heavy
excitation by a term of the size of the light gap, and terms that act on a heavy excitation have to
be small compared with the heavy gap only.

*Proof.* Write `A_i = B_i D_i` with `D_i = Δ + Σ_{e ∈ S_i, x_e ≠ o_e} g_e` and `‖B_i‖ ≤ η`. The
conjugation of `D_i` with `e^{a†(T)}` is exact, `e^{-a†(T)} D_i e^{a†(T)} = D_i + a†(D'_i T)` with
`D'_i = D_i - Δ`. So the cluster equation is estimated as for bounded terms, with the weight
`Σ_{I ∋ e} g(I) ‖P_I T‖`, `g(I) = Σ_{e ∈ I} g_e`, in which the energy cancels.

This file mentions no gauge theory; it belongs in QICLean.
-/

open ManyBody Metric
open scoped ENNReal Matrix

noncomputable section

namespace LGT

namespace ProductVacuum

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] {o : Config X} {ι : Type*} [Fintype ι]

/-- **A dressed vacuum with a gap in terms of an energy**: a dressed vacuum of `H` with gap `δ`,
such that every other eigenvalue with an eigenvector of the charge `c` is at least `s M` above it,
if the configurations of the charge `c`, other than the vacuum, have `Σ_{x_e ≠ o_e} g_e ≥ M`. -/
structure IsScaledVacuum (o : Config X) {Q : Type*} [AddCommGroup Q]
    (H : Matrix (Config X) (Config X) ℂ) (g : E → ℝ) (s δ : ℝ) (q : Config X → Q) (E₀ : ℂ)
    (ψ : Config X → ℂ) : Prop extends IsDressedVacuum o H δ q E₀ ψ where
  /-- The other eigenvalues with an eigenvector of the charge `c`. -/
  energy_gap : ∀ (c : Q) (M : ℝ), (∀ x, q x = c → x ≠ o → M ≤ ∑ e ∈ excited o x, g e) →
    ∀ (lam : ℂ) (φ : Config X → ℂ), φ ≠ 0 → H *ᵥ φ = lam • φ → (∀ x, q x ≠ c → φ x = 0) →
      lam ≠ E₀ → E₀.re + s * M ≤ lam.re

/-- **Terms that are small compared with the energy on their support.** -/
structure IsRelativelyWeak (σ : ExchangeFactor o) (p : ℝ≥0∞) [Fact (1 ≤ p)] (ε : ∀ e, X e → ℝ)
    (S : ι → Finset E) (A : ι → Matrix (Config X) (Config X) ℂ) (g : E → ℝ) (Δ η : ℝ) (k d : ℕ) :
    Prop where
  /-- The vacuum state of a site has energy zero. -/
  energy_vacuum : ∀ e, ε e (o e) = 0
  /-- The other states of the site `e` have energy at least `g e`. -/
  le_energy : ∀ e a, a ≠ o e → g e ≤ ε e a
  /-- The least gap of a site is positive. -/
  gap_pos : 0 < Δ
  /-- The gap of every site is at least `Δ`. -/
  le_gap : ∀ e, Δ ≤ g e
  /-- A term is supported on at most `k` sites. -/
  card_support_le : ∀ i, (S i).card ≤ k
  /-- The bound on the number of sites of a term is not zero. -/
  one_le : 1 ≤ k
  /-- At most `d` terms act at a site. -/
  card_terms_le : ∀ e, (Finset.univ.filter fun i ↦ e ∈ S i).card ≤ d
  /-- The relative bound is not negative. -/
  nonneg : 0 ≤ η
  /-- The terms are weak. -/
  weak : Real.exp 1 * η * d * (3 * k + 4) ≤ 1
  /-- The terms are local. -/
  isLocal : ∀ i, IsLocal σ (S i) (A i)
  /-- The terms are small compared with the energy on their support. -/
  term_le : ∀ i (f : Config X → ℂ), blockNorm p o (A i *ᵥ f) ≤
    η * blockNorm p o (weigh o (fun I ↦ Δ + ∑ e ∈ S i ∩ I, g e) f)

omit [∀ e, DecidableEq (X e)] in
private theorem conjExp_mul (a V W : L1 (Config X) →L[ℂ] L1 (Config X)) :
    conjExp a (V * W) = conjExp a V * conjExp a W := by
  classical
  simp only [conjExp]
  calc _ = NormedSpace.exp (-a) * V * 1 * W * NormedSpace.exp a := by simp only [mul_one, mul_assoc]
    _ = _ := by rw [← ProductFormula.exp_mul_exp_neg a]; simp only [mul_assoc]

variable {σ : ExchangeFactor o} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ε : ∀ e, X e → ℝ} {S : ι → Finset E}
  {A : ι → Matrix (Config X) (Config X) ℂ} {g : E → ℝ} {Δ η : ℝ} {k d : ℕ}

/-- The energy of the excited sites in `s`. -/
private def locGap (g : E → ℝ) (s : Finset E) (I : Finset E) : ℝ := ∑ e ∈ s ∩ I, g e

namespace IsRelativelyWeak

variable (h : IsRelativelyWeak σ p ε S A g Δ η k d)

include h

theorem isWeakCoupling : IsWeakCoupling o ε S Δ 0 k d where
  energy_vacuum := h.energy_vacuum
  le_energy e a ha := (h.le_gap e).trans (h.le_energy e a ha)
  gap_pos := h.gap_pos
  card_support_le := h.card_support_le
  one_le := h.one_le
  card_terms_le := h.card_terms_le
  nonneg := le_rfl
  weak := by simpa using h.gap_pos.le

private theorem gap_nonneg (e : E) : 0 ≤ g e := h.gap_pos.le.trans (h.le_gap e)

private theorem locGap_nonneg (s I : Finset E) : 0 ≤ locGap g s I :=
  Finset.sum_nonneg fun e _ ↦ h.gap_nonneg e

/-- The energy is at least the sum of the gaps of the excited sites. -/
theorem sum_gap_le_energy (x : Config X) : ∑ e ∈ excited o x, g e ≤ energy ε x := by
  rw [energy, excited, Finset.sum_filter]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  split_ifs with he
  · exact h.le_energy e _ he
  · rw [not_not.1 he, h.energy_vacuum]

/-- The inverse of the local energy, as a matrix factor. -/
private theorem local_ne (i : ι) (I : Finset E) : 0 < Δ + locGap g (S i) I :=
  add_pos_of_pos_of_nonneg h.gap_pos (h.locGap_nonneg _ _)

end IsRelativelyWeak

variable (o S A g Δ) in
/-- The term divided by the local energy. -/
private def reduced (i : ι) : Matrix (Config X) (Config X) ℂ :=
  A i * Matrix.diagonal fun x ↦ (((Δ + locGap g (S i) (excited o x))⁻¹ : ℝ) : ℂ)

/-- The local energy as an operator. -/
private def locEnergy (o : Config X) (g : E → ℝ) (Δ : ℝ) (s : Finset E) :
    L1 (Config X) →L[ℂ] L1 (Config X) :=
  diag fun x ↦ ((Δ + locGap g s (excited o x) : ℝ) : ℂ)

omit [∀ e, Fintype (X e)] in
private theorem locGap_join (g : E → ℝ) (s : Finset E) {x y : Config X} (hxy : Apart o x y) :
    locGap g s (excited o (join o x y)) =
      locGap g s (excited o x) + locGap g s (excited o y) := by
  have h1 (z : Config X) : locGap g s (excited o z) = ∑ e ∈ s, if z e ≠ o e then g e else 0 := by
    rw [locGap, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext e
    simp
  rw [h1, h1, h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hx : x e = o e
  · simp [join, hx]
  · simp [join, hx, (hxy e).resolve_left hx]

private theorem locEnergy_mul_creation (s : Finset E) (T : Config X → ℂ) :
    locEnergy o g Δ s * creation σ T = creation σ T * locEnergy o g Δ s +
      creation σ (weigh o (locGap g s) T) := by
  have h1 : locEnergy o g Δ s = (Δ : ℂ) • 1 +
      diag fun x : Config X ↦ (locGap g s (excited o x) : ℂ) := by
    refine ext_ket fun x ↦ ?_
    simp [locEnergy, add_smul]
  have h2 := diag_mul_creation σ (ε := fun x : Config X ↦ (locGap g s (excited o x) : ℂ))
    (fun x y hxy ↦ by rw [locGap_join g s hxy]; push_cast; rfl) T
  rw [h1, add_mul, mul_add, h2, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, add_assoc]
  rfl

namespace IsRelativelyWeak

variable (h : IsRelativelyWeak σ p ε S A g Δ η k d)

include h

private theorem ofMatrix_term (i : ι) :
    ofMatrix (A i) = ofMatrix (reduced o S A g Δ i) * locEnergy o g Δ (S i) := by
  rw [locEnergy, ← ofMatrix_diagonal, ← ofMatrix_mul, reduced, Matrix.mul_assoc,
    Matrix.diagonal_mul_diagonal]
  have h1 : (fun x : Config X ↦ (((Δ + locGap g (S i) (excited o x))⁻¹ : ℝ) : ℂ) *
      ((Δ + locGap g (S i) (excited o x) : ℝ) : ℂ)) = fun _ ↦ 1 := funext fun x ↦ by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (h.local_ne i _).ne', Complex.ofReal_one]
  rw [h1, Matrix.diagonal_one, Matrix.mul_one]

private theorem isLocal_reduced (i : ι) : IsLocal σ (S i) (reduced o S A g Δ i) where
  commute x hx := by
    rw [reduced, ofMatrix_mul, ofMatrix_diagonal]
    refine ((h.isLocal i).commute x hx).mul_right (ext_ket fun y ↦ ?_)
    rw [mul_apply_eq_comp, mul_apply_eq_comp, diag_ket, map_smul, create_ket]
    split_ifs with hxy
    · rw [map_smul, diag_ket, smul_comm]
      congr 3
      rw [locGap_join g _ hxy]
      have h1 : locGap g (S i) (excited o x) = 0 := by
        refine Finset.sum_eq_zero fun e he ↦ ?_
        rw [Finset.mem_inter, mem_excited] at he
        exact (he.2 (hx e he.1)).elim
      rw [h1, zero_add]
    · rw [smul_zero, map_zero]
  excited_iff x y hxy := by
    rw [reduced, Matrix.mul_diagonal] at hxy
    exact (h.isLocal i).excited_iff x y (left_ne_zero_of_mul hxy)

private theorem blockOpNorm_reduced_le (i : ι) :
    blockOpNorm p o (ofMatrix (reduced o S A g Δ i)) ≤ η :=
  blockOpNorm_le p o h.nonneg fun f ↦ by
    have h1 : WithLp.ofLp (ofMatrix (reduced o S A g Δ i) f) = A i *ᵥ
        weigh o (fun I ↦ (Δ + locGap g (S i) I)⁻¹) (WithLp.ofLp f) := by
      funext x
      rw [ofMatrix_apply, reduced, ← Matrix.mulVec_mulVec]
      congr 2
      funext y
      rw [Matrix.mulVec_diagonal]
      rfl
    rw [h1]
    refine (h.term_le i _).trans (le_of_eq ?_)
    congr 2
    funext x
    rw [weigh, weigh, ← mul_assoc, ← Complex.ofReal_mul]
    rw [show Δ + ∑ e ∈ S i ∩ excited o x, g e = Δ + locGap g (S i) (excited o x) from rfl,
      mul_inv_cancel₀ (h.local_ne i _).ne', Complex.ofReal_one, one_mul]

/-- The conjugated term. -/
private theorem conjExp_term {T : Config X → ℂ} (hTc : σ.IsCentralFun T) (i : ι) :
    conjExp (creation σ T) (ofMatrix (A i)) =
      conjExp (creation σ T) (ofMatrix (reduced o S A g Δ i)) *
        (locEnergy o g Δ (S i) + creation σ (weigh o (locGap g (S i)) T)) := by
  rw [h.ofMatrix_term i, conjExp_mul]
  congr 1
  exact conjExp_of_mul_eq (locEnergy_mul_creation (S i) T) (commute_creation hTc _).symm

/-! ### The estimates -/

/-- The weight of the excited sets that contain `e`: the energy of the excited sites. -/
private def siteWeight (g : E → ℝ) (e : E) (I : Finset E) : ℝ :=
  if e ∈ I then ∑ e' ∈ I, g e' else 0

private theorem siteWeight_nonneg (e : E) (I : Finset E) : 0 ≤ siteWeight g e I := by
  rw [siteWeight]
  split_ifs
  exacts [Finset.sum_nonneg fun e _ ↦ h.gap_nonneg e, le_rfl]

private theorem le_siteWeight {e : E} {I : Finset E} (he : e ∈ I) : g e ≤ siteWeight g e I := by
  rw [siteWeight, ite_eq_left he]
  exact Finset.single_le_sum (fun e _ ↦ h.gap_nonneg e) he

private theorem tot_nonneg (I : Finset E) : 0 ≤ ∑ e ∈ I, g e :=
  Finset.sum_nonneg fun e _ ↦ h.gap_nonneg e

private theorem mul_card_le_tot (I : Finset E) : Δ * I.card ≤ ∑ e ∈ I, g e := by
  rw [mul_comm, ← nsmul_eq_mul]
  exact Finset.card_nsmul_le_sum _ _ _ fun e _ ↦ h.le_gap e

/-- The parts of a function near the supports of the terms, by the energy. -/
private theorem sum_near_le (f : Config X → ℂ) :
    Δ * ∑ i, blockNorm p o (near o (S i) f) ≤
      d * blockNorm p o (weigh o (fun I ↦ ∑ e ∈ I, g e) f) := by
  have h1 := h.isWeakCoupling.sum_blockNorm_near_le (p := p) f
  have h2 : Δ * blockNorm p o (weigh o (fun I ↦ (I.card : ℝ)) f) ≤
      blockNorm p o (weigh o (fun I ↦ ∑ e ∈ I, g e) f) := by
    rw [← blockNorm_weigh_mul p o h.gap_pos.le]
    exact blockNorm_weigh_mono p o (fun I ↦ mul_nonneg h.gap_pos.le (Nat.cast_nonneg _))
      h.mul_card_le_tot f
  calc _ ≤ Δ * (d * blockNorm p o (weigh o (fun I ↦ (I.card : ℝ)) f)) :=
        mul_le_mul_of_nonneg_left h1 h.gap_pos.le
    _ = d * (Δ * blockNorm p o (weigh o (fun I ↦ (I.card : ℝ)) f)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

/-- The local energies of the terms add up to at most `d` times the energy. -/
private theorem sum_locGap_le (f : Config X → ℂ) :
    ∑ i, blockNorm p o (weigh o (locGap g (S i)) f) ≤
      d * blockNorm p o (weigh o (fun I ↦ ∑ e ∈ I, g e) f) := by
  rw [sum_blockNorm_weigh p o _ fun i I ↦ h.locGap_nonneg (S i) I,
    ← blockNorm_weigh_mul p o (Nat.cast_nonneg d)]
  refine blockNorm_weigh_mono p o (fun I ↦ Finset.sum_nonneg fun i _ ↦ h.locGap_nonneg _ _)
    (fun I ↦ ?_) f
  have h1 (i : ι) : locGap g (S i) I = ∑ e ∈ I, if e ∈ S i then g e else 0 := by
    rw [locGap, Finset.inter_comm, ← Finset.sum_filter, Finset.filter_mem_eq_inter]
  simp only [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.card_terms_le e) (h.gap_nonneg e)

variable {T : Config X → ℂ}

/-- The local energy of `T` near a term. -/
private theorem locGap_le (hT : ∀ e, blockNorm p o (weigh o (siteWeight g e) T) ≤ Δ / (2 * k))
    (i : ι) : blockNorm p o (weigh o (locGap g (S i)) T) ≤ Δ / 2 := by
  have hk : (0 : ℝ) < k := by exact_mod_cast h.one_le
  calc _ ≤ blockNorm p o (weigh o (fun I ↦ ∑ e ∈ S i, siteWeight g e I) T) := by
        refine blockNorm_weigh_mono p o (h.locGap_nonneg _) (fun I ↦ ?_) T
        rw [locGap, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
        refine Finset.sum_le_sum fun e _ ↦ ?_
        split_ifs with he
        exacts [h.le_siteWeight he, h.siteWeight_nonneg e I]
    _ = ∑ e ∈ S i, blockNorm p o (weigh o (siteWeight g e) T) :=
        (sum_blockNorm_weigh p o _ (fun e I ↦ h.siteWeight_nonneg e I) T).symm
    _ ≤ (S i).card • (Δ / (2 * k)) := Finset.sum_le_card_nsmul _ _ _ fun e _ ↦ hT e
    _ ≤ k * (Δ / (2 * k)) := by
        rw [nsmul_eq_mul]
        have := h.gap_pos
        gcongr
        exact h.card_support_le i
    _ = Δ / 2 := by field_simp

private theorem near_le_half (hT : ∀ e, blockNorm p o (weigh o (siteWeight g e) T) ≤ Δ / (2 * k))
    (i : ι) : blockNorm p o (near o (S i) T) ≤ 1 / 2 := by
  have h1 : Δ * blockNorm p o (near o (S i) T) ≤ blockNorm p o (weigh o (locGap g (S i)) T) := by
    rw [near, ← blockNorm_weigh_mul p o h.gap_pos.le]
    refine blockNorm_weigh_mono p o (fun I ↦ mul_nonneg h.gap_pos.le (by split_ifs <;> norm_num))
      (fun I ↦ ?_) T
    split_ifs with hI
    · obtain ⟨e, he, heI⟩ := hI
      rw [mul_one]
      exact (h.le_gap e).trans (Finset.single_le_sum (f := g) (fun e _ ↦ h.gap_nonneg e)
        (Finset.mem_inter.2 ⟨he, heI⟩))
    · rw [mul_zero]; exact h.locGap_nonneg _ _
  have h2 := h1.trans (h.locGap_le hT i)
  have h3 := h.gap_pos
  nlinarith

/-- The value of the second factor of a conjugated term at the vacuum. -/
private theorem second_vacuum_le
    (hT : ∀ e, blockNorm p o (weigh o (siteWeight g e) T) ≤ Δ / (2 * k)) (i : ι) :
    blockNorm p o (WithLp.ofLp ((locEnergy o g Δ (S i) +
      creation σ (weigh o (locGap g (S i)) T)) (ket o))) ≤ 3 / 2 * Δ := by
  have h1 : WithLp.ofLp ((locEnergy o g Δ (S i) + creation σ (weigh o (locGap g (S i)) T))
      (ket o)) = (Δ : ℂ) • WithLp.ofLp (ket o) + weigh o (locGap g (S i)) T := by
    funext x
    rw [add_apply, PiLp.add_apply, locEnergy, diag_ket, creation_vacuum_apply]
    have h2 : locGap g (S i) (excited o o) = 0 := by
      rw [(excited_eq_empty_iff o).2 rfl, locGap, Finset.inter_empty, Finset.sum_empty]
    rw [h2, add_zero]
    rfl
  rw [h1]
  refine (blockNorm_add_le p o _ _).trans ?_
  rw [blockNorm_smul, blockNorm_vacuum, Complex.norm_real, Real.norm_of_nonneg h.gap_pos.le]
  linarith [h.locGap_le hT i]

private theorem blockOpNorm_conj_le (hTc : σ.IsCentralFun T)
    (hT : ∀ e, blockNorm p o (weigh o (siteWeight g e) T) ≤ Δ / (2 * k)) (i : ι) :
    blockOpNorm p o (conjExp (creation σ T) (ofMatrix (reduced o S A g Δ i))) ≤
      η * Real.exp 1 :=
  norm_conjExp_creation_le o p (h.isLocal_reduced i) (h.blockOpNorm_reduced_le i) hTc
    (h.near_le_half hT i)

/-- **The cluster equation maps a ball into itself.** -/
private theorem clusterStep_le (hTc : σ.IsCentralFun T)
    (hT : ∀ e, blockNorm p o (weigh o (siteWeight g e) T) ≤ Δ / (2 * k)) (e : E) :
    blockNorm p o (weigh o (siteWeight g e) (clusterStep ε σ A T)) ≤ Δ / (2 * k) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast h.one_le
  have hη := h.nonneg
  have hΔ := h.gap_pos
  have he1 := Real.exp_pos 1
  set F : ι → Config X → ℂ := fun i ↦
    WithLp.ofLp (conjExp (creation σ T) (ofMatrix (A i)) (ket o)) with hF
  set w : Finset E → ℝ := fun I ↦ if e ∈ I then 1 else 0 with hw
  have hw0 : ∀ I, 0 ≤ w I := fun I ↦ by simp only [hw]; split_ifs <;> norm_num
  have hw1 : ∀ I, w I ≤ 1 := fun I ↦ by simp only [hw]; split_ifs <;> norm_num
  -- the energy cancels
  have h1 : blockNorm p o (weigh o (siteWeight g e) (clusterStep ε σ A T)) ≤
      ∑ i, blockNorm p o (weigh o w (F i)) := by
    have h2 : blockNorm p o (weigh o (siteWeight g e) (clusterStep ε σ A T)) ≤
        blockNorm p o (∑ i, weigh o w (F i)) := by
      refine blockNorm_mono p o fun x ↦ ?_
      have h3 : (∑ i, weigh o w (F i)) x = (w (excited o x) : ℂ) *
          conjExp (creation σ T) (ofMatrix (∑ i, A i)) (ket o) x := by
        rw [ofMatrix_sum, conjExp_sum, Finset.sum_apply]
        simp only [sum_apply, WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum, weigh, hF]
      rw [h3, weigh, clusterStep, norm_mul, norm_mul, norm_div, norm_neg, Complex.norm_real,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (h.siteWeight_nonneg e _),
        Real.norm_of_nonneg (hw0 _), siteWeight]
      by_cases hx : e ∈ excited o x
      · have h4 := h.sum_gap_le_energy x
        have h5 : 0 < ∑ e' ∈ excited o x, g e' :=
          (h.gap_pos.trans_le (h.le_gap e)).trans_le
            (Finset.single_le_sum (fun e _ ↦ h.gap_nonneg e) hx)
        rw [ite_eq_left hx, Real.norm_of_nonneg (h5.le.trans h4)]
        simp only [hw, ite_eq_left hx, one_mul]
        rw [mul_div_left_comm]
        exact mul_le_of_le_one_right (norm_nonneg _) ((div_le_one (h5.trans_le h4)).2 h4)
      · rw [ite_eq_right hx, zero_mul]
        exact mul_nonneg (hw0 _) (norm_nonneg _)
    exact h2.trans (blockNorm_sum_le p o _ _)
  -- one term
  have h2 (i : ι) : blockNorm p o (weigh o w (F i)) ≤
      η * Real.exp 1 * (3 / 2 * Δ) * (if e ∈ S i then 1 else 0) +
        (η * Real.exp 1 * (3 * Δ) * blockNorm p o (weigh o w (near o (S i) T)) +
          η * Real.exp 1 * blockNorm p o (weigh o w (weigh o (locGap g (S i)) T))) := by
    set B := conjExp (creation σ T) (ofMatrix (reduced o S A g Δ i)) with hB
    set V := (locEnergy o g Δ (S i) + creation σ (weigh o (locGap g (S i)) T)) (ket o) with hV
    have hFi : F i = WithLp.ofLp (B V) := by
      simp only [hF]
      rw [h.conjExp_term hTc i, mul_apply_eq_comp]
    have hVn : blockNorm p o (WithLp.ofLp V) ≤ 3 / 2 * Δ := h.second_vacuum_le hT i
    have hBn : blockOpNorm p o B ≤ η * Real.exp 1 := h.blockOpNorm_conj_le hTc hT i
    have hn1 := blockNorm_nonneg p o (weigh o w (near o (S i) T))
    have hn2 := blockNorm_nonneg p o (weigh o w (weigh o (locGap g (S i)) T))
    by_cases he : e ∈ S i
    · rw [ite_eq_left he, mul_one]
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [hFi]
      calc _ ≤ blockNorm p o (WithLp.ofLp (B V)) := excNorm_weigh_le _ o hw0 hw1 _
        _ ≤ blockOpNorm p o B * blockNorm p o (WithLp.ofLp V) := blockNorm_apply_le p o B V
        _ ≤ _ := mul_le_mul hBn hVn (blockNorm_nonneg p o _) (by positivity)
    · rw [ite_eq_right he, mul_zero, zero_add]
      set V₁ : L1 (Config X) := WithLp.toLp 1 (weigh o w (WithLp.ofLp V)) with hV₁
      set V₂ : L1 (Config X) := WithLp.toLp 1 fun x ↦ if x e ≠ o e then 0 else V x with hV₂
      have hV12 : V = V₁ + V₂ := by
        ext x
        rw [PiLp.add_apply]
        change V x = (w (excited o x) : ℂ) * V x + if x e ≠ o e then 0 else V x
        simp only [hw, mem_excited]
        split_ifs <;> simp
      have hV1n : blockNorm p o (WithLp.ofLp V₁) ≤
          blockNorm p o (weigh o w (weigh o (locGap g (S i)) T)) := by
        refine blockNorm_mono p o fun x ↦ ?_
        change ‖(w (excited o x) : ℂ) * V x‖ ≤ ‖(w (excited o x) : ℂ) * _‖
        by_cases hx : e ∈ excited o x
        · refine le_of_eq (congrArg (fun c : ℂ ↦ ‖(w (excited o x) : ℂ) * c‖) ?_)
          rw [hV, add_apply, PiLp.add_apply, locEnergy, diag_ket, creation_vacuum_apply,
            PiLp.smul_apply, ket_apply, ite_eq_right, smul_zero, zero_add]
          exact fun h0 ↦ (mem_excited o).1 hx (congrFun h0 e)
        · simp [hw, hx]
      have hV2n : blockNorm p o (WithLp.ofLp V₂) ≤ 3 / 2 * Δ := by
        refine (blockNorm_mono p o fun x ↦ ?_).trans hVn
        change ‖if x e ≠ o e then 0 else V x‖ ≤ _
        split_ifs
        · rw [norm_zero]; exact norm_nonneg _
        · exact le_rfl
      have h3 : blockNorm p o (weigh o w (WithLp.ofLp (B V₂))) ≤
          2 * η * Real.exp 1 * blockNorm p o (weigh o w (near o (S i) T)) *
            blockNorm p o (WithLp.ofLp V₂) :=
        (isExcitationNorm_lpSeminorm p σ).excNorm_conjExp_creation_apply_le (h.isLocal_reduced i)
          hη (fun f ↦ (blockNorm_apply_le p o _ f).trans (mul_le_mul_of_nonneg_right
            (h.blockOpNorm_reduced_le i) (blockNorm_nonneg p o _))) hTc (h.near_le_half hT i) he
          fun x hx ↦ ite_eq_left hx
      have h4 : blockNorm p o (weigh o w (WithLp.ofLp (B V₁))) ≤
          η * Real.exp 1 * blockNorm p o (weigh o w (weigh o (locGap g (S i)) T)) := by
        calc _ ≤ blockNorm p o (WithLp.ofLp (B V₁)) := excNorm_weigh_le _ o hw0 hw1 _
          _ ≤ blockOpNorm p o B * blockNorm p o (WithLp.ofLp V₁) := blockNorm_apply_le p o B V₁
          _ ≤ _ := mul_le_mul hBn hV1n (blockNorm_nonneg p o _) (by positivity)
      have h5 : weigh o w (F i) = weigh o w (WithLp.ofLp (B V₂)) +
          weigh o w (WithLp.ofLp (B V₁)) := by
        rw [hFi, hV12, map_add, WithLp.ofLp_add, weigh_add, add_comm]
      rw [h5]
      refine (blockNorm_add_le p o _ _).trans (add_le_add (h3.trans ?_) h4)
      calc _ ≤ 2 * η * Real.exp 1 * blockNorm p o (weigh o w (near o (S i) T)) * (3 / 2 * Δ) := by
            gcongr
        _ = _ := by ring
  -- the sum
  have hcomm (i : ι) : weigh o w (near o (S i) T) = near o (S i) (weigh o w T) := by
    simp only [near, weigh_weigh, mul_comm]
  have hcomm' (i : ι) : weigh o w (weigh o (locGap g (S i)) T) =
      weigh o (locGap g (S i)) (weigh o w T) := by
    simp only [weigh_weigh, mul_comm]
  have hwT : blockNorm p o (weigh o (fun I ↦ ∑ e ∈ I, g e) (weigh o w T)) ≤ Δ / (2 * k) := by
    refine le_of_eq_of_le ?_ (hT e)
    rw [weigh_weigh]
    congr 2
    funext I
    simp only [hw, siteWeight]
    split_ifs <;> simp
  have h6 := h.sum_near_le (weigh o w T)
  have h7 := h.sum_locGap_le (weigh o w T)
  calc _ ≤ ∑ i, (η * Real.exp 1 * (3 / 2 * Δ) * (if e ∈ S i then 1 else 0) +
        (η * Real.exp 1 * (3 * Δ) * blockNorm p o (weigh o w (near o (S i) T)) +
          η * Real.exp 1 * blockNorm p o (weigh o w (weigh o (locGap g (S i)) T)))) :=
        h1.trans (Finset.sum_le_sum fun i _ ↦ h2 i)
    _ = η * Real.exp 1 * (3 / 2 * Δ) * ((Finset.univ.filter fun i ↦ e ∈ S i).card) +
        (η * Real.exp 1 * 3 * (Δ * ∑ i, blockNorm p o (near o (S i) (weigh o w T))) +
          η * Real.exp 1 * ∑ i, blockNorm p o (weigh o (locGap g (S i)) (weigh o w T))) := by
        simp only [hcomm, hcomm']
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum, Finset.sum_boole]
        ring
    _ ≤ η * Real.exp 1 * (3 / 2 * Δ) * d + (η * Real.exp 1 * 3 * (d * (Δ / (2 * k))) +
          η * Real.exp 1 * (d * (Δ / (2 * k)))) := by
        refine add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast h.card_terms_le e)
          (by positivity)) (add_le_add (mul_le_mul_of_nonneg_left (h6.trans ?_) (by positivity))
            (mul_le_mul_of_nonneg_left (h7.trans ?_) (by positivity)))
        · exact mul_le_mul_of_nonneg_left hwT (Nat.cast_nonneg d)
        · exact mul_le_mul_of_nonneg_left hwT (Nat.cast_nonneg d)
    _ = Real.exp 1 * η * d * (3 * k + 4) * (Δ / (2 * k)) := by field_simp; ring
    _ ≤ 1 * (Δ / (2 * k)) := by gcongr; exact h.weak
    _ = _ := one_mul _

/-- **The conjugated Hamiltonian is nearly diagonal**, relative to the energy. -/
private theorem conjExp_sub_le (hTc : σ.IsCentralFun T)
    (hT : ∀ e, blockNorm p o (weigh o (siteWeight g e) T) ≤ Δ / (2 * k))
    (heq : ∀ x ≠ o, (energy ε x : ℂ) * T x =
      -(conjExp (creation σ T) (ofMatrix (∑ i, A i)) (ket o) x)) (f : Config X → ℂ) :
    blockNorm p o (WithLp.ofLp (conjExp (creation σ T)
        (diag (fun y ↦ (energy ε y : ℂ)) + ofMatrix (∑ i, A i)) (WithLp.toLp 1 f)) -
        fun x ↦ (conjExp (creation σ T) (ofMatrix (∑ i, A i)) (ket o) o + energy ε x) * f x) ≤
      blockNorm p o (weigh o (fun I ↦ 4 * Real.exp 1 * η * d * ∑ e ∈ I, g e) f) := by
  have hη := h.nonneg
  have hΔ := h.gap_pos
  have he1 := Real.exp_pos 1
  rw [h.isWeakCoupling.conjExp_sub_eq_sum_commutator hTc heq f]
  set F : ι → L1 (Config X) →L[ℂ] L1 (Config X) := fun i ↦
    conjExp (creation σ T) (ofMatrix (A i)) with hF
  have hterm (i : ι) : blockNorm p o
      (WithLp.ofLp ((F i * creation σ f - creation σ f * F i) (ket o))) ≤
      η * Real.exp 1 * (3 * Δ) * blockNorm p o (near o (S i) f) +
        η * Real.exp 1 * blockNorm p o (weigh o (locGap g (S i)) f) := by
    set f' := near o (S i) f with hf'
    have hf : f = f' + fun x ↦ if ∃ e ∈ S i, x e ≠ o e then 0 else f x := by
      funext x
      simp only [hf', near_apply, Pi.add_apply]
      split_ifs <;> simp
    have h3 : Commute (F i) (creation σ fun x ↦ if ∃ e ∈ S i, x e ≠ o e then 0 else f x) := by
      refine commute_conjExp (commute_creation hTc _)
        ((h.isLocal i).commute_creation fun x hx e he ↦ ?_).symm
      by_contra h
      exact hx (ite_eq_left ⟨e, he, h⟩)
    have h4 : F i * creation σ f - creation σ f * F i =
        F i * creation σ f' - creation σ f' * F i := by
      conv_lhs => rw [hf, creation_add, mul_add, add_mul, h3.eq]
      abel
    have hloc : weigh o (locGap g (S i)) f' = weigh o (locGap g (S i)) f := by
      funext x
      rw [weigh, weigh, hf', near_apply]
      split_ifs with hx
      · rfl
      · have h5 : locGap g (S i) (excited o x) = 0 := by
          refine Finset.sum_eq_zero fun e he ↦ ?_
          rw [Finset.mem_inter, mem_excited] at he
          exact (hx ⟨e, he.1, he.2⟩).elim
        rw [h5, Complex.ofReal_zero, zero_mul, zero_mul]
    set B := conjExp (creation σ T) (ofMatrix (reduced o S A g Δ i)) with hB
    set D := locEnergy o g Δ (S i) + creation σ (weigh o (locGap g (S i)) T) with hD
    have hFi : F i = B * D := h.conjExp_term hTc i
    have hDc : D * creation σ f' = creation σ f' * D +
        creation σ (weigh o (locGap g (S i)) f) := by
      rw [hD, add_mul, mul_add, locEnergy_mul_creation, hloc,
        (commute_creation (hTc.weigh _) f').eq]
      abel
    have hBn : blockOpNorm p o B ≤ η * Real.exp 1 := h.blockOpNorm_conj_le hTc hT i
    have hVn : blockNorm p o (WithLp.ofLp (D (ket o))) ≤ 3 / 2 * Δ := h.second_vacuum_le hT i
    have hcf (u : L1 (Config X)) := blockNorm_creation_le p σ f' u
    have hvac : WithLp.ofLp (creation σ (weigh o (locGap g (S i)) f) (ket o)) =
        weigh o (locGap g (S i)) f := funext fun x ↦ creation_vacuum_apply σ _ x
    have h6 : (F i * creation σ f' - creation σ f' * F i) (ket o) =
        B (creation σ f' (D (ket o))) + B (creation σ (weigh o (locGap g (S i)) f) (ket o)) -
          creation σ f' (B (D (ket o))) := by
      rw [hFi, mul_assoc, hDc, mul_add, ← mul_assoc]
      simp only [sub_apply, add_apply, mul_apply_eq_comp]
    have hn := blockNorm_nonneg p o f'
    have hB' (u : L1 (Config X)) : blockNorm p o (WithLp.ofLp (B u)) ≤
        η * Real.exp 1 * blockNorm p o (WithLp.ofLp u) :=
      (blockNorm_apply_le p o B u).trans
        (mul_le_mul_of_nonneg_right hBn (blockNorm_nonneg p o _))
    rw [h4, h6]
    have h7 (a b c : Config X → ℂ) : blockNorm p o (a + b - c) ≤
        blockNorm p o a + blockNorm p o b + blockNorm p o c := by
      have h8 : a + b - c = a + b + (-1 : ℂ) • c := by rw [neg_one_smul, sub_eq_add_neg]
      rw [h8]
      refine (blockNorm_add_le p o _ _).trans (add_le_add (blockNorm_add_le p o _ _) ?_)
      rw [blockNorm_smul, norm_neg, norm_one, one_mul]
    refine (h7 _ _ _).trans ?_
    have e1 : blockNorm p o (WithLp.ofLp (B (creation σ f' (D (ket o))))) ≤
        η * Real.exp 1 * (blockNorm p o f' * (3 / 2 * Δ)) :=
      (hB' _).trans (by gcongr; exact (hcf _).trans (by gcongr))
    have e2 : blockNorm p o (WithLp.ofLp (B (creation σ (weigh o (locGap g (S i)) f) (ket o)))) ≤
        η * Real.exp 1 * blockNorm p o (weigh o (locGap g (S i)) f) := by
      refine (hB' _).trans (le_of_eq ?_)
      rw [hvac]
    have e3 : blockNorm p o (WithLp.ofLp (creation σ f' (B (D (ket o))))) ≤
        blockNorm p o f' * (η * Real.exp 1 * (3 / 2 * Δ)) :=
      (hcf _).trans (by gcongr; exact (hB' _).trans (by gcongr))
    refine (add_le_add (add_le_add e1 e2) e3).trans (le_of_eq ?_)
    ring
  have hG0 : ∀ I : Finset E, 0 ≤ ∑ e ∈ I, g e := h.tot_nonneg
  rw [blockNorm_weigh_mul p o (by positivity)]
  calc _ ≤ ∑ i, (η * Real.exp 1 * (3 * Δ) * blockNorm p o (near o (S i) f) +
        η * Real.exp 1 * blockNorm p o (weigh o (locGap g (S i)) f)) :=
        (blockNorm_sum_le p o _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm i)
    _ = η * Real.exp 1 * 3 * (Δ * ∑ i, blockNorm p o (near o (S i) f)) +
        η * Real.exp 1 * ∑ i, blockNorm p o (weigh o (locGap g (S i)) f) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        ring
    _ ≤ η * Real.exp 1 * 3 * (d * blockNorm p o (weigh o (fun I ↦ ∑ e ∈ I, g e) f)) +
        η * Real.exp 1 * (d * blockNorm p o (weigh o (fun I ↦ ∑ e ∈ I, g e) f)) := by
        exact add_le_add (mul_le_mul_of_nonneg_left (h.sum_near_le f) (by positivity))
          (mul_le_mul_of_nonneg_left (h.sum_locGap_le f) (by positivity))
    _ = _ := by ring

/-- The loss of the gap is less than one: `4 e η d ≤ 4/7`. -/
theorem loss_lt_one : 4 * Real.exp 1 * η * d < 1 := by
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast h.one_le
  have h2 := h.weak
  have h3 : 0 ≤ Real.exp 1 * η * d := by have := h.nonneg; positivity
  nlinarith

/-- A solution of the cluster equation in the ball is a dressing. -/
private theorem isDressingWith_of_solution (hTc : σ.IsCentralFun T) (hT0 : T o = 0)
    (hT : ∀ e, blockNorm p o (weigh o (siteWeight g e) T) ≤ Δ / (2 * k))
    (heq : ∀ x ≠ o, (energy ε x : ℂ) * T x =
      -(conjExp (creation σ T) (ofMatrix (∑ i, A i)) (ket o) x)) :
    IsDressingWith σ (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + ∑ i, A i)
      (fun I ↦ (1 - 4 * Real.exp 1 * η * d) * ∑ e ∈ I, g e) T
      (conjExp (creation σ T) (ofMatrix (∑ i, A i)) (ket o) o) := by
  have hΔ := h.gap_pos
  have hη := h.nonneg
  have hloss := sub_pos.2 h.loss_lt_one
  refine isDressingWith_of_sub_le (p := p) h.isWeakCoupling.energy_eq_zero hT0
    (ℓ := fun I ↦ 4 * Real.exp 1 * η * d * ∑ e ∈ I, g e)
    (fun I ↦ mul_nonneg (by positivity) (h.tot_nonneg I)) (by simp) (mul_pos hloss hΔ)
    (fun I hI ↦ ?_) (fun x _ ↦ ?_) (h.conjExp_sub_le hTc hT heq)
  · obtain ⟨e, he⟩ := hI
    exact mul_le_mul_of_nonneg_left ((h.le_gap e).trans
      (Finset.single_le_sum (fun e _ ↦ h.gap_nonneg e) he)) hloss.le
  · rw [← add_mul, add_sub_cancel, one_mul]
    exact h.sum_gap_le_energy x

/-- **The dressing of a product vacuum by terms that are small compared with the energy on their
support.** Let `L` be a subspace of central functions that the cluster equation preserves. There is
`T` in `L` such that `e^T` dresses the vacuum, and the other eigenvalues are at least
`(1 - 4 e η d) Σ_{e ∈ I} g_e` above that of the dressed vacuum, `I` the excited sites. -/
theorem exists_isDressingWith (L : Submodule ℂ (Config X → ℂ))
    (hLc : ∀ T ∈ L, σ.IsCentralFun T) (hL : ∀ T ∈ L, clusterStep ε σ A T ∈ L) :
    ∃ T ∈ L, ∃ E₀, IsDressingWith σ (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + ∑ i, A i)
      (fun I ↦ (1 - 4 * Real.exp 1 * η * d) * ∑ e ∈ I, g e) T E₀ := by
  have hk : (0 : ℝ) < k := by exact_mod_cast h.one_le
  have hΔ := h.gap_pos
  obtain ⟨T, hTL, hT0, hT, heq⟩ := h.isWeakCoupling.exists_cluster_solution_of_weight (p := p)
    L hL (w := siteWeight g) hΔ h.siteWeight_nonneg
    (fun e I he ↦ (h.le_gap e).trans (h.le_siteWeight he)) (r := Δ / (2 * k)) (by positivity)
    fun T hT h1 e ↦ h.clusterStep_le (hLc T hT) h1 e
  exact ⟨T, hTL, _, h.isDressingWith_of_solution (hLc T hTL) hT0 hT heq⟩

/-- The dressed vacuum of a neutral dressing. -/
private theorem isScaledVacuum_of_dressing {Q : Type*} [AddCommGroup Q] {q : Config X → Q}
    (hq : ∀ x y, Apart o x y → q (join o x y) = q x + q y) (hTq : ∀ x, q x ≠ 0 → T x = 0)
    {E₀ : ℂ} (hT : IsDressingWith σ (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + ∑ i, A i)
      (fun I ↦ (1 - 4 * Real.exp 1 * η * d) * ∑ e ∈ I, g e) T E₀) :
    IsScaledVacuum o (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + ∑ i, A i) g
      (1 - 4 * Real.exp 1 * η * d) ((1 - 4 * Real.exp 1 * η * d) * Δ) q E₀
      (WithLp.ofLp (NormedSpace.exp (creation σ T) (ket o))) := by
  classical
  have hloss := sub_pos.2 h.loss_lt_one
  have hD : IsDressing σ (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + ∑ i, A i)
      ((1 - 4 * Real.exp 1 * η * d) * Δ) T E₀ :=
    ⟨hT.apply_vacuum, hT.mulVec_eq, hT.eq_smul, fun n lam φ hφ hHφ hne hn ↦
      hT.gap _ lam φ hφ hHφ hne fun x hx hxo ↦ by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (h.mul_card_le_tot _)) hloss.le
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn x hx hxo) h.gap_pos.le⟩
  refine ⟨hD.isDressedVacuum_of_charge hq hTq, fun c M hM lam φ hφ hHφ hc hne ↦
    hT.gap _ lam φ hφ hHφ hne fun x hx hxo ↦ mul_le_mul_of_nonneg_left (hM x ?_ hxo) hloss.le⟩
  by_contra hqx
  refine hx ?_
  have h1 := (commute_creation_charge σ hq hTq
    fun c' ↦ if c' = c then 1 else 0).neg_left.exp_left
  have h2 := congrArg
    (fun B : L1 (Config X) →L[ℂ] L1 (Config X) ↦ B (WithLp.toLp 1 φ) x) h1.eq
  have h3 : diag (fun y ↦ if q y = c then 1 else 0) (WithLp.toLp 1 φ) = WithLp.toLp 1 φ := by
    ext y
    by_cases hy : q y = c
    · simp [hy]
    · simp [hy, hc y hy]
  simpa [mul_apply_eq_comp, h3, hqx] using h2

/-- **The dressed vacuum of a product vacuum with excitations on several scales.** Let
`H = Σ_e ε_e + Σ_i A_i` with terms that are small compared with the energy on their support
(`LGT.ProductVacuum.IsRelativelyWeak`), and let `q` be a charge that is additive over disjoint
excitations and preserved by the terms, such that the neutral configurations are central. Then `H`
has a simple eigenvalue `E₀` with a neutral eigenvector `ψ` of component one on the vacuum. Every
other eigenvalue `λ` with an eigenvector of the charge `c` satisfies
`Re λ ≥ Re E₀ + (1 - 4 e η d) M`, if the configurations of the charge `c` other than the vacuum have
the energy `Σ_{x_e ≠ o_e} g_e ≥ M`; every other eigenvalue has this property with `M = Δ`. -/
theorem exists_isDressedVacuum {Q : Type*} [AddCommGroup Q] {q : Config X → Q}
    (hq : IsCentralCharge σ A q) :
    ∃ E₀ ψ, IsScaledVacuum o (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + ∑ i, A i) g
      (1 - 4 * Real.exp 1 * η * d) ((1 - 4 * Real.exp 1 * η * d) * Δ) q E₀ ψ := by
  obtain ⟨T, hTq, E₀, hT⟩ := h.exists_isDressingWith
    { carrier := {T | ∀ x, q x ≠ 0 → T x = 0}
      add_mem' := fun h1 h2 x hx ↦ by simp [h1 x hx, h2 x hx]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun c T h1 x hx ↦ by simp [h1 x hx] }
    (fun T hT ↦ hq.isCentralFun hT)
    fun T hT ↦ clusterStep_eq_zero_of_charge hq.join_eq hq.eq_of_ne_zero hT
  exact ⟨E₀, _, h.isScaledVacuum_of_dressing hq.join_eq hTq hT⟩

/-! ### The vacuum energy as a function of the couplings -/

/-- Couplings of absolute value at most one keep the terms relatively weak. -/
theorem smul {c : ι → ℂ} (hc : ‖c‖ ≤ 1) :
    IsRelativelyWeak σ p ε S (fun i ↦ c i • A i) g Δ η k d :=
  { h with
    isLocal := fun i ↦ (h.isLocal i).smul (c i)
    term_le := fun i f ↦ by
      rw [Matrix.smul_mulVec, blockNorm_smul]
      exact (mul_le_of_le_one_left (blockNorm_nonneg p o _) ((norm_le_pi_norm c i).trans hc)).trans
        (h.term_le i f) }

private theorem clusterIterateWith_mem {Q : Type*} [AddCommGroup Q] {q : Config X → Q}
    (hq : IsCentralCharge σ A q) {c : ι → ℂ} (hc : ‖c‖ ≤ 1) (n : ℕ) :
    clusterIterateWith σ ε A n c o = 0 ∧
      ∀ e, blockNorm p o (weigh o (siteWeight g e) (clusterIterateWith σ ε A n c)) ≤
        Δ / (2 * k) := by
  induction n with
  | zero =>
    refine ⟨rfl, fun e ↦ ?_⟩
    have h1 : weigh o (siteWeight g e) (0 : Config X → ℂ) = 0 := funext fun x ↦ mul_zero _
    rw [clusterIterateWith_zero, h1, blockNorm_zero]
    have := h.gap_pos
    positivity
  | succ n ih =>
    rw [clusterIterateWith_succ]
    exact ⟨by simp [clusterStep, h.isWeakCoupling.energy_eq_zero],
      (h.smul hc).clusterStep_le (hq.isCentralFun (hq.clusterIterateWith_eq_zero c n)) ih.2⟩

private theorem hasBoundedIterates {Q : Type*} [AddCommGroup Q] {q : Config X → Q}
    (hq : IsCentralCharge σ A q) : HasBoundedIterates σ ε A (1 / (2 * k)) := fun m c hc ↦ by
  obtain ⟨h0, h1⟩ := h.clusterIterateWith_mem hq hc m
  have hΔ := h.gap_pos
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro x
  by_cases hx : x = o
  · rw [hx, h0, norm_zero]
    positivity
  · obtain ⟨e, he⟩ := Function.ne_iff.mp hx
    have h2 : Δ * ‖clusterIterateWith σ ε A m c x‖ ≤ Δ / (2 * k) := by
      refine le_trans ?_ ((norm_apply_le_blockNorm p o _ x).trans (h1 e))
      rw [weigh, norm_mul, Complex.norm_real, Real.norm_of_nonneg (h.siteWeight_nonneg e _)]
      exact mul_le_mul_of_nonneg_right
        ((h.le_gap e).trans (h.le_siteWeight ((mem_excited o).2 he))) (norm_nonneg _)
    refine le_of_mul_le_mul_left (h2.trans (le_of_eq ?_)) hΔ
    rw [mul_one_div]

/-- **The vacuum energy is analytic in the couplings.** Let the terms `A_i` be small compared with
the energy on their support. For complex couplings `c` with `|c_i| < 1` the matrix
`Σ_e ε_e + Σ_i c_i A_i` has a dressed vacuum of an energy `𝓔(c)` that is analytic along every
analytic family of couplings, with `|𝓔(c)| ≤ (3/2) e η Δ n`, `n` the number of terms. -/
theorem exists_analytic_energy {Q : Type*} [AddCommGroup Q] {q : Config X → Q}
    (hq : IsCentralCharge σ A q) : ∃ 𝓔 : (ι → ℂ) → ℂ,
      (∀ c, ‖c‖ < 1 → ∃ ψ, IsScaledVacuum o
        (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + ∑ i, c i • A i) g
        (1 - 4 * Real.exp 1 * η * d) ((1 - 4 * Real.exp 1 * η * d) * Δ) q (𝓔 c) ψ) ∧
      (∀ c, ‖c‖ < 1 → ‖𝓔 c‖ ≤ 3 / 2 * Real.exp 1 * η * Δ * Fintype.card ι) ∧
      ∀ (U : Set ℂ) (γ : ℂ → ι → ℂ), IsOpen U → DifferentiableOn ℂ γ U → (∀ z ∈ U, ‖γ z‖ < 1) →
        DifferentiableOn ℂ (fun z ↦ 𝓔 (γ z)) U := by
  have hB := h.hasBoundedIterates hq
  have hk : (0 : ℝ) < k := by exact_mod_cast h.one_le
  have hη := h.nonneg
  have hΔ := h.gap_pos
  have hmem {c : ι → ℂ} (hc : ‖c‖ < 1) : (∀ x, q x ≠ 0 → dressingWith σ ε A c x = 0) ∧
      dressingWith σ ε A c o = 0 ∧
      ∀ e, blockNorm p o (weigh o (siteWeight g e) (dressingWith σ ε A c)) ≤ Δ / (2 * k) := by
    have ht := hB.tendsto hc
    refine ⟨fun x hx ↦ ?_, ?_, fun e ↦ ?_⟩
    · refine tendsto_nhds_unique ((tendsto_pi_nhds.1 ht) x) ?_
      simp only [fun n ↦ hq.clusterIterateWith_eq_zero (ε := ε) c n x hx]
      exact tendsto_const_nhds
    · refine tendsto_nhds_unique ((tendsto_pi_nhds.1 ht) o) ?_
      simp only [(h.clusterIterateWith_mem hq hc.le _).1]
      exact tendsto_const_nhds
    · have hcont : Continuous fun T ↦ blockNorm p o (weigh o (siteWeight g e) T) :=
        (continuous_blockNorm p o).comp
          (continuous_pi fun x ↦ continuous_const.mul (continuous_apply x))
      exact le_of_tendsto ((hcont.tendsto _).comp ht)
        (.of_forall fun n ↦ (h.clusterIterateWith_mem hq hc.le n).2 e)
  refine ⟨fun c ↦ conjExp (creation σ (dressingWith σ ε A c)) (ofMatrix (∑ i, c i • A i))
    (ket o) o, fun c hc ↦ ⟨_, (h.smul hc.le).isScaledVacuum_of_dressing hq.join_eq (hmem hc).1
      ((h.smul hc.le).isDressingWith_of_solution (hq.isCentralFun (hmem hc).1) (hmem hc).2.1
        (hmem hc).2.2 fun x hx ↦ ?_)⟩, fun c hc ↦ ?_, fun U γ hU hγ hγ1 ↦ ?_⟩
  · have h5 : (energy ε x : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (h.isWeakCoupling.energy_pos hx).ne'
    conv_lhs => rw [← hB.dressingWith_eq hc, clusterStep]
    field_simp
  · obtain ⟨h1, -, h2⟩ := hmem hc
    have h3 (i : ι) : ‖conjExp (creation σ (dressingWith σ ε A c)) (ofMatrix (c i • A i))
        (ket o) o‖ ≤ 3 / 2 * Real.exp 1 * η * Δ := by
      refine (norm_apply_le_blockNorm p o _ o).trans ?_
      rw [(h.smul hc.le).conjExp_term (hq.isCentralFun h1) i, mul_apply_eq_comp]
      refine (blockNorm_apply_le p o _ _).trans ((mul_le_mul
        ((h.smul hc.le).blockOpNorm_conj_le (hq.isCentralFun h1) h2 i)
        ((h.smul hc.le).second_vacuum_le h2 i) (blockNorm_nonneg p o _)
        (by positivity)).trans (le_of_eq (by ring)))
    beta_reduce
    rw [ofMatrix_sum, conjExp_sum]
    simp only [sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ h3 i).trans (le_of_eq ?_))
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_comm]
  · have h1 := (differentiable_creationWith σ).comp_differentiableOn
      (hB.differentiableOn_dressingWith hU hγ hγ1)
    have hexp : ∀ {B : ℂ → L1 (Config X) →L[ℂ] L1 (Config X)}, DifferentiableOn ℂ B U →
        DifferentiableOn ℂ (fun z ↦ NormedSpace.exp (B z)) U := fun {B} hB z hz ↦
      DifferentiableAt.comp_differentiableWithinAt (g := NormedSpace.exp) (f := B) z
        (NormedSpace.exp_analytic (𝕂 := ℂ) (B z)).differentiableAt (hB z hz)
    have h2 : DifferentiableOn ℂ (fun z ↦ ofMatrix (∑ i, γ z i • A i)) U := by
      simp only [ofMatrix_sum, ofMatrix_smul]
      refine DifferentiableOn.fun_sum fun i _ ↦ ?_
      exact (differentiableOn_pi.1 hγ i).smul_const _
    exact (differentiable_apply_apply (ket o) o).comp_differentiableOn
      (((hexp h1.fun_neg).mul h2).mul (hexp h1))

end IsRelativelyWeak

/-! ### Conjugation by a diagonal matrix -/

/-- **A dressed vacuum of a conjugated matrix.** Let `w` be a function of the configuration without
zeros and with `w(o) = 1`, and let `H' = w H w⁻¹`. If `ψ` is a dressed vacuum of `H'`, then `w⁻¹ ψ`
is one of `H`, with the same energies. -/
theorem IsDressedVacuum.of_conj {Q : Type*} [AddCommGroup Q] {q : Config X → Q}
    {H H' : Matrix (Config X) (Config X) ℂ} {w : Config X → ℂ} (hw : ∀ x, w x ≠ 0) (hwo : w o = 1)
    (hH : ∀ x y, H' x y = w x * H x y * (w y)⁻¹) {δ : ℝ} {E₀ : ℂ} {ψ : Config X → ℂ}
    (h : IsDressedVacuum o H' δ q E₀ ψ) :
    IsDressedVacuum o H δ q E₀ fun x ↦ (w x)⁻¹ * ψ x := by
  have hmul (φ : Config X → ℂ) (x : Config X) :
      (H' *ᵥ fun y ↦ w y * φ y) x = w x * (H *ᵥ φ) x := by
    simp only [Matrix.mulVec, dotProduct, hH, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have := hw y
    field_simp
  have heig {lam : ℂ} {φ : Config X → ℂ} (hφ : H *ᵥ φ = lam • φ) :
      H' *ᵥ (fun y ↦ w y * φ y) = lam • fun y ↦ w y * φ y := by
    funext x
    rw [hmul, hφ, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
  have hne {φ : Config X → ℂ} (hφ : φ ≠ 0) : (fun y ↦ w y * φ y) ≠ 0 := fun h0 ↦
    hφ (funext fun x ↦ (mul_eq_zero.1 (congrFun h0 x)).resolve_left (hw x))
  refine ⟨?_, by simp [hwo, h.apply_vacuum], fun x hx ↦ by rw [h.neutral x hx, mul_zero],
    fun φ hφ ↦ ?_, fun lam φ hφ0 hφ ↦ h.gap lam _ (hne hφ0) (heig hφ),
    fun c n hn lam φ hφ0 hφ hc ↦ h.charge_gap c n hn lam _ (hne hφ0) (heig hφ)
      fun x hx ↦ by rw [hc x hx, mul_zero]⟩
  · funext x
    have h1 := hmul (fun y ↦ (w y)⁻¹ * ψ y) x
    have h2 : (fun y ↦ w y * ((w y)⁻¹ * ψ y)) = ψ := funext fun y ↦ mul_inv_cancel_left₀ (hw y) _
    rw [h2, h.mulVec_eq] at h1
    refine mul_left_cancel₀ (hw x) (h1.symm.trans ?_)
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm (w x),
      mul_inv_cancel_left₀ (hw x)]
  · funext x
    have h1 := congrFun (h.eq_smul _ (heig hφ)) x
    simp only [Pi.smul_apply, smul_eq_mul, hwo, one_mul] at h1 ⊢
    rw [mul_left_comm, ← h1, inv_mul_cancel_left₀ (hw x)]

/-- The energies of the charges are the same for a conjugated matrix. -/
theorem IsScaledVacuum.of_conj {Q : Type*} [AddCommGroup Q] {q : Config X → Q}
    {H H' : Matrix (Config X) (Config X) ℂ} {w : Config X → ℂ} (hw : ∀ x, w x ≠ 0) (hwo : w o = 1)
    (hH : ∀ x y, H' x y = w x * H x y * (w y)⁻¹) {g : E → ℝ} {s δ : ℝ} {E₀ : ℂ}
    {ψ : Config X → ℂ} (h : IsScaledVacuum o H' g s δ q E₀ ψ) :
    IsScaledVacuum o H g s δ q E₀ fun x ↦ (w x)⁻¹ * ψ x where
  toIsDressedVacuum := h.toIsDressedVacuum.of_conj hw hwo hH
  energy_gap c M hM lam φ hφ0 hφ hc hne := by
    refine h.energy_gap c M hM lam (fun x ↦ w x * φ x) ?_ ?_
      (fun x hx ↦ by rw [hc x hx, mul_zero]) hne
    · exact fun h0 ↦ hφ0 (funext fun x ↦ (mul_eq_zero.1 (congrFun h0 x)).resolve_left (hw x))
    · funext x
      have h3 := congrFun hφ x
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hH] at h3 ⊢
      rw [mul_left_comm, ← h3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have := hw y
      field_simp

/-! ### Two scales -/

section TwoScale

open scoped Matrix.Norms.L2Operator

/-- The projection onto the configurations without an excited heavy site in `s`. -/
def lowProj (o : Config X) (heavy s : Finset E) : Matrix (Config X) (Config X) ℂ :=
  Matrix.diagonal fun x ↦ if ∃ e ∈ s, e ∈ heavy ∧ x e ≠ o e then 0 else 1

/-- A projection has norm at most one. -/
theorem norm_lowProj_le {heavy : Finset E} (s : Finset E) : ‖lowProj o heavy s‖ ≤ 1 := by
  rw [lowProj, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun x ↦ ?_
  split_ifs <;> simp

/-- The complementary projection has norm at most one. -/
theorem norm_one_sub_lowProj_le {heavy : Finset E} (s : Finset E) :
    ‖1 - lowProj o heavy s‖ ≤ 1 := by
  rw [lowProj, ← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun x ↦ ?_
  split_ifs <;> simp

/-- **Light and heavy excitations.** The sites in `heavy` have the gap `Δ'`, the others the gap
`Δ ≤ Δ'`. For a term on `S_i` let `P_i` be the projection onto the configurations without an excited
heavy site in `S_i`. In operator norm the term has the size `α_i` from low to low, `β_i` from low to
high, and `γ_i` on the configurations with an excited heavy site. For some `ω ∈ (0, 1]`,
`2^{k/2} ((α_i + ω β_i) / Δ + ω^{-h_i} γ_i / Δ') ≤ η`, `h_i` the number of the heavy sites in `S_i`,
and `e η d (3 k + 4) ≤ 1`. -/
structure IsTwoScale (σ : ExchangeFactor o) (ε : ∀ e, X e → ℝ) (S : ι → Finset E)
    (A : ι → Matrix (Config X) (Config X) ℂ) (heavy : Finset E) (Δ Δ' : ℝ) (α β γ : ι → ℝ)
    (ω η : ℝ) (k d : ℕ) : Prop where
  /-- The vacuum state of a site has energy zero. -/
  energy_vacuum : ∀ e, ε e (o e) = 0
  /-- The energy of an excitation. -/
  le_energy : ∀ e a, a ≠ o e → (if e ∈ heavy then Δ' else Δ) ≤ ε e a
  /-- The light gap is positive. -/
  gap_pos : 0 < Δ
  /-- The heavy gap is not less than the light one. -/
  gap_le : Δ ≤ Δ'
  /-- A term is supported on at most `k` sites. -/
  card_support_le : ∀ i, (S i).card ≤ k
  /-- The bound on the number of sites of a term is not zero. -/
  one_le : 1 ≤ k
  /-- At most `d` terms act at a site. -/
  card_terms_le : ∀ e, (Finset.univ.filter fun i ↦ e ∈ S i).card ≤ d
  /-- The terms are local. -/
  isLocal : ∀ i, IsLocal σ (S i) (A i)
  /-- The weight of a heavy excitation. -/
  weight_pos : 0 < ω
  /-- The weight of a heavy excitation. -/
  weight_le : ω ≤ 1
  /-- From low to low. -/
  low_low : ∀ i, ‖lowProj o heavy (S i) * A i * lowProj o heavy (S i)‖ ≤ α i
  /-- From low to high. -/
  low_high : ∀ i, ‖(1 - lowProj o heavy (S i)) * A i * lowProj o heavy (S i)‖ ≤ β i
  /-- From high to low and to high. -/
  high : ∀ i, ‖A i * (1 - lowProj o heavy (S i))‖ ≤ γ i
  /-- The relative size. -/
  size_le : ∀ i, √2 ^ k *
    ((α i + ω * β i) / Δ + (ω ^ (S i ∩ heavy).card)⁻¹ * γ i / Δ') ≤ η
  /-- The terms are weak. -/
  weak : Real.exp 1 * η * d * (3 * k + 4) ≤ 1

/-- The weight `ω` for every excited heavy site in `s`. -/
private def heavyWeight (o : Config X) (heavy : Finset E) (ω : ℝ) (s : Finset E)
    (x : Config X) : ℝ :=
  ω ^ ((s ∩ heavy) ∩ excited o x).card

namespace IsTwoScale

variable {heavy : Finset E} {Δ' ω : ℝ} {α β γ : ι → ℝ}
  (h : IsTwoScale σ ε S A heavy Δ Δ' α β γ ω η k d)

include h

private theorem weight_ne (s : Finset E) (x : Config X) :
    ((heavyWeight o heavy ω s x : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (pow_pos h.weight_pos _).ne'

/-- The weights on all sites may be replaced by those on the support of the term. -/
private theorem conj_eq (i : ι) (x y : Config X) :
    (heavyWeight o heavy ω Finset.univ x : ℂ) * A i x y *
        (heavyWeight o heavy ω Finset.univ y : ℂ)⁻¹ =
      (heavyWeight o heavy ω (S i) x : ℂ) * A i x y * (heavyWeight o heavy ω (S i) y : ℂ)⁻¹ := by
  by_cases hA : A i x y = 0
  · simp [hA]
  have hsplit (z : Config X) : heavyWeight o heavy ω Finset.univ z =
      heavyWeight o heavy ω (S i) z * heavyWeight o heavy ω (S i)ᶜ z := by
    rw [heavyWeight, heavyWeight, heavyWeight, ← pow_add, ← Finset.card_union_of_disjoint]
    · congr 2
      ext e
      by_cases he : e ∈ S i <;> simp [he]
    · refine Finset.disjoint_left.2 fun e h1 h2 ↦ ?_
      simp only [Finset.mem_inter, Finset.mem_compl] at h1 h2
      exact h2.1.1 h1.1.1
  have hout : heavyWeight o heavy ω (S i)ᶜ x = heavyWeight o heavy ω (S i)ᶜ y := by
    rw [heavyWeight, heavyWeight]
    congr 2
    ext e
    simp only [Finset.mem_inter, Finset.mem_compl, mem_excited]
    refine and_congr_right fun he ↦ not_congr ?_
    exact (h.isLocal i).excited_iff x y hA e he.1
  rw [hsplit, hsplit, hout]
  have h1 := h.weight_ne (S i)ᶜ y
  have h2 := h.weight_ne (S i) y
  push_cast
  field_simp

private theorem heavy_pos : 0 < Δ' := h.gap_pos.trans_le h.gap_le

omit h in
/-- The conjugated terms. -/
private def conjTerm (o : Config X) (heavy : Finset E) (ω : ℝ)
    (A : ι → Matrix (Config X) (Config X) ℂ) (i : ι) : Matrix (Config X) (Config X) ℂ :=
  .of fun x y ↦ (heavyWeight o heavy ω Finset.univ x : ℂ) * A i x y *
    (heavyWeight o heavy ω Finset.univ y : ℂ)⁻¹

private theorem conjTerm_eq (i : ι) : conjTerm o heavy ω A i =
    Matrix.diagonal (fun x ↦ (heavyWeight o heavy ω (S i) x : ℂ)) * A i *
      Matrix.diagonal fun x ↦ (heavyWeight o heavy ω (S i) x : ℂ)⁻¹ := by
  ext x y
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  exact h.conj_eq i x y

private theorem isLocal_conjTerm (i : ι) : IsLocal σ (S i) (conjTerm o heavy ω A i) where
  commute x hx := by
    have h1 (f : ℂ → ℂ) : Commute (create σ x)
        (diag fun y ↦ f (heavyWeight o heavy ω (S i) y : ℂ)) := by
      refine ext_ket fun y ↦ ?_
      rw [mul_apply_eq_comp, mul_apply_eq_comp, diag_ket, map_smul, create_ket]
      split_ifs with hxy
      · rw [map_smul, diag_ket, smul_comm]
        congr 4
        rw [heavyWeight, heavyWeight]
        congr 2
        ext e
        simp only [Finset.mem_inter, mem_excited]
        refine and_congr_right fun he ↦ ?_
        rw [join, ite_eq_left (hx e he.1)]
      · rw [smul_zero, map_zero]
    rw [h.conjTerm_eq i, ofMatrix_mul, ofMatrix_mul, ofMatrix_diagonal, ofMatrix_diagonal]
    exact ((h1 id).mul_right ((h.isLocal i).commute x hx)).mul_right (h1 fun c ↦ c⁻¹)
  excited_iff x y hxy :=
    (h.isLocal i).excited_iff x y (right_ne_zero_of_mul (left_ne_zero_of_mul hxy))

omit [∀ e, Fintype (X e)] h in
private theorem one_sub_lowProj (s : Finset E) : 1 - lowProj o heavy s =
    Matrix.diagonal fun x ↦ if ∃ e ∈ s, e ∈ heavy ∧ x e ≠ o e then 1 else 0 := by
  rw [lowProj, ← Matrix.diagonal_one, Matrix.diagonal_sub]
  congr 1
  funext x
  split_ifs <;> simp

omit [∀ e, Fintype (X e)] h in
/-- The weight is one on the configurations without a heavy excitation. -/
private theorem heavyWeight_low {s : Finset E} {x : Config X}
    (hx : ¬∃ e ∈ s, e ∈ heavy ∧ x e ≠ o e) : heavyWeight o heavy ω s x = 1 := by
  rw [heavyWeight, Finset.card_eq_zero.2, pow_zero]
  refine Finset.eq_empty_of_forall_notMem fun e he ↦ hx ?_
  simp only [Finset.mem_inter, mem_excited] at he
  exact ⟨e, he.1.1, he.1.2, he.2⟩

set_option maxHeartbeats 450000 in
-- The two diagonal weights and the low-energy projection are expanded in the same norm estimate.
/-- From the configurations without a heavy excitation. -/
private theorem norm_conjTerm_low (i : ι) :
    ‖conjTerm o heavy ω A i * lowProj o heavy (S i)‖ ≤ α i + ω * β i := by
  set P := lowProj o heavy (S i) with hP
  set W := Matrix.diagonal fun x : Config X ↦ (heavyWeight o heavy ω (S i) x : ℂ) with hW
  have h1 : (Matrix.diagonal fun x : Config X ↦ (heavyWeight o heavy ω (S i) x : ℂ)⁻¹) * P =
      P := by
    rw [hP, lowProj, Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    split_ifs with hx
    · rw [mul_zero]
    · rw [heavyWeight_low hx, Complex.ofReal_one, inv_one, one_mul]
  have h2 : W = P + W * (1 - P) := by
    rw [hP, one_sub_lowProj, lowProj, hW, Matrix.diagonal_mul_diagonal, Matrix.diagonal_add]
    congr 1
    funext x
    split_ifs with hx
    · rw [mul_one, zero_add]
    · rw [heavyWeight_low hx, mul_zero, add_zero, Complex.ofReal_one]
  have h3 : (1 - P) * (1 - P) = 1 - P := by
    rw [hP, one_sub_lowProj, Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    split_ifs <;> simp
  have h4 : ‖W * (1 - P)‖ ≤ ω := by
    rw [hP, one_sub_lowProj, hW, Matrix.diagonal_mul_diagonal, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg h.weight_pos.le).2 fun x ↦ ?_
    split_ifs with hx
    · rw [mul_one, Complex.norm_real, heavyWeight,
        Real.norm_of_nonneg (pow_nonneg h.weight_pos.le _)]
      refine pow_le_of_le_one h.weight_pos.le h.weight_le (Finset.card_pos.2 ?_).ne'
      obtain ⟨e, he, heh, hne⟩ := hx
      exact ⟨e, by simp [he, heh, hne]⟩
    · rw [mul_zero, norm_zero]; exact h.weight_pos.le
  have h5 : conjTerm o heavy ω A i * P = P * A i * P + W * (1 - P) * ((1 - P) * A i * P) := by
    rw [h.conjTerm_eq i, Matrix.mul_assoc, h1]
    conv_lhs => rw [show (Matrix.diagonal fun x ↦ (heavyWeight o heavy ω (S i) x : ℂ)) = W from rfl,
      h2]
    rw [Matrix.add_mul, Matrix.add_mul]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (1 - P) (1 - P), h3]
  rw [h5]
  refine (norm_add_le _ _).trans (add_le_add (h.low_low i) ((Matrix.l2_opNorm_mul _ _).trans ?_))
  exact mul_le_mul h4 (h.low_high i) (norm_nonneg _) h.weight_pos.le

/-- From the configurations with a heavy excitation. -/
private theorem norm_conjTerm_high (i : ι) :
    ‖conjTerm o heavy ω A i * (1 - lowProj o heavy (S i))‖ ≤ (ω ^ (S i ∩ heavy).card)⁻¹ * γ i := by
  have hω := h.weight_pos
  set W := Matrix.diagonal fun x : Config X ↦ (heavyWeight o heavy ω (S i) x : ℂ) with hW
  set W' := Matrix.diagonal fun x : Config X ↦ (heavyWeight o heavy ω (S i) x : ℂ)⁻¹ with hW'
  have h1 : W' * (1 - lowProj o heavy (S i)) = (1 - lowProj o heavy (S i)) * W' := by
    rw [one_sub_lowProj, hW', Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    simp only [mul_comm]
  have h2 : ‖W‖ ≤ 1 := by
    rw [hW, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun x ↦ ?_
    rw [Complex.norm_real, heavyWeight, Real.norm_of_nonneg (pow_nonneg hω.le _)]
    exact pow_le_one₀ hω.le h.weight_le
  have h3 : ‖W'‖ ≤ (ω ^ (S i ∩ heavy).card)⁻¹ := by
    rw [hW', Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x ↦ ?_
    rw [norm_inv, Complex.norm_real, heavyWeight, Real.norm_of_nonneg (pow_nonneg hω.le _)]
    refine inv_anti₀ (by positivity) (pow_le_pow_of_le_one hω.le h.weight_le ?_)
    exact Finset.card_le_card Finset.inter_subset_left
  have h4 : conjTerm o heavy ω A i * (1 - lowProj o heavy (S i)) =
      W * (A i * (1 - lowProj o heavy (S i))) * W' := by
    rw [show conjTerm o heavy ω A i = W * A i * W' from h.conjTerm_eq i, Matrix.mul_assoc, h1]
    simp only [Matrix.mul_assoc]
  have hγ : 0 ≤ γ i := (norm_nonneg _).trans (h.high i)
  rw [h4]
  calc _ ≤ ‖W‖ * ‖A i * (1 - lowProj o heavy (S i))‖ * ‖W'‖ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ 1 * γ i * (ω ^ (S i ∩ heavy).card)⁻¹ := by gcongr; exact h.high i
    _ = _ := by ring

private theorem nonneg_of_term (i : ι) :
    0 ≤ (α i + ω * β i) / Δ ∧ 0 ≤ (ω ^ (S i ∩ heavy).card)⁻¹ * γ i / Δ' := by
  have hω := h.weight_pos
  have hα : 0 ≤ α i := (norm_nonneg _).trans (h.low_low i)
  have hβ : 0 ≤ β i := (norm_nonneg _).trans (h.low_high i)
  have hγ : 0 ≤ γ i := (norm_nonneg _).trans (h.high i)
  have := h.gap_pos
  have := h.heavy_pos
  constructor <;> positivity

/-- The conjugated terms are small compared with the energy on their support. -/
private theorem isRelativelyWeak (hη : 0 ≤ η) : IsRelativelyWeak σ 2 ε S (conjTerm o heavy ω A)
    (fun e ↦ if e ∈ heavy then Δ' else Δ) Δ η k d where
  energy_vacuum := h.energy_vacuum
  le_energy := h.le_energy
  gap_pos := h.gap_pos
  le_gap e := by
    split_ifs
    exacts [h.gap_le, le_rfl]
  card_support_le := h.card_support_le
  one_le := h.one_le
  card_terms_le := h.card_terms_le
  nonneg := hη
  weak := h.weak
  isLocal := h.isLocal_conjTerm
  term_le i f := by
    have hΔ := h.gap_pos
    have hΔ' := h.heavy_pos
    obtain ⟨hn1, hn2⟩ := h.nonneg_of_term i
    have hsize := h.size_le i
    have h2k : (0 : ℝ) < √2 ^ k := by positivity
    set g : E → ℝ := fun e ↦ if e ∈ heavy then Δ' else Δ with hg
    have hg0 (e : E) : 0 ≤ g e := by simp only [hg]; split_ifs <;> positivity
    set P := lowProj o heavy (S i) with hP
    set l : Finset E → ℝ := fun I ↦ if ∃ e ∈ S i, e ∈ heavy ∧ e ∈ I then 0 else 1 with hl
    set D : Finset E → ℝ := fun I ↦ Δ + ∑ e ∈ S i ∩ I, g e with hD
    have hD0 (I) : 0 ≤ D I := add_nonneg hΔ.le (Finset.sum_nonneg fun e _ ↦ hg0 e)
    have hPf : P *ᵥ f = weigh o l f := by
      funext x
      rw [hP, lowProj, Matrix.mulVec_diagonal, weigh]
      simp only [hl, mem_excited]
      split_ifs <;> simp
    have hQf : (1 - P) *ᵥ f = weigh o (fun I ↦ 1 - l I) f := by
      funext x
      rw [hP, one_sub_lowProj, Matrix.mulVec_diagonal, weigh]
      simp only [hl, mem_excited]
      split_ifs <;> simp
    have hl0 (I) : 0 ≤ l I := by simp only [hl]; split_ifs <;> norm_num
    have hl1 (I) : 0 ≤ 1 - l I := by simp only [hl]; split_ifs <;> norm_num
    have hPP : P * P = P := by
      rw [hP, lowProj, Matrix.diagonal_mul_diagonal]
      congr 1
      funext x
      split_ifs <;> simp
    have hQQ : (1 - P) * (1 - P) = 1 - P := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hPP, Matrix.one_mul, sub_self,
        sub_zero]
    have hexc (Q : Matrix (Config X) (Config X) ℂ) (hQ : ∃ w, Q = Matrix.diagonal w)
        (x y : Config X) (hxy : (conjTerm o heavy ω A i * Q) x y ≠ 0) (e : E) (he : e ∉ S i) :
        x e = o e ↔ y e = o e := by
      obtain ⟨w, rfl⟩ := hQ
      rw [Matrix.mul_diagonal] at hxy
      exact (h.isLocal_conjTerm i).excited_iff x y (left_ne_zero_of_mul hxy) e he
    have h1 : blockNorm 2 o ((conjTerm o heavy ω A i * P) *ᵥ (P *ᵥ f)) ≤
        √2 ^ k * (α i + ω * β i) * blockNorm 2 o (P *ᵥ f) :=
      blockNorm_two_mulVec_le o (hexc P ⟨_, rfl⟩) (h.card_support_le i) (h.norm_conjTerm_low i) _
    have h2 : blockNorm 2 o ((conjTerm o heavy ω A i * (1 - P)) *ᵥ ((1 - P) *ᵥ f)) ≤
        √2 ^ k * ((ω ^ (S i ∩ heavy).card)⁻¹ * γ i) * blockNorm 2 o ((1 - P) *ᵥ f) :=
      blockNorm_two_mulVec_le o (hexc (1 - P) ⟨_, one_sub_lowProj _⟩) (h.card_support_le i)
        (h.norm_conjTerm_high i) _
    have h3 : conjTerm o heavy ω A i *ᵥ f = (conjTerm o heavy ω A i * P) *ᵥ (P *ᵥ f) +
        (conjTerm o heavy ω A i * (1 - P)) *ᵥ ((1 - P) *ᵥ f) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hPP, Matrix.mul_assoc, hQQ,
        ← Matrix.add_mulVec, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
    have h4 : Δ * blockNorm 2 o (P *ᵥ f) ≤ blockNorm 2 o (weigh o (fun I ↦ l I * D I) f) := by
      rw [hPf, ← blockNorm_weigh_mul 2 o hΔ.le]
      refine blockNorm_weigh_mono 2 o (fun I ↦ mul_nonneg hΔ.le (hl0 I)) (fun I ↦ ?_) f
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (Finset.sum_nonneg fun e _ ↦ hg0 e)) (hl0 I)
    have h5 : Δ' * blockNorm 2 o ((1 - P) *ᵥ f) ≤
        blockNorm 2 o (weigh o (fun I ↦ (1 - l I) * D I) f) := by
      rw [hQf, ← blockNorm_weigh_mul 2 o hΔ'.le]
      refine blockNorm_weigh_mono 2 o (fun I ↦ mul_nonneg hΔ'.le (hl1 I)) (fun I ↦ ?_) f
      rw [mul_comm]
      by_cases hI : ∃ e ∈ S i, e ∈ heavy ∧ e ∈ I
      · refine mul_le_mul_of_nonneg_left ?_ (hl1 I)
        obtain ⟨e, he, heh, heI⟩ := hI
        have h6 := Finset.single_le_sum (f := g) (fun e _ ↦ hg0 e) (Finset.mem_inter.2 ⟨he, heI⟩)
        have h7 : g e = Δ' := ite_eq_left heh
        rw [h7] at h6
        exact h6.trans (le_add_of_nonneg_left hΔ.le)
      · have h6 : l I = 1 := ite_eq_right hI
        rw [h6, sub_self, zero_mul, zero_mul]
    have h6 : blockNorm 2 o (weigh o (fun I ↦ l I * D I) f) +
        blockNorm 2 o (weigh o (fun I ↦ (1 - l I) * D I) f) = blockNorm 2 o (weigh o D f) := by
      rw [blockNorm_weigh_add 2 o (fun I ↦ mul_nonneg (hl0 I) (hD0 I))
        fun I ↦ mul_nonneg (hl1 I) (hD0 I)]
      congr 2
      funext I
      ring
    have h7 : √2 ^ k * ((α i + ω * β i) / Δ) ≤ η := by
      refine le_trans ?_ hsize
      gcongr
      exact le_add_of_nonneg_right hn2
    have h8 : √2 ^ k * ((ω ^ (S i ∩ heavy).card)⁻¹ * γ i / Δ') ≤ η := by
      refine le_trans ?_ hsize
      gcongr
      exact le_add_of_nonneg_left hn1
    have hnP := blockNorm_nonneg 2 o (P *ᵥ f)
    have hnQ := blockNorm_nonneg 2 o ((1 - P) *ᵥ f)
    rw [h3]
    calc _ ≤ √2 ^ k * (α i + ω * β i) * blockNorm 2 o (P *ᵥ f) +
          √2 ^ k * ((ω ^ (S i ∩ heavy).card)⁻¹ * γ i) * blockNorm 2 o ((1 - P) *ᵥ f) :=
          (blockNorm_add_le 2 o _ _).trans (add_le_add h1 h2)
      _ = √2 ^ k * ((α i + ω * β i) / Δ) * (Δ * blockNorm 2 o (P *ᵥ f)) +
          √2 ^ k * ((ω ^ (S i ∩ heavy).card)⁻¹ * γ i / Δ') *
            (Δ' * blockNorm 2 o ((1 - P) *ᵥ f)) := by
          field_simp
      _ ≤ η * blockNorm 2 o (weigh o (fun I ↦ l I * D I) f) +
          η * blockNorm 2 o (weigh o (fun I ↦ (1 - l I) * D I) f) :=
          add_le_add (mul_le_mul h7 h4 (by positivity) hη) (mul_le_mul h8 h5 (by positivity) hη)
      _ = _ := by rw [← mul_add, h6]

/-- The loss of the gap is less than one: `4 e η d ≤ 4/7`. -/
theorem loss_lt_one (hη : 0 ≤ η) : 4 * Real.exp 1 * η * d < 1 :=
  (h.isRelativelyWeak hη).loss_lt_one

omit [∀ e, Fintype (X e)] h in
/-- The conjugated Hamiltonian. -/
private theorem conj_apply (hω : 0 < ω) (B : ι → Matrix (Config X) (Config X) ℂ)
    (x y : Config X) :
    (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + ∑ i, conjTerm o heavy ω B i) x y =
      (heavyWeight o heavy ω Finset.univ x : ℂ) *
        (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + ∑ i, B i) x y *
        (heavyWeight o heavy ω Finset.univ y : ℂ)⁻¹ := by
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply, mul_add, add_mul,
    Finset.mul_sum, Finset.sum_mul]
  congr 1
  by_cases hxy : x = y
  · subst hxy
    rw [mul_right_comm, mul_inv_cancel₀, one_mul]
    exact Complex.ofReal_ne_zero.2 (pow_pos hω _).ne'
  · rw [Matrix.diagonal_apply_ne _ hxy, mul_zero, zero_mul]

omit [∀ e, Fintype (X e)] h in
private theorem heavyWeight_vacuum (s : Finset E) : heavyWeight o heavy ω s o = 1 :=
  heavyWeight_low fun ⟨_, _, _, he⟩ ↦ he rfl

omit [∀ e, Fintype (X e)] [Fintype ι] h in
private theorem isCentralCharge_conj {Q : Type*} [AddCommGroup Q] {q : Config X → Q}
    (hq : IsCentralCharge σ A q) : IsCentralCharge σ (conjTerm o heavy ω A) q where
  join_eq := hq.join_eq
  eq_of_ne_zero i x y hxy :=
    hq.eq_of_ne_zero i x y (right_ne_zero_of_mul (left_ne_zero_of_mul hxy))
  isCentral := hq.isCentral

/-- **The dressed vacuum of a product vacuum with light and heavy excitations.** Let `H` be as in
`LGT.ProductVacuum.IsTwoScale`, and let `q` be a charge that is additive over disjoint excitations
and preserved by the terms, such that the neutral configurations are central. Then `H` has a dressed
vacuum of energy `E₀` with the gap `(1 - 4 e η d) Δ`, and every other eigenvalue `λ` with an
eigenvector of the charge `c` satisfies `Re λ ≥ Re E₀ + (1 - 4 e η d) M`, if the configurations of
the charge `c` other than the vacuum have at least the energy `M`, where a heavy excitation counts
`Δ'` and a light one `Δ`. -/
theorem exists_isDressedVacuum (hη : 0 ≤ η) {Q : Type*} [AddCommGroup Q] {q : Config X → Q}
    (hq : IsCentralCharge σ A q) :
    ∃ E₀ ψ, IsScaledVacuum o (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + ∑ i, A i)
      (fun e ↦ if e ∈ heavy then Δ' else Δ) (1 - 4 * Real.exp 1 * η * d)
      ((1 - 4 * Real.exp 1 * η * d) * Δ) q E₀ ψ := by
  obtain ⟨E₀, ψ, h1⟩ := (h.isRelativelyWeak hη).exists_isDressedVacuum (isCentralCharge_conj hq)
  exact ⟨E₀, _, h1.of_conj (fun x ↦ h.weight_ne Finset.univ x)
    (by rw [heavyWeight_vacuum, Complex.ofReal_one]) (conj_apply h.weight_pos A)⟩

/-- **The vacuum energy is analytic in the couplings**, for light and heavy excitations; see
`LGT.ProductVacuum.IsRelativelyWeak.exists_analytic_energy`. -/
theorem exists_analytic_energy (hη : 0 ≤ η) {Q : Type*} [AddCommGroup Q] {q : Config X → Q}
    (hq : IsCentralCharge σ A q) : ∃ 𝓔 : (ι → ℂ) → ℂ,
      (∀ c, ‖c‖ < 1 → ∃ ψ, IsScaledVacuum o
        (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + ∑ i, c i • A i)
        (fun e ↦ if e ∈ heavy then Δ' else Δ)
        (1 - 4 * Real.exp 1 * η * d) ((1 - 4 * Real.exp 1 * η * d) * Δ) q (𝓔 c) ψ) ∧
      (∀ c, ‖c‖ < 1 → ‖𝓔 c‖ ≤ 3 / 2 * Real.exp 1 * η * Δ * Fintype.card ι) ∧
      ∀ (U : Set ℂ) (γ : ℂ → ι → ℂ), IsOpen U → DifferentiableOn ℂ γ U → (∀ z ∈ U, ‖γ z‖ < 1) →
        DifferentiableOn ℂ (fun z ↦ 𝓔 (γ z)) U := by
  obtain ⟨𝓔, h1, h2, h3⟩ :=
    (h.isRelativelyWeak hη).exists_analytic_energy (isCentralCharge_conj hq)
  refine ⟨𝓔, fun c hc ↦ ?_, h2, h3⟩
  obtain ⟨ψ, hψ⟩ := h1 c hc
  have h4 : (fun i ↦ c i • conjTerm o heavy ω A i) = conjTerm o heavy ω fun i ↦ c i • A i := by
    funext i x y
    simp only [conjTerm, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    ring
  simp only [congrFun h4] at hψ
  exact ⟨_, hψ.of_conj (fun x ↦ h.weight_ne Finset.univ x)
    (by rw [heavyWeight_vacuum, Complex.ofReal_one])
    (conj_apply h.weight_pos fun i ↦ c i • A i)⟩

end IsTwoScale

end TwoScale

end ProductVacuum

end LGT

end
