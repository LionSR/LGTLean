/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballHopping
import LGTLean.Reduction.BlochNearest

/-!
# The dispersion relation of the glueball of `SU(2)` in two dimensions

`LGT.YangMills.exists_glueball_dispersion_square`: on the square lattice with periodic boundary
conditions, for `SU(2)` and at strong coupling, the energies of the states of one glueball are the
values of one entire function `ε(k)` at the momenta of the torus, and

`ε(k) = m - 2 h (cos k_1 + cos k_2) + O(θ³ / a²)`, `h = (2 Re β)² / (21 a)`,

with a constant that does not depend on the volume. If `θ / a` is small compared with
`(Re β / θ)²`, then the minimum of `ε` over the real momenta lies at `k = 0` and nowhere else modulo
`2 π`: the glueball at rest has the least energy of the band, and the band is not flat.

The estimates are those of the hopping matrix (`LGT.YangMills.exists_glueball_hopping`), summed over
the torus. For the place of the minimum the hopping matrix has to be real; then `ε(k) - ε(0)` is a
sum of terms `1 - cos (k · z)`, and the error of the third order vanishes at `k = 0` in the same way
as the leading term (`LGT.abs_blochMatrix_sub_zero_le`). It is real, since the complex conjugation
of the wave functions commutes with the Hamiltonian and with `tr U_p`
(`LGTLean/Models/YangMills/WaveConjugation.lean`). A comparison of the functions `ε` of two volumes
is not made.
-/

open Finset Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

/-- The directions of the plaquettes of the square lattice. -/
def squareDirections : {μν : Fin 2 × Fin 2 // μν.1 < μν.2} := ⟨(0, 1), by decide⟩

theorem eq_squareDirections (q : {μν : Fin 2 × Fin 2 // μν.1 < μν.2}) : q = squareDirections := by
  revert q
  decide

variable [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] {μ : Measure (specialUnitaryGroup (Fin 2) ℂ)}
  [IsProbabilityMeasure μ] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin 2))} {κ : Type*}
  {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin 2)))} {ev : κ → ℝ} {o : κ} {c : ℝ}
  {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o c}

section Band

variable {L : ℕ} [NeZero L] {β : {μν : Fin 2 × Fin 2 // μν.1 < μν.2} → ℂ} {a θ K g : ℝ} {m : ℕ}
  {Ψ : Fin (m + 1) → ConfigL2 ((Fin 2 → ZMod L) × Fin 2) κ} {E : Fin (m + 1) → ℝ}
  {Φ : PlaquetteIndex L 2 → ConfigL2 ((Fin 2 → ZMod L) × Fin 2) κ}
  {t : Matrix (PlaquetteIndex L 2) (PlaquetteIndex L 2) ℂ} {lam : (Fin 2 → ZMod L) → ℂ}

/-- The hopping amplitude `(2 Re β)² / (21 a)` of the glueball of `SU(2)`. -/
def glueballHopping (β : ℂ) (a : ℝ) : ℝ := (2 * β.re) ^ 2 / (21 * a)

/-- The mean energy of the band, the diagonal of the hopping matrix. -/
def bandCentre (t : Matrix (PlaquetteIndex L 2) (PlaquetteIndex L 2) ℂ) : ℝ :=
  (t (0, squareDirections) (0, squareDirections)).re

/-- **The energy of the glueball as a function of the momentum.** -/
def glueballEnergy (t : Matrix (PlaquetteIndex L 2) (PlaquetteIndex L 2) ℂ) (k : Fin 2 → ℂ) : ℂ :=
  blochMatrix t k squareDirections squareDirections

omit [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] in
/-- The energy is an entire function of the momentum. -/
theorem differentiable_glueballEnergy : Differentiable ℂ (glueballEnergy t) :=
  differentiable_blochMatrix t _ _

theorem IsLinkBasis.IsGlueballBand.shift (h : hb.IsGlueballBand β a θ K g Ψ E Φ t lam)
    (v x : Fin 2 → ZMod L) (q : {μν : Fin 2 × Fin 2 // μν.1 < μν.2}) (y : Fin 2 → ZMod L)
    (q' : {μν : Fin 2 × Fin 2 // μν.1 < μν.2}) : t (x + v, q) (y + v, q') = t (x, q) (y, q') :=
  h.shift_matrix v (x, q) (y, q')

/-- The energy is real at a real momentum. -/
theorem IsLinkBasis.IsGlueballBand.energy_im (h : hb.IsGlueballBand β a θ K g Ψ E Φ t lam)
    {k : Fin 2 → ℂ} (hk : ∀ μ, (k μ).im = 0) : (glueballEnergy t k).im = 0 :=
  Complex.conj_eq_iff_im.1 ((isHermitian_blochMatrix h.isHermitian h.shift hk).apply _ _)

/-- The diagonal is constant and real. -/
theorem IsLinkBasis.IsGlueballBand.diagonal_eq (h : hb.IsGlueballBand β a θ K g Ψ E Φ t lam)
    (p : PlaquetteIndex L 2) : t p p = (bandCentre t : ℂ) := by
  have h1 := h.shift p.1 0 squareDirections 0 squareDirections
  rw [zero_add] at h1
  have h2 : p = (p.1, squareDirections) := Prod.ext rfl (eq_squareDirections p.2)
  rw [h2, h1]
  exact (Complex.conj_eq_iff_re.1 (h.isHermitian.apply _ _)).symm

theorem IsLinkBasis.IsGlueballBand.abs_bandCentre_sub_le
    (h : hb.IsGlueballBand β a θ K g Ψ E Φ t lam) : |bandCentre t - (E 0 + 3 * a)| ≤ K * θ := by
  have h1 := h.diagonal (0, squareDirections)
  rwa [h.diagonal_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1

open Classical in
/-- The hopping matrix is that between nearest neighbours, up to the third order. -/
theorem IsLinkBasis.IsGlueballBand.norm_matrix_sub_nearest_le (hL : 3 ≤ L) (hK : 0 ≤ K)
    (hθ : 0 ≤ θ) (h : hb.IsGlueballBand β a θ K g Ψ E Φ t lam) (i j : PlaquetteIndex L 2) :
    ‖t i j - (if i = j then (bandCentre t : ℂ) else if i.2 = j.2 ∧ ∃ μ : Fin 2,
      i.1 = j.1 + Pi.single μ 1 ∨ j.1 = i.1 + Pi.single μ 1 then
        ((-(glueballHopping (β squareDirections) a) : ℝ) : ℂ) else 0)‖ ≤
      K * (θ ^ 3 / a ^ 2) * Real.exp (-(1 / 4 * (hypercubicNeighbours L 2).dist i.1 j.1)) := by
  have : Fact (1 < L) := ⟨by omega⟩
  obtain ⟨x, q⟩ := i
  obtain ⟨y, q'⟩ := j
  obtain rfl := eq_squareDirections q
  obtain rfl := eq_squareDirections q'
  by_cases hxy : x = y
  · rw [ite_eq_left (by rw [hxy]), hxy, h.diagonal_eq, sub_self, norm_zero]
    positivity
  have hne : ((x, squareDirections) : PlaquetteIndex L 2) ≠ (y, squareDirections) :=
    fun h ↦ hxy (congrArg Prod.fst h)
  have h2 := h.hopping _ _ hne
  have h3 : (squareDirections = squareDirections ∧ ∃ μ : Fin 2, x = y + Pi.single μ 1 ∨
      y = x + Pi.single μ 1) ↔ ¬Disjoint (hypercubicSquares L 2 (x, squareDirections)).2.links
        (hypercubicSquares L 2 (y, squareDirections)).2.links := by
    rw [not_disjoint_links_hypercubicSquares_iff hxy, and_iff_right rfl]
    refine exists_congr fun ρ ↦ (and_iff_right ?_).symm
    fin_cases ρ
    exacts [.inl rfl, .inr rfl]
  rw [ite_eq_right hne]
  dsimp only at h2 ⊢
  rw [one_div_mul_eq_div (4 : ℝ)]
  refine (le_of_eq ?_).trans h2
  congr 2
  by_cases h4 : Disjoint (hypercubicSquares L 2 (x, squareDirections)).2.links
      (hypercubicSquares L 2 (y, squareDirections)).2.links
  · rw [ite_eq_right fun h5 ↦ h3.1 h5 h4, ite_eq_left h4]
  · rw [ite_eq_left (h3.2 h4), ite_eq_right h4, glueballHopping]
    congr 2
    ring

/-- **The dispersion relation**: `ε(k) = m - 2 (2 Re β)² / (21 a) (cos k_1 + cos k_2)` up to the
third order, on a strip of complex momenta. -/
theorem IsLinkBasis.IsGlueballBand.norm_glueballEnergy_sub_le (hL : 3 ≤ L) (hK : 0 ≤ K)
    (hθ : 0 ≤ θ) (h : hb.IsGlueballBand β a θ K g Ψ E Φ t lam) {k : Fin 2 → ℂ}
    (hk : ∑ μ, |(k μ).im| ≤ 1 / 8) :
    ‖glueballEnergy t k - ((bandCentre t : ℂ) - 2 * (glueballHopping (β squareDirections) a : ℂ) *
      (Complex.cos (k 0) + Complex.cos (k 1)))‖ ≤
        K * distanceSum 2 (1 / 8) * (θ ^ 3 / a ^ 2) := by
  classical
  have : Fact (1 < L) := ⟨by omega⟩
  have h1 := norm_blochMatrix_sub_nearest_le (t := t) (m := (bandCentre t : ℂ))
    (h := (-(glueballHopping (β squareDirections) a) : ℝ)) (M := K * (θ ^ 3 / a ^ 2))
    (c := 1 / 4) hL (by norm_num) (fun i j ↦ by
      convert h.norm_matrix_sub_nearest_le hL hK hθ i j) (hk.trans (by norm_num)) squareDirections
  rw [Fin.sum_univ_two] at h1
  have h2 : (1 / 4 / 2 : ℝ) = 1 / 8 := by norm_num
  rw [h2] at h1
  refine (le_of_eq ?_).trans (h1.trans (le_of_eq (by ring)))
  congr 1
  rw [glueballEnergy]
  push_cast
  ring

/-- **The plane waves are eigenvectors** with the eigenvalue `ε(k)`. -/
theorem IsLinkBasis.IsGlueballBand.energy_planeWave (h : hb.IsGlueballBand β a θ K g Ψ E Φ t lam)
    {χ : AddChar (Fin 2 → ZMod L) ℂ} {k : Fin 2 → ℂ}
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ))
    (x : (Fin 2 → ZMod L) × Fin 2 → κ) :
    ((∑ e, a * ev (x e) : ℝ) : ℂ) * (∑ y, χ y • Φ (y, squareDirections)) x +
      (∑ p : PlaquetteIndex L 2, hb.magneticOperator (β p.2) (hypercubicSquares L 2 p).2.steps)
        (∑ y, χ y • Φ (y, squareDirections)) x =
      glueballEnergy t k * (∑ y, χ y • Φ (y, squareDirections)) x := by
  have h1 := LGT.energy_planeWave (d := fun x : (Fin 2 → ZMod L) × Fin 2 → κ ↦ ∑ e, a * ev (x e))
    (Φ := Φ) (t := t) h.basis_eigen h.shift χ squareDirections x
  have h2 : (Finset.univ : Finset {μν : Fin 2 × Fin 2 // μν.1 < μν.2}) = {squareDirections} := by
    decide
  rw [h2, Finset.sum_singleton, ← blochMatrix_eq_of_addChar t hk] at h1
  exact h1

/-- **The energies of the band are the values of `ε`**: at a momentum of the torus `ε(k)` is one of
the energies `E_1, …, E_m`. -/
theorem IsLinkBasis.IsGlueballBand.exists_energy_eq (h : hb.IsGlueballBand β a θ K g Ψ E Φ t lam)
    {χ : AddChar (Fin 2 → ZMod L) ℂ} {k : Fin 2 → ℂ}
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ)) :
    ∃ j : Fin m, glueballEnergy t k = E j.succ := by
  refine exists_eq_of_mem_span (Ψ := fun j : Fin m ↦ Ψ j.succ) (E := fun j ↦ (E j.succ : ℂ))
    (h.orthonormal.comp _ (Fin.succ_injective m)) (fun j x ↦ h.eigen j.succ x)
    (w := ∑ y, χ y • Φ (y, squareDirections)) ?_ (fun h0 ↦ ?_) (h.energy_planeWave hk)
  · rw [← h.span_eq]
    exact Submodule.sum_mem _ fun y _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self _))
  · have h1 := inner_planeWave h.basis_orthonormal χ χ squareDirections squareDirections
    rw [h0, inner_zero_left, ite_eq_left ⟨rfl, rfl⟩] at h1
    exact Nat.cast_ne_zero.2 Fintype.card_ne_zero h1.symm

/-- The constant `256 K ∑_z e^{-|z| / 8}`, up to a bound of the sum, of the error of the dispersion
relation. -/
def dispersionConstant (K : ℝ) : ℝ := 256 * K * distanceSum 2 (1 / 8)

/-- **The energy as a function of the momentum near its minimum**: `ε(k) - ε(0)` is
`2 h (2 - cos k_1 - cos k_2)` up to an error that is smaller by the factor `θ / a` and vanishes in
the same way at `k = 0`. -/
theorem IsLinkBasis.IsGlueballBand.abs_energy_sub_le (hL : 3 ≤ L) (hK : 0 ≤ K) (hθ : 0 ≤ θ)
    (h : hb.IsGlueballBand β a θ K g Ψ E Φ t lam) (k : Fin 2 → ℝ) :
    |(glueballEnergy t fun μ ↦ k μ).re - (glueballEnergy t 0).re -
        2 * glueballHopping (β squareDirections) a * (2 - Real.cos (k 0) - Real.cos (k 1))| ≤
      dispersionConstant K * (θ ^ 3 / a ^ 2) * (2 - Real.cos (k 0) - Real.cos (k 1)) := by
  have h1 := abs_blochMatrix_sub_zero_le (t := t) (m := bandCentre t)
    (h := -glueballHopping (β squareDirections) a) (M := K * (θ ^ 3 / a ^ 2)) (c := 1 / 4) hL
    (by norm_num) h.im_eq_zero (fun i j ↦ by
      convert h.norm_matrix_sub_nearest_le hL hK hθ i j) k squareDirections
  rw [Fin.sum_univ_two] at h1
  have h2 : (1 / 4 / 2 : ℝ) = 1 / 8 := by norm_num
  rw [h2] at h1
  refine (le_of_eq ?_).trans (h1.trans (le_of_eq ?_))
  · congr 1
    rw [glueballEnergy, glueballEnergy]
    ring
  · rw [dispersionConstant]
    push_cast
    ring

/-- **The minimum lies at the momentum zero**, and nowhere else, if `θ / a` is small compared with
`(Re β / θ)²`. -/
theorem IsLinkBasis.IsGlueballBand.energy_zero_le (hL : 3 ≤ L) (hK : 0 ≤ K) (hθ : 0 ≤ θ)
    (h : hb.IsGlueballBand β a θ K g Ψ E Φ t lam)
    (hs : dispersionConstant K * (θ ^ 3 / a ^ 2) < 2 * glueballHopping (β squareDirections) a)
    (k : Fin 2 → ℝ) : (glueballEnergy t 0).re ≤ (glueballEnergy t fun μ ↦ k μ).re ∧
      ((glueballEnergy t fun μ ↦ k μ).re = (glueballEnergy t 0).re → ∀ μ, Real.cos (k μ) = 1) := by
  have h1 := (abs_le.1 (h.abs_energy_sub_le hL hK hθ k)).1
  have h2 := Real.cos_le_one (k 0)
  have h3 := Real.cos_le_one (k 1)
  have h4 : 0 < 2 * glueballHopping (β squareDirections) a -
      dispersionConstant K * (θ ^ 3 / a ^ 2) := sub_pos.2 hs
  have h5 := mul_nonneg h4.le (by linarith : 0 ≤ 2 - Real.cos (k 0) - Real.cos (k 1))
  refine ⟨by nlinarith, fun h6 ↦ ?_⟩
  have h7 : 2 - Real.cos (k 0) - Real.cos (k 1) = 0 := by
    refine le_antisymm (le_of_mul_le_mul_left ?_ h4) (by linarith)
    rw [mul_zero]
    nlinarith
  refine Fin.forall_fin_two.2 ⟨by linarith, by linarith⟩

/-- **Every energy of the band is a value of `ε`**: the eigenvalue `E_j`, `1 ≤ j ≤ m`, is `ε(k)` at
a momentum `k` of the torus. -/
theorem IsLinkBasis.IsGlueballBand.exists_momentum [Fact (1 < L)]
    (h : hb.IsGlueballBand β a θ K g Ψ E Φ t lam) (j : Fin m) :
    ∃ (χ : AddChar (Fin 2 → ZMod L) ℂ) (k : Fin 2 → ℝ),
      (∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ)) ∧
        glueballEnergy t (fun μ ↦ k μ) = E j.succ := by
  classical
  -- the state in the basis of the plaquettes
  have h1 : Ψ j.succ ∈ Submodule.span ℂ (Set.range Φ) := by
    rw [h.span_eq]
    exact Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h1
  have h2 : ∀ χ : AddChar (Fin 2 → ZMod L) ℂ,
      ⟪∑ y, χ y • Φ (y, squareDirections), Ψ j.succ⟫_ℂ =
        ∑ y, χ (-y) * w (y, squareDirections) := fun χ ↦ by
    rw [← hw, sum_inner]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [inner_smul_left, h.basis_orthonormal.inner_right_fintype, AddChar.map_neg_eq_conj]
  -- one of the plane waves is not orthogonal to it
  obtain ⟨χ, hχ⟩ : ∃ χ : AddChar (Fin 2 → ZMod L) ℂ,
      ⟪∑ y, χ y • Φ (y, squareDirections), Ψ j.succ⟫_ℂ ≠ 0 := by
    by_contra! h0
    have h3 : ∀ y₀, w (y₀, squareDirections) = 0 := fun y₀ ↦ by
      have h4 : ∑ χ : AddChar (Fin 2 → ZMod L) ℂ, χ y₀ * ∑ y, χ (-y) * w (y, squareDirections) =
          0 := Finset.sum_eq_zero fun χ _ ↦ by rw [← h2, h0, mul_zero]
      simp_rw [Finset.mul_sum, ← mul_assoc, ← AddChar.map_add_eq_mul] at h4
      rw [Finset.sum_comm] at h4
      simp_rw [← Finset.sum_mul, AddChar.sum_apply_eq_ite, ← sub_eq_add_neg, sub_eq_zero,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h4
      exact (mul_eq_zero.1 h4).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    have h5 : Ψ j.succ = 0 := by
      rw [← hw]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      obtain ⟨y, q⟩ := p
      rw [eq_squareDirections q, h3, zero_smul]
    exact h.orthonormal.ne_zero j.succ h5
  refine ⟨χ, fun μ ↦ (χ (Pi.single μ 1)).arg, fun μ ↦ ?_, ?_⟩
  · have h3 := Complex.norm_mul_exp_arg_mul_I (χ (Pi.single μ 1))
    rw [AddChar.norm_apply, Complex.ofReal_one, one_mul] at h3
    rw [mul_comm, h3]
  set k : Fin 2 → ℂ := fun μ ↦ (((χ (Pi.single μ 1)).arg : ℝ) : ℂ) with hk
  have hχk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ) := fun μ ↦ by
    have h3 := Complex.norm_mul_exp_arg_mul_I (χ (Pi.single μ 1))
    rw [AddChar.norm_apply, Complex.ofReal_one, one_mul] at h3
    rw [mul_comm, h3]
  have h3 := h.energy_planeWave hχk
  have hTs : IsSelfAdjoint (∑ p : PlaquetteIndex L 2,
      hb.magneticOperator (β p.2) (hypercubicSquares L 2 p).2.steps) :=
    isSelfAdjoint_sum _ fun p _ ↦ hb.isSelfAdjoint_magneticOperator _ _
  have h4 := inner_energy_comm (d := fun x : (Fin 2 → ZMod L) × Fin 2 → κ ↦ ∑ e, a * ev (x e)) hTs
    (v := ∑ y, χ y • Φ (y, squareDirections)) (w := Ψ j.succ)
    (z := glueballEnergy t k • ∑ y, χ y • Φ (y, squareDirections))
    (z' := (E j.succ : ℂ) • Ψ j.succ) (fun x ↦ (h3 x).symm) fun x ↦ (h.eigen j.succ x).symm
  rw [inner_smul_left, inner_smul_right,
    Complex.conj_eq_iff_im.2 (h.energy_im fun μ ↦ Complex.ofReal_im _)] at h4
  exact mul_right_cancel₀ hχ h4

/-- **The band is not flat, and the glueball at rest has the least energy**: the least energy of the
band is `ε(0)`, and another one is larger by at least `4 (2 Re β)² / (21 a)`, up to an error of the
third order. -/
theorem IsLinkBasis.IsGlueballBand.exists_le_energy_sub (hL : 5 ≤ L) (hK : 0 ≤ K) (hθ : 0 ≤ θ)
    (h : hb.IsGlueballBand β a θ K g Ψ E Φ t lam)
    (hs : dispersionConstant K * (θ ^ 3 / a ^ 2) < 2 * glueballHopping (β squareDirections) a) :
    ∃ i j : Fin m, glueballEnergy t 0 = E i.succ ∧ (∀ l : Fin m, E i.succ ≤ E l.succ) ∧
      4 * glueballHopping (β squareDirections) a -
        2 * (dispersionConstant K * (θ ^ 3 / a ^ 2)) ≤ E j.succ - E i.succ := by
  have : Fact (1 < L) := ⟨by omega⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  set k : ℝ := 2 * Real.pi * ((L / 2 : ℕ) : ℤ) / L with hk
  have h1 : Real.cos k ≤ 0 := by
    have h2 : (L : ℝ) ≤ 4 * ((L / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : L ≤ 4 * (L / 2))
    have h3 : 2 * ((L / 2 : ℕ) : ℝ) ≤ L := by exact_mod_cast (by omega : 2 * (L / 2) ≤ L)
    have hπ := Real.pi_pos
    refine Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_
    · rw [hk, le_div_iff₀ hL0, Int.cast_natCast]
      nlinarith [mul_nonneg hπ.le (sub_nonneg.2 h2)]
    · rw [hk, div_le_iff₀ hL0, Int.cast_natCast]
      nlinarith [mul_nonneg hπ.le (sub_nonneg.2 h3), mul_pos hπ hL0]
  obtain ⟨χ, hχ⟩ := exists_addChar_sum (L := L) (D := 2) ((L / 2 : ℕ) : ℤ)
  obtain ⟨j, hj⟩ := h.exists_energy_eq (k := fun _ ↦ (k : ℂ)) hχ
  obtain ⟨i, hi⟩ := h.exists_energy_eq (χ := 1) (k := 0) fun μ ↦ by simp
  refine ⟨i, j, hi, fun l ↦ ?_, ?_⟩
  · obtain ⟨-, k', -, hk'⟩ := h.exists_momentum l
    have h2 := (h.energy_zero_le (by omega) hK hθ hs k').1
    rwa [hk', hi, Complex.ofReal_re, Complex.ofReal_re] at h2
  have h2 := (abs_le.1 (h.abs_energy_sub_le (by omega) hK hθ fun _ ↦ k)).1
  rw [hj, hi, Complex.ofReal_re, Complex.ofReal_re] at h2
  nlinarith [mul_nonneg (sub_pos.2 hs).le (neg_nonneg.2 h1)]

private theorem IsLinkBasis.IsGlueballBand.norm_glueballEnergy_sub_le' (hL : 5 ≤ L) (hK : 0 ≤ K)
    (hθ : 0 ≤ θ) (h : hb.IsGlueballBand β a θ K g Ψ E Φ t lam) {k : Fin 2 → ℂ}
    (hk : ∑ μ, |(k μ).im| ≤ 1 / 8) :
    ‖glueballEnergy t k - ((bandCentre t : ℂ) - 2 * (glueballHopping (β squareDirections) a : ℂ) *
      (Complex.cos (k 0) + Complex.cos (k 1)))‖ ≤ dispersionConstant K * (θ ^ 3 / a ^ 2) := by
  have hdS : 0 ≤ distanceSum 2 (1 / 8) := tsum_nonneg fun r ↦ by positivity
  refine (h.norm_glueballEnergy_sub_le (by omega) hK hθ hk).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have h1 : 0 ≤ K * distanceSum 2 (1 / 8) := by positivity
  rw [dispersionConstant]
  linarith

/-- The place of the minimum and the energies at it, with the smallness in terms of `θ`, `a` and
`β`. -/
theorem IsLinkBasis.IsGlueballBand.exists_minimum (hL : 5 ≤ L) (hK : 0 ≤ K) (hθ : 0 ≤ θ)
    (ha : 0 < a) (h : hb.IsGlueballBand β a θ K g Ψ E Φ t lam)
    (hs : 21 * dispersionConstant K * θ ^ 3 < 8 * a * (β squareDirections).re ^ 2) :
    (∀ k : Fin 2 → ℝ, (glueballEnergy t 0).re ≤ (glueballEnergy t fun μ ↦ k μ).re ∧
      ((glueballEnergy t fun μ ↦ k μ).re = (glueballEnergy t 0).re → ∀ μ, Real.cos (k μ) = 1)) ∧
    ∃ i j : Fin m, glueballEnergy t 0 = E i.succ ∧ (∀ l : Fin m, E i.succ ≤ E l.succ) ∧
      E i.succ < E j.succ := by
  have h1 : 0 < 2 * glueballHopping (β squareDirections) a -
      dispersionConstant K * (θ ^ 3 / a ^ 2) := by
    have h2 : 2 * glueballHopping (β squareDirections) a - dispersionConstant K * (θ ^ 3 / a ^ 2) =
        1 / (21 * a ^ 2) *
          (8 * a * (β squareDirections).re ^ 2 - 21 * dispersionConstant K * θ ^ 3) := by
      rw [glueballHopping]
      field_simp
      ring
    rw [h2]
    exact mul_pos (by positivity) (sub_pos.2 hs)
  refine ⟨h.energy_zero_le (by omega) hK hθ (sub_pos.1 h1), ?_⟩
  obtain ⟨i, j, h2, h3, h4⟩ := h.exists_le_energy_sub hL hK hθ (sub_pos.1 h1)
  exact ⟨i, j, h2, h3, by linarith⟩

omit [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] in
open Classical in
/-- On the square lattice a plaquette has a link in common with four others. -/
theorem glueballSecondOrder_square (hL : 3 ≤ L) (β : {μν : Fin 2 × Fin 2 // μν.1 < μν.2} → ℂ)
    (a : ℝ) : glueballSecondOrder β a ((0, squareDirections) : PlaquetteIndex L 2) =
      29 / 105 * ((2 * (β squareDirections).re) ^ 2 / a) := by
  have : Fact (1 < L) := ⟨by omega⟩
  set w : ℝ := (2 * (β squareDirections).re) ^ 2 / (21 * a) with hw
  have h1 := blochMatrix_nearest (D := 2) (q := squareDirections) (m := 0) (h := (w : ℂ)) hL
    (t := .of fun i j : PlaquetteIndex L 2 ↦ if i ≠ j ∧ ¬Disjoint (hypercubicSquares L 2 j).2.links
      (hypercubicSquares L 2 i).2.links then (w : ℂ) else 0) (fun z ↦ by
      rw [Matrix.of_apply]
      by_cases hz : z = 0
      · rw [ite_eq_left hz, ite_eq_right fun h ↦ h.1 (by rw [hz])]
      rw [ite_eq_right hz]
      refine if_congr ?_ rfl rfl
      have h2 : ((z, squareDirections) : PlaquetteIndex L 2) ≠ (0, squareDirections) :=
        fun h ↦ hz (congrArg Prod.fst h)
      rw [and_iff_right h2, not_disjoint_links_hypercubicSquares_iff (Ne.symm hz)]
      refine exists_congr fun ρ ↦ ?_
      rw [and_iff_right (by fin_cases ρ; exacts [.inl rfl, .inr rfl]), zero_add, or_comm]
      refine or_congr Iff.rfl ?_
      rw [eq_comm, add_eq_zero_iff_eq_neg]) 0
  have h2 : ∀ z : Fin 2 → ZMod L, blochPhase 0 z = 1 := fun z ↦ by
    simp [blochPhase, momentumPairing]
  have h3 : (Finset.univ : Finset {μν : Fin 2 × Fin 2 // μν.1 < μν.2}) = {squareDirections} := by
    decide
  have h4 : (∑ r : PlaquetteIndex L 2, if r ≠ (0, squareDirections) ∧
      ¬Disjoint (hypercubicSquares L 2 (0, squareDirections)).2.links
        (hypercubicSquares L 2 r).2.links then (2 * (β r.2).re) ^ 2 / (21 * a) else 0) = 4 * w := by
    have h5 : ((∑ z : Fin 2 → ZMod L, if ((z, squareDirections) : PlaquetteIndex L 2) ≠
        (0, squareDirections) ∧ ¬Disjoint (hypercubicSquares L 2 (0, squareDirections)).2.links
          (hypercubicSquares L 2 (z, squareDirections)).2.links then w else 0 : ℝ) : ℂ) =
        ((4 * w : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Eq.trans ?_ (h1.trans ?_)
      · refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [h2, one_mul, Matrix.of_apply]
        split_ifs <;> simp
      · rw [Fin.sum_univ_two]
        simp only [Pi.zero_apply, Complex.cos_zero]
        push_cast
        ring
    rw [Fintype.sum_prod_type]
    simp_rw [h3, Finset.sum_singleton]
    exact Complex.ofReal_injective h5
  rw [glueballSecondOrder, h4, hw]
  by_cases ha : a = 0
  · simp [ha]
  field_simp
  ring

/-- **The mass of the glueball to the second order**: the energy at rest is
`E_0 + 3 a + (3 / 35) (2 Re β)² / a`, up to the third order. -/
theorem IsLinkBasis.IsGlueballBand.norm_mass_sub_le (hL : 5 ≤ L) (hK : 0 ≤ K) (hθ : 0 ≤ θ)
    (h : hb.IsGlueballBand β a θ K g Ψ E Φ t lam) :
    ‖glueballEnergy t 0 - ((E 0 + 3 * a + 3 / 35 * ((2 * (β squareDirections).re) ^ 2 / a) : ℝ) :
      ℂ)‖ ≤ dispersionConstant K * (θ ^ 3 / a ^ 2) := by
  have h1 := h.norm_glueballEnergy_sub_le (by omega) hK hθ (k := 0) (by simp)
  have h2 := h.diagonal_second (0, squareDirections)
  rw [h.diagonal_eq, glueballSecondOrder_square (by omega)] at h2
  have h3 : glueballEnergy t 0 - ((E 0 + 3 * a + 3 / 35 *
      ((2 * (β squareDirections).re) ^ 2 / a) : ℝ) : ℂ) =
      (glueballEnergy t 0 - ((bandCentre t : ℂ) - 2 *
        (glueballHopping (β squareDirections) a : ℂ) *
          (Complex.cos ((0 : Fin 2 → ℂ) 0) + Complex.cos ((0 : Fin 2 → ℂ) 1)))) +
      ((bandCentre t : ℂ) - ((E 0 + 3 * a + 29 / 105 *
        ((2 * (β squareDirections).re) ^ 2 / a) : ℝ) : ℂ)) := by
    have h4 : glueballHopping (β squareDirections) a =
        1 / 21 * ((2 * (β squareDirections).re) ^ 2 / a) := by
      rw [glueballHopping, mul_comm 21 a, ← div_div]
      ring
    rw [h4]
    simp only [Pi.zero_apply, Complex.cos_zero]
    push_cast
    ring
  have hy : 0 ≤ θ ^ 3 / a ^ 2 := by positivity
  have hD : 1 ≤ distanceSum 2 (1 / 8) := by
    refine le_trans (by simp) ((summable_distanceSum 2 (by norm_num)).le_tsum 0
      fun r _ ↦ by positivity)
  rw [h3]
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  rw [← add_mul, dispersionConstant]
  refine mul_le_mul_of_nonneg_right ?_ hy
  nlinarith [mul_le_mul_of_nonneg_left hD hK]

variable (hb) in
/-- **The dispersion relation of the glueball of `SU(2)` on the square lattice**, for the coupling
`β` of all plaquettes, the hopping matrix `t` in the basis `Φ_p`, and the energies `E`. The function
`ε = LGT.YangMills.glueballEnergy t` is the energy as a function of the momentum, `h` stands for
`(2 Re β)² / (21 a)`, and `m_0 = LGT.YangMills.bandCentre t`. -/
structure IsLinkBasis.IsSquareDispersion (β : ℂ) (a θ K' : ℝ) {m : ℕ} (E : Fin (m + 1) → ℝ)
    (Φ : PlaquetteIndex L 2 → ConfigL2 ((Fin 2 → ZMod L) × Fin 2) κ)
    (t : Matrix (PlaquetteIndex L 2) (PlaquetteIndex L 2) ℂ) : Prop where
  /-- `ε` is an entire function. -/
  differentiable : Differentiable ℂ (glueballEnergy t)
  /-- `ε(k)` is real for real `k`. -/
  im_eq_zero : ∀ k : Fin 2 → ℂ, (∀ μ, (k μ).im = 0) → (glueballEnergy t k).im = 0
  /-- `|ε(k) - (m_0 - 2 h (cos k_1 + cos k_2))| ≤ K' θ³ / a²` for `|Im k_1| + |Im k_2| ≤ 1 / 8`. -/
  norm_sub_le : ∀ k : Fin 2 → ℂ, ∑ μ, |(k μ).im| ≤ 1 / 8 →
    ‖glueballEnergy t k - ((bandCentre t : ℂ) - 2 * (((2 * β.re) ^ 2 / (21 * a) : ℝ) : ℂ) *
      (Complex.cos (k 0) + Complex.cos (k 1)))‖ ≤ K' * (θ ^ 3 / a ^ 2)
  /-- **The mass to the second order**:
  `|ε(0) - (E_0 + 3 a + (3 / 35) (2 Re β)² / a)| ≤ K' θ³ / a²`. -/
  norm_mass_sub_le : ‖glueballEnergy t 0 -
    ((E 0 + 3 * a + 3 / 35 * ((2 * β.re) ^ 2 / a) : ℝ) : ℂ)‖ ≤ K' * (θ ^ 3 / a ^ 2)
  /-- The plane waves are eigenvectors of the Hamiltonian with the eigenvalues `ε(k)`. -/
  planeWave : ∀ (χ : AddChar (Fin 2 → ZMod L) ℂ) (k : Fin 2 → ℂ),
    (∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ)) →
      ∀ x, ((∑ e, a * ev (x e) : ℝ) : ℂ) * (∑ y, χ y • Φ (y, squareDirections)) x +
        (∑ p : PlaquetteIndex L 2, hb.magneticOperator β (hypercubicSquares L 2 p).2.steps)
          (∑ y, χ y • Φ (y, squareDirections)) x =
            glueballEnergy t k * (∑ y, χ y • Φ (y, squareDirections)) x
  /-- At the momenta of the torus `ε(k)` is one of the energies `E_1, …, E_m`. -/
  exists_energy_eq : ∀ (χ : AddChar (Fin 2 → ZMod L) ℂ) (k : Fin 2 → ℂ),
    (∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ)) →
      ∃ j : Fin m, glueballEnergy t k = E j.succ
  /-- Every one of the energies `E_1, …, E_m` is `ε(k)` for a momentum `k` of the torus. -/
  exists_momentum : ∀ j : Fin m, ∃ (χ : AddChar (Fin 2 → ZMod L) ℂ) (k : Fin 2 → ℝ),
    (∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ)) ∧
      glueballEnergy t (fun μ ↦ k μ) = E j.succ
  /-- `ε(k) - ε(0)` is `2 h (2 - cos k_1 - cos k_2)` up to a relative error of the order `θ / a`, if
  `|Re β|` is of the order `θ`. -/
  abs_sub_zero_le : ∀ k : Fin 2 → ℝ, |(glueballEnergy t fun μ ↦ k μ).re - (glueballEnergy t 0).re -
    2 * ((2 * β.re) ^ 2 / (21 * a)) * (2 - Real.cos (k 0) - Real.cos (k 1))| ≤
      K' * (θ ^ 3 / a ^ 2) * (2 - Real.cos (k 0) - Real.cos (k 1))
  /-- **The minimum over the real momenta lies at `k = 0`**, and nowhere else modulo `2 π`. -/
  minimum : 21 * K' * θ ^ 3 < 8 * a * β.re ^ 2 → ∀ k : Fin 2 → ℝ,
    (glueballEnergy t 0).re ≤ (glueballEnergy t fun μ ↦ k μ).re ∧
      ((glueballEnergy t fun μ ↦ k μ).re = (glueballEnergy t 0).re → ∀ μ, Real.cos (k μ) = 1)
  /-- **The band is not flat**: `ε(0)` is the least of the energies `E_1, …, E_m`, and one of them
  is larger. -/
  exists_lt : 21 * K' * θ ^ 3 < 8 * a * β.re ^ 2 → ∃ i j : Fin m,
    glueballEnergy t 0 = E i.succ ∧ (∀ l : Fin m, E i.succ ≤ E l.succ) ∧ E i.succ < E j.succ

/-- The dispersion relation from the hopping matrix. -/
theorem IsLinkBasis.IsGlueballBand.isSquareDispersion {β : ℂ} (hL : 5 ≤ L) (hK : 0 ≤ K)
    (hθ : 0 ≤ θ) (ha : 0 < a) (h : hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam) :
    hb.IsSquareDispersion β a θ (dispersionConstant K) E Φ t := by
  have : Fact (1 < L) := ⟨by omega⟩
  have h1 : ∀ k : Fin 2 → ℂ, ∑ μ, |(k μ).im| ≤ 1 / 8 → _ :=
    fun k hk ↦ h.norm_glueballEnergy_sub_le' hL hK hθ hk
  have h2 := h.abs_energy_sub_le (by omega) hK hθ
  have h3 := h.norm_mass_sub_le hL hK hθ
  dsimp only [glueballHopping] at h1 h2
  exact
    { differentiable := differentiable_glueballEnergy
      im_eq_zero := fun k hk ↦ h.energy_im hk
      norm_sub_le := h1
      norm_mass_sub_le := h3
      planeWave := fun χ k hk ↦ h.energy_planeWave hk
      exists_energy_eq := fun χ k hk ↦ h.exists_energy_eq hk
      exists_momentum := h.exists_momentum
      abs_sub_zero_le := h2
      minimum := fun hs ↦ (h.exists_minimum hL hK hθ ha hs).1
      exists_lt := fun hs ↦ (h.exists_minimum hL hK hθ ha hs).2 }

end Band

/-- **The dispersion relation of the glueball of `SU(2)` on the square lattice.** There are an
orthonormal basis `b` of the functions of a link and constants `x₀, K, g > 0` and `K'` with the
following property. On the torus of period `L ≥ 5` and dimension two let `β` be the coupling of all
plaquettes, `0 < a`, `0 < θ ≤ x₀ a` and `|β| ≤ θ`, and let
`H = a Σ_e E_e² + Σ_p (β tr U_p + h.c.)`. Then there are the states `Ψ_0, …, Ψ_m` with the energies
`E_0, …, E_m`, and the basis `Φ_p` of the span of `Ψ_1, …, Ψ_m` with the hopping matrix `t`, as in
`LGT.YangMills.exists_glueball_hopping`, and the entire function
`ε = LGT.YangMills.glueballEnergy t` of `k ∈ ℂ²` has the properties listed in
`LGT.YangMills.IsLinkBasis.IsSquareDispersion`. In particular, with `h = (2 Re β)² / (21 a)` and a
real number `m_0`,

* `|ε(k) - (m_0 - 2 h (cos k_1 + cos k_2))| ≤ K' θ³ / a²` for `|Im k_1| + |Im k_2| ≤ 1 / 8`;
* `|ε(0) - (E_0 + 3 a + (3 / 35) (2 Re β)² / a)| ≤ K' θ³ / a²`, the mass to the second order;
* the energies `E_1, …, E_m` are the values of `ε` at the momenta of the torus;
* `|ε(k) - ε(0) - 2 h (2 - cos k_1 - cos k_2)| ≤ K' (θ³ / a²) (2 - cos k_1 - cos k_2)` for real `k`;
* if `21 K' θ³ < 8 a (Re β)²`, then the minimum of `ε` over the real momenta lies at `k = 0`, and
  nowhere else modulo `2 π`; so `ε(0)` is the least of the energies `E_1, …, E_m`, and these are not
  all equal. -/
theorem exists_glueball_dispersion_square
    (μ : Measure (specialUnitaryGroup (Fin 2) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin 2) ℂ) d) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin 2))} (hT : IsColourBasis T) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 2)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem_unitaryGroup T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin 2))),
      IsIrrepBasis R b ∧ ∃ x₀ K K' g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < g ∧
      ∀ {L : ℕ} [NeZero L] {β : ℂ} {a θ : ℝ} {m : ℕ},
        5 ≤ L → 0 < a → 0 < θ → θ ≤ x₀ * a → ‖β‖ ≤ θ →
        m = Fintype.card (PlaquetteIndex L 2) →
        ∃ (Ψ : Fin (m + 1) → ConfigL2 ((Fin 2 → ZMod L) × Fin 2) (Σ J, d J × d J))
          (E : Fin (m + 1) → ℝ)
          (Φ : PlaquetteIndex L 2 → ConfigL2 ((Fin 2 → ZMod L) × Fin 2) (Σ J, d J × d J))
          (t : Matrix (PlaquetteIndex L 2) (PlaquetteIndex L 2) ℂ) (lam : (Fin 2 → ZMod L) → ℂ),
          hb.IsGlueballBand (fun _ ↦ β) a θ K g Ψ E Φ t lam ∧
          hb.IsSquareDispersion β a θ K' E Φ t := by
  obtain ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, H⟩ := exists_glueball_hopping μ R hT 2
  refine ⟨b, C, o, hb, hR, x₀, K, dispersionConstant K, g, hx₀, hK, hg, ?_⟩
  intro L _ β a θ m hL ha hθ hθx hβ hm
  obtain ⟨Ψ, E, Φ, t, lam, h⟩ := H (β := fun _ ↦ β) hL ha hθ hθx (fun _ ↦ hβ) hm
  exact ⟨Ψ, E, Φ, t, lam, h, h.isSquareDispersion hL hK.le hθ.le ha⟩

end YangMills

end LGT

end
