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

with a constant that does not depend on the volume. So the energies of the band are not all equal if
`θ / a` is small compared with `(Re β / θ)²`, and the energy grows from the momentum zero up to the
error of the third order.

The estimates are those of the hopping matrix (`LGT.YangMills.exists_glueball_hopping`), summed over
the torus. What is not shown: that the minimum of `ε` lies exactly at `k = 0`. The terms of the
third order could move it, by a momentum of at most the order `(θ / a)^{1/2}` if `|Re β|` is of the
order `θ`, since it is not shown that `ε` is an even function. A comparison of the functions `ε` of two volumes is not made either.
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
    (c := 1 / 4) hL (by norm_num) (fun i j ↦ ?_) (hk.trans (by norm_num)) squareDirections
  · rw [Fin.sum_univ_two] at h1
    have h2 : (1 / 4 / 2 : ℝ) = 1 / 8 := by norm_num
    rw [h2] at h1
    refine (le_of_eq ?_).trans (h1.trans (le_of_eq (by ring)))
    congr 1
    rw [glueballEnergy]
    push_cast
    ring
  · obtain ⟨x, q⟩ := i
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

/-- **The energy grows away from the momentum zero**, up to the third order. -/
theorem IsLinkBasis.IsGlueballBand.le_energy_sub (hL : 3 ≤ L) (hK : 0 ≤ K) (hθ : 0 ≤ θ)
    (h : hb.IsGlueballBand β a θ K g Ψ E Φ t lam) (k : Fin 2 → ℝ) :
    2 * glueballHopping (β squareDirections) a * (2 - Real.cos (k 0) - Real.cos (k 1)) -
        2 * (K * distanceSum 2 (1 / 8) * (θ ^ 3 / a ^ 2)) ≤
      (glueballEnergy t fun μ ↦ k μ).re - (glueballEnergy t 0).re := by
  have key : ∀ k : Fin 2 → ℝ, |(glueballEnergy t fun μ ↦ k μ).re - (bandCentre t -
      2 * glueballHopping (β squareDirections) a * (Real.cos (k 0) + Real.cos (k 1)))| ≤
        K * distanceSum 2 (1 / 8) * (θ ^ 3 / a ^ 2) := fun k ↦ by
    have h1 := h.norm_glueballEnergy_sub_le hL hK hθ (k := fun μ ↦ k μ) (by simp)
    refine (le_of_eq ?_).trans ((Complex.abs_re_le_norm _).trans h1)
    rw [← Complex.ofReal_cos, ← Complex.ofReal_cos, Complex.sub_re]
    congr 2
    norm_cast
  have h1 := abs_le.1 (key k)
  have h2 := abs_le.1 (key 0)
  have h3 : (fun μ ↦ (((0 : Fin 2 → ℝ) μ : ℝ) : ℂ)) = (0 : Fin 2 → ℂ) := by
    funext μ
    simp
  rw [h3, Pi.zero_apply, Pi.zero_apply, Real.cos_zero] at h2
  linarith [h1.1, h2.2]

/-- **The band is not flat**: two of its energies differ by at least `4 (2 Re β)² / (21 a)`, up to
the third order. -/
theorem IsLinkBasis.IsGlueballBand.exists_le_energy_sub (hL : 5 ≤ L) (hK : 0 ≤ K) (hθ : 0 ≤ θ)
    (ha : 0 < a) (h : hb.IsGlueballBand β a θ K g Ψ E Φ t lam) :
    ∃ i j : Fin m, 4 * glueballHopping (β squareDirections) a -
      2 * (K * distanceSum 2 (1 / 8) * (θ ^ 3 / a ^ 2)) ≤ E j.succ - E i.succ := by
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
  refine ⟨i, j, ?_⟩
  have h2 := h.le_energy_sub (by omega) hK hθ fun _ ↦ k
  rw [hj, hi, Complex.ofReal_re, Complex.ofReal_re] at h2
  have h3 : 0 ≤ glueballHopping (β squareDirections) a := by
    rw [glueballHopping]
    positivity
  nlinarith

end Band

/-- **The dispersion relation of the glueball of `SU(2)` on the square lattice.** There are an
orthonormal basis `b` of the functions of a link and constants `x₀, K, g > 0` and `K'` with the
following property. On the torus of period `L ≥ 5` and dimension two let `β` be the coupling of all
plaquettes, `0 < a`, `0 < θ ≤ x₀ a` and `|β| ≤ θ`, and let `H = a Σ_e E_e² + Σ_p (β tr U_p + h.c.)`. Then there
are the states `Ψ_0, …, Ψ_m` with the energies `E_0, …, E_m`, and the basis `Φ_p` of the span of
`Ψ_1, …, Ψ_m` with the hopping matrix `t`, as in `LGT.YangMills.exists_glueball_hopping`, and the
entire function `ε = LGT.YangMills.glueballEnergy t` of `k ∈ ℂ²` satisfies, with
`h = (2 Re β)² / (21 a)` and the real number `m_0 = LGT.YangMills.bandCentre t`,

* `ε(k)` is real for real `k`, and `|m_0 - (E_0 + 3 a)| ≤ K θ`;
* `|ε(k) - (m_0 - 2 h (cos k_1 + cos k_2))| ≤ K' θ³ / a²` for `|Im k_1| + |Im k_2| ≤ 1 / 8`;
* at a momentum of the torus the plane wave of the states `Φ_p` is an eigenvector of `H` with the
  eigenvalue `ε(k)`, and `ε(k)` is one of the energies `E_1, …, E_m`;
* `ε(k) - ε(0) ≥ 2 h (2 - cos k_1 - cos k_2) - 2 K' θ³ / a²` for real `k`;
* if `21 K' θ³ < 8 a (Re β)²`, then the energies `E_1, …, E_m` are not all equal. -/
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
          Differentiable ℂ (glueballEnergy t) ∧
          (∀ k, (∀ μ, (k μ).im = 0) → (glueballEnergy t k).im = 0) ∧
          |bandCentre t - (E 0 + 3 * a)| ≤ K * θ ∧
          (∀ k, ∑ μ, |(k μ).im| ≤ 1 / 8 → ‖glueballEnergy t k - ((bandCentre t : ℂ) -
            2 * (((2 * β.re) ^ 2 / (21 * a) : ℝ) : ℂ) *
              (Complex.cos (k 0) + Complex.cos (k 1)))‖ ≤ K' * (θ ^ 3 / a ^ 2)) ∧
          (∀ (χ : AddChar (Fin 2 → ZMod L) ℂ) (k : Fin 2 → ℂ),
            (∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ)) →
            (∀ x, ((∑ e, a * C (x e).1 : ℝ) : ℂ) * (∑ y, χ y • Φ (y, squareDirections)) x +
              (∑ p : PlaquetteIndex L 2, hb.magneticOperator β (hypercubicSquares L 2 p).2.steps)
                (∑ y, χ y • Φ (y, squareDirections)) x =
                  glueballEnergy t k * (∑ y, χ y • Φ (y, squareDirections)) x) ∧
            ∃ j : Fin m, glueballEnergy t k = E j.succ) ∧
          (∀ k : Fin 2 → ℝ, 2 * ((2 * β.re) ^ 2 / (21 * a)) *
              (2 - Real.cos (k 0) - Real.cos (k 1)) - 2 * (K' * (θ ^ 3 / a ^ 2)) ≤
            (glueballEnergy t fun μ ↦ k μ).re - (glueballEnergy t 0).re) ∧
          (21 * K' * θ ^ 3 < 8 * a * β.re ^ 2 → ∃ i j : Fin m, E i.succ < E j.succ) := by
  obtain ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, H⟩ := exists_glueball_hopping μ R hT 2
  refine ⟨b, C, o, hb, hR, x₀, K, K * distanceSum 2 (1 / 8), g, hx₀, hK, hg, ?_⟩
  intro L _ β a θ m hL ha hθ hθx hβ hm
  obtain ⟨Ψ, E, Φ, t, lam, h⟩ := H (β := fun _ ↦ β) hL ha hθ hθx (fun _ ↦ hβ) hm
  refine ⟨Ψ, E, Φ, t, lam, h, differentiable_glueballEnergy, fun k hk ↦ h.energy_im hk,
    h.abs_bandCentre_sub_le, fun k hk ↦ h.norm_glueballEnergy_sub_le (by omega) hK.le hθ.le hk,
    fun χ k hk ↦ ⟨h.energy_planeWave hk, h.exists_energy_eq hk⟩,
    h.le_energy_sub (by omega) hK.le hθ.le, fun hs ↦ ?_⟩
  obtain ⟨i, j, hij⟩ := h.exists_le_energy_sub hL hK.le hθ.le ha
  refine ⟨i, j, ?_⟩
  have h1 : 0 < 4 * glueballHopping β a -
      2 * (K * distanceSum 2 (1 / 8) * (θ ^ 3 / a ^ 2)) := by
    have h2 : 4 * glueballHopping β a - 2 * (K * distanceSum 2 (1 / 8) * (θ ^ 3 / a ^ 2)) =
        2 / (21 * a ^ 2) * (8 * a * β.re ^ 2 - 21 * (K * distanceSum 2 (1 / 8)) * θ ^ 3) := by
      rw [glueballHopping]
      field_simp
      ring
    rw [h2]
    exact mul_pos (by positivity) (sub_pos.2 hs)
  linarith

end YangMills

end LGT

end
