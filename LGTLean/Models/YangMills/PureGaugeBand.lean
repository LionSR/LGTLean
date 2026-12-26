/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PureGaugeLevels
import LGTLean.Reduction.ConnectedLinks

/-!
# Isolated bands of the pure gauge theory at strong coupling

Let `H = a Σ_e E_e² + Σ_p (β_p tr U_p + h.c.)` be the Hamiltonian of the pure gauge theory of a
compact group of matrices on a finite lattice, without a cutoff of the links, on the gauge-invariant
states, with `|β_p| ≤ θ`. Let `a y` be a value of the electric energy `H₀ = a Σ_e E_e²` and let `Q`
be the projection on the states with this energy. For `θ ≤ x₀ a` there are operators `Z` and `k`
with `Z* Z = Q` and `H Z = Z k`, and

`|⟨φ, (k - (E + a y) Q) ψ⟩| ≤ K θ e^{-(N(A ∪ A') - N(A)) / 2} ‖φ‖ ‖ψ‖`

for states `φ`, `ψ` with flux on the links in `A` and in `A'`, respectively, where `N(A)` is the
least number of links of a connected set that contains `A`, and `|E - E_0| ≤ K θ³ / a²` for the
energy `E_0` of the ground state (`LGT.YangMills.exists_band_pureGauge`). The constants `x₀` and `K`
depend on the group, on `y` and on the number of plaquettes at a link, not on the size of the
lattice. The theorem also gives the matrix elements between the vectors `Z φ` and the states that the
operator of a plaquette creates from the ground state.

*Proof.* `LGT.PatternGap.exists_local_band`. The values of `Σ_e E_e²` near `y` are discrete,
uniformly in the number of the links (`LGT.exists_gap_sum`).
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap LGT.ProductVacuum
  LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {ι' : Type*} [Fintype ι'] {T : ι' → lieAlgebra D}
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {R : IrrepFamily G d}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)} {C ℓ : ι → ℝ} {o : Σ J, d J × d J} {c : ℝ}
  {M : ℕ}

/-- The bounded functions of the electric energy preserve the gauge-invariant states. -/
theorem mulOp_electric_mem_invariantLinks (hR : IsIrrepBasis R b)
    (hb : IsLinkBasis μ hD hU T b (fun x ↦ C x.1) o c) {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {Λ : Lattice V E} {a : ℝ} (g : ℝ → ℝ) (m : ℝ)
    (hg : ∀ x : E → Σ J, d J × d J, |g (∑ e, a * C (x e).1)| ≤ m)
    {ψ : ConfigL2 E (Σ J, d J × d J)} (hψ : ψ ∈ invariantLinks b Λ) :
    mulOp (fun x ↦ g (∑ e, a * C (x e).1)) m hg ψ ∈ invariantLinks b Λ := by
  refine mem_invariantLinks.2 fun u ↦ lp.ext (funext fun x ↦ ?_)
  have h1 := apply_eq_mul_of_forall_ne_zero (U := linksGaugeL2 b Λ u)
    (f := fun x : E → Σ J, d J × d J ↦ ((g (∑ e, a * C (x e).1) : ℝ) : ℂ))
    (g := fun x : E → Σ J, d J × d J ↦ ((g (∑ e, a * C (x e).1) : ℝ) : ℂ))
    (fun x y hxy ↦ by
      rw [linksGaugeL2_ketL2 hb] at hxy
      have h2 : ∀ e, (x e).1 = (y e).1 := fun e ↦ fst_eq_of_repr_leftRight_ne_zero hR _ _
        (Finset.prod_ne_zero_iff.1 hxy e (Finset.mem_univ _))
      simp only [h2]) (mulOp_apply _ m hg ψ) x
  rw [h1, mem_invariantLinks.1 hψ u, mulOp_apply]

/-- **An isolated band of the pure gauge theory at strong coupling.** Let `b` be an orthonormal
basis of matrix elements of the irreducible representations `J` of the compact group, with the
electric energies `C(J)`, `C(J) ≥ c > 0` for the nontrivial ones, finitely many below every bound.
For `y ≥ 0` there are `x₀, K > 0` that depend on the group, on `q` and on `y` only, with the
following property. On a finite lattice let the plaquettes have four steps, let at most `q` of them
contain a given link, let the initial vertices of the links of a plaquette be connected in a graph
`Γ` on the vertices, and let `0 < a`, `|β_p| ≤ θ ≤ x₀ a`, `0 < θ`. Let `Q` be the projection on the
functions supported on the configurations with `a Σ_e C(x_e) = a y`. Then there are operators `Z`,
`k` that preserve the gauge-invariant states and a number `E` such that, for
`H = a Σ_e E_e² + Σ_p (β_p tr U_p + h.c.)`,

* `Z* Z = Q`, `Z Q = Z`, `Q k = k = k Q` and `H Z = Z k`;
* `|E_0 - E| ≤ K θ³ / a²` for the lowest level `E_0` of `H` on the gauge-invariant states;
* `‖k - (E + a y) Q‖ ≤ K θ`;
* `|⟨φ, (k - (E + a y) Q) ψ⟩| ≤ K θ e^{-(N(A ∪ A') - N(A)) / 2} ‖φ‖ ‖ψ‖` if `φ` and `ψ` are
  supported on configurations with flux exactly on the links in `A` and in `A'`, respectively, where
  `N(A)` is the least number of links of a connected set that contains `A`;
* for such `φ` and `ψ` with the electric energy `a y`, `⟨φ, (k - (E + a y) Q) ψ⟩` is the second
  order of perturbation theory `LGT.PatternGap.secondForm` in the magnetic energy, up to
  `K (θ³ / a²) e^{-(N(A ∪ A') - N(A)) / 2} ‖φ‖ ‖ψ‖`;
* for a normalized eigenvector `Ω` of `H` with the eigenvalue `E_0` there is a number `ζ`,
  `1/2 ≤ |ζ| ≤ 1`, such that for the operator `B = z tr U_p + h.c.`, `|z| ≤ 1`, of a plaquette `p`
  and all `φ = Q φ` with flux exactly on the links in `A'`
  `|⟨Z φ, B Ω⟩ - ζ ⟨φ, B 1⟩| ≤ K (θ / a) e^{-N(p ∪ A') / 2} ‖φ‖`, where `1` is the state without
  flux. -/
theorem exists_band_pureGauge [Nonempty n] (hc : 0 < c) (hR : IsIrrepBasis R b)
    (hb : IsLinkBasis μ hD hU T b (fun x ↦ C x.1) o c) (hO : IsIrrepLabel b C ℓ o.1 c M)
    (ho : Subsingleton (d o.1)) (hfin : ∀ r, {k : Σ J, d J × d J | C k.1 ≤ r}.Finite) (q : ℕ)
    {y : ℝ} (hy : 0 ≤ y) :
    ∃ x₀ K : ℝ, 0 < x₀ ∧ 0 < K ∧ ∀ {V E P : Type*} [Fintype V] [DecidableEq V]
      [Fintype E] [DecidableEq E] [Fintype P] {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x}
      {β : P → ℂ} {a θ : ℝ} {Γ : SimpleGraph V}, (∀ p, (plaq p).2.steps.length = 4) →
      (∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ q) →
      (∀ p, (plaq p).2.links ∈ connectedLinks Λ Γ) → 0 < a → 0 < θ →
      θ ≤ x₀ * a → (∀ p, ‖β p‖ ≤ θ) →
      ∃ (Z k : ConfigL2 E (Σ J, d J × d J) →L[ℂ] ConfigL2 E (Σ J, d J × d J)) (E₁ : ℝ),
        star Z * Z = bandCut (fun x ↦ ∑ e, a * C (x e).1) (a * y) ∧
        Z * bandCut (fun x ↦ ∑ e, a * C (x e).1) (a * y) = Z ∧
        bandCut (fun x ↦ ∑ e, a * C (x e).1) (a * y) * k = k ∧
        k * bandCut (fun x ↦ ∑ e, a * C (x e).1) (a * y) = k ∧
        (∀ ψ ∈ invariantLinks b Λ, Z ψ ∈ invariantLinks b Λ) ∧
        (∀ ψ ∈ invariantLinks b Λ, k ψ ∈ invariantLinks b Λ) ∧
        (∀ ψ x, ((∑ e, a * C (x e).1 : ℝ) : ℂ) * Z ψ x +
          (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) (Z ψ) x = Z (k ψ) x) ∧
        |level (invariantLinks b Λ) (fun x ↦ ∑ e, a * C (x e).1)
          (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) 0 - E₁| ≤ K * (θ ^ 3 / a ^ 2) ∧
        ‖k - ((E₁ + a * y : ℝ) : ℂ) •
          bandCut (fun x : E → Σ J, d J × d J ↦ ∑ e, a * C (x e).1) (a * y)‖ ≤ K * θ ∧
        (∀ (A A' : Finset E) (φ ψ : ConfigL2 E (Σ J, d J × d J)),
          (∀ x, φ x ≠ 0 → excitedSites (fun _ ↦ o) x = A) →
          (∀ x, ψ x ≠ 0 → excitedSites (fun _ ↦ o) x = A') →
          ‖⟪φ, (k - ((E₁ + a * y : ℝ) : ℂ) •
              bandCut (fun x : E → Σ J, d J × d J ↦ ∑ e, a * C (x e).1) (a * y)) ψ⟫_ℂ‖ ≤
            K * θ * Real.exp (-(((coverSize (connectedLinks Λ Γ) (A ∪ A') : ℝ) -
              coverSize (connectedLinks Λ Γ) A) / 2)) * ‖φ‖ * ‖ψ‖) ∧
        (∀ (A A' : Finset E) (φ ψ : ConfigL2 E (Σ J, d J × d J)),
          (∀ x, φ x ≠ 0 → ∑ e, a * C (x e).1 = a * y ∧ excitedSites (fun _ ↦ o) x = A) →
          (∀ x, ψ x ≠ 0 → ∑ e, a * C (x e).1 = a * y ∧ excitedSites (fun _ ↦ o) x = A') →
          ‖⟪φ, (k - ((E₁ + a * y : ℝ) : ℂ) •
              bandCut (fun x : E → Σ J, d J × d J ↦ ∑ e, a * C (x e).1) (a * y)) ψ⟫_ℂ -
              secondForm (fun x ↦ ∑ e, a * C (x e).1) (a * y)
                (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) (fun _ ↦ o) φ ψ‖ ≤
            K * (θ ^ 3 / a ^ 2) * Real.exp (-(((coverSize (connectedLinks Λ Γ) (A ∪ A') : ℝ) -
              coverSize (connectedLinks Λ Γ) A) / 2)) * ‖φ‖ * ‖ψ‖) ∧
        ∀ Ω : ConfigL2 E (Σ J, d J × d J), ‖Ω‖ = 1 →
          (∀ x, ((∑ e, a * C (x e).1 : ℝ) : ℂ) * Ω x +
            (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) Ω x =
              level (invariantLinks b Λ) (fun x ↦ ∑ e, a * C (x e).1)
                (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) 0 * Ω x) →
          ∃ ζ : ℂ, 1 / 2 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 1 ∧ ∀ (p : P) (z : ℂ), ‖z‖ ≤ 1 →
            ∀ (A' : Finset E) (φ : ConfigL2 E (Σ J, d J × d J)),
              bandCut (fun x ↦ ∑ e, a * C (x e).1) (a * y) φ = φ →
              (∀ x, φ x ≠ 0 → excitedSites (fun _ ↦ o) x = A') →
              ‖⟪Z φ, hb.magneticOperator z (plaq p).2.steps Ω⟫_ℂ -
                  ζ * ⟪φ, hb.magneticOperator z (plaq p).2.steps (ketL2 fun _ ↦ o)⟫_ℂ‖ ≤
                K * (θ / a) * Real.exp (-((coverSize (connectedLinks Λ Γ)
                  ((plaq p).2.links ∪ A') : ℝ) / 2)) * ‖φ‖ := by
  obtain ⟨a₀, K₀, K₃, ha₀, hK₀, hK₃, H⟩ := exists_local_band (κ₀ := 1) one_pos
  have hCc : ∀ k : Σ J, d J × d J, C k.1 = 0 ∨ c ≤ C k.1 := fun k ↦ by
    by_cases h : k = o
    · left; rw [h]; exact hb.ev_vacuum
    · exact .inr (hb.le_ev k h)
  obtain ⟨δ, hδ, hgap⟩ := exists_gap_sum (C := fun k : Σ J, d J × d J ↦ C k.1) hc hCc hfin y
  set K₁ : ℝ := plaquetteFamilySize (Fintype.card n) M q c with hK₁
  have hK₁0 : 0 < K₁ := plaquetteFamilySize_pos Fintype.card_pos hc
  set S : ℝ := 16 * ((y + c / 4) / (c / 4) * ((1 + (y + c / 4) / δ) * (K₀ * K₁))) with hS
  have hS0 : 0 < S := by positivity
  set w := plaquetteStrength (Fintype.card n) M c with hw
  have hw0 : 0 < w := by
    have : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
    rw [hw, plaquetteStrength]
    positivity
  set K₂ : ℝ := K₁ * (11 * ((y + c / 4) / (c / 4) * (1 + (y + c / 4) / δ)) * K₀ *
    (Real.exp 4 * (w * (c / 4))) + 1) with hK₂
  set K₄ : ℝ := K₃ * ((y + c / 4) * (((y + c / 4) / (c / 4) * (1 + (y + c / 4) / δ)) ^ 2 *
    K₁ ^ 3)) + c / 4 * K₁ ^ 3 with hK₄
  have hK₄0 : 0 < K₄ := by positivity
  set K : ℝ := 4 * ((y + c / 4) * (K₀ * K₁)) + K₄ + K₂ with hK
  refine ⟨min (a₀ / K₁) S⁻¹, K, by positivity, by positivity, ?_⟩
  intro V E P _ _ _ _ _ Λ plaq β a θ Γ h4 hq hΓ ha hθ hθx hβ
  obtain ⟨𝒞, Vt, v, hh, h𝒞, hloc, h𝒞𝒮, hinv, hV, hVsa, hW, hVs, hplaq⟩ := exists_family_pureGauge
    (𝒮 := connectedLinks Λ Γ) hc hR hb hO ho h4 hq ha hθ.le hβ union_mem_connectedLinks hΓ
  have hθa : 0 < θ / a := by positivity
  have hθa' : θ / a ≤ min (a₀ / K₁) S⁻¹ := (div_le_iff₀ ha).2 hθx
  have hsmall : K₁ * (θ / a) ≤ a₀ := by
    calc K₁ * (θ / a) ≤ K₁ * (a₀ / K₁) :=
          mul_le_mul_of_nonneg_left (hθa'.trans (min_le_left _ _)) hK₁0.le
      _ = a₀ := by field_simp
  have hS1 : 16 * ((a * y + a * c / 4) / (a * c / 4) *
      ((1 + (a * y + a * c / 4) / (a * δ)) * (K₀ * (K₁ * (θ / a))))) ≤ 1 := by
    have h1 : (a * y + a * c / 4) / (a * c / 4) = (y + c / 4) / (c / 4) := by field_simp
    have h2 : (a * y + a * c / 4) / (a * δ) = (y + c / 4) / δ := by field_simp
    calc _ = S * (θ / a) := by rw [h1, h2, hS]; ring
      _ ≤ S * S⁻¹ := mul_le_mul_of_nonneg_left (hθa'.trans (min_le_right _ _)) hS0.le
      _ = 1 := mul_inv_cancel₀ hS0.ne'
  have hsumE : ∀ x : E → Σ J, d J × d J, ∑ i : E × Bool, splitEnergy C ℓ a i x = a * y ∨
      a * δ ≤ |∑ i : E × Bool, splitEnergy C ℓ a i x - a * y| := fun x ↦ by
    rw [sum_splitEnergy, ← Finset.mul_sum, ← mul_sub, abs_mul, abs_of_pos ha]
    rcases hgap x with h | h
    · exact .inl (by rw [h])
    · exact .inr (mul_le_mul_of_nonneg_left h ha.le)
  obtain ⟨Z, k, E₁, h1, h2, h3, h3', h5, h6, h7, h8, h9, h10, h10', h11⟩ :=
    H (h := splitEnergy C ℓ a) (by positivity : 0 < a * c / 4) hh
      (fun i ↦ Finset.singleton_nonempty _)
      (fun i x y hxy ↦ by
        rw [splitEnergy, splitEnergy, hxy i.1 (Finset.mem_singleton_self _)])
      h𝒞 hloc union_mem_connectedLinks h𝒞𝒮 hV hVsa hW (by positivity) hsmall (p := fun _ ↦ o)
      (F := invariantLinks b Λ) (ε₀ := a * y) (δ := a * δ) (splitEnergy_vacuum hO)
      isClosed_invariantLinks (ketL2_vacuum_mem_invariantLinks hb) hinv
      (fun g m hg ψ hψ ↦ by
        simp only [sum_splitEnergy] at hg ⊢
        exact mulOp_electric_mem_invariantLinks hR hb g m hg hψ)
      (by positivity) (by positivity) hsumE hS1 (2 * (Fintype.card n : ℝ) ^ 5) (by positivity)
  simp only [hVs, sum_splitEnergy] at h1 h2 h3 h3' h7 h8 h9 h10 h10' h11
  have hKθ' : K * θ = 4 * ((y + c / 4) * (K₀ * K₁)) * θ + (K₄ * θ + K₂ * θ) := by
    rw [hK]; ring
  have hθ₁ : 0 ≤ K₄ * θ + K₂ * θ := by positivity
  have hθ₂ : 0 ≤ 4 * ((y + c / 4) * (K₀ * K₁)) * θ := by positivity
  have hKθ : 4 * ((a * y + a * c / 4) * (K₀ * (K₁ * (θ / a)))) ≤ K * θ := by
    have h : 4 * ((a * y + a * c / 4) * (K₀ * (K₁ * (θ / a)))) =
        4 * ((y + c / 4) * (K₀ * K₁)) * θ := by field_simp
    rw [h, hKθ']
    exact le_add_of_nonneg_right hθ₁
  have hK₄K : K₄ ≤ K := by
    have : 0 ≤ 4 * ((y + c / 4) * (K₀ * K₁)) := by positivity
    have : 0 ≤ K₂ := by positivity
    rw [hK]
    linarith
  refine ⟨Z, k, E₁, h1, h2, h3, h3', h5, h6, h7, h8.trans ?_, h9.trans hKθ,
    fun A A' φ ψ hφ hψ ↦ (h10 A A' φ ψ hφ hψ).trans ?_,
    fun A A' φ ψ hφ hψ ↦ (h10' A A' φ ψ hφ hψ).trans ?_, fun Ω hΩ hΩe ↦ ?_⟩
  · have h : a * c / 4 * (K₁ * (θ / a)) ^ 3 = c / 4 * K₁ ^ 3 * (θ ^ 3 / a ^ 2) := by field_simp
    rw [h]
    have h' : c / 4 * K₁ ^ 3 ≤ K₄ := by
      rw [hK₄]
      exact le_add_of_nonneg_left (by positivity)
    exact mul_le_mul_of_nonneg_right (h'.trans hK₄K) (by positivity)
  · have h : ∀ t : ℝ, 1 / 2 * t = t / 2 := fun t ↦ by ring
    rw [h]
    gcongr
  · have h : ∀ t : ℝ, 1 / 2 * t = t / 2 := fun t ↦ by ring
    rw [h]
    have h12 : K₃ * ((a * y + a * c / 4) * (((a * y + a * c / 4) / (a * c / 4) *
        (1 + (a * y + a * c / 4) / (a * δ))) ^ 2 * (K₁ * (θ / a)) ^ 3)) ≤
          K * (θ ^ 3 / a ^ 2) := by
      have h13 : (a * y + a * c / 4) / (a * c / 4) = (y + c / 4) / (c / 4) := by field_simp
      have h14 : (a * y + a * c / 4) / (a * δ) = (y + c / 4) / δ := by field_simp
      have h15 : K₃ * ((a * y + a * c / 4) * (((y + c / 4) / (c / 4) *
          (1 + (y + c / 4) / δ)) ^ 2 * (K₁ * (θ / a)) ^ 3)) =
          K₃ * ((y + c / 4) * (((y + c / 4) / (c / 4) * (1 + (y + c / 4) / δ)) ^ 2 * K₁ ^ 3)) *
            (θ ^ 3 / a ^ 2) := by field_simp
      rw [h13, h14, h15]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hK₄K) (by positivity)
      rw [hK₄]
      exact le_add_of_nonneg_right (by positivity)
    gcongr
  · -- the created states
    obtain ⟨ζ, hζ, hζ', H'⟩ := h11 (fun x hx ↦ funext fun e ↦ eq_vacuum_of_label_eq_zero hc hO ho
      ((mul_eq_zero.1 (hx (e, true) : a * ℓ (x e).1 = 0)).resolve_left ha.ne')) Ω hΩ hΩe
    refine ⟨ζ, hζ, hζ', fun p z hz A' φ hQφ hφ ↦ ?_⟩
    obtain ⟨hpm, hpc⟩ := hplaq p z
    have h12 : ‖hb.magneticOperator z (plaq p).2.steps‖ ≤ 2 * (Fintype.card n : ℝ) ^ 5 := by
      refine (hb.norm_magneticOperator_le _ _).trans ?_
      rw [h4 p]
      calc _ ≤ 2 * 1 * (Fintype.card n : ℝ) ^ 5 := by gcongr
        _ = _ := by ring
    have hne : (plaq p).2.links.Nonempty := by
      obtain ⟨t, ht⟩ := List.exists_mem_of_length_pos (by rw [h4 p]; norm_num :
        0 < (plaq p).2.steps.length)
      exact ⟨t.1, (Lattice.Path.mem_links_iff _).2 (List.mem_map_of_mem (f := Prod.fst) ht)⟩
    have hcard : ((plaq p).2.links.card : ℝ) ≤ 4 := by
      exact_mod_cast (Lattice.Path.card_links_le_length _).trans
        (by rw [← h4 p, Lattice.Path.length_steps])
    refine (H' _ hne (hΓ p) _ hpm (hb.isSelfAdjoint_magneticOperator _ _) h12 _ (by positivity) hpc
      A' φ hQφ hφ).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h13 : (a * y + a * c / 4) / (a * c / 4) = (y + c / 4) / (c / 4) := by field_simp
    have h14 : (a * y + a * c / 4) / (a * δ) = (y + c / 4) / δ := by field_simp
    have h15 : w * (‖z‖ / a) * (a * c / 4) ≤ w * (c / 4) := by
      calc _ = ‖z‖ * (w * (c / 4)) := by field_simp
        _ ≤ 1 * (w * (c / 4)) := by gcongr
        _ = _ := one_mul _
    have h16 : K₂ ≤ K := by
      rw [hK]
      exact le_add_of_nonneg_left (by positivity)
    have h17 : ∀ t : ℝ, 1 / 2 * t = t / 2 := fun t ↦ by ring
    rw [h13, h14, h17, one_mul]
    set Eν := Real.exp (-((coverSize (connectedLinks Λ Γ)
      ((plaq p).2.links ∪ A') : ℝ) / 2)) with hEν
    calc _ ≤ K₁ * (θ / a) * Eν * (11 * ((y + c / 4) / (c / 4) * (1 + (y + c / 4) / δ)) * K₀ *
          (Real.exp 4 * (w * (c / 4))) + 1) := by gcongr
      _ = K₂ * (θ / a) * Eν := by rw [hK₂]; ring
      _ ≤ _ := by gcongr

end YangMills

end LGT

end
