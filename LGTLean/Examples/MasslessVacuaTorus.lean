/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MasslessVacua
import LGTLean.Examples.PatternTorus
import LGTLean.Models.YangMills.WilsonLoopAreaLaw

/-!
# Two vacua and a gap for lattice gauge theory with massless quarks

The Kogut–Susskind Hamiltonian of `SU(N)`, `N ≥ 3`, with one species of massless fermions on the
hypercubic torus `(ℤ/L)^D`, without a truncation of the links:

`H = a ∑_e E_e² + ∑_e t_e (ψ†_x U_e ψ_y + h.c.) + ∑_p β_p (tr U_p + h.c.)`, `|t_e| = θ`,
`|β_p| ≤ K θ`.

`LGT.YangMills.exists_hasTwoVacua_torus`, a special case of
`LGT.YangMills.IsQuarkLinkBasis.exists_hasTwoVacua_specialUnitary` for all lattices with two
colours: **for `N ≥ 3`,
`D ≥ 1`, `K ≥ 1` and `0 < ε < 1` there are `x₀ > 0` and `L₀` such that for `θ ≤ x₀ a` and all even
`L ≥ L₀` there are exactly two low energies on the gauge-invariant states.** With `j = θ²/(a C_F)`,
`C_F = (N² - 1)/(2 N)`, and `J = N j`,

* their distance is at most `6 (D + 1) L^D e^{-L^D/2} j`, and all other energies are at least
  `(1 - ε) 2 D J` above the lower one: a gap of the order `t²/a` that does not depend on `L`,
  although the mass is zero. `2 D J` is the energy of one vertex that is changed from empty to full
  or back, in the second order of perturbation theory;
* in all states of the span of the two eigenvectors the mean of `E_e²` is at most `ε` for every
  link;
* **the span has one orthonormal basis `φ_A`, `φ_B` that shows the staggered density at all
  vertices**: `⟨φ_A, n_v φ_A⟩ / N` is at least `1 - ε` on the even and at most `ε` on the odd
  vertices, conversely for `φ_B`, and the matrix elements of `n_v / N` between the two are at most
  `ε`. The density breaks the charge conjugation;
* for every single vertex there is also an orthonormal basis in which the density is diagonal, with
  two values `m` and `1 - m` at a distance of at least `1 - ε`.

The coefficients `t_e` are real with any signs, the staggered signs included. The parameters are
those of strong coupling at a fixed lattice spacing: `a = g²/2` is large compared to the hopping
amplitude and to `β_p`, which is `1/(2 g²)` in the usual units. The theorem says nothing on the
continuum limit.

*Proof.* Two local Schrieffer–Wolff steps remove the flux and give the energy `J = N j` of a link
with equal ends (`LGT.YangMills.MatterSites.IsQuarkModel.exists_wall_form_of_le`). The energy of
these walls has two ground states, and the local terms that remain can neither distinguish nor
connect them, by the charge conjugation, so that the gap is stable
(`LGT.PatternGap.exists_isGappedGroundSpaceOn`). The unitary operator is quasi-local, and the
statements return to `H` (`LGT.YangMills.IsLinkBasis.exists_vacua_of_isQuarkModel`).
-/

open Filter ManyBody MeasureTheory Topology LGT.FluxTail LGT.LocalCutoff LGT.PatternGap
  LGT.ProductVacuum
open Matrix (specialUnitaryGroup)
open scoped lp InnerProductSpace TensorProduct

noncomputable section

namespace LGT

namespace FluxTail

/-- A smaller gap and a larger splitting. -/
theorem IsGappedGroundSpaceOn.mono {X ι : Type*} {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    {K : Submodule ℂ ℓ²(X, ℂ)} {Ψ : ι → ℓ²(X, ℂ)} {E : ι → ℝ} {E₀ δ δ' Δ Δ' : ℝ}
    (h : IsGappedGroundSpaceOn K d T Ψ E E₀ δ Δ) (hδ : δ ≤ δ') (hΔ : Δ' ≤ Δ) :
    IsGappedGroundSpaceOn K d T Ψ E E₀ δ' Δ' where
  mem := h.mem
  orthonormal := h.orthonormal
  eigen := h.eigen
  le_energy := h.le_energy
  energy_le j := (h.energy_le j).trans (by linarith)
  gap y hy hfin h0 := (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans
    (h.gap y hy hfin h0)

/-- Orthonormal vectors in the span of as many orthonormal vectors have the same span. -/
theorem span_eq_of_orthonormal {X ι : Type*} [Finite ι] {Ψ φ : ι → ℓ²(X, ℂ)}
    (hΨ : Orthonormal ℂ Ψ) (hφ : Orthonormal ℂ φ)
    (h : ∀ i, φ i ∈ Submodule.span ℂ (Set.range Ψ)) :
    Submodule.span ℂ (Set.range φ) = Submodule.span ℂ (Set.range Ψ) := by
  have := Fintype.ofFinite ι
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range Ψ)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range Ψ)
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact h i
  · rw [finrank_span_eq_card hΨ.linearIndependent, finrank_span_eq_card hφ.linearIndependent]

end FluxTail

namespace YangMills

open MatterSites RepFunctions GaugeSystem

/-- The choice of the size `w` of the local terms for a given precision `ε`. -/
private theorem exists_size {B w₀ C R ε : ℝ} (hB : 0 ≤ B) (hw₀ : 0 < w₀) (hC : 0 < C) (hR : 5 ≤ R)
    (hε : 0 < ε) (hε1 : ε < 1) : ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 2 ∧ w ≤ w₀ ∧ B * w ≤ 1 / 2 ∧ B * w ≤ ε ∧
      (B + 12) * w ≤ ε ∧
      ∀ y τ ρ Δ j : ℝ, 0 ≤ y → y ≤ w → 0 ≤ τ → τ ≤ w → ρ = Real.exp (1 * 3) * (B * w + 3 * y) →
        2 ≤ Δ → 0 ≤ j → j ≤ 1 / C →
        4 * ((2 * (1 + ρ * 3 / 1) * w + y) / ((1 - B * w) * Δ) + ρ + 24 * τ) ≤ ε ∧
        9 * (ρ * j) + 1100 * τ * Real.exp (R * 3) * (3 * (ρ * j) / (R - 4) + C / 4) ≤ ε := by
  set e := Real.exp (1 * 3) with he
  have he0 : 0 < e := Real.exp_pos _
  set g := Real.exp (R * 3) with hg
  have hg0 : 0 < g := Real.exp_pos _
  set q := e * (B + 3) with hq
  have hq0 : 0 ≤ q := by positivity
  set Q := 12 + 2 * B + q + 4 * (33 + q) + (9 * (q / C) + 1100 * g * (3 / C + C / 4)) with hQ
  have hs0 : 0 ≤ 9 * (q / C) + 1100 * g * (3 / C + C / 4) := by positivity
  have hQ0 : 0 < Q := by positivity
  set w := min w₀ (ε / Q) with hw
  have hw0 : 0 < w := lt_min hw₀ (div_pos hε hQ0)
  have hwQ : Q * w ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ hQ0).1 (min_le_right _ _)
  have hle : ∀ x, x ≤ Q → x * w ≤ ε := fun x hx ↦
    (mul_le_mul_of_nonneg_right hx hw0.le).trans hwQ
  have h1 := hle 2 (by rw [hQ]; linarith)
  have h2 := hle (2 * B) (by rw [hQ]; linarith)
  have h3 := hle B (by rw [hQ]; linarith)
  have h4 := hle q (by rw [hQ]; linarith)
  have h5 := hle (4 * (33 + q)) (by rw [hQ]; linarith)
  have h6 := hle (9 * (q / C) + 1100 * g * (3 / C + C / 4)) (by rw [hQ]; linarith)
  refine ⟨w, hw0, by linarith, min_le_left _ _, by linarith, h3, hle _ (by rw [hQ]; linarith), ?_⟩
  intro y τ ρ Δ j hy0 hy hτ0 hτ hρ hΔ hj0 hj
  have hBw : B * w ≤ 1 / 2 := by linarith
  have hρq : ρ ≤ q * w := by
    rw [hρ, hq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) he0.le
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hρ1 : ρ ≤ 1 := by linarith
  constructor
  · have h7 : 1 ≤ (1 - B * w) * Δ := by nlinarith
    have h8 : (2 * (1 + ρ * 3 / 1) * w + y) / ((1 - B * w) * Δ) ≤ 9 * w := by
      refine (div_le_self (by positivity) h7).trans ?_
      nlinarith
    nlinarith
  · have h7 : ρ * j ≤ q * w * (1 / C) := mul_le_mul hρq hj hj0 (by positivity)
    have h8 : ρ * j ≤ 1 / C := by
      calc ρ * j ≤ 1 * (1 / C) := mul_le_mul hρ1 hj hj0 zero_le_one
        _ = _ := one_mul _
    have h9 : 3 * (ρ * j) / (R - 4) ≤ 3 / C := by
      refine (div_le_self (by positivity) (by linarith)).trans ?_
      calc 3 * (ρ * j) ≤ 3 * (1 / C) := by linarith
        _ = _ := by ring
    have h10 : 0 ≤ 3 * (ρ * j) / (R - 4) + C / 4 :=
      add_nonneg (div_nonneg (by positivity) (by linarith)) (by positivity)
    calc 9 * (ρ * j) + 1100 * τ * g * (3 * (ρ * j) / (R - 4) + C / 4)
        ≤ 9 * (q * w * (1 / C)) + 1100 * w * g * (3 / C + C / 4) := by gcongr
      _ = (9 * (q / C) + 1100 * g * (3 / C + C / 4)) * w := by ring
      _ ≤ ε := h6

/-- `6 q n e^{-n/2}` tends to zero. -/
theorem exists_volume (q : ℕ) {w : ℝ} (hw : 0 < w) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 6 * (q * n : ℝ) * Real.exp (-(1 / 2 * n)) ≤ w := by
  have h1 : Tendsto (fun x : ℝ ↦ x ^ 1 * Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 : Tendsto (fun n : ℕ ↦ 1 / 2 * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have h3 := (h1.comp h2).const_mul (12 * (q : ℝ))
  rw [mul_zero] at h3
  obtain ⟨n₀, h⟩ := eventually_atTop.1 (h3.eventually (gt_mem_nhds hw))
  refine ⟨n₀, fun n hn ↦ le_trans (le_of_eq ?_) (h n hn).le⟩
  change _ = 12 * (q : ℝ) * ((1 / 2 * (n : ℝ)) ^ 1 * Real.exp (-(1 / 2 * n)))
  ring

/-- The two parts of the electric energy commute with every operator that commutes with the Casimir
operator and with the labels. -/
theorem commute_splitEnergy_of_commute {G : Type*} [Group G] {n : Type*} [Fintype n]
    [DecidableEq n] {D : G →* Matrix n n ℂ} {ι κ E : Type*} [Fintype ι] {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev u₀ : κ → ℝ} (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
    {X : Module.End ℂ (Space D)} (hX : Commute X (casimir T))
    (hX' : Commute X (b.constr ℂ fun k ↦ (u₀ k : ℂ) • b k)) (a : E → ℝ) (f : Bool) (e : E) :
    Commute X (diagonalEnd b fun k ↦ (splitEnergy a ev u₀ f e k : ℂ)) := by
  set A : Module.End ℂ (Space D) := b.constr ℂ fun k ↦ (u₀ k : ℂ) • b k with hA
  have hAb : ∀ k, A (b k) = (u₀ k : ℂ) • b k := fun k ↦ b.constr_basis ℂ _ k
  have h1 : diagonalEnd b (fun k ↦ (splitEnergy a ev u₀ f e k : ℂ)) =
      if f then (a e : ℂ) • A else (a e : ℂ) • (casimir T - A) := b.ext fun k ↦ by
    rw [diagonalEnd_basis]
    cases f
    · change ((a e * (ev k - u₀ k) : ℝ) : ℂ) • b k = (a e : ℂ) • (casimir T (b k) - A (b k))
      rw [hev, hAb, ← sub_smul, smul_smul]
      push_cast
      rfl
    · change ((a e * u₀ k : ℝ) : ℂ) • b k = (a e : ℂ) • A (b k)
      rw [hAb, smul_smul]
      push_cast
      rfl
  rw [h1]
  cases f
  exacts [(hX.sub_right hX').smul_right _, hX'.smul_right _]

/-- The bounds of the couplings. -/
theorem coupling_bounds {c W w Δ₀ a θ : ℝ} (hc : 0 < c) (hW : 0 < W) (hΔ₀ : 2 ≤ Δ₀)
    (ha : 0 < a) (hθ : 0 < θ) (hθa : θ ≤ min (w / W) (min 1 (c ^ 2 / (4 * Δ₀))) * a) :
    W * (θ / a) ≤ w ∧ 0 < θ ^ 2 / (a * c) ∧ θ ^ 2 / (a * c) = (θ / a) ^ 2 / c * a ∧ θ / a ≤ 1 ∧
      Δ₀ * (θ ^ 2 / (a * c)) ≤ a * c / 4 := by
  set x := θ / a with hx
  have hx0 : 0 < x := div_pos hθ ha
  have hθx : θ = x * a := (div_mul_cancel₀ θ ha.ne').symm
  have hxle : x ≤ min (w / W) (min 1 (c ^ 2 / (4 * Δ₀))) := (div_le_iff₀ ha).2 hθa
  have hx1 : x ≤ 1 := hxle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hxC : x * (4 * Δ₀) ≤ c ^ 2 :=
    (le_div_iff₀ (by positivity)).1 (hxle.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hjx : θ ^ 2 / (a * c) = x ^ 2 / c * a := by rw [hθx]; field_simp
  refine ⟨?_, by positivity, hjx, hx1, ?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hW).1 (hxle.trans (min_le_left _ _))
  · have h1 : Δ₀ * (x ^ 2 / c) ≤ c / 4 := by
      rw [← mul_div_assoc, div_le_iff₀ hc]
      nlinarith [mul_le_mul_of_nonneg_left hx1 (mul_nonneg hx0.le (by linarith : 0 ≤ Δ₀))]
    rw [hjx]
    nlinarith

/-- **Two vacua that the density of fermions tells apart.** On the gauge-invariant states of the
lattice gauge theory with one species of massless fermions, `H = a ∑_e E_e² + ∑_i t_i` with the
hopping terms and the plaquettes `t_i`, there are two orthonormal eigenvectors with energies in
`[E₀, E₀ + δ]`, and `H` is at least `E₀ + Δ` on the finitely supported gauge-invariant functions
that are orthogonal to both. For all normalized states of their span the mean of `E_e²` is at most
`ε` for every link.

**One basis for all vertices.** The span has an orthonormal basis `φ_0`, `φ_1` with
`|⟨φ_i, (n_v / N) φ_i⟩ - 1| ≤ ε` at the vertices with `s v ≠ i`, `|⟨φ_i, (n_v / N) φ_i⟩| ≤ ε` at the
vertices with `s v = i`, and `|⟨φ_0, (n_v / N) φ_1⟩| ≤ ε` at all vertices. The vectors `φ_i` need
not be eigenvectors, but their mean energies are also in `[E₀, E₀ + δ]`.

For every single vertex `v` the span has an orthonormal basis in which the form of the
density `n_v / N` is diagonal, with two values that add up to one and have a distance of at least
`1 - ε`. -/
def HasTwoVacua {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
    {D : G →* Matrix n n ℂ} {κ V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V]
    [Fintype E] [Fintype P] (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ) (o : κ) (Λ : Lattice V E)
    (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (t : E → ℂ) (a : ℝ) (r : V ↪ ℕ) (s : V → Bool)
    (δ Δ ε : ℝ) : Prop :=
  ∃ (Ψ : Bool → ConfigL2 (E ⊕ V) (κ × Finset n)) (En : Bool → ℝ) (E₀ : ℝ),
    IsGappedGroundSpaceOn
      (physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅)
      (MatterLattice.latticeEnergy ev (fun _ ↦ a) fun _ _ ↦ 0) (∑ i, quarkTerm b Λ plaq β t r i)
      Ψ En E₀ δ Δ ∧
    (∀ φ ∈ Submodule.span ℂ (Set.range Ψ), ‖φ‖ = 1 → ∀ e,
      Summable (fun x : E ⊕ V → κ × Finset n ↦ ev (x (.inl e)).1 * ‖φ x‖ ^ 2) ∧
      ∑' x : E ⊕ V → κ × Finset n, ev (x (.inl e)).1 * ‖φ x‖ ^ 2 ≤ ε) ∧
    (∃ φ : Bool → ConfigL2 (E ⊕ V) (κ × Finset n), Orthonormal ℂ φ ∧
      Submodule.span ℂ (Set.range φ) = Submodule.span ℂ (Set.range Ψ) ∧
      ∀ (v : V) {N₀ : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)},
        (∀ ψ x, N₀ ψ x = (((x (.inr v)).2.card / Fintype.card n : ℝ) : ℂ) * ψ x) → ∀ i j,
          ‖⟪φ i, N₀ (φ j)⟫_ℂ - if i = j ∧ (s v ^^ i) = true then 1 else 0‖ ≤ ε) ∧
    ∀ (v : V) {N₀ : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)},
      (∀ ψ x, N₀ ψ x = (((x (.inr v)).2.card / Fintype.card n : ℝ) : ℂ) * ψ x) →
      ∃ (φ : Bool → ConfigL2 (E ⊕ V) (κ × Finset n)) (m : Bool → ℝ), Orthonormal ℂ φ ∧
        Submodule.span ℂ (Set.range φ) = Submodule.span ℂ (Set.range Ψ) ∧
        (∀ i j, ⟪φ i, N₀ (φ j)⟫_ℂ = if i = j then (m j : ℂ) else 0) ∧
        ∀ i j, i ≠ j → m i + m j = 1 ∧ 1 - ε ≤ |m i - m j|

/-- **Two vacua of massless quarks at strong coupling**, on every large lattice with two colours.
For a compact group with a representation of determinant one and the moments of the link variable of
`SU(N)`, `N ≥ 3`, for all numbers `k`, `d`, `q`, `K ≥ 1`, `Δ₀ ≥ 2` and `0 < ε < 1` there are
`x₀ > 0` and `n₀` with the following property. Let the lattice be connected, with two colours, at
least `n₀` vertices and `q` links and vertices for each vertex, where the supports of the terms have
at most `k` sites and a site is in at most `d` of them. Let `|t_e| = θ ≤ x₀ a`, `|β_p| ≤ K θ`, let a
charge conjugation commute with the terms, and let the energy of the walls be at least `Δ₀ j`,
`j = θ²/(a c)`, on the configurations other than the two patterns that occur in gauge-invariant
states. Then `H` has two vacua (`LGT.YangMills.HasTwoVacua`) with a splitting of at most
`6 (|E| + |V|) e^{-|V|/2} j` and the gap `(1 - ε) Δ₀ j`. -/
theorem IsLinkBasis.exists_hasTwoVacua {G : Type*} [Group G] {n : Type*} [Fintype n]
    [LinearOrder n] [Nonempty n] {D : G →* Matrix n n ℂ} {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    {o : κ} {c : ℝ} (hc : 0 < c) (hb : IsLinkBasis μ hD hU T b ev o c)
    (hdet : ∀ g, (D g).det = 1) {f : κ → ℕ} (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
    {M : ℕ} {u₀ : κ → ℝ} (hu : IsFluxLabel b ev o c M u₀) (hM : 1 ≤ M)
    (hQ : (gaugeLink D).IsFluxFree (constProj μ hD)) (k d q : ℕ) {K Δ₀ ε : ℝ} (hK : 1 ≤ K)
    (hΔ₀ : 2 ≤ Δ₀) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ (x₀ : ℝ) (n₀ : ℕ), 0 < x₀ ∧ ∀ {V E P : Type*} [DecidableEq V] [DecidableEq E]
      [Fintype V] [Fintype E] [Fintype P] [Nontrivial V] {Λ : Lattice V E}
      {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {s : V → Bool}
      {u : Bool → E → κ → ℝ} {a θ : ℝ}
      {Cj : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)} (r : V ↪ ℕ),
      n₀ ≤ Fintype.card V → Fintype.card (E ⊕ V) = q * Fintype.card V →
      IsQuarkModel n T plaq o ev (fun _ ↦ a) u c (a * c / 4) → (∀ e k, u true e k = a * u₀ k) →
      (∀ f e g, Commute (diagonalEnd b fun k ↦ (u f e k : ℂ)) (leftHom D g) ∧
        Commute (diagonalEnd b fun k ↦ (u f e k : ℂ)) (rightHom D g)) →
      (∀ e, s (Λ.dst e) = !s (Λ.src e)) →
      (∀ A : Set V, (∀ e, Λ.src e ∈ A ↔ Λ.dst e ∈ A) → (∀ v, v ∈ A) ∨ ∀ v, v ∉ A) →
      (∀ p, (plaq p).2.steps.length = 4) → IsConjugationOp o u Cj →
      (∀ ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅,
        Cj ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅) →
      (∀ i, Commute Cj (quarkTerm b Λ plaq β t r i)) →
      0 < a → 0 < θ → θ ≤ x₀ * a → (∀ e, ‖t e‖ = θ) → (∀ p, ‖β p‖ ≤ K * θ) →
      (∀ i, (quarkSites Λ plaq i).card ≤ k) →
      (∀ s, (Finset.univ.filter fun i ↦ s ∈ quarkSites Λ plaq i).card ≤ d) →
      (Δ₀ * (θ ^ 2 / (a * c)) ≤ a * c / 4 → ∀ ψ ∈ physicalSubspace b (FermionFock.basis n) Λ
        (fun _ : V ↦ FermionFock.matter D) o ∅, ∀ x, ψ x ≠ 0 →
        (∃ b, patternEnergy Λ o u (Fintype.card n * θ ^ 2 / (a * c)) (a * c / 4) b x ≠ 0) →
        Δ₀ * (θ ^ 2 / (a * c)) ≤
          ∑ b, patternEnergy Λ o u (Fintype.card n * θ ^ 2 / (a * c)) (a * c / 4) b x) →
      HasTwoVacua b ev o Λ plaq β t a r s
        (6 * Fintype.card (E ⊕ V) * Real.exp (-(Fintype.card V / 2)) * (θ ^ 2 / (a * c)))
        ((1 - ε) * Δ₀ * (θ ^ 2 / (a * c))) ε := by
  obtain ⟨w₀, B, hw₀, hB, -, H⟩ := hb.exists_vacua_of_isQuarkModel hT hc hdet hUl hu hM hQ
    (κ₀ := 1) one_pos
  have hR : 5 ≤ wallRate (Fintype.card n) 1 := by
    have h1 : 0 ≤ Real.log ((Fintype.card n + 1 : ℕ) : ℝ) := Real.log_natCast_nonneg _
    rw [wallRate]; linarith
  obtain ⟨w, hw0, hw12, hww₀, hBw, hBε, hB12, harith⟩ := exists_size hB hw₀ hc hR hε hε1
  obtain ⟨n₀, hn₀⟩ := exists_volume q hw0
  set W := wallConstant (Fintype.card n) M k d c c K 1 with hW
  set τ₀ := termConstant (Fintype.card n) M k d c K 1 with hτ₀
  have hτ₀0 : 0 ≤ τ₀ := termConstant_nonneg _ _ _ _ _ hc (zero_le_one.trans hK)
  have hWτ : τ₀ + 1 ≤ W := by
    rw [hW, wallConstant, ← hτ₀]
    have h1 : 0 ≤ 5 * 1100 ^ 2 * τ₀ ^ 3 * (c * c / 4) := by positivity
    have h2 : 0 ≤ (d : ℝ) * Real.exp (wallRate (Fintype.card n) 1 * k) *
      ((Fintype.card n + 2 * K ^ 2) / c) * (4 / c) := by positivity
    linarith
  have hW0 : 0 < W := by linarith
  refine ⟨min (w / W) (min 1 (c ^ 2 / (4 * Δ₀))), n₀, lt_min (div_pos hw0 hW0)
    (lt_min one_pos (by positivity)), ?_⟩
  intro V E P _ _ _ _ _ _ Λ plaq β t s u a θ Cj r hn hcard hm hut htr hs hconn hp hCj hCjF hCt ha hθ
    hθa hteq hβle hk hd hΔ
  obtain ⟨hxW, hj0, hjx, hx1, hjle⟩ := coupling_bounds hc hW0 hΔ₀ ha hθ hθa
  have hx0 : 0 < θ / a := div_pos hθ ha
  set j := θ ^ 2 / (a * c) with hj
  set y := 6 * (Fintype.card (E ⊕ V) : ℝ) * Real.exp (-(1 / 2 * Fintype.card V)) with hy
  have hy0 : 0 ≤ y := by positivity
  have hyw : y ≤ w := by
    refine le_trans (le_of_eq ?_) (hn₀ _ hn)
    rw [hy, hcard]
    push_cast; ring
  have hj1 : j ≤ a * c / 4 := by nlinarith
  have hθx : θ = θ / a * a := (div_mul_cancel₀ θ ha.ne').symm
  obtain ⟨Ψ, En, E₀, h1, h2, ⟨χ, hχ, hχs, hbas⟩, h3⟩ := H
    (J := Fintype.card n * θ ^ 2 / (a * c)) (j := j) (Δ₀ := Δ₀) (y := y) (w := w) r hm hut htr hs
    hconn hp hCj hCjF hCt ha hθ hteq hβle hK hk hd (by
      rw [← hW]
      nth_rw 1 [hθx]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hxW ha.le) (by linarith) hww₀ rfl rfl hj1
    (by linarith) (hΔ hjle) (by rw [hy]) (by nlinarith) rfl rfl
  have hτ0 : 0 ≤ τ₀ * (θ / a) := by positivity
  have hτw : τ₀ * (θ / a) ≤ w := by
    refine le_trans ?_ hxW
    exact mul_le_mul_of_nonneg_right (by linarith) hx0.le
  obtain ⟨h4, h5⟩ := harith y (τ₀ * (θ / a)) _ Δ₀ ((θ / a) ^ 2 / c) hy0 hyw hτ0 hτw rfl
    hΔ₀ (by positivity) (div_le_div_of_nonneg_right (by nlinarith) hc.le)
  refine ⟨Ψ, En, E₀, h1.mono (le_of_eq ?_) ?_, fun φ hφ hφ1 e ↦ ?_,
    ⟨χ, hχ, span_eq_of_orthonormal h1.orthonormal hχ hχs, fun v₀ N₀ hN₀ i j ↦ ?_⟩,
    fun v₀ N₀ hN₀ ↦ ?_⟩
  · rw [hy]
    congr 3
    ring
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by linarith)) hj0.le
    linarith
  · obtain ⟨h6, h7⟩ := h2 φ hφ hφ1 e
    refine ⟨h6, ?_⟩
    refine le_of_mul_le_mul_left (h7.trans ?_) ha
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h5 ha.le)
    rw [hjx]
    ring
  · refine (hbas v₀ hN₀ i j).trans ?_
    have h6 : 1 ≤ (1 - B * w) * Δ₀ := by nlinarith
    have h7 : 4 * y / ((1 - B * w) * Δ₀) ≤ 4 * y := div_le_self (by positivity) h6
    linarith
  · obtain ⟨φ, m, h6, h7, h8, h9⟩ := h3 v₀ hN₀
    refine ⟨φ, m, h6, h7, h8, fun i j hij ↦ ⟨(h9 i j hij).1, ?_⟩⟩
    have h10 := (h9 i j hij).2
    have h11 := abs_nonneg (m i - m j)
    nlinarith

/-- **A basis of the states of a link of `SU(N)` for which the Hamiltonian with staggered quarks
satisfies the conditions of the general theorems.** It is an eigenbasis `b` of the electric energy
with labels of the flux; and on every lattice with two colours, for real hopping amplitudes and real
coefficients of the plaquettes, there is a charge conjugation that commutes with all terms. The
plaquettes have four different links, different ones for different plaquettes. The theorems with
different masses hold for the same basis. It exists for `N ≥ 3`:
`LGT.YangMills.exists_quarkModel_specialUnitary`. -/
def IsQuarkLinkBasis {N : ℕ}
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ]
    {ι : Type*} [Fintype ι] (T : ι → lieAlgebra (specialUnitaryHom (Fin N))) {κ : Type}
    (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))) (ev : κ → ℝ) (o : κ) : Prop :=
  ∃ u₀ : κ → ℝ,
    IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
      (fundamentalCasimir (Fin N)) ∧
    (∃ f : κ → ℕ, IsUnitaryLink b f (linkU (specialUnitaryHom (Fin N)))
      (linkUrev (specialUnitaryHom (Fin N)))) ∧
    IsFluxLabel b ev o (fundamentalCasimir (Fin N)) (4 * N ^ 2) u₀ ∧
    (gaugeLink (specialUnitaryHom (Fin N))).IsFluxFree
      (constProj μ (continuous_specialUnitaryHom (n := Fin N))) ∧
    ∀ {V E P : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype P]
      {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {s : V → Bool}
      {a : ℝ} (r : V ↪ ℕ), (∀ e, s (Λ.dst e) = !s (Λ.src e)) →
      (∀ p, (plaq p).2.linkList.Nodup) → (∀ p, 2 ≤ (plaq p).2.links.card) →
      (∀ p p', (plaq p).2.links = (plaq p').2.links → p = p') →
      0 < a → (∀ e, star (t e) = t e) → (∀ p, star (β p) = β p) →
      IsQuarkModel (Fin N) T plaq o ev (fun _ ↦ a) (splitEnergy (fun _ ↦ a) ev u₀)
        (fundamentalCasimir (Fin N)) (a * fundamentalCasimir (Fin N) / 4) ∧
      (∀ f (e : E) g,
        Commute (diagonalEnd b fun k ↦ (splitEnergy (fun _ ↦ a) ev u₀ f e k : ℂ))
          (leftHom (specialUnitaryHom (Fin N)) g) ∧
        Commute (diagonalEnd b fun k ↦ (splitEnergy (fun _ ↦ a) ev u₀ f e k : ℂ))
          (rightHom (specialUnitaryHom (Fin N)) g)) ∧
      ∃ Cj : ConfigL2 (E ⊕ V) (κ × Finset (Fin N)) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset (Fin N)),
        IsConjugationOp o (splitEnergy (fun _ ↦ a) ev u₀) Cj ∧
        (∀ ψ ∈ physicalSubspace b (FermionFock.basis (Fin N)) Λ
            (fun _ : V ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅,
          Cj ψ ∈ physicalSubspace b (FermionFock.basis (Fin N)) Λ
            (fun _ : V ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅) ∧
        ∀ i, Commute Cj (quarkTerm b Λ plaq β t r i)

theorem IsQuarkLinkBasis.isLinkBasis {N : ℕ}
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    {μ : Measure (specialUnitaryGroup (Fin N) ℂ)} [IsProbabilityMeasure μ]
    {ι : Type*} [Fintype ι] {T : ι → lieAlgebra (specialUnitaryHom (Fin N))} {κ : Type}
    {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
    (h : IsQuarkLinkBasis μ T b ev o) :
    IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
      (fundamentalCasimir (Fin N)) := by
  obtain ⟨_, hb, _⟩ := h
  exact hb

/-- **The Hamiltonian of `SU(N)`, `N ≥ 3`, with massless quarks** satisfies the conditions of the
general theorems on every lattice with two colours. -/
theorem exists_quarkModel_specialUnitary {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))) (ev : κ → ℝ) (o : κ),
      IsQuarkLinkBasis μ T b ev o := by
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨κ, b, ev, o, u₀, hb, hUl, hu, hdual, hQ, hmodel⟩ := exists_isQuarkModel_torus hN μ hT
  refine ⟨κ, b, ev, o, u₀, hb, hUl, hu, hQ, ?_⟩
  intro V E P _ _ _ _ _ Λ plaq β t s a r hs hnd h2 hinj ha ht hβ
  set C := fundamentalCasimir (Fin N) with hCdef
  have hC : 0 < C := fundamentalCasimir_pos
  obtain ⟨f₀, hUl⟩ := hUl
  have hm := isQuarkModel_splitEnergy (Λ := Λ) (plaq := plaq) hb hC hu
    hT.sum_mul_self_eq_fundamentalCasimir hC ha hnd h2 hinj
  have htr : ∀ f (e : E) g,
      Commute (diagonalEnd b fun k ↦ (splitEnergy (fun _ ↦ a) ev u₀ f e k : ℂ))
      (leftHom (specialUnitaryHom (Fin N)) g) ∧
        Commute (diagonalEnd b fun k ↦ (splitEnergy (fun _ ↦ a) ev u₀ f e k : ℂ))
          (rightHom (specialUnitaryHom (Fin N)) g) := fun f _ g ↦
    have : Fact (1 < 2) := ⟨one_lt_two⟩
    (hmodel 2 1 a ha).2 f (0, 0) g
  have hne : ∀ e, Λ.src e ≠ Λ.dst e := fun e h ↦ by
    have h1 := hs e
    rw [← h] at h1
    cases h2 : s (Λ.src e) <;> simp [h2] at h1
  -- the charge conjugation
  obtain ⟨Cj, hCj, hCjF, hCp, hCe⟩ := hb.exists_isConjugationOp hT hUl (fun g ↦ g.2.2) Λ r plaq
    hβ ht isDualHom_specialUnitaryConj continuous_specialUnitaryConj surjective_specialUnitaryConj
    (η := fun v ↦ if s v then 1 else -1) (fun v ↦ by split_ifs <;> norm_num)
    (u := splitEnergy (fun _ ↦ a) ev u₀) fun f e ↦
      commute_splitEnergy_of_commute hb.casimir_eq (commute_dualLink_casimir _ hT) hdual _ f e
  have hCt : ∀ i, Commute Cj (quarkTerm b Λ plaq β t r i) := by
    rintro (p | e)
    · exact hCp p
    · refine hCe e (hne e) ?_
      rw [hs]
      cases s (Λ.src e) <;> simp
  exact ⟨hm, htr, Cj, hCj, hCjF, hCt⟩

/-- **`SU(N)`, `N ≥ 3`, with massless quarks on every large lattice with two colours.** Let `b` be a
basis as in `LGT.YangMills.IsQuarkLinkBasis`. For all numbers `k`, `d`, `q`,
`w ≥ 1`, `K ≥ 1` and `0 < ε < 1` there are `x₀ > 0` and `n₀` with the following property. Let the
lattice be connected, with a two-colouring `s`, at least `n₀` vertices and `q` links and vertices
for each vertex. Let the plaquettes have four different links, different ones for different
plaquettes, let the supports of the terms have at most `k` sites and a site be in at most `d` of
them. For all numbers of fermions `0` or `N` at the vertices, other than the two patterns, let at
least `w` links have equal ends, in the sense of the energy `LGT.wallEnergy`. Let the hopping
amplitudes be real, `|t_e| = θ`, `0 < θ ≤ x₀ a`, and let the coefficients of the plaquettes be real,
`|β_p| ≤ K θ`. Then there are two vacua (`LGT.YangMills.HasTwoVacua`) with a splitting of at most
`6 (|E| + |V|) e^{-|V|/2} j` and the gap `(1 - ε) w N j`, `j = θ²/(a C_F)`. -/
theorem IsQuarkLinkBasis.exists_hasTwoVacua_specialUnitary {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    {μ : Measure (specialUnitaryGroup (Fin N) ℂ)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom (Fin N))} {κ : Type}
    {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
    (hq : IsQuarkLinkBasis μ T b ev o) (hT : IsColourBasis T) :
    ∀ (k d q : ℕ) {w K ε : ℝ}, 1 ≤ w → 1 ≤ K → 0 < ε → ε < 1 →
    ∃ (x₀ : ℝ) (n₀ : ℕ), 0 < x₀ ∧ ∀ {V E P : Type} [DecidableEq V] [DecidableEq E]
      [Fintype V] [Fintype E] [Fintype P] [Nontrivial V] {Λ : Lattice V E}
      {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {s : V → Bool} {a θ : ℝ}
      (r : V ↪ ℕ), n₀ ≤ Fintype.card V → Fintype.card (E ⊕ V) = q * Fintype.card V →
      (∀ e, s (Λ.dst e) = !s (Λ.src e)) →
      (∀ A : Set V, (∀ e, Λ.src e ∈ A ↔ Λ.dst e ∈ A) → (∀ v, v ∈ A) ∨ ∀ v, v ∉ A) →
      (∀ p, (plaq p).2.linkList.Nodup) → (∀ p, (plaq p).2.steps.length = 4) →
      (∀ p, 2 ≤ (plaq p).2.links.card) →
      (∀ p p', (plaq p).2.links = (plaq p').2.links → p = p') →
      (∀ i, (quarkSites Λ plaq i).card ≤ k) →
      (∀ s, (Finset.univ.filter fun i ↦ s ∈ quarkSites Λ plaq i).card ≤ d) →
      (∀ m : V → ℕ, (∀ v, m v = 0 ∨ m v = N) → (∃ v, m v ≠ if s v then N else 0) →
        (∃ v, m v ≠ if s v then 0 else N) →
          w ≤ ∑ e, wallEnergy N (m (Λ.src e)) (m (Λ.dst e))) →
      0 < a → 0 < θ → θ ≤ x₀ * a → (∀ e, star (t e) = t e) → (∀ e, ‖t e‖ = θ) →
      (∀ p, star (β p) = β p) → (∀ p, ‖β p‖ ≤ K * θ) →
      HasTwoVacua b ev o Λ plaq β t a r s
        (6 * Fintype.card (E ⊕ V) * Real.exp (-(Fintype.card V / 2)) *
          (θ ^ 2 / (a * fundamentalCasimir (Fin N))))
        ((1 - ε) * (w * N) * (θ ^ 2 / (a * fundamentalCasimir (Fin N)))) ε := by
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨u₀, hb, ⟨f, hUl⟩, hu, hQ, hmodel⟩ := hq
  intro k d q w K ε hw hK hε hε1
  set C := fundamentalCasimir (Fin N) with hCdef
  have hC : 0 < C := fundamentalCasimir_pos
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨x₀, n₀, hx₀, H⟩ := hb.exists_hasTwoVacua hT hC (fun g ↦ g.2.2) hUl hu (by nlinarith) hQ
    k d q hK (Δ₀ := w * N) (by nlinarith) hε hε1
  refine ⟨x₀, n₀, hx₀, ?_⟩
  intro V E P _ _ _ _ _ _ Λ plaq β t s a θ r hn hcard hs hconn hnd hp h2 hinj hk hd hwall ha hθ hθa
    ht hteq hβ hβle
  obtain ⟨hm, htr, Cj, hCj, hCjF, hCt⟩ := hmodel (β := β) (t := t) r hs hnd h2 hinj ha ht hβ
  -- the energy above the patterns
  have hNF : (0 : ℝ) < Fintype.card (Fin N) := by exact_mod_cast Fintype.card_pos
  have hj0 : 0 < θ ^ 2 / (a * C) := by positivity
  set J := Fintype.card (Fin N) * θ ^ 2 / (a * C) with hJ
  have hJ0 : 0 < J := by positivity
  have hNj : J / Fintype.card (Fin N) = θ ^ 2 / (a * C) := by rw [hJ]; field_simp
  have hNj' : w * N * (θ ^ 2 / (a * C)) = w * J := by rw [hJ, Fintype.card_fin]; ring
  have hwN : 1 ≤ w * N := by nlinarith
  obtain ⟨z, ζ, hζ, hz⟩ := exists_isPrimitiveRoot_specialUnitaryGroup (Fin N)
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  refine H (β := β) (t := t) (s := s) (a := a) (θ := θ) r hn hcard hm (fun _ _ ↦ rfl) htr hs
    hconn hp hCj hCjF hCt ha hθ hθa hteq hβle hk hd fun hj ψ hψ x hx hne ↦ ?_
  have hjle : θ ^ 2 / (a * C) ≤ a * C / 4 := by nlinarith
  rw [hNj'] at hj ⊢
  have hE : IsPatternEnergy (Fin N) o (splitEnergy (E := E) (fun _ ↦ a) ev u₀) J (a * C / 4)
      (a * C / 4) := ⟨hm.vacuum, hm.le_electric, hJ0, hNj.trans_le hjle, hNj.trans_le hjle⟩
  refine le_sum_patternEnergy hE hs hj hj (fun h0 h1 h2 ↦ ?_) hne
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hJ0.le
  simp only [Fintype.card_fin] at h1 h2 ⊢
  refine hwall (fun v ↦ (x (.inr v)).2.card) (fun v ↦ ?_) h1 h2
  simpa using card_eq_of_mem_physicalSubspace hl hr specialUnitaryHom_mem_unitaryGroup hb.vacuum
    (IsPrimitiveRoot.coe_units_iff.2 hζ) hz hψ hx h0 v

/-- **Lattice gauge theory with massless quarks has two vacua and a gap at strong coupling.** Let
`N ≥ 3`. There is an eigenbasis `b` of the electric energy of a link of `SU(N)`, such that for every
dimension `D ≥ 1` and all `K ≥ 1`, `0 < ε < 1` there are `x₀ > 0` and `L₀` with the following
property. Let `L ≥ L₀` be even, let the hopping amplitudes `t_e` on the torus `(ℤ/L)^D` be real with
`|t_e| = θ`, `0 < θ ≤ x₀ a`, and let the coefficients of the plaquettes be real with `|β_p| ≤ K θ`.
Then the Kogut–Susskind Hamiltonian with one species of massless fermions and no truncation has two
vacua (`LGT.YangMills.HasTwoVacua`) on the gauge-invariant states, with a splitting of at most
`6 (D + 1) L^D e^{-L^D/2} j` and the gap `(1 - ε) 2 D N j`, `j = θ²/(a C_F)`. One basis
`φ_0`, `φ_1` shows the staggered density: up to `ε`, `φ_0` has the density one at the vertices with
an even sum of the coordinates (`LGT.YangMills.MatterSites.evenVertex`) and zero at the others,
conversely for `φ_1`.

`x₀` and `L₀` depend on `N`, `D`, `K` and `ε` only. -/
theorem exists_hasTwoVacua_torus {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))) (ev : κ → ℝ) (o : κ),
      IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir (Fin N)) ∧
      ∀ (D : ℕ), 1 ≤ D → ∀ (K ε : ℝ), 1 ≤ K → 0 < ε → ε < 1 →
      ∃ (x₀ : ℝ) (L₀ : ℕ), 0 < x₀ ∧ ∀ (L : ℕ) [NeZero L], Even L → L₀ ≤ L →
        ∀ {a θ : ℝ} {t : (Fin D → ZMod L) × Fin D → ℂ}
          {β : (Fin D → ZMod L) × {μν : Fin D × Fin D // μν.1 < μν.2} → ℂ}
          (r : (Fin D → ZMod L) ↪ ℕ),
        0 < a → 0 < θ → θ ≤ x₀ * a → (∀ e, star (t e) = t e) → (∀ e, ‖t e‖ = θ) →
        (∀ p, star (β p) = β p) → (∀ p, ‖β p‖ ≤ K * θ) →
        HasTwoVacua b ev o (hypercubicTorus L D) (hypercubicSquares L D) β t a r
          (evenVertex L D)
          (6 * ((D + 1) * L ^ D) * Real.exp (-(L ^ D / 2)) *
            (θ ^ 2 / (a * fundamentalCasimir (Fin N))))
          ((1 - ε) * (2 * D * N) * (θ ^ 2 / (a * fundamentalCasimir (Fin N)))) ε := by
  obtain ⟨κ, b, ev, o, hq⟩ := exists_quarkModel_specialUnitary hN μ hT
  have hb := hq.isLinkBasis
  have H := hq.exists_hasTwoVacua_specialUnitary hN hT
  refine ⟨κ, b, ev, o, hb, fun D hD K ε hK hε hε1 ↦ ?_⟩
  have hD0 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  obtain ⟨x₀, n₀, hx₀, H⟩ := H (12 * D) (12 * D ^ 2) (D + 1) (w := 2 * D) (by linarith) hK hε hε1
  refine ⟨x₀, max n₀ 2, hx₀, ?_⟩
  intro L _ hLeven hL a θ t β r ha hθ hθa ht hteq hβ hβle
  have hL2 : 2 ≤ L := (le_max_right _ _).trans hL
  have : Fact (1 < L) := ⟨hL2⟩
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  have : Nontrivial (ZMod L) := ZMod.nontrivial_iff.2 (by omega)
  have hs := evenVertex_dst (D := D) hLeven
  have hcardV : Fintype.card (Fin D → ZMod L) = L ^ D := by simp [ZMod.card]
  have hcard : Fintype.card (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L)) =
      (D + 1) * Fintype.card (Fin D → ZMod L) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  have h := H (Λ := hypercubicTorus L D) (plaq := hypercubicSquares L D) (β := β) (t := t)
    (s := evenVertex L D) r
    (by rw [hcardV]; exact ((le_max_left _ _).trans hL).trans (Nat.le_self_pow (by omega) L)) hcard
    hs (MatterSites.hypercubicTorus_connected hL2) (fun p ↦ (hypercubicSquares_nodup p).1)
    (fun p ↦ (hypercubicSquares_nodup p).2)
    (fun p ↦ by rw [card_links_hypercubicSquares]; omega)
    (fun p p' ↦ links_hypercubicSquares_injective) card_quarkSites_torus_le
    card_filter_quarkSites_torus_le
    (fun m hm h0 h1 ↦ two_mul_le_sum_wallEnergy hL2 (by omega) (fun x i ↦ hs (x, i)) hm h0 h1)
    ha hθ hθa ht hteq hβ hβle
  rw [hcard, hcardV] at h
  convert h using 3 <;> push_cast <;> ring

end YangMills

end LGT

end
