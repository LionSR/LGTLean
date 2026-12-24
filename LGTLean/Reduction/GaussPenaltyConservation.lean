/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CommutingCharges
import LGTLean.Net.GeneratedNet
import LGTLean.Net.LocalSchriefferWolff.Conservation
import LGTLean.Net.LocalSchriefferWolff.Solutions

/-!
# Gauss laws conserved for exponentially long times by an energy penalty

A quantum simulator of a lattice gauge theory has the Hamiltonian `H = H₀ + H₁`, where `H₁` breaks
the Gauss laws `G_v`. Two terms are added to protect them:

* the **penalty** `λ Σ_v G_v²`, and
* the **linear protection** `λ Σ_v c_v G_v` with integer coefficients (arXiv:2007.00668,
  `eq:LinearProtection`).

The commuting `G_v` act on overlapping sets of links. The results of
`LGTLean.Net.LocalSchriefferWolff` apply since the vertices are taken as the sites of the net:
`G_v` is localized in `{v}`, and every other operator in a set of vertices that contains those
whose Gauss law it changes, such that operators with disjoint sets commute (`IsGaussFamily`,
`gaussNet`). The gauge group is `U(1)` or a subgroup, or any other group with commuting `G_v` with
integer spectrum; for `SU(2)` one can take for `G_v` the multiple `4 J_v²` of the Casimir operator
of the Gauss law, whose eigenvalues `2 j (2 j + 2)` are integers.

**The penalty.** By the conservation of the energy,
`‖τ_t(Σ_v G_v²) - Σ_v G_v²‖ ≤ 2 |V| ‖H‖_0 / λ` at *all* times (`penalty_all_times`): the violation
per vertex, averaged over the vertices, is `O(1 / λ)` with no limit on the time and no condition on
`λ`. What the transformation adds is an effective Hamiltonian that commutes with `Σ_v G_v²`,
hence preserves the gauge-invariant subspace, with an error `2^{-n}`
(`penaltySolution`, `ManyBody.CommutatorSolution.exists_unitary`).

**The linear protection.** The energy does not bound the violation, since `Σ_v c_v G_v` is not
positive. Let the coefficients separate the values of `G_v` on every region of at most `R` vertices
that contains `v` and belongs to a class `P` with the supports of `H` that is closed under unions
of regions that meet, such as the connected regions. Then for `n ≥ 1`, `λ ≥ n λ₁`, `2^{-n}` at least
`e^{-κ' (R + 1)}`, and every `t`,
```
‖τ_t(G_v) - G_v‖ ≤ 2 ‖G_v‖ ((λ₁ / λ) e^{κ₀ - κ'} + 5 |t| 2^{-n} ‖H‖_{κ₀}),
λ₁ = 60 π e^{-κ'} ‖H‖_{κ₀} / (κ₀ - κ')
```
(`linear_protection`): at every vertex, in the operator norm, independent of the size of the
lattice. The coefficients `m^{χ(v)}`, for a colouring `χ` that is injective on these regions, have
this property (`linear_protection_of_coloring`).

**Comparison with the source** (arXiv:2007.00668, section `sec:theorem`, lines 197–281). The source
requires `Σ_v c_v g_v = 0` only for `g = 0` ("compliant" coefficients, `eq:c_j`), a condition on
all vertices at once, and concludes `|⟨G_j⟩| ≤ K / V` with `K` independent of the volume.

* The condition is not needed on regions with more than `R` vertices, where `R` grows with the time
  of protection, but it is needed for all pairs of values: `g_v = g'_v` if the sums agree. With the
  value zero alone, the effective Hamiltonian may exchange violations that are already present in
  the dressed state.
* Compliant coefficients on `L` vertices satisfy `2^L ≤ L max |c_v| + 1`
  (`LGT.two_pow_card_le_of_compliant`). In the normalization `max |c_v| = 1` of the source the
  energy that multiplies an *integer* combination is `V / max |c_v|`, and the condition
  `V / max |c_v| ≥ V₀` of its theorem is then exponential in the volume.
* The argument of the source uses its `eq:norm_of_operator` on local observables, which does not
  hold up to exponentially long times. It is not used here.

See `docs/paper-gaps/hlmjh20_compliant_sequences.tex` and
`docs/paper-gaps/adhh15_local_observables.tex`.

## Main definitions

* `LGT.IsGaussFamily` — Gauss laws localized in single vertices of a net.
* `LGT.gaussNet` — the net of a family of operators with sets of vertices as supports.
* `LGT.IsGaussFamily.linearSolution`, `LGT.IsGaussFamily.penaltySolution` — the local solutions of
  the commutator equation, with the constant `π / 2`.
* `LGT.protectionScale` — the energy `λ₁`.

## Main results

* `LGT.IsGaussFamily.penalty_all_times`, `LGT.IsGaussFamily.penalty_violation_le`.
* `LGT.IsGaussFamily.linear_protection`, `LGT.IsGaussFamily.linear_protection_of_coloring`,
  `LGT.IsGaussFamily.linear_violation_le`.
-/

open Finset NormedSpace

namespace LGT

open ManyBody ManyBody.Potential PeriodicAverage

variable {V : Type*} {A : Type*} [CStarAlgebra A]

/-- **Gauss laws of a net over the vertices**: self-adjoint, with integer spectrum, and localized in
the single vertices. They commute, since the regions `{u}` and `{v}` are disjoint. -/
structure IsGaussFamily (𝔄 : LocalNet ℂ V A) (G : V → A) : Prop where
  /-- The Gauss laws are self-adjoint. -/
  isSelfAdjoint : ∀ v, IsSelfAdjoint (G v)
  /-- The Gauss laws have integer spectrum. -/
  hasIntegerSpectrum : ∀ v, HasIntegerSpectrum (G v)
  /-- `G_v` is localized in the vertex `v`. -/
  mem_region : ∀ v, G v ∈ 𝔄.region {v}

/-- **The net of a gauge theory over the vertices**: generated by the Gauss laws `G_v` with the
supports `{v}` and by operators `a_i` with supports `S_i ⊆ V`, if `a_i` and `a_j` commute when their
supports are disjoint, and `a_i` commutes with `G_v` for `v ∉ S_i`. An operator on a link has as
its support the two ends of the link. -/
def gaussNet {ι : Type*} (G : V → A) (a : ι → A) (S : ι → Finset V)
    (hG : ∀ u v, Commute (G u) (G v)) (ha : ∀ i j, Disjoint (S i) (S j) → Commute (a i) (a j))
    (haG : ∀ i, ∀ v ∉ S i, Commute (a i) (G v)) : LocalNet ℂ V A :=
  LocalNet.generate ℂ (Sum.elim G a) (Sum.elim (fun v ↦ {v}) S) (by
    rintro (u | i) (v | j) h
    · exact hG u v
    · exact (haG j u (disjoint_singleton_left.mp h)).symm
    · exact haG i v (disjoint_singleton_right.mp h)
    · exact ha i j h)

theorem isGaussFamily_gaussNet {ι : Type*} {G : V → A} {a : ι → A} {S : ι → Finset V}
    (hG : ∀ u v, Commute (G u) (G v)) (ha : ∀ i j, Disjoint (S i) (S j) → Commute (a i) (a j))
    (haG : ∀ i, ∀ v ∉ S i, Commute (a i) (G v)) (hsa : ∀ v, IsSelfAdjoint (G v))
    (hint : ∀ v, HasIntegerSpectrum (G v)) : IsGaussFamily (gaussNet G a S hG ha haG) G :=
  ⟨hsa, hint, fun v ↦ LocalNet.mem_generate (a := Sum.elim G a) (Sum.inl v)⟩

/-- The generators `a_i` are localized in their supports. -/
theorem mem_gaussNet {ι : Type*} {G : V → A} {a : ι → A} {S : ι → Finset V}
    (hG : ∀ u v, Commute (G u) (G v)) (ha : ∀ i j, Disjoint (S i) (S j) → Commute (a i) (a j))
    (haG : ∀ i, ∀ v ∉ S i, Commute (a i) (G v)) (i : ι) :
    a i ∈ (gaussNet G a S hG ha haG).region (S i) :=
  LocalNet.mem_generate (a := Sum.elim G a) (Sum.inr i)

/-- **The energy scale of the protection**, `λ₁ = 60 π e^{-κ'} ‖H‖_{κ₀} / (κ₀ - κ')`. -/
noncomputable def protectionScale [Fintype V] [DecidableEq V] (H : Finset V → A) (κ₀ κ' : ℝ) : ℝ :=
  60 * Real.pi * Real.exp (-κ') * localNorm κ₀ H / (κ₀ - κ')

/-- The parts of `H` have the norms `‖D‖ ≤ ‖H‖` and `‖V‖ ≤ 2 ‖H‖`. -/
theorem localNorm_parts_le [DecidableEq V] {𝔄 : LocalNet ℂ V A} {c : ℝ} (C : LocalSplitting 𝔄 c)
    (κ : ℝ) (H : Finset V → A) (hH : HasFiniteNorm κ H := by finite_norm) :
    localNorm κ (fun Z ↦ C.diag Z (H Z)) ≤ localNorm κ H ∧
      localNorm κ (fun Z ↦ H Z - C.diag Z (H Z)) ≤ 2 * localNorm κ H :=
  ⟨localNorm_le_of_norm_le fun Z ↦ (C.norm_diag_le Z _).trans_eq (one_mul _),
    localNorm_le_mul zero_le_two fun Z ↦ by
      linarith [norm_sub_le (H Z) (C.diag Z (H Z)), C.norm_diag_le Z (H Z)]⟩

/-- `λ₀ ≤ λ₁`. -/
theorem scale_le_protectionScale [Fintype V] [DecidableEq V] {𝔄 : LocalNet ℂ V A}
    (C : LocalSplitting 𝔄 (Real.pi / 2)) (H : Finset V → A) {κ₀ κ' : ℝ} (h : κ' < κ₀) :
    C.scale H κ₀ κ' ≤ protectionScale H κ₀ κ' := by
  have h1 : 0 < κ₀ - κ' := sub_pos.mpr h
  obtain ⟨h2, h3⟩ := localNorm_parts_le C κ₀ H
  calc C.scale H κ₀ κ' ≤ 40 * (Real.pi / 2) * Real.exp (-κ') *
        (localNorm κ₀ H + 2 * localNorm κ₀ H) / (κ₀ - κ') := by
        rw [LocalSplitting.scale, one_mul]
        gcongr
    _ = _ := by rw [protectionScale]; ring

namespace IsGaussFamily

variable {𝔄 : LocalNet ℂ V A} {G : V → A} (hG : IsGaussFamily 𝔄 G)
include hG

/-- The Gauss laws commute. -/
theorem commute (u v : V) : Commute (G u) (G v) := by
  rcases eq_or_ne u v with rfl | h
  · exact Commute.refl _
  · exact 𝔄.commute_of_disjoint (by simpa using h) (hG.mem_region u) (hG.mem_region v)

/-- The squares of the Gauss laws. -/
theorem square : IsGaussFamily 𝔄 fun v ↦ G v * G v where
  isSelfAdjoint v := by
    have h := (hG.isSelfAdjoint v).star_eq
    rw [IsSelfAdjoint, star_mul, h]
  hasIntegerSpectrum v := (hG.hasIntegerSpectrum v).mul_self (hG.isSelfAdjoint v)
  mem_region v := mul_mem (hG.mem_region v) (hG.mem_region v)

variable [Fintype V]

theorem isSelfAdjoint_linear (c : V → ℤ) : IsSelfAdjoint (∑ v, (c v : ℝ) • G v) :=
  isSelfAdjoint_sum _ fun v _ ↦ (IsSelfAdjoint.all _).smul (hG.isSelfAdjoint v)

/-- `e^{2 π i Σ_v c_v G_v} = 1` for integer coefficients. -/
theorem exp_linear (c : V → ℤ) :
    exp ((2 * Real.pi) • (Complex.I • ∑ v, (c v : ℝ) • G v)) = 1 :=
  exp_two_pi_sum_eq_one _ _ _ hG.commute fun v ↦
    (hG.hasIntegerSpectrum v).exp_eq_one (hG.isSelfAdjoint v)

theorem isLocallyGenerated_linear (c : V → ℤ) :
    IsLocallyGenerated 𝔄.closure (∑ v, (c v : ℝ) • G v) :=
  isLocallyGenerated_sum fun v ↦ 𝔄.region_le_closure _ (by
    rw [← Complex.coe_smul]
    exact (𝔄.region {v}).smul_mem (hG.mem_region v) _)

/-- **The commutator equation of the linear protection** `Σ_v c_v G_v`. -/
noncomputable def linearSolution (c : V → ℤ) :
    CommutatorSolution 𝔄.closure (fun _ ↦ ∑ v, (c v : ℝ) • G v) (Real.pi / 2) :=
  .periodic (hG.isSelfAdjoint_linear c) (hG.exp_linear c) (hG.isLocallyGenerated_linear c)
    𝔄.isClosed_closure

/-- The solution of the commutator equation of the linear protection is compatible with the
adjoint. -/
theorem isStar_linearSolution (c : V → ℤ) : (hG.linearSolution c).IsStar :=
  CommutatorSolution.isStar_periodic (hG.isSelfAdjoint_linear c) (hG.exp_linear c)
    (hG.isLocallyGenerated_linear c) 𝔄.isClosed_closure

/-- **The commutator equation of the penalty** `Σ_v G_v²`. -/
noncomputable def penaltySolution :
    CommutatorSolution 𝔄.closure (fun _ ↦ ∑ v, ((1 : ℤ) : ℝ) • (G v * G v)) (Real.pi / 2) :=
  hG.square.linearSolution fun _ ↦ 1

/-- The solution of the commutator equation of the penalty is compatible with the adjoint. -/
theorem isStar_penaltySolution : hG.penaltySolution.IsStar :=
  hG.square.isStar_linearSolution _

/-- **The penalty bounds the average violation at all times.** Let `H = Σ_Z H_Z` be self-adjoint
without a term on the empty region and `λ > 0`. Then for all `t`
`‖τ_t(Σ_v G_v²) - Σ_v G_v²‖ ≤ 2 |V| ‖H‖_0 / λ`. -/
theorem penalty_all_times {H : Finset V → A} (hHs : star H = H)
    (hH0 : H ∅ = 0) {lam : ℝ} (hl : 0 < lam) (t : ℝ) :
    ‖flow (lam • ∑ v, G v * G v + total H) t (∑ v, G v * G v) - ∑ v, G v * G v‖ ≤
      Fintype.card V * (2 * localNorm 0 H / lam) := by
  classical
  have hN : IsSelfAdjoint (∑ v, G v * G v) :=
    isSelfAdjoint_sum _ fun v _ ↦ hG.square.isSelfAdjoint v
  refine (norm_flow_sub_le_of_norm hl
    (((IsSelfAdjoint.all lam).smul hN).add (isSelfAdjoint_total hHs)) t).trans ?_
  calc _ ≤ 2 * (Fintype.card V * localNorm 0 H) / lam := by
        gcongr
        exact norm_total_le hH0
    _ = _ := by ring

/-- **The violation per vertex under the penalty**: in a state `φ` in which the Gauss laws hold,
the average `|V|⁻¹ Σ_v φ(τ_t(G_v²))` is at most `2 ‖H‖_0 / λ` for all `t`. Compare
arXiv:2007.00668, `eq:violation`. -/
theorem penalty_violation_le {H : Finset V → A} (hHs : star H = H)
    (hH0 : H ∅ = 0) {lam : ℝ} (hl : 0 < lam) (t : ℝ) {φ : A →ₗ[ℂ] ℂ} (hφ : ∀ X, ‖φ X‖ ≤ ‖X‖)
    (hφG : ∀ v, φ (G v * G v) = 0) :
    ‖∑ v, φ (flow (lam • ∑ v, G v * G v + total H) t (G v * G v))‖ ≤
      Fintype.card V * (2 * localNorm 0 H / lam) := by
  classical
  have h1 : flow (lam • ∑ v, G v * G v + total H) t (∑ v, G v * G v) =
      ∑ v, flow (lam • ∑ v, G v * G v + total H) t (G v * G v) := by
    simp only [flow, mul_sum, sum_mul]
  have h2 := (hφ _).trans (hG.penalty_all_times hHs hH0 hl t)
  rw [map_sub, h1, map_sum, map_sum, sum_eq_zero fun v _ ↦ hφG v, sub_zero] at h2
  exact h2

variable [DecidableEq V] {H : Finset V → A} (hH : IsLocal 𝔄 H) (hHs : star H = H)
  {κ₀ κ' lam : ℝ} {n R : ℕ} (hl : 0 < lam) (hκ' : 0 ≤ κ') (h : κ' < κ₀) (hn : 0 < n)
  (hlam : n * protectionScale H κ₀ κ' ≤ lam) (hR : n * Real.log 2 ≤ κ' * (R + 1))
  {P : Finset V → Prop} (hP : SupportedOn P H)
  (hPu : ∀ Z₁ Z₂, P Z₁ → P Z₂ → ¬Disjoint Z₁ Z₂ → P (Z₁ ∪ Z₂))
include hH hHs hl hκ' h hn hlam hR hP hPu

/-- **The Gauss law at every vertex is conserved for exponentially long times by the linear
protection.** Let the integer coefficients `c` separate the values of `G_v` on the regions of the
class `P` with at most `R` vertices that contain `v`, `n ≥ 1`, `λ ≥ n λ₁` and
`n ln 2 ≤ κ' (R + 1)`. Then for every `K` in the region `{v}` that commutes with all operators
commuting with `G_v`, such as `G_v`, `G_v²` and the spectral projections of `G_v`, and every `t`,
`‖τ_t(K) - K‖ ≤ 2 ‖K‖ ((λ₁ / λ) e^{κ₀ - κ'} + 5 |t| 2^{-n} ‖H‖_{κ₀})`. -/
theorem linear_protection {c : V → ℤ} {v : V}
    (hsep : ∀ Z, P Z → v ∈ Z → #Z ≤ R → Separates G (fun u ↦ (c u : ℝ)) Z v) {K : A}
    (hK : K ∈ 𝔄.region {v}) (hKG : ∀ X, Commute X (G v) → Commute X K) (t : ℝ) :
    ‖flow (lam • ∑ u, (c u : ℝ) • G u + total H) t K - K‖ ≤
      2 * ‖K‖ * (protectionScale H κ₀ κ' / lam * Real.exp (κ₀ - κ') +
        5 * |t| * (1 / 2) ^ n * localNorm κ₀ H) := by
  set C := hG.linearSolution c with hC
  have hstar : C.IsStar := hG.isStar_linearSolution c
  have hs := scale_le_protectionScale C.toLocalSplitting H h
  have hs' : n * C.scale H κ₀ κ' ≤ lam := (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans
    hlam
  have hGc : ∀ u, G u ∈ 𝔄.closure.region {u} := fun u ↦
    𝔄.region_le_closure _ (hG.mem_region u)
  have hKN : Commute (∑ u, (c u : ℝ) • G u) K :=
    hKG _ (Commute.sum_left _ _ _ fun u _ ↦ (hG.commute u v).smul_left _)
  have h1 := LocalBlockSplitting.norm_flow_local_charge_sub_le (Λ := univ) hstar
    (hG.isSelfAdjoint_linear c) 𝔄.isClosed_closure (fun Z ↦ 𝔄.region_le_closure Z (hH Z)) hHs hl
    hκ' h
    hn hs' (.of_finite _ _ _) hP hPu (singleton_nonempty v) (subset_univ _)
    (𝔄.region_le_closure _ hK) hKN (R := R)
    (fun Z _ hZ hZv hZR X hX hXN ↦ hKG X (commute_of_separates (𝔄 := 𝔄.closure) hG.isSelfAdjoint
      hG.hasIntegerSpectrum hG.commute hGc (fun hv ↦ hsep Z hZ hv hZR) hX
      (C.commute_of_diag_eq (subset_univ Z) hX hXN))) t
  rw [totalOn_univ] at h1
  refine h1.trans ?_
  obtain ⟨h2, h3⟩ := localNorm_parts_le C.toLocalSplitting κ₀ H
  have h4 : Real.exp (-(κ' * (R + 1))) ≤ (1 / 2) ^ n := by
    have h5 : ((1 : ℝ) / 2) ^ n = Real.exp (-(n * Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log two_pos, one_div, inv_pow]
    rw [h5]
    exact Real.exp_le_exp.mpr (neg_le_neg hR)
  have h6 := localNorm_nonneg κ₀ H
  have h7 := localNorm_nonneg κ₀ (fun Z ↦ C.diag Z (H Z))
  have h8 := localNorm_nonneg κ₀ (fun Z ↦ H Z - C.diag Z (H Z))
  rw [card_singleton, Nat.cast_one, mul_one, mul_one]
  calc _ ≤ 2 * (protectionScale H κ₀ κ' / lam) * Real.exp (κ₀ - κ') * ‖K‖ +
        2 * |t| * ‖K‖ * ((1 / 2) ^ n * (2 * localNorm κ₀ H) +
          (1 / 2) ^ n * (localNorm κ₀ H + 2 * localNorm κ₀ H)) := by
        gcongr
    _ = _ := by ring

/-- **Violation of the Gauss law at one vertex under the linear protection**: in a state `φ` with
`φ(G_v²) = 0`,
`|φ(τ_t(G_v²))| ≤ 2 ‖G_v‖² ((λ₁ / λ) e^{κ₀ - κ'} + 5 |t| 2^{-n} ‖H‖_{κ₀})`. Compare
arXiv:2007.00668, lines 247–254. -/
theorem linear_violation_le {c : V → ℤ} {v : V}
    (hsep : ∀ Z, P Z → v ∈ Z → #Z ≤ R → Separates G (fun u ↦ (c u : ℝ)) Z v) (t : ℝ)
    {φ : A →ₗ[ℂ] ℂ} (hφ : ∀ X, ‖φ X‖ ≤ ‖X‖) (hφG : φ (G v * G v) = 0) :
    ‖φ (flow (lam • ∑ u, (c u : ℝ) • G u + total H) t (G v * G v))‖ ≤
      2 * ‖G v‖ ^ 2 * (protectionScale H κ₀ κ' / lam * Real.exp (κ₀ - κ') +
        5 * |t| * (1 / 2) ^ n * localNorm κ₀ H) := by
  have h1 := (hφ _).trans (hG.linear_protection hH hHs hl hκ' h hn hlam hR hP hPu hsep
    (hG.square.mem_region v) (fun X hX ↦ hX.mul_right hX) t)
  rw [map_sub, hφG, sub_zero] at h1
  have h2 : ‖G v * G v‖ = ‖G v‖ ^ 2 := by
    have h3 := CStarRing.norm_star_mul_self (x := G v)
    rw [(hG.isSelfAdjoint v).star_eq] at h3
    rw [h3, sq]
  rwa [h2] at h1

/-- **Coefficients that do not depend on the size of the lattice**: if the values of every `G_u`
lie in an interval of length less than `m` and the colouring `χ` is injective on the regions of the
class `P` with at most `R` vertices, the coefficients `c_u = m^{χ(u)}` protect the Gauss law at
every vertex. -/
theorem linear_protection_of_coloring {m : ℤ} {χ : V → ℕ}
    (hχ : ∀ Z, P Z → #Z ≤ R → Set.InjOn χ Z)
    (hm : ∀ u, ∀ μ ∈ spectrum ℝ (G u), ∀ ν ∈ spectrum ℝ (G u), |μ - ν| < m) (v : V) (t : ℝ) :
    ‖flow (lam • ∑ u, ((m ^ χ u : ℤ) : ℝ) • G u + total H) t (G v) - G v‖ ≤
      2 * ‖G v‖ * (protectionScale H κ₀ κ' / lam * Real.exp (κ₀ - κ') +
        5 * |t| * (1 / 2) ^ n * localNorm κ₀ H) :=
  hG.linear_protection hH hHs hl hκ' h hn hlam hR hP hPu
    (fun Z hZ hv hZR ↦ separates_pow hG.hasIntegerSpectrum (hχ Z hZ hZR) (fun u _ ↦ hm u) hv)
    (hG.mem_region v) (fun _ hX ↦ hX) t

end IsGaussFamily

end LGT
