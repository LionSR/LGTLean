/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.LinkSupport
import LGTLean.Models.YangMills.InvariantVacuum
import LGTLean.Models.YangMills.StaticFermions
import LGTLean.Net.ChargeCost

/-!
# The energy of a large charge in Yang–Mills theory

Let `H = Σ_e a_e E_e² + Σ_p (β_p Tr U_p + β̄_p Tr U_p†)`, `a_e > 0`, on a finite lattice with a
compact gauge group `G`, without a cutoff of the electric field, and let `E₀` be its least energy
on all states. The states are not required to be gauge invariant. The divergence of the electric
field at the vertex `v`, `𝒢_v(X) = Σ_{e out of v} E^L_e(X) + Σ_{e into v} E^R_e(X)`, is the colour
charge at `v`; its size is the value `q` of `Σ_c 𝒢_v(T_c)²`. A large charge costs energy, with
constants that depend on the links at `v` only. Let `w_v` be the sum of `1/a_e` over the link ends
at `v` and `d_v` their number.

* For the group `SU(2)` and a state `y` of spin `j > 0` at `v`, `q = j (j + 1)`,

  `(j + 1 - 3 d_v / 4) ‖y‖² ≤ w_v (⟨y, H y⟩ - E₀ ‖y‖²)`

  (`LGT.YangMills.spin_charge_cost`); for `a_e = α` at the links of `v` this is
  `α (j + 1 - 3 d_v / 4) ‖y‖² ≤ d_v (⟨y, H y⟩ - E₀ ‖y‖²)`
  (`LGT.YangMills.spin_charge_cost_of_eq`).
* For every compact group and `K` with `Σ_c T_c² ≤ K`,

  `(2 √(K q) / (1 + 2 |n| K) - K d_v) ‖y‖² ≤ w_v (⟨y, H y⟩ - E₀ ‖y‖²)`

  (`LGT.YangMills.charge_cost`).

The coefficients `β_p` and the lattice do not enter. In the pure theory `E₀` is also the least
energy on the gauge-invariant states (`LGT.YangMills.minMaxValue_physical_zero_eq_leastEnergy`), so
the bounds compare with the vacuum energy.

*Proof.* The matrix entries `U_{ab}` of the variable of a link `e` commute with the plaquette terms
and with the electric energies of the other links, and `Σ_b U_{ab}† U_{ab} = 1`. For a family `Y_a`
of states the states `Σ_a U_{ab} Y_a` have energy at least `E₀`. Summed over `b` this is an
inequality in which `a_e E_e²` contributes a term that is linear in the electric field of `e` at the
end `v` (`LGT.YangMills.re_matrixForm_link`). Divided by `a_e` and summed over the link ends at `v`
it contains the electric fields only in their sum `𝒢_v`. Both `U` and `U†` are used, so that the
charge can be reduced by a representation or by its dual. The families `Y` are chosen in
`LGTLean/Net/ChargeCost.lean`.

For the group `U(1)` the corresponding statement, with charges of either sign, is
`LGT.CompactQED.mul_sub_le_form_of_divergence`. The bounds are about large charges only: for
`j + 1 ≤ 3 d_v / 4` they are empty, and they say nothing about the gap of the gauge-invariant
states.

## Main definitions

* `LGT.YangMills.endWeight` — the sum `w_v` of `1/a_e` over the link ends at a vertex.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct ComplexOrder

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace YangMills

open RepFunctions

/-! ### The Casimir operator of a representation of the Lie algebra -/

/-- **The Casimir operator of a representation of the Lie algebra commutes with the
representation.** -/
theorem commute_sum_mul_self_of_lie {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
    {D : G →* Matrix n n ℂ} {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D}
    (hT : IsColourBasis T) {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] (ρ : lieAlgebra D →ₗ[ℂ] 𝒜)
    (hρ : ∀ X Y, ρ X * ρ Y - ρ Y * ρ X = ρ ⁅X, Y⁆) (X : lieAlgebra D) :
    Commute (ρ X) (∑ c, ρ (T c) * ρ (T c)) := by
  set f : ι → ι → ℂ := fun c d ↦ 2 * (⁅X, T c⁆.val * (T d).val).trace with hf
  have hanti : ∀ c d, f d c = -f c d := fun c d ↦ by
    have h1 : ∀ c, (⁅X, T c⁆ : lieAlgebra D).val = X.val * (T c).val - (T c).val * X.val :=
      fun _ ↦ rfl
    simp only [hf, h1, sub_mul, Matrix.trace_sub]
    rw [Matrix.trace_mul_comm (X.val * (T d).val), ← Matrix.mul_assoc,
      Matrix.trace_mul_comm ((T c).val * X.val), ← Matrix.mul_assoc,
      Matrix.trace_mul_comm ((T d).val * X.val), ← Matrix.mul_assoc]
    have h2 : ((T d).val * (T c).val * X.val).trace = (X.val * (T d).val * (T c).val).trace := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    have h3 : ((T c).val * (T d).val * X.val).trace = (X.val * (T c).val * (T d).val).trace := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    simp only [h2, h3]
    ring
  have h1 : ∀ c, ρ ⁅X, T c⁆ = ∑ d, f c d • ρ (T d) := fun c ↦ by
    have h := congrArg ρ (hT.eq_sum ⁅X, T c⁆)
    simpa only [map_sum, map_smul] using h
  refine sub_eq_zero.1 ?_
  have h2 : ∀ c, ρ X * (ρ (T c) * ρ (T c)) - ρ (T c) * ρ (T c) * ρ X =
      ρ ⁅X, T c⁆ * ρ (T c) + ρ (T c) * ρ ⁅X, T c⁆ := fun c ↦ by
    rw [← hρ]
    noncomm_ring
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp only [h2, h1, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun c d ↦ f c d • (ρ (T c) * ρ (T d))), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun d _ ↦ by rw [hanti c d, neg_smul, add_neg_cancel]

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] {κM : V → Type*}
  [∀ v, Fintype (κM v)] (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) {ι : Type*} [Fintype ι]
  [DecidableEq ι] {T : ι → lieAlgebra D} {P : Type*} [Fintype P]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
  (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
  (matter : ∀ v, Matter D (Module.End ℂ (MM v))) {a : E → ℝ} (β : P → ℂ)
  (plaq : P → Σ x : V, Λ.Path x x)

omit [Fintype V] [Fintype E] [∀ v, Fintype (κM v)] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [Fintype P] in
/-- Multiplication by a function of a link commutes with the Wilson loops. -/
theorem commute_linkEmb_lmul_wilsonLoop (e : E) (f : Space D) {x : V} (p : Λ.Path x x) :
    Commute ((system Λ matter).linkEmb e (Algebra.lmul ℂ (Space D) f))
      ((system Λ matter).wilsonLoop p) := by
  have h1 : ∀ f' : Space D,
      Commute (Algebra.lmul ℂ (Space D) f) (Algebra.lmul ℂ (Space D) f') := fun f' ↦
    (Commute.all f f').map (Algebra.lmul ℂ (Space D))
  have h2 : ∀ (e' : E) (f' : Space D),
      Commute ((system Λ matter).linkEmb e (Algebra.lmul ℂ (Space D) f))
        ((system Λ matter).linkEmb e' (Algebra.lmul ℂ (Space D) f')) := fun e' f' ↦ by
    by_cases he : e = e'
    · subst he
      exact (h1 f').map ((system Λ matter).linkEmb e)
    · exact (system Λ matter).link_commute he _ _
  exact .sum_right _ _ _ fun i _ ↦ (system Λ matter).commute_wilsonLine_of_links p
    (fun e' _ a b ↦ ⟨h2 e' (coeff D a b), h2 e' (coeffInv D a b)⟩) i i

omit [Fintype V] [∀ v, Fintype (κM v)] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [DecidableEq ι] in
/-- Multiplication by a function of a link commutes with the Hamiltonian without the electric
energy of the link. -/
theorem commute_hamiltonian_sub_linkEmb_lmul (e : E) (f : Space D) :
    Commute (couplingHamiltonian Λ matter T a β plaq -
        (a e : ℂ) • (system Λ matter).linkEmb e (casimir T))
      ((system Λ matter).linkEmb e (Algebra.lmul ℂ (Space D) f)) := by
  rw [couplingHamiltonian, GaugeSystem.electric, ← Finset.add_sum_erase _ _ (Finset.mem_univ e),
    map_smul, add_assoc, add_sub_cancel_left]
  refine .add_left (.sum_left _ _ _ fun e' he' ↦ ?_) (.sum_left _ _ _ fun p _ ↦ ?_)
  · exact (system Λ matter).link_commute (Finset.ne_of_mem_erase he') _ _
  · exact .add_left ((commute_linkEmb_lmul_wilsonLoop matter e f _).symm.smul_left _)
      ((commute_linkEmb_lmul_wilsonLoop matter e f _).symm.smul_left _)

local notation "𝓗" => couplingHamiltonian Λ matter T a β plaq

local notation "E₀" => leastEnergy bM μ 𝓗

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [∀ v, Fintype (κM v)]
  [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [Fintype P] [DecidableEq ι] [Fintype ι] in
/-- The commutators of the electric fields with a link variable, for one of the four choices of a
field and a variable. -/
theorem linkEmb_commutator [DecidableEq V] [DecidableEq E] (e : E) {t : ι → Matrix n n ℂ}
    {F : ι → Module.End ℂ (Space D)} {u : Matrix n n (Module.End ℂ (Space D))}
    (hF : ∀ c i k, F c * u i k - u i k * F c = -∑ x, t c i x • u x k) (c : ι) (i k : n) :
    (system Λ matter).linkEmb e (F c) * (system Λ matter).linkEmb e (u i k) -
      (system Λ matter).linkEmb e (u i k) * (system Λ matter).linkEmb e (F c) =
        -∑ x, t c i x • (system Λ matter).linkEmb e (u x k) := by
  rw [← map_mul, ← map_mul, ← map_sub, hF, map_neg, map_sum]
  simp only [map_smul]

omit [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [DecidableEq ι]
  [∀ v, Fintype (κM v)] [Fintype ι] [Fintype P] in
/-- The adjoint of the multiplication by a function of a link. -/
theorem isAdjoint_linkEmb_lmul [IsFiniteMeasure μ] {κ : Type*} {b : Module.Basis κ ℂ (Space D)}
    (hb : ∀ φ χ, haarInner μ hD hU φ χ = basisInner b φ χ) (e : E) {f f' : Space D}
    (hf : ∀ φ χ, haarInner μ hD hU (f * φ) χ = haarInner μ hD hU φ (f' * χ)) :
    IsAdjoint (productBasis bM fun _ : E ↦ b)
      ((system Λ matter).linkEmb e (Algebra.lmul ℂ (Space D) f))
      ((system Λ matter).linkEmb e (Algebra.lmul ℂ (Space D) f')) := by
  have h : IsAdjoint b (Algebra.lmul ℂ (Space D) f) (Algebra.lmul ℂ (Space D) f') := fun φ χ ↦ by
    rw [← hb, ← hb]
    exact hf φ χ
  exact GaugeSystem.isAdjoint_linkEmb (bM := bM) (bL := fun _ : E ↦ b)
    (link := fun _ ↦ gaugeLink D) (matter := matter) (e := e) h

section Link

variable {κ : Type*} {b : Module.Basis κ ℂ (Space D)}
  (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f')
  {H : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))} {r : ℝ}
  (hE : ∀ x, r * (basisInner (productBasis bM fun _ : E ↦ b) x x).re ≤
    (basisInner (productBasis bM fun _ : E ↦ b) x (H x)).re)
  (hH : ∀ e f, Commute (H - (a e : ℂ) • (system Λ matter).linkEmb e (casimir T))
    ((system Λ matter).linkEmb e (Algebra.lmul ℂ (Space D) f)))
  (ha : ∀ e, 0 < a e) {K : ℝ}

include hb hE hH ha

/-- The inequality of a link for one of the four choices of a field and a variable. -/
theorem re_matrixForm_link (e : E) {t : ι → Matrix n n ℂ} {F : ι → Module.End ℂ (Space D)}
    (hFF : ∑ c, F c * F c = casimir T) {f f' : n → n → Space D}
    (hf : ∀ i k φ χ, haarInner μ hD hU (f i k * φ) χ = haarInner μ hD hU φ (f' k i * χ))
    (hff : ∀ i i', ∑ k, f' k i * f i' k = if i = i' then 1 else 0)
    (hF : ∀ c i k, F c * Algebra.lmul ℂ (Space D) (f i k) - Algebra.lmul ℂ (Space D) (f i k) * F c =
      -∑ x, t c i x • Algebra.lmul ℂ (Space D) (f x k))
    (hK : ((K : ℂ) • (1 : Matrix n n ℂ) - ∑ c, t c * t c).PosSemidef)
    (Y : n → (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    0 ≤ (matrixForm (productBasis bM fun _ : E ↦ b) Y
      (Matrix.scalar n ((((a e)⁻¹ : ℝ) : ℂ) • (H - (r : ℂ) • 1) + (K : ℂ) • 1) -
        (2 : ℂ) • chargeMatrix (fun c ↦ (t c)ᵀ)
          fun c ↦ (system Λ matter).linkEmb e (F c))).re := by
  set u : Matrix n n (Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))) :=
    Matrix.of fun i k ↦ (system Λ matter).linkEmb e (Algebra.lmul ℂ (Space D) (f i k)) with hu
  set w : Matrix n n (Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))) :=
    Matrix.of fun i k ↦ (system Λ matter).linkEmb e (Algebra.lmul ℂ (Space D) (f' i k)) with hw
  have h1 : ∀ i k, IsAdjoint (productBasis bM fun _ : E ↦ b) (u i k) (w k i) := fun i k ↦
    isAdjoint_linkEmb_lmul (Λ := Λ) bM μ hD hU matter hb e (hf i k)
  have h2 : ∀ i i', ∑ k, w k i * u i' k = if i = i' then 1 else 0 := fun i i' ↦ by
    simp only [hu, hw, Matrix.of_apply, ← map_mul, ← map_sum, hff]
    split_ifs
    · rw [map_one, map_one]
    · rw [map_zero, map_zero]
  have h3 : ∀ c i k, (system Λ matter).linkEmb e (F c) * u i k -
      u i k * (system Λ matter).linkEmb e (F c) = -∑ x, t c i x • u x k :=
    linkEmb_commutator matter e (u := Matrix.of fun i k ↦ Algebra.lmul ℂ (Space D) (f i k)) hF
  have h4 : ∀ i k, Commute (H - (a e : ℂ) • ∑ c, (system Λ matter).linkEmb e (F c) *
      (system Λ matter).linkEmb e (F c)) (u i k) := fun i k ↦ by
    have h5 : ∑ c, (system Λ matter).linkEmb e (F c) * (system Λ matter).linkEmb e (F c) =
        (system Λ matter).linkEmb e (casimir T) := by
      rw [← hFF, map_sum]
      exact Finset.sum_congr rfl fun c _ ↦ (map_mul _ _ _).symm
    rw [h5]
    exact hH e _
  exact re_matrixForm_nonneg_of_multiplet hE h1 h2 h3 (ha e) h4 hK Y

end Link

/-- The sum of `1/a_e` over the link ends at the vertex `v`. A loop at `v` counts twice. -/
def endWeight (Λ : Lattice V E) (a : E → ℝ) (v : V) : ℝ :=
  ∑ e with Λ.src e = v, (a e)⁻¹ + ∑ e with Λ.dst e = v, (a e)⁻¹

omit [Fintype V] [DecidableEq E] in
/-- For equal coefficients at the links of `v` the weight is the number of link ends over the
coefficient. -/
theorem endWeight_eq {α : ℝ} {v : V} (h : ∀ e, Λ.src e = v ∨ Λ.dst e = v → a e = α) :
    endWeight Λ a v = Λ.linkDegree Finset.univ v / α := by
  have h1 : ∑ e with Λ.src e = v, (a e)⁻¹ = ∑ e with Λ.src e = v, α⁻¹ :=
    Finset.sum_congr rfl fun e he ↦ by rw [h e (.inl (Finset.mem_filter.1 he).2)]
  have h2 : ∑ e with Λ.dst e = v, (a e)⁻¹ = ∑ e with Λ.dst e = v, α⁻¹ :=
    Finset.sum_congr rfl fun e he ↦ by rw [h e (.inr (Finset.mem_filter.1 he).2)]
  rw [endWeight, h1, h2, Finset.sum_const, Finset.sum_const, Lattice.linkDegree, nsmul_eq_mul,
    nsmul_eq_mul]
  push_cast
  ring

/-- The divergence of the electric field at `v` in the direction `X`. -/
local notation "𝒢[" v "]" => gauss Λ matter 0 v

omit [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] in
/-- The link variable is the adjoint of the reverse link variable. -/
theorem haarInner_coeffInv [IsFiniteMeasure μ] (i k : n) (f f' : Space D) :
    haarInner μ hD hU (coeffInv D i k * f) f' = haarInner μ hD hU f (coeff D k i * f') := by
  have h := haarInner_linkU μ hD hU k i f' f
  rw [linkU_apply, linkUrev_apply] at h
  rw [← star_haarInner, ← h, star_haarInner]

section Vertex

variable {κ : Type*} {b : Module.Basis κ ℂ (Space D)}
  (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f')
  {H : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))} {r : ℝ}
  (hE : ∀ x, r * (basisInner (productBasis bM fun _ : E ↦ b) x x).re ≤
    (basisInner (productBasis bM fun _ : E ↦ b) x (H x)).re)
  (hH : ∀ e f, Commute (H - (a e : ℂ) • (system Λ matter).linkEmb e (casimir T))
    ((system Λ matter).linkEmb e (Algebra.lmul ℂ (Space D) f)))
  (ha : ∀ e, 0 < a e) {K : ℝ}

omit [∀ v, Fintype (κM v)] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [DecidableEq ι] in
/-- The sum of the inequalities of the link ends at a vertex. -/
theorem re_matrixForm_vertex_of_links (v : V) (t : ι → Matrix n n ℂ)
    {H : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
    (Y : n → (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))
    (h1 : ∀ e, 0 ≤ (matrixForm (productBasis bM fun _ : E ↦ b) Y
      (Matrix.scalar n ((((a e)⁻¹ : ℝ) : ℂ) • H + (K : ℂ) • 1) -
        (2 : ℂ) • chargeMatrix t fun c ↦ (system Λ matter).linkEmb e (leftGen D (T c)))).re)
    (h2 : ∀ e, 0 ≤ (matrixForm (productBasis bM fun _ : E ↦ b) Y
      (Matrix.scalar n ((((a e)⁻¹ : ℝ) : ℂ) • H + (K : ℂ) • 1) -
        (2 : ℂ) • chargeMatrix t fun c ↦ (system Λ matter).linkEmb e (rightGen D (T c)))).re) :
    0 ≤ (matrixForm (productBasis bM fun _ : E ↦ b) Y
      (Matrix.scalar n ((endWeight Λ a v : ℂ) • H +
          ((K * Λ.linkDegree Finset.univ v : ℝ) : ℂ) • 1) -
        (2 : ℂ) • chargeMatrix t fun c ↦ 𝒢[v] (T c))).re := by
  have h3 := add_nonneg (Finset.sum_nonneg fun e (_ : e ∈ Finset.univ.filter (Λ.src · = v)) ↦ h1 e)
    (Finset.sum_nonneg fun e (_ : e ∈ Finset.univ.filter (Λ.dst · = v)) ↦ h2 e)
  rw [← Complex.re_sum, ← Complex.re_sum, ← map_sum, ← map_sum, ← Complex.add_re, ← map_add] at h3
  convert h3 using 3
  have hg : ∀ c, 𝒢[v] (T c) = ∑ e with Λ.src e = v, (system Λ matter).linkEmb e (leftGen D (T c)) +
      ∑ e with Λ.dst e = v, (system Λ matter).linkEmb e (rightGen D (T c)) := fun c ↦ by
    rw [gauss_apply, GaugeSystem.gauss]
    simp
  refine Matrix.ext fun i i' ↦ ?_
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
    chargeMatrix_apply, hg, smul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.smul_sum, Matrix.scalar_apply, Matrix.diagonal_apply]
  rw [Finset.sum_comm (s := Finset.univ.filter (Λ.src · = v)),
    Finset.sum_comm (s := Finset.univ.filter (Λ.dst · = v))]
  by_cases hi : i = i'
  · simp only [hi, ite_true, Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_smul,
      endWeight, Lattice.linkDegree]
    push_cast
    module
  · simp only [hi, ite_false, Finset.sum_const_zero]
    abel

include hb hE hH ha

/-- **The inequality of a vertex**, with the link variables of the links that leave it. -/
theorem re_matrixForm_vertex (hT : IsColourBasis T)
    (hK : ((K : ℂ) • (1 : Matrix n n ℂ) - ∑ c, (T c).val * (T c).val).PosSemidef) (v : V)
    (Y : n → (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    0 ≤ (matrixForm (productBasis bM fun _ : E ↦ b) Y
      (Matrix.scalar n ((endWeight Λ a v : ℂ) • (H - (r : ℂ) • 1) +
          ((K * Λ.linkDegree Finset.univ v : ℝ) : ℂ) • 1) -
        (2 : ℂ) • chargeMatrix (fun c ↦ (T c).valᵀ) fun c ↦ 𝒢[v] (T c))).re := by
  refine re_matrixForm_vertex_of_links bM matter v _ Y (fun e ↦ ?_) fun e ↦ ?_
  · refine re_matrixForm_link bM μ hD hU matter hb hE hH ha e (t := fun c ↦ (T c).val)
      (F := fun c ↦ leftGen D (T c)) rfl (f := coeff D) (f' := coeffInv D)
      (fun i k ↦ haarInner_linkU μ hD hU i k) (fun i i' ↦ ?_)
      (fun c i k ↦ leftGen_mul_linkU_sub (T c) i k) hK Y
    simp only [mul_comm (coeffInv D _ _), sum_coeff_mul_coeffInv, eq_comm (a := i)]
  · refine re_matrixForm_link bM μ hD hU matter hb hE hH ha e (t := fun c ↦ (T c).val)
      (F := fun c ↦ rightGen D (T c)) (sum_rightGen_mul_self hT) (f := coeffInv D) (f' := coeff D)
      (fun i k φ χ ↦ ?_) (fun i i' ↦ ?_) (fun c i k ↦ rightGen_mul_linkUrev_sub (T c) i k) hK Y
    · exact haarInner_coeffInv μ hD hU i k φ χ
    · simp only [mul_comm (coeff D _ _), sum_coeffInv_mul_coeff, eq_comm (a := i)]

/-- **The inequality of a vertex**, with the inverse link variables of the links that leave it. -/
theorem re_matrixForm_vertex_neg (hT : IsColourBasis T)
    (hK : ((K : ℂ) • (1 : Matrix n n ℂ) - ∑ c, (T c).val * (T c).val).PosSemidef) (v : V)
    (Y : n → (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    0 ≤ (matrixForm (productBasis bM fun _ : E ↦ b) Y
      (Matrix.scalar n ((endWeight Λ a v : ℂ) • (H - (r : ℂ) • 1) +
          ((K * Λ.linkDegree Finset.univ v : ℝ) : ℂ) • 1) -
        (2 : ℂ) • chargeMatrix (fun c ↦ -(T c).val) fun c ↦ 𝒢[v] (T c))).re := by
  have hK' : ((K : ℂ) • (1 : Matrix n n ℂ) - ∑ c, -(T c).valᵀ * -(T c).valᵀ).PosSemidef := by
    have h3 := hK.transpose
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.transpose_sum] at h3
    simpa only [neg_mul_neg, ← Matrix.transpose_mul] using h3
  have ht : (fun c ↦ (-(T c).valᵀ)ᵀ) = fun c ↦ -(T c).val := by
    simp only [Matrix.transpose_neg, Matrix.transpose_transpose]
  rw [← ht]
  refine re_matrixForm_vertex_of_links bM matter v _ Y (fun e ↦ ?_) fun e ↦ ?_
  · refine re_matrixForm_link bM μ hD hU matter hb hE hH ha e (t := fun c ↦ -(T c).valᵀ)
      (F := fun c ↦ leftGen D (T c)) rfl (f := fun i k ↦ coeffInv D k i)
      (f' := fun k i ↦ coeff D i k) (fun i k φ χ ↦ ?_) (fun i i' ↦ ?_) (fun c i k ↦ ?_) hK' Y
    · exact haarInner_coeffInv μ hD hU k i φ χ
    · simp only [sum_coeff_mul_coeffInv]
    · refine (leftGen_mul_linkUrev_sub (T c) k i).trans ?_
      simp only [Matrix.neg_apply, Matrix.transpose_apply, neg_smul, Finset.sum_neg_distrib,
        neg_neg]
      rfl
  · refine re_matrixForm_link bM μ hD hU matter hb hE hH ha e (t := fun c ↦ -(T c).valᵀ)
      (F := fun c ↦ rightGen D (T c)) (sum_rightGen_mul_self hT) (f := fun i k ↦ coeff D k i)
      (f' := fun k i ↦ coeffInv D i k) (fun i k φ χ ↦ ?_) (fun i i' ↦ ?_) (fun c i k ↦ ?_) hK' Y
    · exact haarInner_linkU μ hD hU k i φ χ
    · simp only [sum_coeffInv_mul_coeff]
    · refine (rightGen_mul_linkU_sub (T c) k i).trans ?_
      simp only [Matrix.neg_apply, Matrix.transpose_apply, neg_smul, Finset.sum_neg_distrib,
        neg_neg]
      rfl

end Vertex

/-! ### The bounds -/

omit [∀ v, Fintype (κM v)] [μ.IsOpenPosMeasure] [Fintype P] [Fintype ι] [DecidableEq ι] in
/-- The divergence of the electric field in the direction of a Hermitian generator is
symmetric. -/
theorem isAdjoint_gauss_zero {κ : Type*} {b : Module.Basis κ ℂ (Space D)}
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f') (v : V) {X : lieAlgebra D}
    (hX : X.val.IsHermitian) :
    IsAdjoint (productBasis bM fun _ : E ↦ b) (𝒢[v] X) (𝒢[v] X) := by
  have _ : μ.IsMulRightInvariant := isMulRightInvariant_of_compactSpace μ
  have h1 : IsAdjoint b (leftGen D X) (leftGen D X) := fun φ χ ↦ by
    rw [← hb, ← hb]
    exact haarInner_leftGen μ hD hU hX φ χ
  have h2 : IsAdjoint b (rightGen D X) (rightGen D X) := fun φ χ ↦ by
    rw [← hb, ← hb]
    exact haarInner_rightGen μ hD hU hX φ χ
  have h3 : ∀ e {A : Module.End ℂ (Space D)}, IsAdjoint b A A →
      IsAdjoint (productBasis bM fun _ : E ↦ b) ((system Λ matter).linkEmb e A)
        ((system Λ matter).linkEmb e A) := fun e A hA ↦
    GaugeSystem.isAdjoint_linkEmb (bM := bM) (bL := fun _ : E ↦ b)
      (link := fun _ ↦ gaugeLink D) (matter := matter) (e := e) hA
  have hg : 𝒢[v] X = ∑ e with Λ.src e = v, (system Λ matter).linkEmb e (leftGen D X) +
      ∑ e with Λ.dst e = v, (system Λ matter).linkEmb e (rightGen D X) := by
    rw [gauss_apply, GaugeSystem.gauss]
    simp
  rw [hg]
  exact (IsAdjoint.sum _ fun e _ ↦ h3 e h1).add (.sum _ fun e _ ↦ h3 e h2)

omit [Fintype V] [∀ v, Fintype (κM v)] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- The Hamiltonian commutes with the divergence of the electric field. -/
theorem commute_couplingHamiltonian_gauss_zero (hT : IsColourBasis T) (v : V)
    (X : lieAlgebra D) : Commute 𝓗 (𝒢[v] X) := by
  have hW : ∀ {x : V} (p : Λ.Path x x), Commute ((system Λ matter).wilsonLoop p) (𝒢[v] X) :=
    fun p ↦ (commute_gauss_wilsonLoop Λ matter v X p).symm
  have hg : 𝒢[v] X = ∑ e with Λ.src e = v, (system Λ matter).linkEmb e (leftGen D X) +
      ∑ e with Λ.dst e = v, (system Λ matter).linkEmb e (rightGen D X) := by
    rw [gauss_apply, GaugeSystem.gauss]
    simp
  have hC : ∀ e e' {A : Module.End ℂ (Space D)}, Commute (casimir T) A →
      Commute ((system Λ matter).linkEmb e ((a e : ℂ) • casimir T))
        ((system Λ matter).linkEmb e' A) := fun e e' A hA ↦ by
    by_cases he : e = e'
    · subst he
      exact (hA.smul_left _).map ((system Λ matter).linkEmb e)
    · exact (system Λ matter).link_commute he _ _
  rw [couplingHamiltonian, GaugeSystem.electric]
  refine .add_left (.sum_left _ _ _ fun e _ ↦ ?_) (.sum_left _ _ _ fun p _ ↦ ?_)
  · rw [hg]
    exact .add_right (.sum_right _ _ _ fun e' _ ↦ hC e e' (commute_casimir_leftGen hT X))
      (.sum_right _ _ _ fun e' _ ↦ hC e e' (commute_casimir_rightGen T X))
  · exact .add_left ((hW _).smul_left _) ((hW _).smul_left _)

omit [Fintype V] [∀ v, Fintype (κM v)] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [Fintype P] [Fintype ι] [DecidableEq ι] in
/-- The divergence of the electric field represents the Lie algebra. -/
theorem gauss_zero_lie (v : V) (X Y : lieAlgebra D) :
    𝒢[v] X * 𝒢[v] Y - 𝒢[v] Y * 𝒢[v] X = 𝒢[v] ⁅X, Y⁆ :=
  gauss_lie Λ matter (Q := 0) (fun _ _ _ ↦ by
    simp only [Pi.zero_apply, LinearMap.zero_apply, mul_zero, sub_zero]) v X Y

omit [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V] in
/-- The operator `w (H - E₀) + r` commutes with what commutes with `H`. -/
theorem commute_smul_sub_add {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] {H X : 𝒜} (h : Commute H X)
    (w z r : ℂ) : Commute (w • (H - z • 1) + r • 1) X :=
  ((h.sub_left ((Commute.one_left X).smul_left z)).smul_left w).add_left
    ((Commute.one_left X).smul_left r)

variable (a) in
/-- The data of the proofs: an orthonormal basis of the states and the lower bound `E₀`. -/
theorem exists_basis_leastEnergy_le (hT : IsColourBasis T) (ha : ∀ e, 0 < a e) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space D)),
      (∀ f f', haarInner μ hD hU f f' = basisInner b f f') ∧
      ∀ x, E₀ * (basisInner (productBasis bM fun _ : E ↦ b) x x).re ≤
        (basisInner (productBasis bM fun _ : E ↦ b) x (𝓗 x)).re := by
  obtain ⟨κ, b, ev, hb, -⟩ := exists_basis_isDiagonalAddTerms (Λ := Λ) bM μ hD hU matter β plaq hT
  refine ⟨κ, b, hb, fun x ↦ ?_⟩
  have h1 := bddBelow_rayleighBounds_of_nonneg (bM := bM) (μ := μ) (matter := matter) (β := β)
    (plaq := plaq) hD hU hT (fun e ↦ (ha e).le) ⊤ 0
  rw [rayleighBounds_eq bM μ hD hU hb] at h1
  rw [leastEnergy, minMaxValue, rayleighBounds_eq bM μ hD hU hb, re_basisInner_self]
  exact minMaxValueOn_top_mul_le h1 x

/-- Every number below the least energy is a lower bound of the energies, in the product basis of
any orthonormal basis of the functions of a link. -/
theorem mul_le_re_basisInner_of_le_leastEnergy (hT : IsColourBasis T) (ha : ∀ e, 0 < a e)
    {κ : Type*} {b : Module.Basis κ ℂ (Space D)}
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f') {r : ℝ} (hr : r ≤ E₀)
    (x : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    r * (basisInner (productBasis bM fun _ : E ↦ b) x x).re ≤
      (basisInner (productBasis bM fun _ : E ↦ b) x (𝓗 x)).re := by
  obtain ⟨κ', b', hb', hE'⟩ := exists_basis_leastEnergy_le bM μ hD hU matter a β plaq hT ha
  have h1 := hE' x
  rw [← latticeInner_eq_basisInner bM μ hD hU hb', ← latticeInner_eq_basisInner bM μ hD hU hb',
    latticeInner_eq_basisInner bM μ hD hU hb, latticeInner_eq_basisInner bM μ hD hU hb] at h1
  exact (mul_le_mul_of_nonneg_right hr (re_basisInner_self_nonneg x)).trans h1

include hD hU in
/-- **The energy of a large charge, for every compact gauge group.** Let `y` be a state on which the
divergence of the electric field at `v` has the size `Σ_c 𝒢_v(T_c)² = q`. Then

`(2 √(K q) / (1 + 2 |n| K) - K d_v) ‖y‖² ≤ w_v (⟨y, H y⟩ - E₀ ‖y‖²)`

for every `K > 0` with `Σ_c T_c² ≤ K`. The least energy `E₀` is that of all states, `d_v` is the
number of link ends at `v` and `w_v` the sum of `1/a_e` over them. No cutoff is used, and the bound
does not depend on the rest of the lattice or on the magnetic coefficients. -/
theorem charge_cost (hT : IsColourBasis T) (hTh : ∀ c, (T c).val.IsHermitian)
    (ha : ∀ e, 0 < a e) {K : ℝ} (hK0 : 0 < K)
    (hK : ((K : ℂ) • (1 : Matrix n n ℂ) - ∑ c, (T c).val * (T c).val).PosSemidef) (v : V) {q : ℝ}
    (hq : 0 ≤ q) {y : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
    (hy : (∑ c, 𝒢[v] (T c) * 𝒢[v] (T c)) y = (q : ℂ) • y) :
    (2 * √(K * q) / (1 + 2 * Fintype.card n * K) - K * Λ.linkDegree Finset.univ v) *
        (latticeInner bM μ y y).re ≤
      endWeight Λ a v * ((latticeInner bM μ y (𝓗 y)).re - E₀ * (latticeInner bM μ y y).re) := by
  obtain ⟨κ, b, hb, hE⟩ := exists_basis_leastEnergy_le bM μ hD hU matter a β plaq hT ha
  rw [latticeInner_eq_basisInner bM μ hD hU hb, latticeInner_eq_basisInner bM μ hD hU hb]
  have hw : 0 ≤ endWeight Λ a v := add_nonneg
    (Finset.sum_nonneg fun e _ ↦ (inv_pos.2 (ha e)).le)
    (Finset.sum_nonneg fun e _ ↦ (inv_pos.2 (ha e)).le)
  have hN := re_basisInner_self_nonneg (b := productBasis bM fun _ : E ↦ b) y
  rcases hq.eq_or_lt with rfl | hq0
  · rw [mul_zero, Real.sqrt_zero, mul_zero, zero_div, zero_sub, neg_mul]
    exact (neg_nonpos.2 (by positivity)).trans (mul_nonneg hw (sub_nonneg.2 (hE y)))
  have hcomm : ∀ e f, Commute (𝓗 - (a e : ℂ) • (system Λ matter).linkEmb e (casimir T))
      ((system Λ matter).linkEmb e (Algebra.lmul ℂ (Space D) f)) :=
    commute_hamiltonian_sub_linkEmb_lmul matter β plaq
  have hS := re_matrixForm_vertex bM μ hD hU matter hb hE hcomm ha hT hK v
  have hS' := re_matrixForm_vertex_neg bM μ hD hU matter hb hE hcomm ha hT hK v
  have hlie : ∀ X Y, 𝒢[v] X * 𝒢[v] Y - 𝒢[v] Y * 𝒢[v] X = 𝒢[v] ⁅X, Y⁆ :=
    gauss_zero_lie matter v
  have h1 := two_mul_sqrt_mul_le_of_matrixForm (b := productBasis bM fun _ : E ↦ b)
    (G := fun c ↦ 𝒢[v] (T c)) (fun c ↦ isAdjoint_gauss_zero bM μ hD hU matter hb v (hTh c))
    (fun c ↦ commute_sum_mul_self_of_lie hT (𝒢[v]) hlie (T c))
    (fun c ↦ commute_smul_sub_add (commute_couplingHamiltonian_gauss_zero matter β plaq hT v (T c))
      (endWeight Λ a v) E₀ ((K * Λ.linkDegree Finset.univ v : ℝ) : ℂ)) hy
    (t := fun c ↦ (T c).valᵀ) (fun c ↦ (hTh c).transpose) (fun c d ↦ by
      rw [← Matrix.transpose_mul, Matrix.trace_transpose, hT.trace_mul]
      exact if_congr eq_comm rfl rfl) hK0 hq0 (by
      have h3 := hK.transpose
      rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
        Matrix.transpose_sum] at h3
      simpa only [← Matrix.transpose_mul] using h3) hS hS'
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, one_apply_eq_self, map_add, map_smul, map_smul, map_sub, map_smul,
    Complex.add_re, smul_eq_mul, smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, Complex.sub_re, Complex.re_ofReal_mul] at h1
  have h2 : 0 < 1 + 2 * (Fintype.card n : ℝ) * K := by positivity
  rw [sub_mul, div_mul_eq_mul_div, sub_le_iff_le_add, div_le_iff₀ h2]
  linarith

/-! ### The group `SU(2)` -/

section SpecialUnitary

open SpinCover

/-- `Σ_c (σ_c/2)² = 3/4`. -/
theorem sum_spinBasis_mul_self :
    ∑ c, (spinBasis c).val * (spinBasis c).val = (3 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h : ∀ c, (spinBasis c).val * (spinBasis c).val =
      (1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := fun c ↦ by
    change ((1 / 2 : ℂ) • pauli c) * ((1 / 2 : ℂ) • pauli c) = _
    rw [smul_mul_smul_comm, pauli_mul_self]
    norm_num
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  module

theorem isHermitian_spinBasis (c : Fin 3) : (spinBasis c).val.IsHermitian := by
  change ((1 / 2 : ℂ) • pauli c).IsHermitian
  ext i j
  fin_cases c <;> fin_cases i <;> fin_cases j <;> simp [pauli]

/-- `[σ_a/2, σ_b/2] = i σ_c/2` for the cyclic permutations `(a, b, c)` of the three generators. -/
theorem spinBasis_lie (a b c : Fin 3)
    (h : (a, b, c) = (0, 1, 2) ∨ (a, b, c) = (1, 2, 0) ∨ (a, b, c) = (2, 0, 1)) :
    ⁅spinBasis a, spinBasis b⁆ = Complex.I • spinBasis c := by
  refine Subtype.ext ?_
  change ((1 / 2 : ℂ) • pauli a) * ((1 / 2 : ℂ) • pauli b) -
    ((1 / 2 : ℂ) • pauli b) * ((1 / 2 : ℂ) • pauli a) = Complex.I • ((1 / 2 : ℂ) • pauli c)
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> ext i j <;>
    fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply] <;> ring_nf <;>
    simp <;> norm_num

/-- **`S² = Q/4 + S/2` for `S = -Σ_c σ_c/2 ⊗ G_c`**, if the `G_c` satisfy the relations of angular
momenta. -/
theorem chargeMatrix_neg_spinBasis_mul_self {M : Type*} [AddCommGroup M] [Module ℂ M]
    {g : Fin 3 → Module.End ℂ M} (h01 : g 0 * g 1 - g 1 * g 0 = Complex.I • g 2)
    (h12 : g 1 * g 2 - g 2 * g 1 = Complex.I • g 0)
    (h20 : g 2 * g 0 - g 0 * g 2 = Complex.I • g 1) :
    chargeMatrix (fun c ↦ -(spinBasis c).val) g * chargeMatrix (fun c ↦ -(spinBasis c).val) g =
      (1 / 4 : ℂ) • Matrix.scalar (Fin 2) (∑ c, g c * g c) +
        (1 / 2 : ℂ) • chargeMatrix (fun c ↦ -(spinBasis c).val) g := by
  have h1 : ∀ i j, chargeMatrix (fun c ↦ -(spinBasis c).val) g i j =
      ∑ c, (-(1 / 2 : ℂ) * pauli c i j) • g c := fun i j ↦ by
    rw [chargeMatrix_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    change (-((1 / 2 : ℂ) • pauli c)) i j • g c = _
    rw [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, neg_mul]
  have e01 := sub_eq_iff_eq_add.1 h01
  have e12 := sub_eq_iff_eq_add.1 h12
  have e20 := sub_eq_iff_eq_add.1 h20
  have hI := Complex.I_mul_I
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, h1, Fin.sum_univ_two,
      Fin.sum_univ_three, Matrix.scalar_apply, Matrix.diagonal_apply] <;>
    simp [pauli, add_mul, mul_add, smul_smul] <;>
    simp only [e01, e12, e20, smul_add, smul_smul] <;>
    match_scalars <;> ring_nf <;> simp <;> norm_num

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] {κM : V → Type*}
  [∀ v, Fintype (κM v)] (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) {P : Type*} [Fintype P]
  (μ : Measure (specialUnitaryGroup (Fin 2) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure]
  (matter : ∀ v, Matter (specialUnitaryHom (Fin 2)) (Module.End ℂ (MM v))) {a : E → ℝ} (β : P → ℂ)
  (plaq : P → Σ x : V, Λ.Path x x)

/-- **The energy of a large colour charge for `SU(2)`.** Let `y` be a state of total spin `j > 0` at
the vertex `v`: `Σ_c 𝒢_v(σ_c/2)² y = j (j + 1) y` for the divergence `𝒢_v` of the electric field.
Then

`(j + 1 - 3 d_v / 4) ‖y‖² ≤ w_v (⟨y, H y⟩ - E₀ ‖y‖²)`,

where `E₀` is the least energy of all states, `d_v` the number of link ends at `v` and `w_v` the sum
of `1/a_e` over them. No cutoff is used, and the bound does not depend on the rest of the lattice or
on the magnetic coefficients. -/
theorem spin_charge_cost (ha : ∀ e, 0 < a e) (v : V) {j : ℝ} (hj : 0 < j)
    {y : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space (specialUnitaryHom (Fin 2)))}
    (hy : (∑ c, gauss Λ matter 0 v (spinBasis c) * gauss Λ matter 0 v (spinBasis c)) y =
      ((j * (j + 1) : ℝ) : ℂ) • y) :
    (j + 1 - 3 / 4 * Λ.linkDegree Finset.univ v) * (latticeInner bM μ y y).re ≤
      endWeight Λ a v *
        ((latticeInner bM μ y (couplingHamiltonian Λ matter spinBasis a β plaq y)).re -
          leastEnergy bM μ (couplingHamiltonian Λ matter spinBasis a β plaq) *
            (latticeInner bM μ y y).re) := by
  have hD : Continuous (specialUnitaryHom (Fin 2)) := continuous_specialUnitaryHom
  have hU : ∀ g, specialUnitaryHom (Fin 2) g ∈ unitaryGroup (Fin 2) ℂ :=
    specialUnitaryHom_mem_unitaryGroup
  have hT := isColourBasis_spinBasis
  obtain ⟨κ, b, hb, hE⟩ := exists_basis_leastEnergy_le bM μ hD hU matter a β plaq hT ha
  rw [latticeInner_eq_basisInner bM μ hD hU hb, latticeInner_eq_basisInner bM μ hD hU hb]
  set H := couplingHamiltonian Λ matter spinBasis a β plaq with hH
  set r := leastEnergy bM μ H with hr
  have hcomm : ∀ e f, Commute (H - (a e : ℂ) • (system Λ matter).linkEmb e (casimir spinBasis))
      ((system Λ matter).linkEmb e (Algebra.lmul ℂ (Space (specialUnitaryHom (Fin 2))) f)) :=
    commute_hamiltonian_sub_linkEmb_lmul matter β plaq
  have hK : (((3 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      ∑ c, (spinBasis c).val * (spinBasis c).val).PosSemidef := by
    rw [sum_spinBasis_mul_self]
    push_cast
    rw [sub_self]
    exact .zero
  have hS := re_matrixForm_vertex_neg bM μ hD hU matter hb hE hcomm ha hT hK v
  have hlie : ∀ c d k, ⁅spinBasis c, spinBasis d⁆ = Complex.I • spinBasis k →
      gauss Λ matter 0 v (spinBasis c) * gauss Λ matter 0 v (spinBasis d) -
        gauss Λ matter 0 v (spinBasis d) * gauss Λ matter 0 v (spinBasis c) =
          Complex.I • gauss Λ matter 0 v (spinBasis k) := fun c d k h ↦ by
    rw [gauss_zero_lie, h, map_smul]
  have h1 := add_one_mul_le_of_matrixForm (b := productBasis bM fun _ : E ↦ b)
    (G := fun c ↦ gauss Λ matter 0 v (spinBasis c))
    (fun c ↦ isAdjoint_gauss_zero bM μ hD hU matter hb v (isHermitian_spinBasis c))
    (fun c ↦ commute_smul_sub_add
      (commute_couplingHamiltonian_gauss_zero matter β plaq hT v (spinBasis c))
      (endWeight Λ a v) r ((3 / 4 * Λ.linkDegree Finset.univ v : ℝ) : ℂ)) hy
    (t := fun c ↦ -(spinBasis c).val) (fun c ↦ (isHermitian_spinBasis c).neg)
    (fun c ↦ by
      rw [Matrix.trace_neg, (mem_lieAlgebra_specialUnitary _).1 (spinBasis c).property, neg_zero])
    (Fintype.card_fin 2)
    (chargeMatrix_neg_spinBasis_mul_self (hlie 0 1 2 (spinBasis_lie 0 1 2 (by simp)))
      (hlie 1 2 0 (spinBasis_lie 1 2 0 (by simp))) (hlie 2 0 1 (spinBasis_lie 2 0 1 (by simp))))
    hj rfl hS
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, one_apply_eq_self, map_add, map_smul, map_smul, map_sub, map_smul,
    Complex.add_re, smul_eq_mul, smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, Complex.sub_re, Complex.re_ofReal_mul] at h1
  linarith

/-- **The energy of a large colour charge for `SU(2)`, for equal coefficients**: if `a_e = α` at the
links of `v`, then `α (j + 1 - 3 d_v / 4) ‖y‖² ≤ d_v (⟨y, H y⟩ - E₀ ‖y‖²)` on the states of total
spin `j > 0` at `v`. For the Kogut–Susskind Hamiltonian `α = g²/2`. -/
theorem spin_charge_cost_of_eq (ha : ∀ e, 0 < a e) (v : V) {α : ℝ} (hα : 0 < α)
    (hav : ∀ e, Λ.src e = v ∨ Λ.dst e = v → a e = α) {j : ℝ} (hj : 0 < j)
    {y : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space (specialUnitaryHom (Fin 2)))}
    (hy : (∑ c, gauss Λ matter 0 v (spinBasis c) * gauss Λ matter 0 v (spinBasis c)) y =
      ((j * (j + 1) : ℝ) : ℂ) • y) :
    α * (j + 1 - 3 / 4 * Λ.linkDegree Finset.univ v) * (latticeInner bM μ y y).re ≤
      Λ.linkDegree Finset.univ v *
        ((latticeInner bM μ y (couplingHamiltonian Λ matter spinBasis a β plaq y)).re -
          leastEnergy bM μ (couplingHamiltonian Λ matter spinBasis a β plaq) *
            (latticeInner bM μ y y).re) := by
  have h := mul_le_mul_of_nonneg_left (spin_charge_cost bM μ matter β plaq ha v hj hy) hα.le
  rwa [endWeight_eq hav, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hα.ne'] at h

/-- **The energy of a large colour charge above the vacuum**, in the pure `SU(2)` theory: the bound
of `LGT.YangMills.spin_charge_cost_of_eq` with the least energy of the gauge-invariant states. -/
theorem spin_charge_cost_physical (ha : ∀ e, 0 < a e) (v : V) {α : ℝ} (hα : 0 < α)
    (hav : ∀ e, Λ.src e = v ∨ Λ.dst e = v → a e = α) {j : ℝ} (hj : 0 < j)
    {y : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space (specialUnitaryHom (Fin 2)))}
    (hy : (∑ c, gauss Λ (noMatter V _) 0 v (spinBasis c) *
      gauss Λ (noMatter V _) 0 v (spinBasis c)) y = ((j * (j + 1) : ℝ) : ℂ) • y) :
    α * (j + 1 - 3 / 4 * Λ.linkDegree Finset.univ v) *
        (latticeInner (noMatterBasis V) μ y y).re ≤
      Λ.linkDegree Finset.univ v *
        ((latticeInner (noMatterBasis V) μ y
          (couplingHamiltonian Λ (noMatter V _) spinBasis a β plaq y)).re -
          minMaxValue (noMatterBasis V) μ (couplingHamiltonian Λ (noMatter V _) spinBasis a β plaq)
            (system Λ (noMatter V _)).physical 0 * (latticeInner (noMatterBasis V) μ y y).re) := by
  rw [minMaxValue_physical_zero_eq_leastEnergy μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup isColourBasis_spinBasis ha β plaq]
  exact spin_charge_cost_of_eq (noMatterBasis V) μ (noMatter V _) β plaq ha v hα hav hj hy

end SpecialUnitary

end YangMills

end LGT
