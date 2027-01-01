/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FreeVertexScaleSpace
import LGTLean.Examples.FreeVertexTranslation
import LGTLean.Reduction.DiagonalPenalty
import LGTLean.Reduction.EffectiveStages
import LGTLean.Reduction.PatternClass

/-!
# The change of scale for a free sublattice

Fermions with a free sublattice `A`, as in `LGTLean/Examples/FreeVertices.lean`. Four local
Schrieffer–Wolff steps bring the Hamiltonian on the gauge-invariant states to the form

`H₀ + ∑_Y V_Y + Φ(ν) + ξ (n - N K(ν))`,

`ν` the filling of the configuration and `Φ(ν)` its energy in the orders two to four. The terms
`V_Y` have the fifth order. By `LGT.YangMills.MatterSites.exists_scaled_terms_of` they are small
relative to the energies of the first scale together with *any* energies `w` of a second scale
that depend on the numbers of the fermions only, with the smallest value `J₂` large compared to
the fifth order. The enlargement `X ↦ N X` of the sets, the spaces `𝒞'` of the second scale and a
class `𝒮` of sets that contains the supports of the couplings are free. If the enlargement is
carried along by a symmetry of the lattice that preserves the couplings, the family `V` is invariant
under it.
-/

open Filter ManyBody MeasureTheory Topology LGT.FluxTail LGT.LocalCutoff LGT.PatternGap
  LGT.ProductVacuum LGT.UniformTrotter
open scoped lp TensorProduct InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ : Type*} [Fintype 𝔼] [DecidableEq 𝔼] {π : Equiv.Perm 𝔼}
  {W : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {N : Finset 𝔼 → Finset 𝔼} {T : OpFamily 𝔼 κ}

/-- An invariant family of terms on larger sets is invariant, if the symmetry carries the larger
sets along. -/
theorem conjFamily_enlarge (hT : conjFamily π W T = T)
    (hN : ∀ X, N (X.map π.toEmbedding) = (N X).map π.toEmbedding) :
    conjFamily π W (enlarge N T) = enlarge N T := funext fun Y ↦ by
  change W * (∑ X with N X = Y.map π.symm.toEmbedding, T X) * star W = ∑ X with N X = Y, T X
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_bij (fun X _ ↦ X.map π.toEmbedding) (fun X hX ↦ ?_) (fun X _ X' _ h ↦ ?_)
    (fun X hX ↦ ⟨X.map π.symm.toEmbedding, ?_, map_perm_symm π X⟩) fun X _ ↦ ?_
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [hN, (Finset.mem_filter.1 hX).2, map_perm_symm]
  · have h1 := congrArg (fun X ↦ X.map π.symm.toEmbedding) h
    simpa only [map_symm_perm] using h1
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have h1 := hN (X.map π.symm.toEmbedding)
    rw [map_perm_symm, (Finset.mem_filter.1 hX).2] at h1
    rw [h1, map_symm_perm]
  · have h1 := congrFun hT (X.map π.toEmbedding)
    change W * T ((X.map π.toEmbedding).map π.symm.toEmbedding) * star W = _ at h1
    rwa [map_symm_perm] at h1

/-- The terms of the second scale are invariant if their parts are. -/
theorem IsEnergySymmetry.conj_secondTerm {B : Type*} {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼}
    {σ : Equiv.Perm B} {F O : OpFamily 𝔼 κ} (hW : IsEnergySymmetry h I π σ W)
    (hT : conjFamily π W T = T) (hF : conjFamily π W F = F) (hO : conjFamily π W O = O)
    (hN : ∀ X, N (X.map π.toEmbedding) = (N X).map π.toEmbedding) :
    conjFamily π W (secondTerm h I N T F O) = secondTerm h I N T F O := funext fun X ↦ by
  have h1 : N (X.map π.symm.toEmbedding) = (N X).map π.symm.toEmbedding := by
    have h2 := hN (X.map π.symm.toEmbedding)
    rw [map_perm_symm] at h2
    rw [h2, map_symm_perm]
  have hc := hW.patternCut_conj X
  have hc' := hW.patternCut_conj (N X)
  have hT' : W * T (X.map π.symm.toEmbedding) * star W = T X := congrFun hT X
  have hF' : W * F (X.map π.symm.toEmbedding) * star W = F X := congrFun hF X
  have hO' : W * O (X.map π.symm.toEmbedding) * star W = O X := congrFun hO X
  change W * (T _ - (patternPart h I _ (F _) * patternCut h I (N _) +
    O _ * (1 - patternCut h I (N _)))) * star W = T X - (patternPart h I X (F X) *
      patternCut h I (N X) + O X * (1 - patternCut h I (N X)))
  have h3 : W * (1 - patternCut h I ((N X).map π.symm.toEmbedding)) * star W =
      1 - patternCut h I (N X) := by rw [mul_sub, sub_mul, mul_one, hW.mul_star_self, hc']
  rw [h1, patternPart, patternPart, mul_sub, sub_mul, mul_add, add_mul]
  simp only [hW.conj_mul]
  rw [h3, hc, hc', hT', hF', hO']

end PatternGap

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

section Symmetry

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {o : κ} {u : Bool → E → κ → ℝ}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {f : κ → ℕ} {Ji m₀ : ℝ}
  {s : V → Bool} {a₀ C : ℝ} {ev : κ → ℝ} {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D}
  {J : ℝ} {g : Bool} [TopologicalSpace G]
  (r : V ↪ ℕ) (hm : IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J)
  (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
  (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
  {σV : Equiv.Perm V} {σE : Equiv.Perm E} {σP : Equiv.Perm P}

include hU

/-- The symmetry on the state of a configuration. -/
theorem fockSymmetry_ketL2 (y : E ⊕ V → κ × Finset n) : ∃ z : ℂ, ‖z‖ = 1 ∧
    fockSymmetry b Λ r σV σE (ketL2 (y ∘ MatterLattice.siteEquiv σV σE)) = z • ketL2 y := by
  classical
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  refine ⟨orderValue (fockSign V n) (movedRank r σV) r y, ?_, lp.ext (funext fun x ↦ ?_)⟩
  · have h1 := congrArg norm (orderValue_mul_self (E := E) (κ := κ)
      (string_value_mul_self hF.string_apply hF.mul_self) (movedRank r σV) r y)
    rw [norm_mul, norm_one] at h1
    nlinarith [norm_nonneg (orderValue (fockSign V n) (movedRank r σV) r y)]
  · rw [fockSymmetry_apply_eq r hU, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply,
      ketL2_apply]
    by_cases hxy : x = y
    · rw [hxy, ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right hxy, ite_eq_right fun h ↦ hxy
        ((MatterLattice.siteEquiv σV σE).surjective.injective_comp_right h), mul_zero, mul_zero]

/-- The symmetry carries the functions of the configuration along. -/
theorem fockSymmetry_conj_diagonal
    {A A' : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    {e e' : (E ⊕ V → κ × Finset n) → ℂ} (hA : ∀ ψ x, A ψ x = e x * ψ x)
    (hA' : ∀ ψ x, A' ψ x = e' x * ψ x) (hee : ∀ x, e' x = e (x ∘ MatterLattice.siteEquiv σV σE)) :
    fockSymmetry b Λ r σV σE * A * star (fockSymmetry b Λ r σV σE) = A' := by
  have h1 : fockSymmetry b Λ r σV σE * A = A' * fockSymmetry b Λ r σV σE :=
    ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ by
      change fockSymmetry b Λ r σV σE (A ψ) x = A' (fockSymmetry b Λ r σV σE ψ) x
      rw [fockSymmetry_apply_eq r hU, hA, hA', fockSymmetry_apply_eq r hU, hee]
      ring)
  rw [h1, mul_assoc, (Unitary.mem_iff.1 (fockSymmetry_mem_unitary r hU)).2, mul_one]

include hUl

/-- **The local energies are carried along by the symmetries of the lattice** that preserve the
couplings. -/
theorem localEnergy_symm [Fintype P] (h : MatterLattice.IsLatticeSymmetry Λ plaq σV σE σP)
    (hs : ∀ v, s (σV v) = s v) (hu : ∀ g e k, u g (σE e) k = u g e k)
    (hβ : ∀ p, β (σP p) = β p) (ht : ∀ e, t (σE e) = t e) (ξ : ℝ) (X : Finset (E ⊕ V))
    (x : E ⊕ V → κ × Finset n) : localEnergy b plaq β t g r hm ξ X x =
      localEnergy b plaq β t g r hm ξ (X.map (MatterLattice.siteEquiv σV σE).symm.toEmbedding)
        (x ∘ MatterLattice.siteEquiv σV σE) := by
  have hW := isEnergySymmetry_fockSymmetry (b := b) (Λ := Λ) (o := o) (m₀ := m₀) (Ji := Ji) r hU
    hs hu
  have hT := conjFamily_couplingFamily (b := b) (t := t) r hU hUl h hβ ht
  have hy : fillingState n E o s (nearFilling g (x ∘ MatterLattice.siteEquiv σV σE)) =
      fillingState n E o s (nearFilling g x) ∘ MatterLattice.siteEquiv σV σE := by
    funext c
    rcases c with e | v
    · rfl
    · change (o, fill n (s v || nearFilling g x (σV v))) =
        (o, fill n (s (σV v) || nearFilling g x (σV v)))
      rw [hs]
  have hF := hW.effectiveTerms_conjFamily hm.pos hm.eq_zero_or_le
    (∑ i, couplingFamily b Λ plaq β t r i)
  rw [hT] at hF
  obtain ⟨z, hz, hz'⟩ := fockSymmetry_ketL2 (b := b) (Λ := Λ) (σV := σV) (σE := σE) r hU
    (fillingState n E o s (nearFilling g x))
  rw [localEnergy, localEnergy, hy]
  refine congrArg₂ (· + ·) (congrArg Complex.re ?_) (congrArg (ξ * ·) ?_)
  · rw [← hW.conj_apply_self hz hz']
    exact congrArg (fun A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n) ↦
      A (ketL2 (fillingState n E o s (nearFilling g x)))
        (fillingState n E o s (nearFilling g x))) (congrFun hF X)
  · refine (Finset.sum_equiv σV (fun v ↦ ?_) fun v _ ↦ ?_).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : ({.inr (σV v)} : Finset (E ⊕ V)) =
          ({.inr v} : Finset (E ⊕ V)).map (MatterLattice.siteEquiv σV σE).toEmbedding := by
        rw [Finset.map_singleton]; rfl
      rw [h1]
      constructor
      · intro h2; rw [h2, map_perm_symm]
      · rintro rfl; rw [map_symm_perm]
    · change ((x (.inr (σV v))).2.card : ℝ) - Fintype.card n *
          (if (s v || nearFilling g x (σV v)) = true then 1 else 0) =
        (x (.inr (σV v))).2.card - Fintype.card n *
          (if (s (σV v) || nearFilling g x (σV v)) = true then 1 else 0)
      rw [hs]

end Symmetry

/-- **The terms at the second scale**, for any energies `w` of the second scale that are functions
of the numbers of the fermions. The constants depend on the number `N`, the size `a₃`, and the
constants `R`, `m` of the enlargement `X ↦ N X`. After a unitary transformation the Hamiltonian is
on the gauge-invariant states `H₀ + ∑_Y V_Y + Φ(ν) + ξ (n - N K(ν))`, `ν` the filling of the
configuration, and the terms `V_Y` have the size `a₃` relative to the energies of both scales. They
are invariant under the symmetries of the lattice that preserve the couplings and carry the
enlargement along. -/
theorem exists_scaled_terms_of {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
    [Nonempty n] {D : G →* Matrix n n ℂ} {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    {o : κ} {c : ℝ} (hb : IsLinkBasis μ hD hU T b ev o c) {f : κ → ℕ}
    (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
    {z₀ : G} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (Fintype.card n))
    (hz₀ : D z₀ = ζ • 1) (hN : 3 ≤ Fintype.card n) (R m : ℕ) (hm1 : 1 ≤ m) {a₃ : ℝ}
    (ha₃0 : 0 < a₃) :
    ∃ a₁ c₀ : ℝ, 0 < a₁ ∧ 0 ≤ c₀ ∧ a₁ ≤ 1 / 10 ^ 4 ∧ ∀ {V E P B' : Type*} [DecidableEq V]
      [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] [Fintype B'] {Λ : Lattice V E}
      {u : Bool → E → κ → ℝ} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ}
      {Ji m₀ a₀ C J : ℝ} {s : V → Bool} (r : V ↪ ℕ)
      (hm : IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J),
      (∀ g e x, Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (leftHom D x) ∧
        Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (rightHom D x)) →
      HasSimplePlaquettes plaq →
      ∀ {w : B' → (E ⊕ V → κ × Finset n) → ℝ} {I' : B' → Finset (E ⊕ V)} {J₂ : ℝ}
        {𝒞' : Finset (E ⊕ V) →
          Submodule ℂ (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n))}
        {𝒮 : Set (Finset (E ⊕ V))} {N : Finset (E ⊕ V) → Finset (E ⊕ V)},
      (∀ i x, 0 ≤ w i x) →
      (∀ i x y, (∀ v, .inr v ∈ I' i → (x (.inr v)).2.card = (y (.inr v)).2.card) →
        w i x = w i y) →
      IsPatternSpace (Sum.elim (freeEnergy o u s m₀ Ji) w) (Sum.elim freeSupport I') 𝒞' 0 →
      (∀ X ∈ 𝒮, ∀ Y ∈ 𝒮, (X ∩ Y).Nonempty → X ∪ Y ∈ 𝒮) → (∀ v, {.inr v} ∈ 𝒮) →
      (∀ X, ∀ A ∈ classSpace 𝒮 (freeSpace b Λ o u Ji m₀ s r) X, A ∈ 𝒞' (N X)) →
      (∀ X ∈ 𝒮, ∀ (A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n))
        (e : (E ⊕ V → κ × Finset n) → ℝ), (∀ ψ x, A ψ x = (e x : ℂ) * ψ x) →
        (∀ x y, (∀ v, .inr v ∈ X → (x (.inr v)).2.card = (y (.inr v)).2.card) → e x = e y) →
          A ∈ 𝒞' (N X)) →
      (∀ X, withLinks Λ X ⊆ N X) → (∀ X, (N X).card ≤ R * X.card) →
      (∀ c, ∃ S : Finset (E ⊕ V), S.card ≤ m ∧ ∀ X, c ∈ N X → ∃ c' ∈ S, c' ∈ X) →
      ∀ {τ : Finset (E ⊕ V) → ℝ} {a : ℝ},
      IsBoundedFamily (freeEnergy o u s m₀ Ji) freeSupport J
        (classSpace 𝒮 (freeSpace b Λ o u Ji m₀ s r))
        (∑ i, couplingFamily b Λ plaq β t r i) τ → HasWeight c₀ τ a → 0 ≤ a → a ≤ a₁ →
      ∀ {g : Bool} {ξ : ℝ}, Fintype.card n * |ξ| ≤ a₁ * J → 0 < J₂ → a ^ 5 * J ≤ a₁ * J₂ →
      ∃ (U T' : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n))
        (Vt : Finset (E ⊕ V) →
          ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n))
        (v : Finset (E ⊕ V) → ℝ),
        IsBoundedFamily (Sum.elim (freeEnergy o u s m₀ Ji) w) (Sum.elim freeSupport I') J₂ 𝒞' Vt v ∧
        (∀ Y, IsSelfAdjoint (Vt Y)) ∧ HasWeight 1 v a₃ ∧
        IsEquivalent (fun x ↦ ∑ i, freeEnergy o u s m₀ Ji i x) U
          (∑ i, quarkTerm b Λ plaq β t r i) T' ∧
        (∀ F : Submodule ℂ (ConfigL2 (E ⊕ V) (κ × Finset n)),
          IsClosed (F : Set (ConfigL2 (E ⊕ V) (κ × Finset n))) →
          (∀ X, ∀ A ∈ freeSpace b Λ o u Ji m₀ s r X, ∀ ψ ∈ F, A ψ ∈ F) →
          (∀ ψ ∈ F, U ψ ∈ F) ∧ ∀ ψ ∈ F, star U ψ ∈ F) ∧
        (∀ ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅,
          ∀ x, T' ψ x = (∑ Y, Vt Y) ψ x +
            ((fillingEnergy b plaq β t r hm (nearFilling g x) +
              ξ * ((totalNumber Finset.card x : ℝ) -
                Fintype.card n * fullNumber s (nearFilling g x)) : ℝ) : ℂ) * ψ x) ∧
        (∀ {σV : Equiv.Perm V} {σE : Equiv.Perm E} {σP : Equiv.Perm P},
          MatterLattice.IsLatticeSymmetry Λ plaq σV σE σP → (∀ v, s (σV v) = s v) →
          (∀ g e k, u g (σE e) k = u g e k) → (∀ p, β (σP p) = β p) → (∀ e, t (σE e) = t e) →
          (∀ X, N (X.map (MatterLattice.siteEquiv σV σE).toEmbedding) =
            (N X).map (MatterLattice.siteEquiv σV σE).toEmbedding) →
          conjFamily (MatterLattice.siteEquiv σV σE) (fockSymmetry b Λ r σV σE) Vt = Vt) ∧
        IsNearlyLocal (freeSpace b Λ o u Ji m₀ s r) (7 * a) U := by
  -- the constants
  set M := Fintype.card n + 1 with hM
  set c' : ℝ := 1 + 2 * Real.log M with hc'
  have hlog : 0 ≤ Real.log M := Real.log_natCast_nonneg _
  set c₁ : ℝ := R * c' with hc₁
  have hc'0 : 0 ≤ c' := by positivity
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  set S : ℝ := m * (Real.exp c₁ + 3 * 10 ^ 11) with hS
  have hS0 : 0 < S := by positivity
  refine ⟨min (1 / 10 ^ 4) (a₃ / S), c₁ + 8, lt_min (by norm_num) (by positivity), by positivity,
    min_le_left _ _, ?_⟩
  set a₁ := min (1 / 10 ^ 4) (a₃ / S) with ha₁
  have ha₁0 : 0 < a₁ := lt_min (by norm_num) (by positivity)
  have ha₁S : S * a₁ ≤ a₃ := by
    calc S * a₁ ≤ S * (a₃ / S) := mul_le_mul_of_nonneg_left (min_le_right _ _) hS0.le
      _ = a₃ := by field_simp
  intro V E P B' _ _ _ _ _ _ Λ u plaq β t Ji m₀ a₀ C J s r hmod htr hsp w' I' J₂ 𝒞' 𝒮 N hw'0 hw'c
    h𝒞₂ h𝒮 h𝒮v h𝒞N hdiag hwN hNR hNm τ a hTb hτ ha0 ha g ξ hξ hJ₂0 haJ₂
  classical
  let _ := rankOrder r
  have : Nonempty κ := ⟨o⟩
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hJ := hmod.pos
  have ha4 : a ≤ 1 / 10 ^ 4 := ha.trans (min_le_left _ _)
  have ha4' : a ^ 4 ≤ (1 / 10 ^ 4) ^ 4 := pow_le_pow_left₀ ha0 ha4 4
  -- the first scale
  have h𝒞 := (isPatternSpace_free (Ji := Ji) (m₀ := m₀) (s := s) (Λ := Λ) (o := o) hl hr hU r
    htr).classSpace h𝒮
  obtain ⟨hTP, hT₀⟩ := patternPart_couplingFamily r hmod hU hUl hb hsp (β := β) (t := t)
  have hTs := isSelfAdjoint_couplingFamily hU r hUl (Finset.univ : Finset (P ⊕ E)) (b := b)
    (Λ := Λ) (plaq := plaq) (β := β) (t := t)
  set F := effectiveTerms freeSupport hJ (hmod.eq_zero_or_le (n := n))
    (∑ i, couplingFamily b Λ plaq β t r i) with hF
  obtain ⟨U, T', L, τ', k, ℓ, hs, hL, hℓ0, hℓ, hℓw, hUeq, hUF, hT'S, hUN⟩ :=
    exists_effective_stage (δ := 1) h𝒞 hJ (hmod.eq_zero_or_le (n := n)) hTb hTs hTP hT₀ hτ ha0
      one_pos ha4 (by linarith)
  obtain ⟨w, hw0, hw, hww⟩ := exists_norm_patternPart_effectiveTerms_le (δ := 1) h𝒞 hJ
    (hmod.eq_zero_or_le (n := n)) hTb hTs hTP hT₀ hτ ha0 one_pos (by linarith) (by linarith)
  rw [show c₁ + 8 - 8 * 1 = c₁ by ring] at hs hℓw
  have hww' : HasWeight c₁ w (7 * a) := hww.mono hw0 (by linarith) (by rw [div_one]; nlinarith)
  -- the diagonal operators
  set εf : Finset (E ⊕ V) → ℝ := fun X ↦
    w X + ∑ v with ({.inr v} : Finset (E ⊕ V)) = X, Fintype.card n * |ξ| / J with hεf
  have hx0 : 0 ≤ Fintype.card n * |ξ| / J := by positivity
  have hεf0 : ∀ X, 0 ≤ εf X := fun X ↦ add_nonneg (hw0 X) (Finset.sum_nonneg fun _ _ ↦ hx0)
  have hεfJ : ∀ X, 0 ≤ εf X * J := fun X ↦ mul_nonneg (hεf0 X) hJ.le
  have hεw : HasWeight c₁ εf (7 * a + Real.exp c₁ * (Fintype.card n * |ξ| / J)) := by
    have h1 := hasWeight_termFamily (s := fun v : V ↦ ({.inr v} : Finset (E ⊕ V))) (k := 1) (d := 1)
      (fun v ↦ (Finset.card_singleton _).le) (fun c ↦ Finset.card_le_one.2 fun v hv v' hv' ↦ by
        have h2 := Finset.mem_singleton.1 (Finset.mem_filter.1 hv).2
        have h3 := Finset.mem_singleton.1 (Finset.mem_filter.1 hv').2
        exact Sum.inr.inj (h2.symm.trans h3)) hc₁0 hx0
    simp only [Nat.cast_one, mul_one, one_mul] at h1
    exact hww'.add h1
  let O : Finset (E ⊕ V) → ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n) :=
    fun X ↦ mulOp (localEnergy b plaq β t g r hmod ξ X) (εf X * J)
      (abs_localEnergy_le r hmod ξ hw X)
  have hO : ∀ X ψ x, O X ψ x = (localEnergy b plaq β t g r hmod ξ X x : ℂ) * ψ x :=
    fun X ψ x ↦ rfl
  have hOs : ∀ X, IsSelfAdjoint (O X) := fun X ↦ isSelfAdjoint_mulOp _ _ _
  -- the diagonal operators are local
  have hFm : ∀ X, F X ∈ classSpace 𝒮 (freeSpace b Λ o u Ji m₀ s r) X := fun X ↦
    effectiveTerms_mem h𝒞 hJ (hmod.eq_zero_or_le (n := n)) hTb.mem X
  have hOm : ∀ X, O X ∈ 𝒞' (N X) := fun X ↦ by
    by_cases hX : X ∈ 𝒮
    · exact hdiag X hX _ _ (hO X) fun x y hxy ↦
        localEnergy_congr r hmod hU hUl hb htr ξ hxy
    · have h1 : F X = 0 := by
        have h2 := hFm X
        rwa [classSpace_of_notMem hX, Submodule.mem_bot] at h2
      have h3 : (Finset.univ.filter fun v : V ↦ ({.inr v} : Finset (E ⊕ V)) = X) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun v _ h ↦ hX (h ▸ h𝒮v v)
      have h4 : O X = 0 := ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ by
        rw [hO, localEnergy, h3, ← hF, h1]
        simp)
      rw [h4]
      exact zero_mem _
  -- the second scale
  have hNc : ∀ X : Finset (E ⊕ V), c' * (N X).card ≤ c₁ * X.card := fun X ↦ by
    have h1 : ((N X).card : ℝ) ≤ R * X.card := by
      exact_mod_cast hNR X
    calc c' * (N X).card ≤ c' * (R * X.card) := mul_le_mul_of_nonneg_left h1 hc'0
      _ = c₁ * X.card := by rw [hc₁]; ring
  obtain ⟨v, hV, hVs, hvw⟩ := hs.exists_second_scale (w := w')
    (I' := I') (F := F) (O := O) (f := w) (ε := εf) (N := N) (J₂ := J₂)
    (c' := c') (m := m) (M := M)
    (fun X A hA ↦ isAdmissible_of_mem_fermionRegion r
      ((mem_freeSpace r).1 (classSpace_le X hA)).1) hJ hJ₂0
    (hmod.eq_zero_or_le (n := n)) h𝒞₂ h𝒞N
    (isWallRefinement_of_card hmod.nonneg hw'0 hw'c) (Nat.succ_pos _)
    hFm
    (isSelfAdjoint_effectiveTerms hJ hmod.eq_zero_or_le hTs) hL hw0 hw hww' hℓ0 hℓ hℓw
    hOm hOs hO hεf0
    (fun X ↦ norm_mulOp_le _ _ _ (hεfJ X)) hεw (fun X ↦ (subset_withLinks X).trans (hwN X)) hNc hNm
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
  -- the size of the terms
  have hsize : m * (8 * a + 7 * a + (7 * a + Real.exp c₁ * (Fintype.card n * |ξ| / J))) +
      2 * (m * (10 ^ 11 * (a / 1) ^ 4 * a)) * J / J₂ +
        m * (3 * 10 ^ 9 * (a / 1) ^ 4 * a) * J / J₂ ≤ a₃ := by
    have h1 : Fintype.card n * |ξ| / J ≤ a₁ := (div_le_iff₀ hJ).2 hξ
    have h2 : a ^ 5 * J / J₂ ≤ a₁ := (div_le_iff₀ hJ₂0).2 haJ₂
    have h3 : m * (8 * a + 7 * a + (7 * a + Real.exp c₁ * (Fintype.card n * |ξ| / J))) +
        2 * (m * (10 ^ 11 * (a / 1) ^ 4 * a)) * J / J₂ +
          m * (3 * 10 ^ 9 * (a / 1) ^ 4 * a) * J / J₂ =
        m * (22 * a + Real.exp c₁ * (Fintype.card n * |ξ| / J) +
          (2 * 10 ^ 11 + 3 * 10 ^ 9) * (a ^ 5 * J / J₂)) := by ring
    rw [h3]
    refine le_trans ?_ ha₁S
    rw [hS, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have h4 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos c₁).le
    linarith
  have hvw' : HasWeight 1 v a₃ := hvw.mono hV.nonneg (by rw [hc']; linarith) hsize
  have hsum : ∑ X, (∑ i, couplingFamily b Λ plaq β t r i) X = ∑ i, quarkTerm b Λ plaq β t r i :=
    sum_couplingFamily_apply r Finset.univ
  rw [hsum] at hUeq
  refine ⟨U, _, _, v, hV, hVs, hvw', hUeq, fun K₁ h1 h2 ↦ ?_, fun ψ hψ x ↦ ?_,
    fun {σV σE σP} h hs' hu hβ ht hNσ ↦ ?_,
    fun X₀ A hA ↦ hUN X₀ A fun X hX T hT ↦ hA X hX T (classSpace_le X hT)⟩
  · have h3 : ∀ X, ∀ A ∈ classSpace 𝒮 (freeSpace b Λ o u Ji m₀ s r) X, ∀ ψ ∈ K₁, A ψ ∈ K₁ :=
      fun X A hA ↦ h2 X A (classSpace_le X hA)
    exact ⟨hUF K₁ h1 h3, star_apply_mem_of_forall h𝒞.star_mem hUF h1 h3⟩
  swap
  · have hW := isEnergySymmetry_fockSymmetry (b := b) (Λ := Λ) (o := o) (m₀ := m₀) (Ji := Ji) r hU
      hs' hu
    have hT := conjFamily_couplingFamily (b := b) (t := t) r hU hUl h hβ ht
    have hFi : conjFamily (MatterLattice.siteEquiv σV σE) (fockSymmetry b Λ r σV σE) F = F := by
      have h1 := hW.effectiveTerms_conjFamily hJ hmod.eq_zero_or_le
        (∑ i, couplingFamily b Λ plaq β t r i)
      rw [hT] at h1
      exact h1.symm
    refine conjFamily_enlarge (hW.conj_secondTerm (hT'S
      (fun T ↦ conjFamily (MatterLattice.siteEquiv σV σE) (fockSymmetry b Λ r σV σE) T = T)
      (hW.isStepStable hJ _) hT) hFi
      (funext fun X ↦ ?_) hNσ) hNσ
    exact fockSymmetry_conj_diagonal r hU (hO _) (hO X) fun x ↦
      congrArg _ (localEnergy_symm r hmod hU hUl h hs' hu hβ ht ξ X x)
  have h2 : ∀ X, secondTerm (freeEnergy o u s m₀ Ji) freeSupport N T' F O X ψ =
      T' X ψ - O X ψ := fun X ↦ secondTerm_apply
    (patternPart_effectiveTerms_apply_of_subset r hmod hU hUl hb hζ hz₀ htr hN ξ (hwN X) (hO X)
      hψ)
  have h3 : (∑ X, O X ψ : ConfigL2 (E ⊕ V) (κ × Finset n)) x =
      ((∑ X, localEnergy b plaq β t g r hmod ξ X x : ℝ) : ℂ) * ψ x := by
    rw [FunLike.coe_sum, Finset.sum_apply, Complex.ofReal_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun X _ ↦ hO X ψ x
  rw [← sum_localEnergy, ← h3, sum_enlarge]
  simp only [_root_.sum_apply, h2, _root_.sub_apply, Finset.sum_sub_distrib, sub_add_cancel]

end MatterSites

end YangMills

end LGT

end
