/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GaugeAlgebraEntropy
import LGTLean.Reduction.InvariantSectors

/-!
# The entropy of the gauge-invariant operators with its electric centre

Let `𝒜_B` be the algebra of the bounded operators on the links of a set `B` that commute with all
gauge transformations, for a compact group `G` of matrices on a finite lattice, without a cutoff
(`LGT.YangMills.gaugeAlgebra`). The gauge transformations act on `ℓ²(B → κ)` through their factors
on the links of `B`. This representation is a direct sum of irreducible ones of finite dimension,

`ℓ²(B → κ) = ⨁_k ℂ^{d_k} ⊗ ℓ²(M_k)`,

(`LGT.YangMills.IsLinkBasis.exists_isSymmetrySectors_gaugeAlgebra`), because a gauge transformation
conserves the electric energy of every link and finitely many states of `B` have a given energy. The
algebra is `𝒜_B = ⨁_k 1 ⊗ B(ℓ²(M_k))`. Its centre, the functions of `k`, is the **electric centre**:
`k` is an irreducible representation of the group `G^V` of the gauge transformations, the electric
flux from `B` into every vertex.

Let `p_k` be the probability of the sector `k` in the state `Ω`, and `ρ_k` its normalized density
operator on `ℓ²(M_k)`.

* `LGT.YangMills.IsLinkBasis.algebraEntropy_gaugeAlgebra_eq_sectors`: for every unit vector `Ω`,
  `S(𝒜_B, Ω) = ∑_k η(p_k) + ∑_k p_k S(ρ_k)`.
* `LGT.YangMills.IsLinkBasis.configEntropy_eq_algebraEntropy_gaugeAlgebra_add`: for a
  gauge-invariant unit vector `Ω` the entropy of the links `B` in the tensor product of the spaces
  `L²(G)` is `S_B(Ω) = S(𝒜_B, Ω) + ∑_k p_k log d_k`.

These are the formulas of Casini, Huerta and Rosabal, arXiv:1312.1183v1, equation `er`, for the
entropy on an algebra with a centre, and of Soni and Trivedi, arXiv:1510.07455v2, equations `feeta`
and `entcc`, for the electric centre of a nonabelian group. There the Hilbert spaces have finite
dimension, or the convergence of the sums is not discussed. Here the sums run over infinitely many
sectors, with values in `[0, ∞]`. In arXiv:1510.07455v2 the term with the dimensions is a sum over
the boundary vertices: an irreducible representation of `G^V` is a tensor product of one
representation `r_v` for each vertex, and `log d_k = ∑_v log dim r_v`. This last identification is
not proved here.
-/

open ManyBody MeasureTheory LGT LGT.BoxEntropy
open scoped InnerProductSpace lp ENNReal

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {V E : Type*} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ hD hU T b ev o c) (Λ : Lattice V E)

include hb

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- **A gauge transformation conserves the electric energy of a link.** -/
theorem IsLinkBasis.repr_vertexLink_eq_zero [DecidableEq ι] (hT : IsColourBasis T) (v : V)
    (g : G) (e : E) {k k' : κ} (h : ev k ≠ ev k') :
    b.repr (vertexLink Λ v e g (b k')) k = 0 := by
  classical
  have h1 : Commute (casimir T) (vertexLink Λ v e g) :=
    (commute_casimir_leftHom hT _).mul_right (commute_casimir_rightHom T _)
  have h2 : casimir T (vertexLink Λ v e g (b k')) = (ev k' : ℂ) • vertexLink Λ v e g (b k') := by
    rw [← mul_apply_eq_comp, h1.eq, mul_apply_eq_comp, hb.casimir_eq, map_smul]
  have h3 : ∀ f, b.repr (casimir T f) k = (ev k : ℂ) * b.repr f k := fun f ↦ by
    have h4 : Finsupp.lapply k ∘ₗ b.repr.toLinearMap ∘ₗ casimir T =
        (ev k : ℂ) • (Finsupp.lapply k ∘ₗ b.repr.toLinearMap) := b.ext fun j ↦ by
      change b.repr (casimir T (b j)) k = (ev k : ℂ) • b.repr (b j) k
      rw [hb.casimir_eq, map_smul, Finsupp.smul_apply, b.repr_self, Finsupp.single_apply]
      split_ifs with hj
      · rw [hj]
      · simp
    exact congrArg (fun A : Space D →ₗ[ℂ] ℂ ↦ A f) h4
  have h4 := h3 (vertexLink Λ v e g (b k'))
  rw [h2, map_smul, Finsupp.smul_apply, smul_eq_mul, ← sub_eq_zero, ← sub_mul] at h4
  refine (mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 fun h5 ↦ h ?_)
  exact (Complex.ofReal_injective h5).symm

/-- **The sectors of the gauge transformations on the links of `B`.** The space of the links of `B`
is a direct sum `⨁_k ℂ^{d_k} ⊗ ℓ²(M_k)` with irreducible inequivalent actions of the gauge
transformations on the first factors. -/
theorem IsLinkBasis.exists_isSymmetrySectors_gaugeAlgebra [DecidableEq ι] (hT : IsColourBasis T)
    (B : Finset E) :
    ∃ (K : Type) (d : K → ℕ) (M : K → Type)
      (J : (s : Σ k, Fin (d k)) → ℓ²(M s.1, ℂ) →ₗᵢ[ℂ] ℓ²({e // e ∈ B} → κ, ℂ)),
      IsSymmetrySectors
        (regionFactors B (Set.range fun p : V × G ↦ vertexGaugeL2 b Λ p.1 p.2)) J := by
  have : Nonempty (E → κ) := ⟨fun _ ↦ o⟩
  refine exists_isSymmetrySectors_regionFactors ?_ (fun a ↦ ∑ e, |ev (a e)|) (fun r ↦ ?_) ?_
  · rintro _ ⟨⟨v, g⟩, rfl⟩
    exact hb.vertexGaugeL2_mem_productUnitaries Λ v g B
  · refine (Set.Finite.pi' fun _ : {e // e ∈ B} ↦ hb.finite r).subset fun a ha e ↦ ?_
    change ev (a e) ≤ r
    refine (le_abs_self _).trans ?_
    rw [← show ∑ e, |ev (a e)| = r from ha]
    exact Finset.single_le_sum (f := fun e ↦ |ev (a e)|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ e)
  · rintro _ ⟨⟨v, g⟩, rfl⟩ x y hxy
    obtain ⟨e, he⟩ : ∃ e : {e // e ∈ B}, ev (x e) ≠ ev (y e) := by
      by_contra! h
      exact hxy (Finset.sum_congr rfl fun e _ ↦ by rw [h e])
    rw [hb.vertexGaugeL2_ketL2_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ (e : E)) (hb.repr_vertexLink_eq_zero Λ hT v g e he)

variable {Λ} {B : Finset E} {K : Type*} {d : K → ℕ} {M : K → Type*}
  {J : (s : Σ k, Fin (d k)) → ℓ²(M s.1, ℂ) →ₗᵢ[ℂ] ℓ²({e // e ∈ B} → κ, ℂ)}
  (hJ : IsSymmetrySectors
    (regionFactors B (Set.range fun p : V × G ↦ vertexGaugeL2 b Λ p.1 p.2)) J)

include hJ

/-- **The entropy of the gauge-invariant operators of a set of links is the entropy with the
electric centre**, `S(𝒜_B, Ω) = ∑_k η(p_k) + ∑_k p_k S(ρ_k)`, for every unit vector `Ω`. The sum
runs over the irreducible representations `k` of the gauge transformations on the links of `B`,
`p_k` is the probability of `k`, and `ρ_k` is the normalized density operator on the multiplicity
space of `k`. -/
theorem IsLinkBasis.algebraEntropy_gaugeAlgebra_eq_sectors {Ω : ConfigL2 E κ} (hΩ : ‖Ω‖ = 1) :
    algebraEntropy (gaugeAlgebra b Λ B) Ω =
      ∑' k, ENNReal.ofReal
        (Real.negMulLog (sectorWeight J (fun y ↦ sliceL2 (configSplit κ B) y Ω) k)) +
      ∑' k, ENNReal.ofReal (sectorWeight J (fun y ↦ sliceL2 (configSplit κ B) y Ω) k) *
        sectorEntropy J (fun y ↦ sliceL2 (configSplit κ B) y Ω) k := by
  refine algebraEntropy_invariantAlgebra_eq_sectors ?_ hJ hΩ
  rintro _ ⟨⟨v, g⟩, rfl⟩
  exact hb.vertexGaugeL2_mem_productUnitaries Λ v g B

/-- **The entropy of a set of links is the entropy of its gauge-invariant operators and the
dimension term** `∑_k p_k log d_k`, for a gauge-invariant unit vector `Ω`. The number `d_k` is the
dimension of the irreducible representation `k` of the gauge transformations. -/
theorem IsLinkBasis.configEntropy_eq_algebraEntropy_gaugeAlgebra_add {Ω : ConfigL2 E κ}
    (hΩ : ‖Ω‖ = 1) (hg : ∀ v g, vertexGaugeL2 b Λ v g Ω = Ω) :
    configEntropy Ω B = algebraEntropy (gaugeAlgebra b Λ B) Ω +
      ∑' k, ENNReal.ofReal
        (sectorWeight J (fun y ↦ sliceL2 (configSplit κ B) y Ω) k * Real.log (d k)) := by
  refine configEntropy_eq_algebraEntropy_add ?_ hJ hΩ ?_
  · rintro _ ⟨⟨v, g⟩, rfl⟩
    exact hb.vertexGaugeL2_mem_productUnitaries Λ v g B
  · rintro _ ⟨⟨v, g⟩, rfl⟩
    exact ⟨1, (hg v g).trans (one_smul ℂ Ω).symm⟩

end YangMills

end LGT

end
