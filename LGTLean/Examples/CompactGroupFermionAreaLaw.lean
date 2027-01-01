/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupFermions

/-!
# The area law for fermions coupled to a compact gauge group at strong coupling

Let `H = Σ_e a_e E_e² + Σ_v M_v + Σ_p (β_p tr U_p + h.c.) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)` be the
Hamiltonian of a compact matrix group with **fermions** on the square lattice, on the untruncated
link spaces. The fermion operators are those of `LGTLean/Gauge/JordanWigner.lean`: they satisfy the
canonical anticommutation relations at all vertices, and the hopping term is
`LGT.GaugeSystem.fermionHopping`. Let a central element `z` of the group with `z² = 1` and
`D(z) = -1` act on the fermions as their parity, up to a constant sign at every vertex
(`LGT.YangMills.MatterSites.IsFermionic`). Such an element exists for `U(N)` and `SU(2N)` in the
defining representation, and **not for `SU(3)`**. Let the mass have one lowest state at a vertex,
gauge invariant, with the other states at least `Δ₀` above it. Then for

`43264 e N B < Δ₀`, `|β_p| ≤ B`, `|t_e| ≤ B`, `Δ₀ ≤ a₀ c ≤ a_e c`,

with `c` a gap of `E²` above the constant functions and `N` the size of the matrices, `H` has a
gauge-invariant ground state `Ψ`, unique up to a factor, with a gap of at least `(12/13) Δ₀` **on
the gauge-invariant states**, and the entropy of every set `A` of vertices in `Ψ` is at most
`C |∂A|`, with a constant that does not depend on the size of the lattice
(`LGT.YangMills.IsLinkBasis.exists_groundState_fermions`). There is no hypothesis on the gap.

*The entropy* is `LGT.YangMills.MatterSites.fermionEntropy`: that of the fermions at the vertices
of `A` and of the links that begin there, after a change to an order of the vertices in which `A`
comes first. It does not depend on this order (`LGT.YangMills.MatterSites.fermionEntropy_eq`), and
it is the entropy of the algebra of the region
(`LGT.YangMills.MatterSites.algebraEntropy_fermionAlgebra`). It counts all operators of the region,
odd ones and those that are not gauge invariant included.

*The basis* `b` of the states of a link consists of eigenvectors of the electric energy and of the
translation by `z`.

*Proof.* For the order in which `A` comes first, a sign `W` of the links maps the gauge-invariant
states of the theory to those of a theory with local terms and commuting matter, which has a gap on
all states and satisfies an area law (`LGTLean/Examples/CompactGroupFermions.lean`). `W` changes the
entropy of `A` by at most `log 2` for every link between `A` and its complement. The ground states
for two orders of the vertices are related by the sign of the reordering, since they are unique.

The statement is about a lattice at a fixed coupling, uniform in its size. The condition is one of
strong coupling and heavy fermions; it is sufficient and far from sharp. Nothing is said about
states with static charges.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy LGT.PlanarLinks
open scoped InnerProductSpace lp TensorProduct ENNReal

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions CompactQED GaugeSystem

/-! ### Regions of the square -/

section Region

variable {L : ℕ}

/-- The vertices with positions in `A`. -/
def vertexSet (A : Finset ↥(rectangularDomain (L + 1) (L + 1))) : Finset (Vertex L) :=
  Finset.univ.filter fun v ↦ rectangleSiteEquiv (L + 1) (L + 1) v ∈ A

theorem mem_vertexSet {A : Finset ↥(rectangularDomain (L + 1) (L + 1))} {v : Vertex L} :
    v ∈ vertexSet A ↔ rectangleSiteEquiv (L + 1) (L + 1) v ∈ A := by
  simp [vertexSet]

theorem regionSites_vertexSet (A : Finset ↥(rectangularDomain (L + 1) (L + 1))) :
    regionSites (squareLinks L) (vertexSet A) = sitesOver sitePos A := by
  ext s
  rcases s with e | v
  · rw [inl_mem_regionSites, mem_vertexSet, mem_sitesOver]; rfl
  · rw [inr_mem_regionSites, mem_vertexSet, mem_sitesOver]; rfl

/-- The links between `A` and its complement are edges between `A` and its complement. -/
theorem card_crossing_le (A : Finset ↥(rectangularDomain (L + 1) (L + 1))) :
    ((squareLinks L).crossing (vertexSet A)).card ≤
      (edgeBoundary (planeDomainGraph (rectangularDomain (L + 1) (L + 1))) A).card := by
  classical
  let q := rectangleSiteEquiv (L + 1) (L + 1)
  refine Finset.card_le_card_of_injOn
    (fun e ↦ s(q ((squareLinks L).src e), q ((squareLinks L).dst e))) (fun e he ↦ ?_)
    fun e _ e' _ h ↦ ?_
  · have h1 := Lattice.mem_crossing.1 he
    rw [mem_vertexSet, mem_vertexSet] at h1
    refine mk_mem_edgeBoundary_iff.2 ⟨adj_src_dst e, ?_⟩
    tauto
  · have h1 : ((squareLinks L).src e = (squareLinks L).src e' ∧
        (squareLinks L).dst e = (squareLinks L).dst e') ∨
        ((squareLinks L).src e = (squareLinks L).dst e' ∧
          (squareLinks L).dst e = (squareLinks L).src e') := by
      rcases Sym2.eq_iff.1 h with ⟨h2, h3⟩ | ⟨h2, h3⟩
      exacts [.inl ⟨q.injective h2, q.injective h3⟩, .inr ⟨q.injective h2, q.injective h3⟩]
    rcases e with ⟨⟨i, j⟩, d⟩
    rcases e' with ⟨⟨i', j'⟩, d'⟩
    have hs : ∀ e : Link L, (squareLinks L).src e = (e.1.1.castSucc, e.1.2.castSucc) :=
      fun _ ↦ rfl
    rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;>
      rcases (by omega : d' = 0 ∨ d' = 1) with rfl | rfl <;>
      simp only [hs, squareLinks_dst_zero, squareLinks_dst_one, Prod.mk.injEq, Fin.ext_iff,
        Fin.val_castSucc, Fin.val_succ] at h1 <;>
      first
        | exact Prod.ext (Prod.ext (Fin.ext (by dsimp only; omega))
            (Fin.ext (by dsimp only; omega))) rfl
        | (exfalso; omega)

end Region

/-! ### The theorem -/

/-- **The gap on the gauge-invariant states and the area law for fermions coupled to a compact gauge
group at strong coupling.** Let `b` be an orthonormal basis of eigenvectors of the electric energy
of a link and of the translation by `z`, with a gap `c > 0` of the electric energy above the
constant function, `0 < a₀ ≤ a₁`, `0 < Δ₀ ≤ a₀ c`, `Δ₀ ≤ M₁` and `43264 e N B < Δ₀`. There is
`C ≥ 0` with the following property. For every `L`, all couplings and matter within these bounds
(`LGT.YangMills.MatterSites.IsMassive`), canonical fermions with the parity element `z`
(`LGT.YangMills.MatterSites.IsFermionic`), whose parity is diagonal in the basis `bm` with the
eigenvalues `q`, and every order `r` of the vertices, there is a vector `Ψ` that

* is a normalized gauge-invariant ground state of the Hamiltonian with the strings of the order `r`,
  with a gap of at least `(12/13) Δ₀` on the gauge-invariant states;
* is unique up to a factor among the gauge-invariant vectors;
* vanishes on the configurations in which an idle factor is not in its idle state;
* has an entropy of at most `C |∂A|` on every set `A` of vertices and the links that begin there.

The gap is not a hypothesis. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_groundState_fermions {G : Type*} [Group G]
    {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} {κ m : Type*} {Mm : Type*}
    [AddCommGroup Mm] [Module ℂ Mm] [Finite m]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m) {z : G} {s : κ → ℂ}
    (hs : ∀ k, leftHom D z (b k) = s k • b k)
    {a₀ a₁ B Δ₀ M₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ₀ : 0 < Δ₀)
    (hc : Δ₀ ≤ a₀ * c) (hM₁ : Δ₀ ≤ M₁)
    (hstrong : 43264 * Real.exp 1 * Fintype.card n * B < Δ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ} {matter : Vertex L → Matter D (Module.End ℂ Mm)} {a : Link L → ℝ}
      {β : Corner L → ℂ} {t : Link L → ℂ} {M : Vertex L → m → ℝ} {τ : Vertex L → Module.End ℂ Mm}
      {cτ : Vertex L → ℂ} {q : Vertex L → m → ℂ},
      IsMassive bm matter a β t M μ₀ a₀ a₁ B Δ₀ M₁ → IsFermionic bm matter τ z cτ →
      (∀ v ν, τ v (bm ν) = q v ν • bm ν) → ∀ r : Vertex L ↪ ℕ,
      ∃ (Ψ : ConfigL2 (Link L ⊕ Vertex L) (κ × m)) (E₀ : ℝ),
        IsGappedGroundStateOn (gaugeInvariantL2 b bm (squareLinks L) matter)
          (fun k ↦ ∑ s, siteWeight ev a a₀ Δ₀ μ₀ M s (k s))
          (∑ p, couplingTerm (fermionEnd b bm matter τ r) (fermionEndAdjoint b bm matter τ r) β t p)
          Ψ E₀ (12 / 13 * Δ₀) ∧
        (∀ Φ ∈ gaugeInvariantL2 b bm (squareLinks L) matter,
          (∀ k, ((∑ s, siteWeight ev a a₀ Δ₀ μ₀ M s (k s) : ℝ) : ℂ) * Φ k + (∑ p, couplingTerm
            (fermionEnd b bm matter τ r) (fermionEndAdjoint b bm matter τ r) β t p) Φ k =
              E₀ * Φ k) → ∃ y : ℂ, Φ = y • Ψ) ∧
        (∀ k s, idleValue o μ₀ s k ≠ 1 → Ψ k = 0) ∧
        ∀ A : Finset ↥(rectangularDomain (L + 1) (L + 1)),
          fermionEntropy (squareLinks L) q r Ψ (vertexSet A) ≤ ENNReal.ofReal
            (C * (edgeBoundary (planeDomainGraph (rectangularDomain (L + 1) (L + 1))) A).card) := by
  classical
  obtain ⟨C, hC, H⟩ := hb.exists_dressed_groundState hT hTh bm μ₀ hs ha₀ ha₁ hB hΔ₀ hc hM₁ hstrong
  obtain ⟨C₁, hC₁, hCD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  have hf := isUnitaryLink_linkU hD hU μ hT hb.haarInner_eq hC₁ hb.casimir_eq hCD
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨C + Real.log 2, by positivity, fun {L matter a β t M τ cτ q} h hF hq r ↦ ?_⟩
  have hτ : ∀ v, τ v * τ v = 1 := fun v ↦ (hF.string v).mul_self
  have hτa := hF.isAdjoint_string
  obtain ⟨Ω, E₀, h1, h2, h3, -, -, h5, -⟩ := H h hF r
  refine ⟨orderSignL2 b bm (squareLinks L) matter z r Ω, E₀, h1, h2, fun k s hk ↦ ?_, fun A ↦ ?_⟩
  · let _ := rankOrder r
    change signL2 b bm (squareLinks L) matter z Ω k = 0
    rw [signL2_apply hF.mul_self hs hl, h5 k s hk, mul_zero]
  -- the order in which `A` comes first
  set r' := firstRank r (vertexSet A) with hr'
  obtain ⟨Ω', E₀', h1', h2', h3', hΩ', -, -, hA'⟩ := H h hF r'
  set Ψ := orderSignL2 b bm (squareLinks L) matter z r Ω with hΨ
  set Ψ' := orderSignL2 b bm (squareLinks L) matter z r' Ω' with hΨ'
  have hcut := fun (r r' : Vertex L ↪ ℕ) (y : ℝ) ψ ↦ cut_reorderL2 (b := b) (Λ := squareLinks L)
    (matter := matter) hq hτ hτa r r' {k | ∑ s, siteWeight ev a a₀ Δ₀ μ₀ M s (k s) = y} ψ
  have hconj := fun (r r' : Vertex L ↪ ℕ) ↦ sum_couplingTerm_reorderL2
    (pl := plaquettes L) hF r r' hf hq h.unitary β t
  -- the change of the order maps eigenvectors to eigenvectors
  have hmove : ∀ (r r' : Vertex L ↪ ℕ) {Φ : ConfigL2 (Link L ⊕ Vertex L) (κ × m)} {E : ℝ},
      (∀ k, ((∑ s, siteWeight ev a a₀ Δ₀ μ₀ M s (k s) : ℝ) : ℂ) * Φ k + (∑ p, couplingTerm
        (fermionEnd b bm matter τ r) (fermionEndAdjoint b bm matter τ r) β t p) Φ k = E * Φ k) →
      ∀ k, ((∑ s, siteWeight ev a a₀ Δ₀ μ₀ M s (k s) : ℝ) : ℂ) *
        reorderL2 b bm (squareLinks L) matter τ r r' Φ k + (∑ p, couplingTerm
          (fermionEnd b bm matter τ r') (fermionEndAdjoint b bm matter τ r') β t p)
            (reorderL2 b bm (squareLinks L) matter τ r r' Φ) k =
              E * reorderL2 b bm (squareLinks L) matter τ r r' Φ k := by
    intro r r' Φ E hE k
    have h6 := DFunLike.congr_fun (hconj r r') Φ
    rw [mul_apply_eq_comp, mul_apply_eq_comp] at h6
    rw [h6, reorderL2_apply hq hτ hτa, reorderL2_apply hq hτ hτa]
    linear_combination orderValue q r r' k * hE k
  have hne : ∀ (r r' : Vertex L ↪ ℕ) {Φ : ConfigL2 (Link L ⊕ Vertex L) (κ × m)}, ‖Φ‖ = 1 →
      reorderL2 b bm (squareLinks L) matter τ r r' Φ ≠ 0 := fun r r' Φ hΦ h0 ↦ by
    have h6 := reorderL2_reorderL2 (b := b) (Λ := squareLinks L) (matter := matter) hq hτ hτa r r' Φ
    rw [h0, map_zero] at h6
    rw [← h6, norm_zero] at hΦ
    exact zero_ne_one hΦ
  have hE : E₀' = E₀ := le_antisymm
    (h3' _ (reorderL2_mem_gaugeInvariantL2 hF r r' hl hr h.unitary h1.mem) (hne r r' h1.norm_eq_one)
      E₀ (hmove r r' h1.eigen))
    (h3 _ (reorderL2_mem_gaugeInvariantL2 hF r' r hl hr h.unitary h1'.mem)
      (hne r' r h1'.norm_eq_one) E₀' (hmove r' r h1'.eigen))
  obtain ⟨y, hy⟩ := h2' _ (reorderL2_mem_gaugeInvariantL2 hF r r' hl hr h.unitary h1.mem)
    (by rw [hE]; exact hmove r r' h1.eigen)
  have hy1 : ‖y‖ ≤ 1 := by
    have h6 := reorderL2_isometry (b := b) (Λ := squareLinks L) (matter := matter) hq hτ hτa r r'
      Ψ Ψ
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hy, norm_smul, h1'.norm_eq_one,
      h1.norm_eq_one, mul_one] at h6
    have h7 : ‖y‖ ^ 2 = 1 := by simpa using (by exact_mod_cast h6 : ‖y‖ ^ 2 = (1 : ℝ) ^ 2)
    nlinarith [norm_nonneg y]
  -- the sign of the strings costs `log 2` for every link of the boundary
  let _ := rankOrder r'
  have hA1 : configEntropy Ψ' (sitesOver sitePos A) ≤ configEntropy Ω' (sitesOver sitePos A) +
      ENNReal.ofReal (((squareLinks L).crossing (vertexSet A)).card * Real.log 2) :=
    configEntropy_signL2_le (bm := bm) (Λ := squareLinks L) (matter := matter) hF.mul_self hs hl
      (firstRank_lt r (vertexSet A)) (fun e ↦ by rw [mem_sitesOver, mem_vertexSet]; rfl)
      hΩ'.norm_eq_one
  have hA2 : fermionEntropy (squareLinks L) q r Ψ (vertexSet A) ≤
      configEntropy Ψ' (sitesOver sitePos A) := by
    rw [fermionEntropy, regionSites_vertexSet]
    refine configEntropy_le_of_sign (sum_norm_sq_splitMatrix_le h1'.norm_eq_one _)
      (u := fun _ ↦ y) (w := fun _ ↦ 1) (fun _ ↦ hy1) (fun _ ↦ norm_one.le) fun x x' ↦ ?_
    change orderValue q r r' _ * Ψ _ = y * 1 * Ψ' _
    rw [← reorderL2_apply (b := b) (Λ := squareLinks L) (matter := matter) hq hτ hτa, hy, mul_one]
    rfl
  refine hA2.trans (hA1.trans ((add_le_add_left (hA' A) _).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  refine ENNReal.ofReal_le_ofReal (add_le_add_right ?_ _)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_crossing_le A) hlog

end MatterSites

end YangMills

end LGT

end
