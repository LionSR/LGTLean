/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FermionThermalNetwork
import LGTLean.Examples.OpenSquareLightFermions
import LGTLean.Examples.TorusPlaced

/-!
# Tensor networks for the thermal states of `SU(N)` with fermions on the square lattice

The theorem of `LGTLean/Examples/FermionThermalNetwork.lean` for the Kogut–Susskind Hamiltonian

`H = (g²/2) Σ_e E_e² + Σ_v m_v ψ†_v ψ_v - (1/(2 g²)) Σ_p (tr U_p + h.c.)
  + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`

of `SU(N)`, `N ≥ 2`, with fermions in the fundamental representation, bounded masses of any sign
(the staggered mass is one case) and bounded hopping amplitudes, without a cutoff of the electric
field, in two space dimensions:

* `LGT.YangMills.exists_fermion_thermal_network_openSquare`: the open `L × L` square, for every
  order of the vertices in the Jordan–Wigner transformation;
* `LGT.YangMills.exists_fermion_thermal_network_torus`: the torus `(ℤ_L)²`, folded onto the open
  square, for every order of the vertices in which the positions on the folded torus are sorted.
-/

open Finset ManyBody Matrix MeasureTheory LGT.RepFunctions LGT.LocalCutoff LGT.PositionParity
  LGT.CompactQED LGT.PlanarLinks
open scoped InnerProductSpace lp TensorProduct ComplexOrder

noncomputable section

namespace LGT

namespace YangMills

open MatterSites MatterLattice GaugeSystem

/-- The position of a link or a vertex of the open square: the vertex where the link begins. -/
def openSquarePos (L : ℕ) : HypercubicOpenLink L 2 ⊕ (Fin 2 → Fin L) → (Fin 2 → Fin L) :=
  Sum.elim (hypercubicOpen L 2).src id

theorem openVertexEquiv_comp_openSquarePos (L : ℕ) :
    openVertexEquiv L ∘ openSquarePos L = openPos := by
  funext s
  rcases s with e | v <;> rfl

/-- The position of a link or a vertex of the folded torus, as a vertex of the open square. -/
def torusSquarePos (L : ℕ) [NeZero L] :
    (ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L → (Fin 2 → Fin L) :=
  (openVertexEquiv L).symm ∘ torusPos (0, 0) 0

variable {n : Type} [Fintype n] [LinearOrder n] [Nontrivial n]
  (μ : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra (specialUnitaryHom n)}

/-- **Tensor networks for the thermal states of `SU(N)` with fermions on a lattice that is placed in
the plane**, with the bounds of the lattice as parameters. -/
theorem IsLinkBasis.exists_fock_thermal_network {κ : Type}
    {b : Module.Basis κ ℂ (Space (specialUnitaryHom n))} {ev : κ → ℝ} {o : κ}
    (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem T b ev o
      (fundamentalCasimir n)) {f : κ → ℕ}
    (hf : IsUnitaryLink b f (linkU (specialUnitaryHom n)) (linkUrev (specialUnitaryHom n)))
    (hT : IsColourBasis T) {g : ℝ} (hg : g ≠ 0) (t₀ m₁ : ℝ) (b₀ d d' : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V E Pq P F Q : Type} [Fintype V] [DecidableEq V] [Nonempty V]
      [Fintype E] [DecidableEq E] [Fintype Pq] [LinearOrder P] [Fintype P] [Fintype F]
      [DecidableEq F] [Fintype Q] {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x}
      {Λ' : Finset (ℤ × ℤ)} {φ : P ≃ ↥Λ'} {pos : E ⊕ V → P} {Γ : Lattice P F}
      {plaq : Q → Σ x : P, Γ.Path x x} {ctr : Q → ↥Λ'} {t : E → ℂ} {m : V → ℝ},
      (planeDomainGraph Λ').Preconnected → IsPlacedLattice Λ pl (φ ∘ pos) b₀ d →
      IsPlaneGraph φ Γ plaq ctr d' → (∀ e, ‖t e‖ ≤ t₀) → (∀ v, |m v| ≤ m₁) →
      ∀ (r : V ↪ ℕ) {β₀ : ℝ}, 0 < β₀ →
        ∃ (η : Type) (ψ : η → ConfigL2 (E ⊕ V) (κ × Finset n)) (lam p : η → ℝ) (z : ℝ),
          IsFermionGibbsState b (FermionFock.basis n) ev o ∅ Λ
            (fun _ ↦ FermionFock.matter (specialUnitaryHom n)) (fun _ ↦ FermionFock.parity) r pl
            (fun _ ↦ g ^ 2 / 2) (fun v s ↦ m v * s.card) (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2))) t β₀
            ψ lam p z ∧
          ((∀ v w, pos (.inr v) < pos (.inr w) → r v < r w) → ∀ x₀, (∀ x, x ≤ x₀) →
            ∀ ε : ℝ, 0 < ε → ε ≤ 1 → HasNetworkApproximation (fieldIncidence φ pos Γ)
              (encodedSymmetries b (FermionFock.basis n) Λ
                (fun _ ↦ FermionFock.matter (specialUnitaryHom n)) Γ plaq pos
                (fun _ (s : Finset n) ↦ (-1) ^ s.card) x₀ o ∅)
              (fun k ↦ fermionEncoding κ Γ pos (fun _ (s : Finset n) ↦ (-1) ^ s.card) x₀ o ∅
                (ψ k)) p ε
              (Real.exp (C * (1 + β₀) * Real.log ((Fintype.card V + Fintype.card E +
                Fintype.card Pq + Fintype.card F) * (1 + β₀ + 1 / β₀) / ε) ^ 2))) := by
  have hg2 : 0 < g ^ 2 / 2 := by positivity
  obtain ⟨C, hC, H⟩ := hb.exists_fermion_thermal_network (B := max (1 / (2 * g ^ 2)) t₀)
    (M₁ := m₁ * Fintype.card n) hT fundamentalCasimir_pos (FermionFock.basis n) ∅ b₀ d d' hg2
    (le_max_of_le_left (by positivity))
  refine ⟨C, hC, ?_⟩
  intro V E Pq P F Q _ _ _ _ _ _ _ _ _ _ _ Λ pl Λ' φ pos Γ plaq ctr t m hconn hΛ hΓ ht hm r β₀ hβ₀
  have hbd := isBoundedLatticeMatter_fock (V := V) (D := specialUnitaryHom n)
    (β := fun _ : Pq ↦ -(1 / (2 * (g : ℂ) ^ 2)))
    (B := max (1 / (2 * g ^ 2)) t₀) specialUnitaryHom_mem
    (fun _ : E ↦ le_refl (g ^ 2 / 2)) (fun _ ↦ le_rfl)
    (fun _ ↦ (norm_magnetic_coupling g).trans_le (le_max_left _ _))
    (fun e ↦ (ht e).trans (le_max_right _ _)) hm
  have hF := isFermionMatter_fock_lattice (V := V) (n := n) specialUnitaryHom_mem
  have hχ : ∀ (_ : V) (g : specialUnitaryGroup n ℂ),
      ((FermionFock.matter (specialUnitaryHom n)).charge g).val (FermionFock.basis n ∅) =
        FermionFock.basis n ∅ := fun _ g ↦ by
    rw [FermionFock.basis_empty]
    exact FermionFock.secondQ_apply_one _
  obtain ⟨η, ψ, lam, p, z, hψ⟩ := hb.exists_isFermionGibbsState (pl := pl)
    (Λ := Λ) (μ₀ := ∅) hT fundamentalCasimir_pos hf hg2 hbd hF
    (χ := fun _ ↦ FermionFock.basis n ∅) (fun _ ↦ (FermionFock.basis n).ne_zero _) hχ r hβ₀
  exact ⟨η, ψ, lam, p, z, hψ, fun hpos x₀ hx₀ ε hε hε1 ↦ H hconn hΛ hΓ hbd hF
    (χ := fun _ ↦ FermionFock.basis n ∅) (fun _ ↦ (FermionFock.basis n).ne_zero _) hχ hpos hx₀ hβ₀
    hψ ε hε hε1⟩

private local instance (L : ℕ) : DecidableEq (HypercubicOpenLink L 2) := by
  unfold HypercubicOpenLink
  infer_instance

/-- **Tensor networks for the thermal states of `SU(N)` with fermions on the open square.** For
every `N ≥ 2` there is an orthonormal basis of eigenvectors of the electric energy of a link with
the following property. For every `g ≠ 0` and all bounds `t₀` and `m₁` there is `C` such that for
every `L ≥ 2`, all hopping amplitudes `|t_e| ≤ t₀` and masses `|m_v| ≤ m₁`, every order `r` of the
vertices in the Jordan–Wigner transformation and every `β₀ > 0` the Gibbs state on the
gauge-invariant states exists, and for every `0 < ε ≤ 1` the encoded Gibbs state has a tensor
network within `ε` in trace norm, with bond dimensions at most
`exp (C (1 + β₀) log² (K (1 + β₀ + 1/β₀)/ε))`, `K` the number of the vertices and plaquettes and
twice that of the links. The graph of the auxiliary field is the open square itself, and `x₀` is the
last vertex in the order `r`. -/
theorem exists_fermion_thermal_network_openSquare (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom n))) (ev : κ → ℝ) (o : κ)
      (_ : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem T b ev o
        (fundamentalCasimir n)),
      ∀ {g : ℝ}, g ≠ 0 → ∀ t₀ m₁ : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ}, 2 ≤ L →
        ∀ {t : HypercubicOpenLink L 2 → ℂ} {m : (Fin 2 → Fin L) → ℝ},
        (∀ e, ‖t e‖ ≤ t₀) → (∀ v, |m v| ≤ m₁) → ∀ (r : (Fin 2 → Fin L) ↪ ℕ) {β₀ : ℝ}, 0 < β₀ →
        ∃ (η : Type)
          (ψ : η → ConfigL2 (HypercubicOpenLink L 2 ⊕ (Fin 2 → Fin L)) (κ × Finset n))
          (lam p : η → ℝ) (z : ℝ),
          IsFermionGibbsState b (FermionFock.basis n) ev o ∅ (hypercubicOpen L 2)
            (fun _ ↦ FermionFock.matter (specialUnitaryHom n)) (fun _ ↦ FermionFock.parity) r
            (hypercubicOpenSquares L 2) (fun _ ↦ g ^ 2 / 2) (fun v s ↦ m v * s.card)
            (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2))) t β₀ ψ lam p z ∧
          ∀ x₀, (∀ x, r x ≤ r x₀) → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
            letI := rankOrder r
            HasNetworkApproximation
              (fieldIncidence (openVertexEquiv L) (openSquarePos L) (hypercubicOpen L 2))
              (encodedSymmetries b (FermionFock.basis n) (hypercubicOpen L 2)
                (fun _ ↦ FermionFock.matter (specialUnitaryHom n))
                (hypercubicOpen L 2) (hypercubicOpenSquares L 2) (openSquarePos L)
                (fun _ (s : Finset n) ↦ (-1) ^ s.card) x₀ o ∅)
              (fun k ↦ fermionEncoding κ (hypercubicOpen L 2) (openSquarePos L)
                (fun _ (s : Finset n) ↦ (-1) ^ s.card) x₀ o ∅ (ψ k))
              p ε
              (Real.exp (C * (1 + β₀) * Real.log ((Fintype.card (Fin 2 → Fin L) +
                Fintype.card (HypercubicOpenLink L 2) + Fintype.card
                  {p : HypercubicOpenPlaquetteIndex L 2 // p.val.2.val.1 < p.val.2.val.2} +
                Fintype.card (HypercubicOpenLink L 2)) * (1 + β₀ + 1 / β₀) / ε) ^ 2)) := by
  obtain ⟨κ, b, ev, o, f, hb, hf⟩ := exists_isLinkBasis_degree μ
    continuous_specialUnitaryHom specialUnitaryHom_mem hT
    (hasLinkGap_specialUnitary hT)
  refine ⟨κ, b, ev, o, hb, fun {g} hg t₀ m₁ ↦ ?_⟩
  obtain ⟨C, hC, H⟩ := hb.exists_fock_thermal_network μ hf.unitary hT hg t₀ m₁ 3 4 2
  refine ⟨C, hC, fun {L} hL {t m} ht hm r {β₀} hβ₀ ↦ ?_⟩
  have _ : NeZero L := ⟨by omega⟩
  let _ : LinearOrder (Fin 2 → Fin L) := rankOrder r
  obtain ⟨η, ψ, lam, p, z, hψ, h⟩ := H (preconnected_rectangularDomain L)
    ((openVertexEquiv_comp_openSquarePos L).symm ▸ isPlacedLattice_hypercubicOpen)
    (isPlaneGraph_hypercubicOpen hL) ht hm r hβ₀
  exact ⟨η, ψ, lam, p, z, hψ, h fun _ _ h ↦ h⟩

/-- **Tensor networks for the thermal states of `SU(N)` with fermions on the torus** `(ℤ_L)²`. As
`LGT.YangMills.exists_fermion_thermal_network_openSquare`, with the auxiliary field on the edges of
the open `L × L` square, onto which the torus is folded, so that no condition along the closed paths
around the torus is needed. `ρ` is any order of the vertices of the open square, with the last
vertex `x₀`, and `r` any order of the vertices of the torus in which their positions are sorted by
`ρ`; there is such an order for every `ρ`
(`LGT.YangMills.MatterLattice.exists_sorted_rank`). -/
theorem exists_fermion_thermal_network_torus (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom n))) (ev : κ → ℝ) (o : κ)
      (_ : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem T b ev o
        (fundamentalCasimir n)),
      ∀ {g : ℝ}, g ≠ 0 → ∀ t₀ m₁ : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ} [NeZero L], 2 ≤ L →
        ∀ {t : (ZMod L × ZMod L) × Bool → ℂ} {m : ZMod L × ZMod L → ℝ},
        (∀ e, ‖t e‖ ≤ t₀) → (∀ v, |m v| ≤ m₁) → ∀ (ρ : (Fin 2 → Fin L) ↪ ℕ)
        (r : ZMod L × ZMod L ↪ ℕ),
        (∀ v w, ρ (torusSquarePos L (.inr v)) < ρ (torusSquarePos L (.inr w)) → r v < r w) →
        ∀ {β₀ : ℝ}, 0 < β₀ → ∃ (η : Type)
          (ψ : η → ConfigL2 ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) (κ × Finset n))
          (lam p : η → ℝ) (z : ℝ),
          IsFermionGibbsState b (FermionFock.basis n) ev o ∅ (squareTorus L)
            (fun _ ↦ FermionFock.matter (specialUnitaryHom n)) (fun _ ↦ FermionFock.parity) r
            (squareTorusPlaquettes L) (fun _ ↦ g ^ 2 / 2) (fun v s ↦ m v * s.card)
            (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2))) t β₀ ψ lam p z ∧
          ∀ x₀, (∀ x, ρ x ≤ ρ x₀) → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
            letI := rankOrder ρ
            HasNetworkApproximation
              (fieldIncidence (openVertexEquiv L) (torusSquarePos L) (hypercubicOpen L 2))
              (encodedSymmetries b (FermionFock.basis n) (squareTorus L)
                (fun _ ↦ FermionFock.matter (specialUnitaryHom n))
                (hypercubicOpen L 2) (hypercubicOpenSquares L 2) (torusSquarePos L)
                (fun _ (s : Finset n) ↦ (-1) ^ s.card) x₀ o ∅)
              (fun k ↦ fermionEncoding κ (hypercubicOpen L 2) (torusSquarePos L)
                (fun _ (s : Finset n) ↦ (-1) ^ s.card) x₀ o ∅ (ψ k))
              p ε
              (Real.exp (C * (1 + β₀) * Real.log ((Fintype.card (ZMod L × ZMod L) +
                Fintype.card ((ZMod L × ZMod L) × Bool) + Fintype.card (ZMod L × ZMod L) +
                Fintype.card (HypercubicOpenLink L 2)) * (1 + β₀ + 1 / β₀) / ε) ^ 2)) := by
  obtain ⟨κ, b, ev, o, f, hb, hf⟩ := exists_isLinkBasis_degree μ
    continuous_specialUnitaryHom specialUnitaryHom_mem hT
    (hasLinkGap_specialUnitary hT)
  refine ⟨κ, b, ev, o, hb, fun {g} hg t₀ m₁ ↦ ?_⟩
  obtain ⟨C, hC, H⟩ := hb.exists_fock_thermal_network μ hf.unitary hT hg t₀ m₁ 12 4 2
  refine ⟨C, hC, fun {L _} hL {t m} ht hm ρ r hr {β₀} hβ₀ ↦ ?_⟩
  let _ : LinearOrder (Fin 2 → Fin L) := rankOrder ρ
  have hp : openVertexEquiv L ∘ torusSquarePos L = torusPos (0, 0) 0 :=
    funext fun s ↦ (openVertexEquiv L).apply_symm_apply _
  obtain ⟨η, ψ, lam, p, z, hψ, h⟩ := H (preconnected_rectangularDomain L)
    (hp.symm ▸ isPlacedLattice_squareTorus hL (by simp) 0)
    (isPlaneGraph_hypercubicOpen hL) ht hm r hβ₀
  exact ⟨η, ψ, lam, p, z, hψ, h hr⟩

end YangMills

end LGT

end
