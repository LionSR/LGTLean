/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.TorusPlaced

/-!
# The area law on the torus for couplings with a period

The Hamiltonian of a compact matrix group with commuting matter on the `L × L` torus is, in this
file, invariant only under the translations by the multiples of a period `ℓ`, in every direction:
the electric and magnetic couplings, the hopping amplitudes, the mass and the matter may be
different at the vertices of a unit cell of `ℓ × ℓ` vertices
(`LGT.YangMills.MatterLattice.IsPeriodic`). The period divides the length `L` of the torus. A
staggered mass `(-1)^(x + y) M` is the case `ℓ = 2`, `L` even; the matter is commuting matter.

* `LGT.YangMills.IsLinkBasis.exists_configEntropy_le_torus_of_isPeriodic` — **the area law** for
  every rectangle, with the gap on the gauge-invariant states as the only hypothesis on the ground
  state. The constant depends on `ℓ`.
* `LGT.YangMills.IsLinkBasis.mean_electric_energy_torus_le_of_isPeriodic` — the mean electric energy
  of a link is at most `2 ℓ² (M₁ + 6 N B) / a₀`.

The matter space of every vertex has a gauge-invariant vector `χ_v ≠ 0`, as in the
translation-invariant case. The vector need not have the least mass, and the mass may have any sign.

*Proof.* The gap makes the ground state invariant up to a phase under the translations by the
multiples of `ℓ`. There is one of them for every `ℓ²` vertices, which gives the factor `ℓ²` in the
bound of the mean energy. The area law in the plane has no hypothesis of translation invariance.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy LGT.PlanarLinks
  LGT.TorusFolding
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

namespace MatterLattice

open RepFunctions MatterSites

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]

/-- **The couplings and the matter have the period `ℓ`** in both directions of the torus. -/
structure IsPeriodic {L : ℕ} (ℓ : ℕ) (matter : ZMod L × ZMod L → Matter D (Module.End ℂ Mm))
    (a : (ZMod L × ZMod L) × Bool → ℝ) (β : ZMod L × ZMod L → ℂ)
    (t : (ZMod L × ZMod L) × Bool → ℂ) (M : ZMod L × ZMod L → m → ℝ) : Prop where
  /-- The matter. -/
  matter : ∀ w v, matter (v + ℓ • w) = matter v
  /-- The electric couplings. -/
  electric : ∀ w v i, a (v + ℓ • w, i) = a (v, i)
  /-- The magnetic couplings. -/
  plaquette : ∀ w v, β (v + ℓ • w) = β v
  /-- The hopping amplitudes. -/
  hopping : ∀ w v i, t (v + ℓ • w, i) = t (v, i)
  /-- The mass. -/
  mass : ∀ w v, M (v + ℓ • w) = M v

/-- The translations by different multiples of `ℓ` that are smaller than `L` are different. -/
theorem injective_mul_cast {L ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Function.Injective fun i : Fin (L / ℓ) ↦ ((ℓ * i.val : ℕ) : ZMod L) := by
  intro i j h
  have h1 (i : Fin (L / ℓ)) : ℓ * i.val < L :=
    (mul_lt_mul_of_pos_left i.isLt hℓ).trans_le (Nat.mul_div_le L ℓ)
  have h2 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
  rw [Nat.mod_eq_of_lt (h1 i), Nat.mod_eq_of_lt (h1 j)] at h2
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left hℓ h2)

/-- **The translations by the multiples of the period**, one for every unit cell. -/
def cellVector {L : ℕ} (ℓ : ℕ) (w : Fin (L / ℓ) × Fin (L / ℓ)) : ZMod L × ZMod L :=
  ℓ • ((w.1.val : ZMod L), (w.2.val : ZMod L))

theorem injective_cellVector {L ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Function.Injective (cellVector (L := L) ℓ) := fun w w' h ↦ by
  have hs (w : Fin (L / ℓ) × Fin (L / ℓ)) : cellVector (L := L) ℓ w =
      (((ℓ * w.1.val : ℕ) : ZMod L), ((ℓ * w.2.val : ℕ) : ZMod L)) := by
    simp [cellVector, nsmul_eq_mul]
  rw [hs, hs, Prod.mk.injEq] at h
  exact Prod.ext (injective_mul_cast hℓ h.1) (injective_mul_cast hℓ h.2)

/-- There are `ℓ²` vertices in a unit cell. -/
theorem card_torus_eq_mul_card_cells {L ℓ : ℕ} [NeZero L] (hℓ : ℓ ∣ L) :
    (Fintype.card (ZMod L × ZMod L) : ℝ) =
      (ℓ : ℝ) ^ 2 * Fintype.card (Fin (L / ℓ) × Fin (L / ℓ)) := by
  rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_fin]
  have h1 : (L : ℝ) = ℓ * (L / ℓ : ℕ) := by exact_mod_cast (Nat.mul_div_cancel' hℓ).symm
  push_cast
  conv_lhs => rw [h1]
  ring

/-- There are three plaquettes and links for every vertex. -/
theorem card_torus_loops_eq {L : ℕ} [NeZero L] :
    (Fintype.card (ZMod L × ZMod L ⊕ (ZMod L × ZMod L) × Bool) : ℝ) =
      3 * Fintype.card (ZMod L × ZMod L) := by
  rw [Fintype.card_sum, Fintype.card_prod (ZMod L × ZMod L) Bool, Fintype.card_bool]
  push_cast
  ring

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}

/-- **The mean electric energy of a link on the `L × L` torus for couplings with a period `ℓ`** that
divides `L ≥ 2`, for a ground state with a gap on the gauge-invariant states: at most
`2 ℓ² (M₁ + 6 N B) / a₀`, for every `L` and every gap `Δ > 0`. The matter space of every vertex `v`
has a gauge-invariant vector `χ_v ≠ 0`. -/
theorem _root_.LGT.YangMills.IsLinkBasis.mean_electric_energy_torus_le_of_isPeriodic [Finite m]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) {bm : Module.Basis m ℂ Mm} {μ₀ : m} {a₀ a₁ B M₁ Δ : ℝ}
    (ha₀ : 0 < a₀) (hB : 0 ≤ B) (hΔ : 0 < Δ) {L ℓ : ℕ} [NeZero L] (hL : 2 ≤ L) (hℓ : ℓ ∣ L)
    {matter : ZMod L × ZMod L → Matter D (Module.End ℂ Mm)} {a : (ZMod L × ZMod L) × Bool → ℝ}
    {β : ZMod L × ZMod L → ℂ} {t : (ZMod L × ZMod L) × Bool → ℂ} {M : ZMod L × ZMod L → m → ℝ}
    {χ : ZMod L × ZMod L → Mm}
    {Ω : ConfigL2 ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) (κ × m)} {E₀ : ℝ}
    (h : IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁) (hper : IsPeriodic ℓ matter a β t M)
    (hχ0 : ∀ v, χ v ≠ 0) (hχ : ∀ v g, ((matter v).charge g).val (χ v) = χ v)
    (hΩ : IsGappedGroundStateOn (physicalSubspace b bm (squareTorus L) matter o μ₀)
      (latticeEnergy ev a M)
      (∑ p, latticeTerm b bm (squareTorus L) (squareTorusPlaquettes L) matter β t p) Ω E₀ Δ)
    (e : (ZMod L × ZMod L) × Bool) :
    (Summable fun k ↦ ev (k (.inl e)).1 * ‖Ω k‖ ^ 2) ∧
      ∑' k, ev (k (.inl e)).1 * ‖Ω k‖ ^ 2 ≤
        2 * (ℓ : ℝ) ^ 2 * (M₁ + 2 * Fintype.card n * B * 3) / a₀ := by
  have hev (k : κ) : 0 ≤ ev k :=
    casimir_eigenvalue_nonneg hD hU μ hTh hb.haarInner_eq hb.casimir_eq k
  obtain ⟨C₁, hC₁, hCD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  have hf := isUnitaryLink_linkU hD hU μ hT hb.haarInner_eq hC₁ hb.casimir_eq hCD
  have hℓ1 : 1 ≤ ℓ := Nat.pos_of_dvd_of_pos hℓ (by omega)
  exact h.mean_electric_energy_le_of_cells (isSquareLattice_squareTorus hL)
    (fun g ↦ (hb.isAdjoint_translations g).1) (fun g ↦ (hb.isAdjoint_translations g).2) hT
    hb.casimir_eq hf hb.vacuum hb.ev_vacuum hev hb.finite ha₀ hB hΔ hχ0 hχ
    (fun w ↦ isLatticeSymmetry_squareTorus (cellVector ℓ w)) (fun w v ↦ hper.matter _ v)
    (fun w e ↦ hper.electric _ e.1 e.2) (fun w p ↦ hper.plaquette _ p)
    (fun w e ↦ hper.hopping _ e.1 e.2) (fun w v ↦ hper.mass _ v)
    (card_torus_eq_mul_card_cells hℓ).le card_torus_loops_eq.le hΩ e
    fun w w' h0 ↦ injective_cellVector hℓ1 (add_left_cancel (congrArg Prod.fst h0))

/-- **The area law on the torus for couplings with a period, from a gap on the gauge-invariant
states.** For all bounds `0 < a₀ ≤ a₁`, `B`, `M₁`, every gap `Δ > 0` and every period `ℓ` there is
`C ≥ 0` with the following property. Let `L ≥ 2` be a multiple of `ℓ`, let the couplings and the
matter have the period `ℓ` (`LGT.YangMills.MatterLattice.IsPeriodic`) and satisfy the bounds
(`LGT.YangMills.MatterLattice.IsBoundedLatticeMatter`), and let the matter space of every vertex `v`
have a gauge-invariant vector `χ_v ≠ 0`. Let `Ω` be a normalized eigenvector of the Hamiltonian in
the space of the physical states with a gap `Δ` **on the physical states**. Then for every `a' × b'`
rectangle of the torus, `1 ≤ a', b' ≤ L`, the entropy of `Ω` on the matter at its vertices and the
links that begin there is at most `C (a' + b')`.

**The gap is a hypothesis**, the only one on `Ω`. For `ℓ = 1` this is
`LGT.YangMills.IsLinkBasis.exists_configEntropy_le_torus`. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_configEntropy_le_torus_of_isPeriodic [Finite m]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m)
    {a₀ a₁ B M₁ Δ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ : 0 < Δ) (ℓ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ} [NeZero L], 2 ≤ L → ℓ ∣ L →
      ∀ {matter : ZMod L × ZMod L → Matter D (Module.End ℂ Mm)}
      {a : (ZMod L × ZMod L) × Bool → ℝ} {β : ZMod L × ZMod L → ℂ}
      {t : (ZMod L × ZMod L) × Bool → ℂ} {M : ZMod L × ZMod L → m → ℝ}
      {χ : ZMod L × ZMod L → Mm}
      {Ω : ConfigL2 ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) (κ × m)} {E₀ : ℝ},
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁ → IsPeriodic ℓ matter a β t M →
      (∀ v, χ v ≠ 0) → (∀ v g, ((matter v).charge g).val (χ v) = χ v) →
      IsGappedGroundStateOn (physicalSubspace b bm (squareTorus L) matter o μ₀)
        (latticeEnergy ev a M)
        (∑ p, latticeTerm b bm (squareTorus L) (squareTorusPlaquettes L) matter β t p) Ω E₀ Δ →
      ∀ (s : ZMod L × ZMod L) (a' b' : ℕ), 1 ≤ a' → a' ≤ L → 1 ≤ b' → b' ≤ L →
        configEntropy Ω (sitesFrom (torusRectangle s a' b')) ≤ ENNReal.ofReal (C * (a' + b')) := by
  classical
  obtain ⟨C, hC, H⟩ := hb.exists_configEntropy_le_of_placed (M₁ := M₁) hT hTh bm μ₀ 12 4 ha₀ ha₁ hB
    hΔ (4 * (2 * (ℓ : ℝ) ^ 2 * (M₁ + 2 * Fintype.card n * B * 3) / a₀ + 1))
  refine ⟨C, hC, ?_⟩
  intro L _ hL hℓ matter a β t M χ Ω E₀ h hper hχ0 hχ hΩ s a' b' ha haL hb' hbL
  obtain ⟨pos, A, hΛ, hA, -, hk⟩ := exists_isPlacedLattice_rectangle hL s ha haL hb' hbL
  rw [← hA]
  refine (H (preconnected_rectangularDomain L) hΛ h hΩ (fun e ↦ ?_) A).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) hC))
  obtain ⟨h2, h3⟩ := hb.mean_electric_energy_torus_le_of_isPeriodic hT hTh ha₀ hB hΔ hL hℓ h
    hper hχ0 hχ hΩ e
  exact hb.norm_cut_electric_sq_le hTh h2 h3

/-- Couplings and matter that are the same everywhere have the period one. -/
theorem isPeriodic_one {L : ℕ} (matter : Matter D (Module.End ℂ Mm)) (a : Bool → ℝ) (β : ℂ)
    (t : Bool → ℂ) (M : m → ℝ) :
    IsPeriodic (L := L) 1 (fun _ ↦ matter) (fun e ↦ a e.2) (fun _ ↦ β) (fun e ↦ t e.2)
      fun _ ↦ M where
  matter _ _ := rfl
  electric _ _ _ := rfl
  plaquette _ _ := rfl
  hopping _ _ _ := rfl
  mass _ _ := rfl

end MatterLattice

end YangMills

end LGT

end
