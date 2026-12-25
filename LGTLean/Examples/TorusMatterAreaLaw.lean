/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.TorusUnitCell
import LGTLean.Gauge.Lattices.HypercubicTorus

/-!
# The area law on the torus, with the gap on the gauge-invariant states as the only hypothesis

Let `H = Σ_e a_e E_e² + Σ_v M_v + Σ_p (β tr U_p + β̄ tr U_p†) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)` be
the Kogut–Susskind Hamiltonian of a compact matrix group with matter on the `L × L` torus, on the
untruncated link spaces. The matter has finitely many states at a vertex, operators at different
vertices commute, and the mass is diagonal and gauge invariant. The Hamiltonian is invariant under
the translations: `a_e` and `t_e` depend on the direction of the link only, and `β`, the mass and
the matter are the same everywhere. **There is no condition on the size of the couplings or of the
mass**, other than `0 < a₀ ≤ a_e ≤ a₁` and bounds `B`, `M₁` of the others.

**The theorem** (`LGT.YangMills.IsLinkBasis.exists_configEntropy_le_torus`). For every `Δ > 0` there
is `C`, a function of the bounds and of `Δ`, with the following property. Let `L ≥ 2`, and let `Ω`
be a gauge-invariant ground state with a gap `Δ` **on the gauge-invariant states**. Then the
entropy of `Ω` on every `a × b` rectangle of the torus is at most `C (a + b)`. The rectangle
consists of the matter at its vertices and the links that **begin** there.

**The gap is the only hypothesis on `Ω`.** It is not proved here, and for a given `H` it may fail.

**The hypothesis on the matter.** The matter space of a vertex has a gauge-invariant vector
`χ ≠ 0`, for example the state of an empty vertex. The proof bounds the electric energy of `Ω` by
that of the state without flux, which is gauge invariant only if the matter at every vertex is in an
invariant state, so the hypothesis cannot be dropped in this argument. For one spin `1/2` of `SU(2)`
at every vertex it fails, and for odd `L` there are then no gauge-invariant states at all.

**Without matter** (`LGT.YangMills.IsLinkBasis.exists_configEntropy_le_torus_pure`) the hypothesis
on the matter is always satisfied.

**The mean electric energy** (`LGT.YangMills.IsLinkBasis.mean_electric_energy_torus_le`,
`LGT.YangMills.IsLinkBasis.mean_electric_energy_hypercubicTorus_le`). On the torus of any dimension
`d` the mean of the electric energy of every link is bounded by a function of `d` and of the
couplings, not of `L` or `Δ`, if there is any gap on the gauge-invariant states.

*Proof of the area law.* This is the case `ℓ = 1` of couplings with a period
(`LGTLean/Examples/TorusUnitCell.lean`). The torus is folded in both directions with the centres of
the foldings at the centre of the rectangle (`LGTLean/Examples/TorusPlaced.lean`). By the bound of
the mean energy and Markov's inequality the electric energy of every link is bounded with
probability `3/4`, and the area law for lattices placed in the plane applies
(`LGT.YangMills.IsLinkBasis.exists_configEntropy_le_of_placed`).

**Not covered**: `L = 1`, where a link is a loop. For fermions see
`LGTLean/Examples/TorusFermionElectric.lean`.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy LGT.PlanarLinks
  LGT.TorusFolding
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

namespace MatterLattice

open RepFunctions MatterSites

/-! ### The theorems -/

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}

/-- **The mean electric energy of a link on the `L × L` torus**, `L ≥ 2`, for translation-invariant
couplings and matter and a ground state with a gap on the gauge-invariant states: at most
`2 (M₁ + 6 N B) / a₀`, for every `L` and every gap `Δ > 0`. The matter space of a vertex has a
gauge-invariant vector `χ ≠ 0`. -/
theorem _root_.LGT.YangMills.IsLinkBasis.mean_electric_energy_torus_le [Finite m]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) {bm : Module.Basis m ℂ Mm} {μ₀ : m} {a₀ a₁ B M₁ Δ : ℝ}
    (ha₀ : 0 < a₀) (hB : 0 ≤ B) (hΔ : 0 < Δ) {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {matter : Matter D (Module.End ℂ Mm)} {a : Bool → ℝ} {β : ℂ} {t : Bool → ℂ} {M : m → ℝ}
    {χ : Mm} {Ω : ConfigL2 ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) (κ × m)} {E₀ : ℝ}
    (h : IsBoundedLatticeMatter (V := ZMod L × ZMod L) (E := (ZMod L × ZMod L) × Bool)
      (Pq := ZMod L × ZMod L) bm (fun _ ↦ matter) (fun e ↦ a e.2) (fun _ ↦ β) (fun e ↦ t e.2)
      (fun _ ↦ M) a₀ a₁ B M₁)
    (hχ0 : χ ≠ 0) (hχ : ∀ g, (matter.charge g).val χ = χ)
    (hΩ : IsGappedGroundStateOn (physicalSubspace b bm (squareTorus L) (fun _ ↦ matter) o μ₀)
      (latticeEnergy ev (fun e ↦ a e.2) fun _ ↦ M)
      (∑ p, latticeTerm b bm (squareTorus L) (squareTorusPlaquettes L) (fun _ ↦ matter)
        (fun _ ↦ β) (fun e ↦ t e.2) p) Ω E₀ Δ) (e : (ZMod L × ZMod L) × Bool) :
    (Summable fun k ↦ ev (k (.inl e)).1 * ‖Ω k‖ ^ 2) ∧
      ∑' k, ev (k (.inl e)).1 * ‖Ω k‖ ^ 2 ≤ 2 * (M₁ + 2 * Fintype.card n * B * 3) / a₀ := by
  have h1 := hb.mean_electric_energy_torus_le_of_isPeriodic hT hTh ha₀ hB hΔ hL (one_dvd L) h
    (isPeriodic_one matter a β t M) (χ := fun _ ↦ χ) (fun _ ↦ hχ0) (fun _ ↦ hχ) hΩ e
  simpa only [Nat.cast_one, one_pow, mul_one] using h1

/-- **The area law on the torus, from a gap on the gauge-invariant states.** Let `b` be an
eigenbasis of the electric energy of a link of a compact matrix group. For all bounds
`0 < a₀ ≤ a₁`, `B`, `M₁` and every gap `Δ > 0` there is `C ≥ 0` with the following property.
Let `L ≥ 2`, let the couplings and the matter be translation invariant and satisfy the bounds
(`LGT.YangMills.MatterLattice.IsBoundedLatticeMatter`), and let the matter space of a vertex have a
gauge-invariant vector `χ ≠ 0`. Let `Ω` be a normalized eigenvector of the Hamiltonian in the space
of the physical states with a gap `Δ` **on the physical states**. Then for every `a' × b'` rectangle
of the torus, `1 ≤ a', b' ≤ L`, the entropy of `Ω` on the matter at its vertices and the links that
begin there is at most `C (a' + b')`.

`C` does not depend on `L`, on the rectangle, or on the couplings and the matter within the bounds.
**The gap is a hypothesis**, the only one on `Ω`. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_configEntropy_le_torus [Finite m]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m)
    {a₀ a₁ B M₁ Δ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ : 0 < Δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ} [NeZero L], 2 ≤ L → ∀ {matter : Matter D (Module.End ℂ Mm)}
      {a : Bool → ℝ} {β : ℂ} {t : Bool → ℂ} {M : m → ℝ} {χ : Mm}
      {Ω : ConfigL2 ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) (κ × m)} {E₀ : ℝ},
      IsBoundedLatticeMatter (V := ZMod L × ZMod L) (E := (ZMod L × ZMod L) × Bool)
        (Pq := ZMod L × ZMod L) bm (fun _ ↦ matter) (fun e ↦ a e.2) (fun _ ↦ β) (fun e ↦ t e.2)
        (fun _ ↦ M) a₀ a₁ B M₁ →
      χ ≠ 0 → (∀ g, (matter.charge g).val χ = χ) →
      IsGappedGroundStateOn (physicalSubspace b bm (squareTorus L) (fun _ ↦ matter) o μ₀)
        (latticeEnergy ev (fun e ↦ a e.2) fun _ ↦ M)
        (∑ p, latticeTerm b bm (squareTorus L) (squareTorusPlaquettes L) (fun _ ↦ matter)
          (fun _ ↦ β) (fun e ↦ t e.2) p) Ω E₀ Δ →
      ∀ (s : ZMod L × ZMod L) (a' b' : ℕ), 1 ≤ a' → a' ≤ L → 1 ≤ b' → b' ≤ L →
        configEntropy Ω (sitesFrom (torusRectangle s a' b')) ≤ ENNReal.ofReal (C * (a' + b')) := by
  obtain ⟨C, hC, H⟩ := hb.exists_configEntropy_le_torus_of_isPeriodic (M₁ := M₁) hT hTh bm μ₀ ha₀
    ha₁ hB hΔ 1
  exact ⟨C, hC, fun {L _} hL {matter a β t M χ Ω E₀} h hχ0 hχ hΩ ↦ H hL (one_dvd L) h
    (isPeriodic_one matter a β t M) (χ := fun _ ↦ χ) (fun _ ↦ hχ0) (fun _ ↦ hχ) hΩ⟩

/-! ### The theory without matter -/

section Pure

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
/-- No matter is unitary matter. -/
theorem isUnitaryMatter_trivial (bm : Module.Basis m ℂ Mm) :
    IsUnitaryMatter bm (Matter.trivial D (Module.End ℂ Mm)) where
  charge _ := .one
  annihilation _ := ⟨fun x y ↦ by simp [Matter.trivial], 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ .one,
    by simp [Matter.trivial]⟩
  creation _ := ⟨fun x y ↦ by simp [Matter.trivial], 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ .one,
    by simp [Matter.trivial]⟩

/-- **The area law on the torus for the theory without matter**, from a gap on the gauge-invariant
states: the case of a matter space of dimension one of
`LGT.YangMills.IsLinkBasis.exists_configEntropy_le_torus`. The Hamiltonian is
`Σ_e a_e E_e² + Σ_p (β tr U_p + β̄ tr U_p†)` with `0 < a₀ ≤ a_e ≤ a₁` and `|β| ≤ B`, and there is no
hypothesis on the ground state other than the gap `Δ > 0` on the gauge-invariant states. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_configEntropy_le_torus_pure
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian)
    {a₀ a₁ B Δ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ : 0 < Δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ} [NeZero L], 2 ≤ L → ∀ {a : Bool → ℝ} {β : ℂ}
      {Ω : ConfigL2 ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) (κ × Unit)} {E₀ : ℝ},
      (∀ i, a₀ ≤ a i ∧ a i ≤ a₁) → ‖β‖ ≤ B →
      IsGappedGroundStateOn (physicalSubspace b (Module.Basis.singleton Unit ℂ) (squareTorus L)
          (fun _ ↦ Matter.trivial D (Module.End ℂ ℂ)) o ())
        (fun k ↦ ∑ e, a e.2 * ev (k (.inl e)).1)
        (∑ v, hermitianTerm β
          ((siteSystem b (Module.Basis.singleton Unit ℂ) (squareTorus L)
            fun _ ↦ Matter.trivial D (Module.End ℂ ℂ)).wilsonLoop (squarePlaquette v))
          ((siteSystem b (Module.Basis.singleton Unit ℂ) (squareTorus L)
            fun _ ↦ Matter.trivial D (Module.End ℂ ℂ)).wilsonLoop (squarePlaquette v).reverse))
        Ω E₀ Δ →
      ∀ (s : ZMod L × ZMod L) (a' b' : ℕ), 1 ≤ a' → a' ≤ L → 1 ≤ b' → b' ≤ L →
        configEntropy Ω (sitesFrom (torusRectangle s a' b')) ≤ ENNReal.ofReal (C * (a' + b')) := by
  obtain ⟨C, hC, H⟩ := hb.exists_configEntropy_le_torus (M₁ := 0) hT hTh
    (Module.Basis.singleton Unit ℂ) () ha₀ ha₁ hB hΔ
  refine ⟨C, hC, ?_⟩
  intro L _ hL a β Ω E₀ ha hβ hΩ
  refine H (L := L) (matter := Matter.trivial D (Module.End ℂ ℂ)) (a := a) (β := β) (t := 0)
    (M := 0) (χ := 1) (E₀ := E₀) hL ?_ one_ne_zero (fun g ↦ rfl) ?_
  · exact
    { le_electric := fun e ↦ (ha e.2).1
      electric_le := fun e ↦ (ha e.2).2
      plaquette_le := fun _ ↦ hβ
      hopping_le := fun _ ↦ by simpa using hB
      mass_le := fun _ _ ↦ by simp
      unitary := fun _ ↦ isUnitaryMatter_trivial _
      mass_invariant := fun _ _ ↦ Commute.one_left _ }
  · have h1 (X X' : Module.End ℂ (((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L → κ × Unit) →₀ ℂ)) :
        hermitianTerm 0 X X' = 0 := by
      rw [hermitianTerm, star_zero, zero_smul, zero_smul, add_zero]
      exact extendL2_eq_of_toL2 (C := 0) (fun x ↦ by simp) fun x ↦ by simp
    have h2 : latticeEnergy (V := ZMod L × ZMod L) ev (fun e : (ZMod L × ZMod L) × Bool ↦ a e.2)
        (fun _ ↦ (0 : Unit → ℝ)) = fun k ↦ ∑ e, a e.2 * ev (k (.inl e)).1 := by
      funext k
      simp [latticeEnergy]
    rw [h2, Fintype.sum_sum_type]
    have h3 : ∑ e, latticeTerm b (Module.Basis.singleton Unit ℂ) (squareTorus L)
        (squareTorusPlaquettes L) (fun _ ↦ Matter.trivial D (Module.End ℂ ℂ)) (fun _ ↦ β)
          (fun e ↦ (0 : Bool → ℂ) e.2) (.inr e) = 0 := Finset.sum_eq_zero fun e _ ↦ h1 _ _
    rw [h3, add_zero]
    exact hΩ

end Pure

/-! ### The torus in any dimension -/

section Hypercubic

variable {L d : ℕ}

/-- The planes of two directions. -/
abbrev LatticePlane (d : ℕ) : Type := {q : Fin d × Fin d // q.1 < q.2}

/-- The plaquettes of the hypercubic torus, one for every vertex and every plane. -/
def hypercubicPlaquettes (L d : ℕ) (p : (Fin d → ZMod L) × LatticePlane d) :
    Σ x : Fin d → ZMod L, (hypercubicTorus L d).Path x x :=
  ⟨p.1, hypercubicPlaquette p.1 p.2.val.1 p.2.val.2⟩

theorem steps_hypercubicPlaquette (x : Fin d → ZMod L) (i j : Fin d) :
    (hypercubicPlaquette x i j).steps =
      [((x, i), false), ((x + Pi.single i 1, j), false), ((x + Pi.single j 1, i), true),
        ((x, j), true)] := by
  simp [hypercubicPlaquette]

theorem isSquareLattice_hypercubicTorus (hL : 2 ≤ L) :
    IsSquareLattice (hypercubicTorus L d) (hypercubicPlaquettes L d) where
  src_ne_dst e := by
    have : Fact (1 < L) := ⟨hL⟩
    exact hypercubic_src_ne_dst e
  length_eq p := by
    rw [← Lattice.Path.length_steps]
    exact congrArg List.length (steps_hypercubicPlaquette _ _ _)
  nodup p := by
    have : Fact (1 < L) := ⟨hL⟩
    have h1 := single_one_ne_zero (L := L) (d := d)
    have h2 := p.2.property.ne
    change ((hypercubicPlaquette _ _ _).steps.map Prod.fst).Nodup
    rw [steps_hypercubicPlaquette]
    simp [Prod.ext_iff, h1, h2, h2.symm]

/-- The translations of the links of the hypercubic torus. -/
def hypercubicLinkTranslation (w : Fin d → ZMod L) : Equiv.Perm ((Fin d → ZMod L) × Fin d) :=
  Equiv.prodCongr (Equiv.addRight w) (Equiv.refl _)

/-- **The translations are symmetries of the hypercubic torus.** -/
theorem isLatticeSymmetry_hypercubicTorus (w : Fin d → ZMod L) :
    IsLatticeSymmetry (hypercubicTorus L d) (hypercubicPlaquettes L d) (Equiv.addRight w)
      (hypercubicLinkTranslation w) (Equiv.prodCongr (Equiv.addRight w) (Equiv.refl _)) where
  src _ := rfl
  dst e := add_right_comm _ _ _
  steps p := by
    change (hypercubicPlaquette _ _ _).steps = (hypercubicPlaquette _ _ _).steps.map _
    rw [steps_hypercubicPlaquette, steps_hypercubicPlaquette]
    simp [hypercubicLinkTranslation, hypercubicPlaquettes, add_right_comm]

/-- There are at most `d²` planes and directions. -/
theorem card_latticePlane_add_le (d : ℕ) : Fintype.card (LatticePlane d) + d ≤ d ^ 2 := by
  have h1 : Fintype.card (LatticePlane d ⊕ Fin d) ≤ Fintype.card (Fin d × Fin d) := by
    refine Fintype.card_le_of_injective (Sum.elim Subtype.val fun i ↦ (i, i)) ?_
    rintro (⟨q, hq⟩ | i) (⟨q', hq'⟩ | i') h
    · exact congrArg Sum.inl (Subtype.ext h)
    · obtain rfl : q = (i', i') := h
      exact absurd hq (lt_irrefl _)
    · obtain rfl : (i, i) = q' := h
      exact absurd hq' (lt_irrefl _)
    · exact congrArg Sum.inr (congrArg Prod.fst h)
  rwa [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ← sq] at h1

/-- **The mean electric energy of a link on the torus `(ℤ_L)^d` of any dimension**, `L ≥ 2`, for
translation-invariant couplings and matter and a ground state with a gap on the gauge-invariant
states: at most `2 (M₁ + 2 N B d²) / a₀`, for every `L` and every gap `Δ > 0`. The electric coupling
and the hopping amplitude may depend on the direction of the link, and the magnetic coupling on the
plane of the plaquette. The matter space of a vertex has a gauge-invariant vector `χ ≠ 0`. -/
theorem _root_.LGT.YangMills.IsLinkBasis.mean_electric_energy_hypercubicTorus_le [Finite m]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) {bm : Module.Basis m ℂ Mm} {μ₀ : m} {a₀ a₁ B M₁ Δ : ℝ}
    (ha₀ : 0 < a₀) (hB : 0 ≤ B) (hΔ : 0 < Δ) [NeZero L] (hL : 2 ≤ L)
    {matter : Matter D (Module.End ℂ Mm)} {a : Fin d → ℝ} {β : LatticePlane d → ℂ} {t : Fin d → ℂ}
    {M : m → ℝ} {χ : Mm}
    {Ω : ConfigL2 ((Fin d → ZMod L) × Fin d ⊕ (Fin d → ZMod L)) (κ × m)} {E₀ : ℝ}
    (h : IsBoundedLatticeMatter (V := Fin d → ZMod L) (E := (Fin d → ZMod L) × Fin d)
      (Pq := (Fin d → ZMod L) × LatticePlane d) bm (fun _ ↦ matter) (fun e ↦ a e.2)
      (fun p ↦ β p.2) (fun e ↦ t e.2) (fun _ ↦ M) a₀ a₁ B M₁)
    (hχ0 : χ ≠ 0) (hχ : ∀ g, (matter.charge g).val χ = χ)
    (hΩ : IsGappedGroundStateOn (physicalSubspace b bm (hypercubicTorus L d) (fun _ ↦ matter) o μ₀)
      (latticeEnergy ev (fun e ↦ a e.2) fun _ ↦ M)
      (∑ p, latticeTerm b bm (hypercubicTorus L d) (hypercubicPlaquettes L d) (fun _ ↦ matter)
        (fun p ↦ β p.2) (fun e ↦ t e.2) p) Ω E₀ Δ) (e : (Fin d → ZMod L) × Fin d) :
    (Summable fun k ↦ ev (k (.inl e)).1 * ‖Ω k‖ ^ 2) ∧
      ∑' k, ev (k (.inl e)).1 * ‖Ω k‖ ^ 2 ≤
        2 * (M₁ + 2 * Fintype.card n * B * (d : ℝ) ^ 2) / a₀ := by
  refine hb.mean_electric_energy_le hT hTh h (isSquareLattice_hypercubicTorus hL) ha₀ hB hΔ
    (χ := fun _ ↦ χ) (fun _ ↦ hχ0) (fun _ ↦ hχ) isLatticeSymmetry_hypercubicTorus (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ?_ hΩ e
    fun w w' h0 ↦ add_left_cancel (congrArg Prod.fst h0)
  have h1 := Nat.mul_le_mul_left (Fintype.card (Fin d → ZMod L)) (card_latticePlane_add_le d)
  rw [Fintype.card_sum, Fintype.card_prod (Fin d → ZMod L) (LatticePlane d),
    Fintype.card_prod (Fin d → ZMod L) (Fin d), Fintype.card_fin, ← mul_add, mul_comm ((d : ℝ) ^ 2)]
  exact_mod_cast h1

end Hypercubic

end MatterLattice

end YangMills

end LGT

end
