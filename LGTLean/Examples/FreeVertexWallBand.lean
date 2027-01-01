/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FreeVertexCrystal
import LGTLean.Examples.FreeVertexOneWall
import LGTLean.Reduction.LowStatesSubspace
import LGTLean.Reduction.SectorLevels

/-!
# The low states with a given energy of the walls on a ring

The setting is that of `LGTLean/Examples/FreeVertexWallEnergies.lean`: fermions with a free
sublattice `A` on a ring, without plaquettes, where the energies are those of the walls up to a
factor `1 ± ε` and an exponentially small error `η`.

`LGT.YangMills.MatterSites.exists_wall_level`: let `p_i` be finitely many fillings of `A` with the
same energy `m₁` of the walls and the same number of fermions, and let all other fillings have at
least the energy `m₂`. If `2 ε m₁ + 2 η < (1 - ε) (m₂ - m₁)`, the Hamiltonian has on the
gauge-invariant states exactly as many low eigenvectors as there are `p_i`: with energies in an
interval of the length `2 ε m₁ + 2 η`, with the number of fermions of the `p_i`, and with the gap
`(1 - ε) (m₂ - m₁)` above the lower end of the interval. With the fillings of
`LGTLean/Examples/FreeVertexOneWall.lean` these are the states with one wall.
-/

open Filter ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum
  LGT.UniformTrotter
open scoped lp TensorProduct InnerProductSpace Topology

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

section Configurations

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] [Nonempty n]
  {D : G →* Matrix n n ℂ} {κ V E ι : Type*} [DecidableEq V] [DecidableEq E] [Fintype V]
  [Fintype E] [Fintype ι] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {o : κ}
  {u : Bool → E → κ → ℝ} {Ji m₀ a₀ C J D₀ h W : ℝ} {s : V → Bool} {ev : κ → ℝ}
  {T : ι → lieAlgebra D} {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {c : ℝ}

/-- **A gauge-invariant configuration is a filling or has an energy of the first scale.** -/
theorem eq_fillingState_or_le (hb : IsLinkBasis μ hD hU T b ev o c) {z₀ : G} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (Fintype.card n)) (hz₀ : D z₀ = ζ • 1)
    (hm : IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J) (hD₀ : 0 ≤ D₀) (hh : 0 ≤ h / 2)
    (hW : 0 ≤ W - h / 2) {ψ : ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hψ : ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅)
    {x : E ⊕ V → κ × Finset n} (hx : ψ x ≠ 0) :
    x = fillingState n E o s (fillingOf x) ∨
      J ≤ ∑ i, Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s D₀ h W) i x := by
  classical
  have hwv : ∀ k, 0 ≤ wallValue h W k := fun k ↦ by
    match k with
    | 0 => exact hh
    | 1 => exact le_rfl
    | k + 2 => exact hW
  have hpos : ∀ i, 0 ≤ Sum.elim (freeEnergy o u s m₀ Ji) (wallEnergy Λ s D₀ h W) i x := fun i ↦ by
    rcases i with i | v | z
    · exact hm.nonneg i x
    · change 0 ≤ if _ then D₀ else 0
      split_ifs
      exacts [hD₀, le_rfl]
    · change 0 ≤ if s z = true then wallValue h W _ else 0
      split_ifs
      exacts [hwv _, le_rfl]
  by_cases h0 : ∀ i, freeEnergy o u s m₀ Ji i x = 0
  · exact .inl (funext fun c ↦ eq_fillingState_of_mem hm hU hb hζ hz₀ hψ hx (X := Finset.univ)
      (energyLabel_eq_zero_iff.2 fun i _ ↦ h0 i) (Finset.mem_univ c))
  · push Not at h0
    obtain ⟨i, hi⟩ := h0
    refine .inr (((hm.eq_zero_or_le i x).resolve_left hi).trans ?_)
    exact Finset.single_le_sum (f := fun i ↦ Sum.elim (freeEnergy o u s m₀ Ji)
      (wallEnergy Λ s D₀ h W) i x) (fun j _ ↦ hpos j) (Finset.mem_univ (.inl i))

omit [Fintype n] [LinearOrder n] [Nonempty n] [DecidableEq V] [DecidableEq E] [Fintype V]
  [Fintype E] in
/-- A filling is determined by its values on the free sublattice. -/
theorem fillingState_congr [Fintype n] {ν ν' : V → Bool} (hν : ∀ w, s w = false → ν w = ν' w) :
    fillingState (κ := κ) n E o s ν = fillingState n E o s ν' := by
  funext c
  rcases c with e | v
  · rfl
  · change (o, fill n (s v || ν v)) = (o, fill n (s v || ν' v))
    cases h : s v
    · rw [hν v h]
    · rfl

end Configurations

/-- **The low states with the energy `m₁` of the walls.** See the module docstring. The constants
depend on the number `N`, the largest number `q` of links at a vertex, and `ε`; the hypotheses are
those of `LGT.YangMills.MatterSites.exists_wall_terms`. -/
theorem exists_wall_level {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
    [Nonempty n] {D : G →* Matrix n n ℂ} {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    {o : κ} {c : ℝ} (hc : 0 ≤ c)
    (hb : IsLinkBasis μ hD hU T b ev o c) {f : κ → ℕ}
    (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
    (hdet : ∀ g, (D g).det = 1) {z₀ : G} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (Fintype.card n))
    (hz₀ : D z₀ = ζ • 1) (hN : 3 ≤ Fintype.card n) (q : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    ∃ a₁ c₀ : ℝ, 0 < a₁ ∧ 0 ≤ c₀ ∧ a₁ ≤ 1 / 10 ^ 4 ∧ ∀ {V E P : Type*} [DecidableEq V]
      [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] [IsEmpty P] {Λ : Lattice V E}
      {u : Bool → E → κ → ℝ} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ}
      {Ji m₀ a₀ C J : ℝ} {s : V → Bool} (r : V ↪ ℕ)
      (hm : IsFreeModel o u Ji m₀ s a₀ C ev n T Λ J),
      (∀ g e x, Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (leftHom D x) ∧
        Commute (diagonalEnd b fun k ↦ (u g e k : ℂ)) (rightHom D x)) →
      (∀ v, (Finset.univ.filter fun e ↦ Λ.src e = v ∨ Λ.dst e = v).card ≤ q) →
      ∀ {σV : Equiv.Perm V} {σE : Equiv.Perm E} {σP : Equiv.Perm P} {e₁ e₂ : V → E},
      MatterLattice.IsLatticeSymmetry Λ plaq σV σE σP → IsWallRing Λ s σV e₁ e₂ →
      (∃ v, s v = false) →
      (∀ g e k, u g (σE e) k = u g e k) → (∀ e, t (σE e) = t e) →
      ∀ {τ : Finset (E ⊕ V) → ℝ} {a : ℝ},
      IsBoundedFamily (freeEnergy o u s m₀ Ji) freeSupport J (freeSpace b Λ o u Ji m₀ s r)
        (∑ i, couplingFamily b Λ plaq β t r i) τ → HasWeight c₀ τ a → 0 ≤ a → a ≤ a₁ →
      ∀ {ξ J₂ h W e₀ : ℝ}, Fintype.card n * |ξ| ≤ a₁ * J → 0 < J₂ → J₂ ≤ a₁ * J →
      J₂ ≤ h / 2 → J₂ ≤ W - h / 2 → a ^ 5 * J ≤ a₁ * J₂ →
      (∀ ν : V → Bool, fillingEnergy b plaq β t r hm ν - ξ * (Fintype.card n * fullNumber s ν) =
        e₀ + ∑ z, if s z = true then wallValue h W (fullNeighbours Λ s ν z) else 0) →
      ∀ {η : ℝ}, η = 3 * J₂ * Fintype.card (E ⊕ V) *
        Real.exp (-(1 / 2 * Fintype.card {v // s v = false})) →
      ∀ {ιp : Type*} [Fintype ιp] {p : ιp → V → Bool} {m₁ m₂ : ℝ} {M : ℕ},
      (∀ i, wallSum Λ s h W (p i) = m₁) →
      (∀ i j, (∀ w, s w = false → p i w = p j w) → i = j) →
      (∀ ν : V → Bool, (∃ i, ∀ w, s w = false → p i w = ν w) ∨ m₂ ≤ wallSum Λ s h W ν) →
      (∀ i, fullNumber s (p i) = M) → 0 ≤ m₁ → m₁ ≤ m₂ → m₂ ≤ J →
      2 * ε * m₁ + 2 * η < (1 - ε) * (m₂ - m₁) →
      ∃ (Ψ : ιp → ConfigL2 (E ⊕ V) (κ × Finset n)) (E' : ιp → ℝ) (E₀ : ℝ),
        IsGappedGroundSpaceOn
          (physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅)
          (fun x ↦ ∑ i, freeEnergy o u s m₀ Ji i x - ξ * (totalNumber Finset.card x : ℕ))
          (∑ i, quarkTerm b Λ plaq β t r i) Ψ E' E₀ (2 * ε * m₁ + 2 * η) ((1 - ε) * (m₂ - m₁)) ∧
        ∀ i, Ψ i ∈ numberSubspace κ V E (Finset.card : Finset n → ℕ) (Fintype.card n * M) := by
  obtain ⟨a₁, c₀, ha₁, hc₀, ha₁', H⟩ := exists_wall_transform hb hUl hζ hz₀ hN q hε
  refine ⟨a₁, c₀, ha₁, hc₀, ha₁', ?_⟩
  intro V E P _ _ _ _ _ _ Λ u plaq β t Ji m₀ a₀ C J s r hmod htr hq σV σE σP e₁ e₂ hσ hR hA hu ht
    τ a hTb hτ ha0 ha ξ J₂ h W e₀ hξ hJ₂0 hJ₂J hJh hJW haJ₂ hΦ η hη ιp _ p m₁ m₂ M hp₁ hpi hp₂ hpM
    hm0 hm₁₂ hm₂J hlt
  classical
  have : Nonempty κ := ⟨o⟩
  have hh0 : 0 ≤ h / 2 := hJ₂0.le.trans hJh
  have hW0 : 0 ≤ W - h / 2 := hJ₂0.le.trans hJW
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hMat := (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).unitary
  have hWp := isPatternSpace_wall (Λ := Λ) (o := o) (m₀ := m₀) (Ji := Ji) (s := s) (D₀ := J₂)
    (h := h) (W := W) r hU hb htr
  obtain ⟨E₀, r', U, T₁, Q, U₂, A', Vt, hr0, hr', hVm, hVs, hUeq, hUF, hback, hagree, hT₂, hU₂⟩ :=
    H r hmod htr hq hσ hR hA hu ht hTb hτ ha0 ha hξ hJ₂0 hJ₂J hJh hJW haJ₂ hΦ hη
  set K := physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅ with hK
  set F := K ⊓ numberSubspace κ V E (Finset.card : Finset n → ℕ) (Fintype.card n * M) with hF
  have hKc : IsClosed (K : Set (ConfigL2 (E ⊕ V) (κ × Finset n))) := isClosed_physicalSubspace
  have hFc : IsClosed (F : Set (ConfigL2 (E ⊕ V) (κ × Finset n))) :=
    hKc.inter (isClosed_numberSubspace _)
  have hKf : ∀ X, ∀ A ∈ freeSpace b Λ o u Ji m₀ s r X, ∀ ψ ∈ K, A ψ ∈ K := fun X A hA ψ hψ ↦
    freeSpace_apply_mem_physicalSubspace hl hr hU r hA hψ
  have hFf : ∀ X, ∀ A ∈ freeSpace b Λ o u Ji m₀ s r X, ∀ ψ ∈ F, A ψ ∈ F := fun X A hA ψ hψ ↦
    ⟨hKf X A hA ψ hψ.1, freeSpace_apply_mem_numberSubspace hl r hA hψ.2⟩
  have hev : ∀ k, 0 ≤ ev k := fun k ↦ by
    by_cases hk : k = o
    · rw [hk, hb.ev_vacuum]
    · exact hc.trans (hb.le_ev k hk)
  have hfin := MatterLattice.finite_energyBox (E := E) (V := V) (m := Finset n) hb.finite
  have hbox : ∀ M, ∀ ψ ∈ K, cut (MatterLattice.energyBox E V (Finset n) ev M) ψ ∈ K := fun M ψ hψ ↦
    MatterLattice.cut_energyBox_mem_physicalSubspace hl hr hMat hT hb.casimir_eq M hψ
  set h₂ := Sum.elim (freeEnergy (n := n) o u s m₀ Ji) (wallEnergy Λ s J₂ h W) with hh₂
  have hdd : ∀ x ∈ {x : E ⊕ V → κ × Finset n | ∀ v, (x (.inr v)).1 = o},
      ∑ b, h₂ b x + ∑ v, ev (x (.inr v)).1 = ∑ b, h₂ b x := fun x hx ↦ by
    have h1 : ∑ v, ev (x (.inr v)).1 = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by rw [hx v, hb.ev_vacuum]
    rw [h1, add_zero]
  -- the fillings of the level
  let pc : ιp → E ⊕ V → κ × Finset n := fun i ↦ fillingState n E o s (p i)
  have hpc : Function.Injective pc := fun i j hij ↦ hpi i j fun w hw ↦ by
    have h1 := congrArg Prod.snd (congrFun hij (.inr w))
    change fill n (s w || p i w) = fill n (s w || p j w) at h1
    rw [hw, Bool.false_or, Bool.false_or] at h1
    have h2 := congrArg Finset.card h1
    revert h2
    cases p i w <;> cases p j w <;>
      simp [fill, Fintype.card_ne_zero, (Fintype.card_pos (α := n)).ne]
  have hpF : ∀ i, (ketL2 (pc i) : ConfigL2 (E ⊕ V) (κ × Finset n)) ∈ F := fun i ↦ by
    have h1 := ketL2_fillingState_mem (Λ := Λ) (s := s) (o := o) hU hb hdet (p i)
    rwa [hpM] at h1
  have hval₂ : ∀ χ ∈ K, ∀ x, χ x ≠ 0 → (∀ i, pc i ≠ x) → m₂ ≤ ∑ b, h₂ b x := fun χ hχ x hx hne ↦ by
    rcases eq_fillingState_or_le (D₀ := J₂) hb hζ hz₀ hmod hJ₂0.le hh0 hW0 hχ hx with h1 | h1
    · rcases hp₂ (fillingOf x) with ⟨i, hi⟩ | h2
      · exact absurd ((fillingState_congr hi).trans h1.symm) (hne i)
      · rw [h1, hh₂, sum_energy_fillingState hmod]
        exact h2
    · exact hm₂J.trans h1
  have hr1 : r' ≤ 1 := hr'.trans hε1
  have hm₂0 : 0 ≤ m₂ := hm0.trans hm₁₂
  have hlt₁ : (1 + r') * m₁ + η < (1 - r') * m₂ - η := by
    have h1 := mul_le_mul_of_nonneg_right hr' hm0
    have h2 := mul_le_mul_of_nonneg_right hr' hm₂0
    linarith
  have hδ : 2 * r' * m₁ + 2 * η ≤ 2 * ε * m₁ + 2 * η := by
    have h1 := mul_le_mul_of_nonneg_right hr' hm0
    linarith
  have hΔ : (1 - ε) * (m₂ - m₁) ≤ (1 - r') * (m₂ - m₁) :=
    mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.2 hm₁₂)
  -- the low states of the second scale
  have level : ∀ F' : Submodule ℂ (ConfigL2 (E ⊕ V) (κ × Finset n)), F' ≤ K →
      IsClosed (F' : Set (ConfigL2 (E ⊕ V) (κ × Finset n))) →
      (∀ X, ∀ A ∈ freeSpace b Λ o u Ji m₀ s r X, ∀ ψ ∈ F', A ψ ∈ F') →
      (∀ θ, ∀ ψ ∈ F', phase (fun x ↦ ∑ b, h₂ b x) θ ψ ∈ F') → (∀ i, ketL2 (pc i) ∈ F') →
      ∃ (Ψ : ιp → ConfigL2 (E ⊕ V) (κ × Finset n)) (E' : ιp → ℝ),
        IsGappedGroundSpaceOn F' (fun x ↦ ∑ b, h₂ b x) (∑ X, Vt X) Ψ E'
          (E₀ + (1 - r') * m₁ - η) (2 * r' * m₁ + 2 * η) ((1 - r') * (m₂ - m₁)) :=
    fun F' hF' hF'c hF'f hF'p hpF' ↦
      hT₂.exists_isGappedGroundSpaceOn_level hU₂ hr1 hWp.star_mem hVm hVs hpc hF'c hpF'
        (fun X A hA ↦ hF'f X A (mem_freeSpace_of_wallSpace r hA)) hF'p
        (tendsto_wall_energy hc hb hmod hJ₂0.le hJh hJW) hdd
        (fun ψ hψ x hx ↦ apply_eq_zero_of_idle _ _ (hF' hψ) hx) hfin
        MatterLattice.monotone_energyBox (MatterLattice.exists_mem_energyBox hev)
        (fun i ↦ (sum_energy_fillingState hmod _).trans (hp₁ i)) hm₁₂
        (fun χ hχ ↦ hval₂ χ (hF' hχ)) hlt₁
  have hphase : ∀ θ, ∀ ψ ∈ K, phase (fun x ↦ ∑ b, h₂ b x) θ ψ ∈ K := fun θ ψ hψ ↦
    phase_wall_mem_physicalSubspace hb htr θ hψ
  obtain ⟨Ψ, E', hΨ⟩ := level K le_rfl hKc hKf hphase fun i ↦ (hpF i).1
  obtain ⟨Ψ', E'', hΨ'⟩ := level F inf_le_left hFc hFf (fun θ ψ hψ ↦ ⟨hphase θ ψ hψ.1,
    fun x hx ↦ by rw [phase_apply, hψ.2 x hx, mul_zero]⟩) hpF
  have hΨF := hΨ.mem_of_le hfin MatterLattice.monotone_energyBox
    (MatterLattice.exists_mem_energyBox hev) hbox (by linarith) hΨ' inf_le_left
  -- the original Hamiltonian
  obtain ⟨hUK, hUK'⟩ := hUF K hKc hKf
  have hE₁ := hΨ.congr_on (d := fun x ↦ ∑ i, freeEnergy o u s m₀ Ji i x) hagree
  have hE₂ := (hE₁.of_isEquivalent hUeq hUK hUK' hfin MatterLattice.monotone_energyBox
    (MatterLattice.exists_mem_energyBox hev) hbox).congr_on (d := fun x ↦
      ∑ i, freeEnergy o u s m₀ Ji i x - ξ * (totalNumber Finset.card x : ℕ))
      (T := ∑ i, quarkTerm b Λ plaq β t r i) fun ψ _ x ↦ hback ψ x
  exact ⟨_, _, _, ⟨hE₂.mem, hE₂.orthonormal, hE₂.eigen, hE₂.le_energy,
    fun i ↦ (hE₂.energy_le i).trans (by linarith),
    fun y hy hfin h0 ↦ (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans
      (hE₂.gap y hy hfin h0)⟩, fun i ↦ ((hUF F hFc hFf).2 _ (hΨF i)).2⟩

end MatterSites

end YangMills

end LGT

end
