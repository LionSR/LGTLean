/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.QuarkWall.WallConfigurations
import LGTLean.Examples.QuarkWall.NumberProfile
import LGTLean.Examples.FreeVertexWallBand

/-!
# The low states of fermions on a ring, in terms of the position of a wall

Let `G` be a compact gauge group with an `n`-dimensional unitary representation of determinant
one, `|n| ≥ 3`, whose centre contains a primitive `|n|`-th root of unity. Consider fermions in
this representation on a ring of free and filled vertices, in strong coupling: the electric energy
and the masses have the scale `J`, the hopping terms are small compared to it, and the energy of
the fillings of the free vertices is, up to a constant, the sum over their bonds of `h/2`, `0` or
`W - h/2` for two empty, one full and two full ends (`wallSum`). For an odd number of free
vertices the lowest fillings have one bond, the wall, whose ends are both empty or both full;
there is one for each position, and the others have an energy greater by at least `g`
(`IsOneWallFamily`). Let `J₂ = min (h/2, W - h/2)`.

Given `ρ > 0` and a bound for the number of links at a vertex, there are constants such that for
couplings below them, and for `ρ ≤ ε < 1/2` with `2ρ J₂ + 6 J₂ m e^{-p/2} ≤ εg`, where `m` is the
number of sites and links and `p` that of the free vertices, the Hamiltonian on the physical states
has as many eigenvalues in an interval `[E₀, E₀ + εg]` as there are positions of the wall, and its
remaining spectrum is above `E₀ + (1 - ε) g`. The corresponding eigenspace has an orthonormal basis
`φ` in which all measurements of fermion numbers on a set `S` agree with the classical fillings up
to

`2ρ |S| + 3 wallLeakage ρ J₂ g`

(`LGT.YangMills.MatterSites.IsNumberProfile`). Here `wallLeakage` is the quotient of a bound for
the width of the group of low eigenvalues by the gap; it is at most `2ε`. The vectors `φ` need not
be eigenvectors.

The spectral statement is `LGT.PatternGap.IsTransform.exists_isGappedGroundSpaceOn_level`; the
link basis and the local terms are those of `LGTLean.Examples.FreeVertexWallTerms`.

## Main definitions

* `LGT.YangMills.MatterSites.wallLeakage`: the quotient of width and gap.

## Main results

* `LGT.YangMills.MatterSites.exists_wall_profiles_leakage`: the theorem with this error.
* `LGT.YangMills.MatterSites.exists_wall_profiles`: the theorem with the error `2ρ |S| + 6ε`.
-/

open Filter ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum
  LGT.UniformTrotter
open scoped lp TensorProduct InnerProductSpace Topology

noncomputable section

namespace LGT.YangMills.MatterSites

open RepFunctions GaugeSystem

/-- For a set `X` of links and vertices with fewer elements than there are free vertices, there is
a filling `ν` that alternates on every bond `(v, σ v)` of free vertices with both ends in `X`. -/
theorem IsOneWallFamily.avoid {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {Λ : Lattice V E} {s : V → Bool} {σ : Equiv.Perm V} {h W g : ℝ} {M : ℕ}
    {p : {v // s v = false} → V → Bool} (hp : IsOneWallFamily Λ s σ h W g M p)
    (X : Finset (E ⊕ V)) :
    ∃ ν : V → Bool, X.card < Fintype.card {v // s v = false} →
      ∀ v, s v = false → (.inr v : E ⊕ V) ∈ X → (.inr (σ v) : E ⊕ V) ∈ X → ν (σ v) = !ν v := by
  by_cases hx : X.card < Fintype.card {v // s v = false}
  · have h : ∃ i : {v // s v = false}, (.inr i.val : E ⊕ V) ∉ X := by
      by_contra! h
      refine hx.not_ge ?_
      rw [← Finset.card_univ]
      exact Finset.card_le_card_of_injOn (fun i ↦ .inr i.val) (fun i _ ↦ h i)
        fun _ _ _ _ he ↦ Subtype.ext (Sum.inr.inj he)
    obtain ⟨i, hi⟩ := h
    exact ⟨p i, fun _ v hv hvX _ ↦ hp.alternating i v hv fun he ↦ hi (he ▸ hvX)⟩
  · exact ⟨fun _ ↦ false, fun h ↦ False.elim (hx h)⟩

/-- The number `(2ρ J₂ + 6 J₂ m e^{-p/2}) / ((1 - ρ) g)`: a bound for the width of the group of
low eigenvalues divided by a lower bound for the gap. Here `m` is the number of sites and links
and `p` the number of free vertices. -/
def wallLeakage (ρ J₂ g : ℝ) (m p : ℕ) : ℝ :=
  (2 * ρ * J₂ + 2 * (3 * J₂ * m * Real.exp (-(1 / 2 * p)))) / ((1 - ρ) * g)

/-- If `g > 0`, `0 ≤ ε < 1/2`, `ρ ≤ ε` and `2ρ J₂ + 6 J₂ m e^{-p/2} ≤ εg`, then
`wallLeakage ρ J₂ g m p ≤ 2ε`. -/
theorem wallLeakage_le_two_mul {ρ J₂ g ε : ℝ} {m p : ℕ} (hg : 0 < g)
    (h₀ : 0 ≤ ε) (hρε : ρ ≤ ε) (hε : ε < 1 / 2)
    (hwidth : 2 * ρ * J₂ + 2 * (3 * J₂ * m * Real.exp (-(1 / 2 * p))) ≤ ε * g) :
    wallLeakage ρ J₂ g m p ≤ 2 * ε := by
  apply (div_le_iff₀ (mul_pos (by linarith : 0 < 1 - ρ) hg)).2
  refine hwidth.trans ?_
  linarith only [mul_nonneg (mul_nonneg h₀ hg.le) (show 0 ≤ 1 - 2 * ρ by linarith)]

/-- **The low states and the position of the wall.** For `ρ > 0` and a bound `q` for the number of
links at a vertex there are constants `a₁ > 0` and `c₀` with the following property. Consider a
ring with couplings of relative size `a ≤ a₁`, for which the energies of the fillings are those of
the walls with parameters `h` and `W`, `0 < J₂ = min (h/2, W - h/2) ≤ a₁ J`, `a⁵ J ≤ a₁ J₂`, a
chemical potential `ξ` with `|n| |ξ| ≤ a₁ J`, and a family of fillings with one wall and the
classical gap `g`, `J₂ + g ≤ J`. If `ρ ≤ ε < 1/2` and `2ρ J₂ + 6 J₂ m e^{-p/2} ≤ εg`, with `m` the
number of sites and links and `p` that of the free vertices, then the Hamiltonian on the physical
states has `p` orthonormal eigenvectors with energies in `[E₀, E₀ + εg]` and the quark number of the
fillings, and its energies on the orthogonal complement are at least `E₀ + (1 - ε) g`. Their span
has an orthonormal basis whose occupation numbers are those of the fillings, with the errors `2ρ`
for each vertex and `3 wallLeakage ρ J₂ g m p`. -/
theorem exists_wall_profiles_leakage {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
    [Nonempty n] {D : G →* Matrix n n ℂ} {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    {o : κ} {c : ℝ} (hc : 0 ≤ c)
    (hb : IsLinkBasis μ hD hU T b ev o c) {f : κ → ℕ}
    (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
    (hdet : ∀ g, (D g).det = 1) {z₀ : G} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (Fintype.card n))
    (hz₀ : D z₀ = ζ • 1) (hN : 3 ≤ Fintype.card n) (q : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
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
      (∀ g e k, u g (σE e) k = u g e k) → (∀ e, t (σE e) = t e) →
      ∀ {τ : Finset (E ⊕ V) → ℝ} {a : ℝ},
      IsBoundedFamily (freeEnergy o u s m₀ Ji) freeSupport J (freeSpace b Λ o u Ji m₀ s r)
        (∑ i, couplingFamily b Λ plaq β t r i) τ → HasWeight c₀ τ a → 0 ≤ a → a ≤ a₁ →
      ∀ {ξ J₂ h W e₀ : ℝ}, Fintype.card n * |ξ| ≤ a₁ * J → 0 < J₂ → J₂ ≤ a₁ * J →
      J₂ = min (h / 2) (W - h / 2) → a ^ 5 * J ≤ a₁ * J₂ →
      (∀ ν : V → Bool, fillingEnergy b plaq β t r hm ν - ξ * (Fintype.card n * fullNumber s ν) =
        e₀ + ∑ z, if s z = true then wallValue h W (fullNeighbours Λ s ν z) else 0) →
      ∀ {ε g : ℝ} {M : ℕ} {p : {v // s v = false} → V → Bool},
      IsOneWallFamily Λ s σV h W g M p → 0 < Fintype.card {v // s v = false} →
      0 < g → J₂ + g ≤ J → ρ ≤ ε → ε < 1 / 2 →
      2 * ρ * J₂ + 2 * (3 * J₂ * Fintype.card (E ⊕ V) *
        Real.exp (-(1 / 2 * Fintype.card {v // s v = false}))) ≤ ε * g →
      ∃ (Ψ : {v // s v = false} → ConfigL2 (E ⊕ V) (κ × Finset n))
        (E' : {v // s v = false} → ℝ) (E₀ : ℝ),
        IsGappedGroundSpaceOn
          (physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅)
          (fun x ↦ ∑ i, freeEnergy o u s m₀ Ji i x - ξ * (totalNumber Finset.card x : ℕ))
          (∑ i, quarkTerm b Λ plaq β t r i) Ψ E' E₀ (ε * g) ((1 - ε) * g) ∧
        (∀ i, Ψ i ∈ numberSubspace κ V E (Finset.card : Finset n → ℕ) (Fintype.card n * M)) ∧
        ∃ φ, IsNumberProfile (occupationTable (Fintype.card n) s p) Ψ φ (2 * ρ)
          (3 * wallLeakage ρ J₂ g (Fintype.card (E ⊕ V)) (Fintype.card {v // s v = false})) := by
  obtain ⟨u₂, C₂, hu₂, hC₂, -, H₂⟩ := exists_equivalent_of_splitting (κ₀ := 1) one_pos
    (Cs := 3 + (1 + q : ℕ) * Real.exp (1 * (1 + 2 * q : ℕ))) (by
      have : 0 ≤ ((1 + q : ℕ) : ℝ) * Real.exp (1 * (1 + 2 * q : ℕ)) := by positivity
      linarith)
  let α := min u₂ (ρ / (C₂ + 1))
  have hα : 0 < α := by unfold α; positivity
  have hcα : C₂ * α ≤ ρ := by
    have h1 := (le_div_iff₀ (by positivity : 0 < C₂ + 1)).1
      (show α ≤ ρ / (C₂ + 1) from min_le_right _ _)
    linarith
  obtain ⟨b₁, c₀, hb₁, hc₀, hb₁', H₁⟩ := exists_wall_terms hb hUl hζ hz₀ hN q hα
  refine ⟨min b₁ (ρ / 7), c₀, by positivity, hc₀, (min_le_left _ _).trans hb₁', ?_⟩
  intro V E P _ _ _ _ _ _ Λ u plaq β t Ji m₀ a₀ C J s r hm htr hq σV σE σP e₁ e₂ hσ hR hu ht
    τ a hTb hτ ha0 ha ξ J₂ h W e₀ hξ hj hj' hjm hw hΦ ε g M p hp hn₀ hg hgg hρε hε hwidth
  classical
  have : Nonempty κ := ⟨o⟩
  have hh : J₂ ≤ h / 2 := hjm.trans_le (min_le_left _ _)
  have hW : J₂ ≤ W - h / 2 := hjm.trans_le (min_le_right _ _)
  have hJJ := mul_le_mul_of_nonneg_right (min_le_left b₁ (ρ / 7)) hm.pos.le
  obtain ⟨U, T₁, Q, Vt, v, hV, hVs, hVi, hvw, hUeq, hnear, hUF, hback, hagree⟩ :=
    H₁ r hm htr hq hσ hR.sublattice hu ht hTb hτ ha0 (ha.trans (min_le_left _ _))
      (hξ.trans hJJ) hj (hj'.trans hJJ) hh hW
      (hw.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hj.le)) hΦ
  let d := Sum.elim (freeEnergy (n := n) o u s m₀ Ji) (wallEnergy Λ s J₂ h W)
  have hd : ∀ i x, d i x = 0 ∨ J₂ ≤ d i x := by
    rintro (i | i) x
    · exact (hm.eq_zero_or_le i x).imp id fun hx ↦ (by linarith : J₂ ≤ J).trans hx
    · exact wallEnergy_eq_zero_or_le le_rfl hh hW i x
  have hs := isEnergySymmetry_wall (b := b) (Λ := Λ) (o := o) (m₀ := m₀) (Ji := Ji) (D₀ := J₂)
    (h := h) (W := W) r hU hσ hR.sublattice hu
  have hc' := isPatternSpace_wall (Λ := Λ) (o := o) (m₀ := m₀) (Ji := Ji) (s := s) (D₀ := J₂)
    (h := h) (W := W) r hU hb htr
  choose ν hν using hp.avoid
  obtain ⟨U₂, E₀, hT₂, A', hU₂⟩ := H₂ hj hn₀ hd
    (fun i ↦ by
      rcases i with i | i
      exacts [freeSupport_nonempty i, scaleSupport_nonempty i])
    hc' hs ((hR.isLocallyBalanced r hU hb htr hm hσ hq hj.ne' (hj.trans_le hh)
      (hj.trans_le hW) (fun _ ↦ false) hν).hasSplitting hs hc' hj hn₀ 1)
    hV hVs hVi hvw hα.le (min_le_left _ _)
  -- The full physical space and the specified number sector.
  let K := physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅
  let F := K ⊓ numberSubspace κ V E (Finset.card : Finset n → ℕ) (Fintype.card n * M)
  have hKc : IsClosed (K : Set (ConfigL2 (E ⊕ V) (κ × Finset n))) := isClosed_physicalSubspace
  have hFc : IsClosed (F : Set (ConfigL2 (E ⊕ V) (κ × Finset n))) :=
    hKc.inter (isClosed_numberSubspace _)
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hKf : ∀ X, ∀ A ∈ freeSpace b Λ o u Ji m₀ s r X, ∀ ψ ∈ K, A ψ ∈ K :=
    fun X A hA ψ hψ ↦ freeSpace_apply_mem_physicalSubspace hl hr hU r hA hψ
  have hFf : ∀ X, ∀ A ∈ freeSpace b Λ o u Ji m₀ s r X, ∀ ψ ∈ F, A ψ ∈ F :=
    fun X A hA ψ hψ ↦ ⟨hKf X A hA ψ hψ.1, freeSpace_apply_mem_numberSubspace hl r hA hψ.2⟩
  let x := fun i ↦ fillingState n E o s (p i)
  have hx : Function.Injective x := by
    refine fun i j he ↦ hp.distinct i j fun w hw ↦ ?_
    have he' := congrArg (fun y ↦ Finset.card (Prod.snd (y (.inr w)))) he
    change (fill n (s w || p i w)).card = (fill n (s w || p j w)).card at he'
    rw [hw, Bool.false_or, Bool.false_or, card_fill, card_fill] at he'
    cases h1 : p i w <;> cases h2 : p j w <;> simp [h1, h2] at he' <;> first | rfl | omega
  have hxF : ∀ i, ketL2 (x i) ∈ F := fun i ↦ by
    have h1 := ketL2_fillingState_mem (Λ := Λ) (s := s) (o := o) hU hb hdet (p i)
    rwa [hp.number] at h1
  have hlow : ∀ i, ∑ j, d j (x i) = J₂ := fun i ↦
    (sum_energy_fillingState hm _).trans ((hp.energy i).trans hjm.symm)
  have hhigh : ∀ ψ ∈ K, ∀ y, ψ y ≠ 0 → (∀ i, x i ≠ y) → J₂ + g ≤ ∑ j, d j y := by
    intro ψ hψ y hy hne
    rcases eq_fillingState_or_le (D₀ := J₂) hb hζ hz₀ hm hj.le (hj.le.trans hh)
        (hj.le.trans hW) hψ hy with he | he
    · rcases hp.gap (fillingOf y) with ⟨i, hi⟩ | hge
      · exact absurd ((fillingState_congr hi).trans he.symm) (hne i)
      · unfold d
        rw [he, sum_energy_fillingState hm, hjm]
        exact hge
    · exact hgg.trans he
  let η := 3 * J₂ * Fintype.card (E ⊕ V) * Real.exp (-(1 / 2 * Fintype.card {v // s v = false}))
  let δ := 2 * (C₂ * α) * J₂ + 2 * η
  let G₂ := (1 - C₂ * α) * (J₂ + g - J₂)
  have he0 : 0 < ε := hρ.trans_le hρε
  let D := 2 * ρ * J₂ + 2 * η
  have hδD : δ ≤ D := by
    unfold δ D
    linarith only [mul_le_mul_of_nonneg_right hcα hj.le]
  have hδ : δ ≤ ε * g := hδD.trans hwidth
  have hGρ : (1 - ρ) * g ≤ G₂ := by
    unfold G₂
    rw [add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_right (by linarith only [hcα]) hg.le
  have hG := (mul_le_mul_of_nonneg_right (sub_le_sub_left hρε 1) hg.le).trans hGρ
  have hgap : δ < G₂ := hδ.trans_lt
    ((mul_lt_mul_of_pos_right (by linarith : ε < 1 - ε) hg).trans_le hG)
  have heq : ∀ y ∈ {y : E ⊕ V → κ × Finset n | ∀ v, (y (.inr v)).1 = o},
      ∑ i, d i y + ∑ v, ev (y (.inr v)).1 = ∑ i, d i y := fun y hy ↦ by
    have hz : ∑ v, ev (y (.inr v)).1 = 0 := Finset.sum_eq_zero fun v _ ↦ by
      rw [hy v, hb.ev_vacuum]
    rw [hz, add_zero]
  have hev : ∀ k, 0 ≤ ev k := fun k ↦ by
    by_cases hk : k = o
    · rw [hk, hb.ev_vacuum]
    · exact hc.trans (hb.le_ev k hk)
  have hfin := MatterLattice.finite_energyBox (E := E) (V := V) (m := Finset n) hb.finite
  have hbox : ∀ R, ∀ ψ ∈ K, cut (MatterLattice.energyBox E V (Finset n) ev R) ψ ∈ K :=
    fun R ψ hψ ↦ MatterLattice.cut_energyBox_mem_physicalSubspace hl hr
      (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).unitary hT hb.casimir_eq R hψ
  have hphase : ∀ t, ∀ ψ ∈ K, phase (fun y ↦ ∑ i, d i y) t ψ ∈ K :=
    fun t ψ hψ ↦ phase_wall_mem_physicalSubspace hb htr t hψ
  have level : ∀ S : Submodule ℂ (ConfigL2 (E ⊕ V) (κ × Finset n)), S ≤ K →
      IsClosed (S : Set (ConfigL2 (E ⊕ V) (κ × Finset n))) →
      (∀ X, ∀ A ∈ freeSpace b Λ o u Ji m₀ s r X, ∀ ψ ∈ S, A ψ ∈ S) →
      (∀ t, ∀ ψ ∈ S, phase (fun y ↦ ∑ i, d i y) t ψ ∈ S) → (∀ i, ketL2 (x i) ∈ S) →
      ∃ (Ψ : {v // s v = false} → ConfigL2 (E ⊕ V) (κ × Finset n))
        (E' : {v // s v = false} → ℝ),
        IsGappedGroundSpaceOn S (fun y ↦ ∑ i, d i y) (∑ X, Vt X) Ψ E'
          (E₀ + (1 - C₂ * α) * J₂ - η) δ G₂ := by
    intro S hSK hSc hSf hSp hSx
    apply hT₂.exists_isGappedGroundSpaceOn_level hU₂ (by linarith) hc'.star_mem hV.mem hVs
      hx hSc hSx (fun X A hA ↦ hSf X A (mem_freeSpace_of_wallSpace r hA)) hSp
      (tendsto_wall_energy hc hb hm hj.le hh hW) heq
      (fun ψ hψ y hy ↦ apply_eq_zero_of_idle _ _ (hSK hψ) hy) hfin
      MatterLattice.monotone_energyBox (MatterLattice.exists_mem_energyBox hev) hlow
      (by linarith) (fun ψ hψ ↦ hhigh ψ (hSK hψ))
    unfold δ G₂ at hgap
    linarith
  obtain ⟨Ψ, E', hΨ⟩ := level K le_rfl hKc hKf hphase fun i ↦ (hxF i).1
  obtain ⟨Ψ', E'', hΨ'⟩ := level F inf_le_left hFc hFf (fun t ψ hψ ↦ ⟨hphase t ψ hψ.1,
    fun y hy ↦ by rw [phase_apply, hψ.2 y hy, mul_zero]⟩) hxF
  have hΨF := hΨ.mem_of_le hfin MatterLattice.monotone_energyBox
    (MatterLattice.exists_mem_energyBox hev) hbox hgap hΨ' inf_le_left
  have hn : IsNearlyLocal (freeSpace b Λ o u Ji m₀ s r) (2 * ρ) (U₂ * U) :=
    ((hT₂.isNearlyLocal.of_le (fun X A hA ↦ mem_freeSpace_of_wallSpace r hA)).mul hnear
      (norm_le_one_of_mem_unitary hUeq.mem_unitary)
      (norm_le_one_of_mem_unitary hT₂.mem_unitary)).mono (by linarith [ha.trans (min_le_right _ _)])
  have hp : 0 < 1 - ρ := by linarith
  have hd0 : 0 ≤ D := by unfold D η; positivity
  have hq : D / ((1 - ρ) * g) < 1 :=
    (wallLeakage_le_two_mul hg he0.le hρε hε hwidth).trans_lt (by linarith)
  have hδq : δ ≤ D / ((1 - ρ) * g) * G₂ := calc
    δ ≤ D := hδD
    _ = D / ((1 - ρ) * g) * ((1 - ρ) * g) := (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hGρ (by positivity)
  obtain ⟨φ, hφ⟩ := hT₂.exists_diagonal_basis (by linarith) hKc
    (fun X A hA ↦ hKf X A (mem_freeSpace_of_wallSpace r hA)) hx hlow hhigh hΨ hUeq.mem_unitary
    (by positivity) hn (by positivity) hq ((mul_pos hp hg).trans_le hGρ) hδq
  obtain ⟨hUK, hUK'⟩ := hUF K hKc hKf
  have hE := hΨ.congr_on (d := fun y ↦ ∑ i, freeEnergy o u s m₀ Ji i y) hagree
  have hE' := (hE.of_isEquivalent hUeq hUK hUK' hfin MatterLattice.monotone_energyBox
    (MatterLattice.exists_mem_energyBox hev) hbox).congr_on
      (d := fun y ↦ ∑ i, freeEnergy o u s m₀ Ji i y - ξ * (totalNumber Finset.card y : ℕ))
      (T := ∑ i, quarkTerm b Λ plaq β t r i) fun ψ _ y ↦ hback ψ y
  exact ⟨_, _, _, ⟨hE'.mem, hE'.orthonormal, hE'.eigen, hE'.le_energy,
    fun i ↦ (hE'.energy_le i).trans (by linarith),
    fun y hy hf h0 ↦ (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans
      (hE'.gap y hy hf h0)⟩, fun i ↦ ((hUF F hFc hFf).2 _ (hΨF i)).2, φ,
    numberProfile_of_filling hφ⟩

/-- The theorem `exists_wall_profiles_leakage` with the additive error `6ε` in place of
`3 wallLeakage ρ J₂ g m p`; this error depends neither on the size of the ring nor on the energies
`J₂` and `g`. -/
theorem exists_wall_profiles {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
    [Nonempty n] {D : G →* Matrix n n ℂ} {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    {o : κ} {c : ℝ} (hc : 0 ≤ c)
    (hb : IsLinkBasis μ hD hU T b ev o c) {f : κ → ℕ}
    (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
    (hdet : ∀ g, (D g).det = 1) {z₀ : G} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (Fintype.card n))
    (hz₀ : D z₀ = ζ • 1) (hN : 3 ≤ Fintype.card n) (q : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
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
      (∀ g e k, u g (σE e) k = u g e k) → (∀ e, t (σE e) = t e) →
      ∀ {τ : Finset (E ⊕ V) → ℝ} {a : ℝ},
      IsBoundedFamily (freeEnergy o u s m₀ Ji) freeSupport J (freeSpace b Λ o u Ji m₀ s r)
        (∑ i, couplingFamily b Λ plaq β t r i) τ → HasWeight c₀ τ a → 0 ≤ a → a ≤ a₁ →
      ∀ {ξ J₂ h W e₀ : ℝ}, Fintype.card n * |ξ| ≤ a₁ * J → 0 < J₂ → J₂ ≤ a₁ * J →
      J₂ = min (h / 2) (W - h / 2) → a ^ 5 * J ≤ a₁ * J₂ →
      (∀ ν : V → Bool, fillingEnergy b plaq β t r hm ν - ξ * (Fintype.card n * fullNumber s ν) =
        e₀ + ∑ z, if s z = true then wallValue h W (fullNeighbours Λ s ν z) else 0) →
      ∀ {ε g : ℝ} {M : ℕ} {p : {v // s v = false} → V → Bool},
      IsOneWallFamily Λ s σV h W g M p → 0 < Fintype.card {v // s v = false} →
      0 < g → J₂ + g ≤ J → ρ ≤ ε → ε < 1 / 2 →
      2 * ρ * J₂ + 2 * (3 * J₂ * Fintype.card (E ⊕ V) *
        Real.exp (-(1 / 2 * Fintype.card {v // s v = false}))) ≤ ε * g →
      ∃ (Ψ : {v // s v = false} → ConfigL2 (E ⊕ V) (κ × Finset n))
        (E' : {v // s v = false} → ℝ) (E₀ : ℝ),
        IsGappedGroundSpaceOn
          (physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅)
          (fun x ↦ ∑ i, freeEnergy o u s m₀ Ji i x - ξ * (totalNumber Finset.card x : ℕ))
          (∑ i, quarkTerm b Λ plaq β t r i) Ψ E' E₀ (ε * g) ((1 - ε) * g) ∧
        (∀ i, Ψ i ∈ numberSubspace κ V E (Finset.card : Finset n → ℕ) (Fintype.card n * M)) ∧
        ∃ φ, IsNumberProfile (occupationTable (Fintype.card n) s p) Ψ φ (2 * ρ) (3 * (2 * ε)) := by
  obtain ⟨a₁, c₀, ha₁, hc₀, ha₁', H⟩ :=
    exists_wall_profiles_leakage hT hc hb hUl hdet hζ hz₀ hN q hρ
  refine ⟨a₁, c₀, ha₁, hc₀, ha₁', ?_⟩
  intro V E P _ _ _ _ _ _ Λ u plaq β t Ji m₀ a₀ C J s r hm htr hq σV σE σP e₁ e₂ hσ hR hu ht
    τ a hTb hτ ha0 ha ξ J₂ h W e₀ hξ hj hj' hjm hw hΦ ε g M p hp hn₀ hg hgg hρε hε hwidth
  obtain ⟨Ψ, E', E₀, hΨ, hmem, φ, hφ⟩ :=
    H r hm htr hq hσ hR hu ht hTb hτ ha0 ha hξ hj hj' hjm hw hΦ hp hn₀ hg hgg hρε hε hwidth
  exact ⟨Ψ, E', E₀, hΨ, hmem, φ, hφ.mono le_rfl
    (mul_le_mul_of_nonneg_left (wallLeakage_le_two_mul hg (hρ.le.trans hρε) hρε hε hwidth)
      (by norm_num))⟩

end LGT.YangMills.MatterSites
