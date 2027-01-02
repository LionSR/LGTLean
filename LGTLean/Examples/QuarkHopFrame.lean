/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.QuarkBandSpectrum
import LGTLean.Gauge.Lattices.CubeDistance
import LGTLean.Reduction.FlowBandLimit
import LGTLean.Reduction.FrameCompletion

/-!
# The states of one hop in the band of quarks at half filling

On every torus of even period let the band above the ground state `Ψ_0` of quarks at half filling
have an orthonormal basis `Φ_e`, one vector for each link, such that the hop along the link `l`
creates from `Ψ_0` the vector `Φ_l`, up to a factor and an error that decays exponentially, and the
components `⟨Φ_e, A Ψ_0⟩` of the states created by local operators `A` of bounded energy decay with
the distance of `e` from the origin (`LGT.YangMills.MatterSites.HasHopFrame`).

* `LGT.YangMills.MatterSites.IsQuarkSector.exists_hop_combination`: **the part in the band of a
  state created by a local operator is a combination of the parts of the states of the hops close
  to the origin**, up to an error that does not depend on the torus.
* `LGT.YangMills.MatterSites.IsQuarkSector.norm_inner_hop_sub_le`: the parts of the states of the
  hops are almost orthogonal.
-/

open Filter ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum
  Topology
open scoped ComplexOrder lp TensorProduct InnerProductSpace

noncomputable section

namespace LGT

open LocalNet UniformTrotter

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem FermionFock

/-! ### Operators of bounded energy near the origin -/

section Near

variable {d L k : ℕ} {n κ : Type*} [Fintype n]

theorem finite_near (L d q : ℕ) : {c : TorusSite L d | cubeNorm (siteBase c) ≤ q}.Finite := by
  have h1 : {v : Fin d → ZMod L | cubeNorm v ≤ q}.Finite :=
    ((finite_cubeNorm_le (d := d) q).preimage (cubeLift d L).injective.injOn).subset fun v hv ↦ hv
  have h2 : {c : TorusSite L d | cubeNorm (siteBase c) ≤ q} ⊆
      Sum.inl '' ({v | cubeNorm v ≤ q} ×ˢ Set.univ) ∪ Sum.inr '' {v | cubeNorm v ≤ q} := by
    rintro (⟨v, μ⟩ | v) hv
    · exact .inl ⟨(v, μ), ⟨hv, trivial⟩, rfl⟩
    · exact .inr ⟨v, hv, rfl⟩
  exact (((h1.prod Set.finite_univ).image _).union (h1.image _)).subset h2

/-- **The links and vertices close to the origin.** -/
def originSites (L d q : ℕ) : Finset (TorusSite L d) := (finite_near L d q).toFinset

@[simp]
theorem mem_originSites {q : ℕ} {c : TorusSite L d} :
    c ∈ originSites L d q ↔ cubeNorm (siteBase c) ≤ q := (finite_near L d q).mem_toFinset

theorem map_originSites {q : ℕ} (hq : q + 1 ≤ k) (h : CubeFits k L) :
    (originSites L d q).map (liftSite d L) = originSites 0 d q := by
  ext a
  rw [Finset.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [mem_originSites] at ha ⊢
    rcases a with l | v <;> exact ha
  · intro ha
    rw [mem_originSites] at ha
    obtain ⟨a', rfl⟩ := exists_cubeSite (k := k) cubeFits_zero (c := a) (by omega)
    refine ⟨cubeSite h a', ?_, liftSite_cubeSite h a'⟩
    rw [mem_originSites]
    rw [← liftSite_cubeSite h a'] at ha
    rcases a' with l | v <;> exact ha

/-- The energy close to the origin. -/
def nearEnergy (o : κ) (e : κ → ℝ) (c : ZMod 2) (M J : ℝ) (L d : ℕ) (hL : 2 ∣ L) (q : ℕ)
    (x : TorusSite L d → κ × Finset n) : ℝ :=
  ∑ a ∈ originSites L d q, siteEnergies o e (staggering hL c) M J a (x a)

theorem nearEnergy_lift {o : κ} {e : κ → ℝ} {c : ZMod 2} {M J : ℝ} {q : ℕ} (hq : q + 1 ≤ k)
    (h : CubeFits k L) (hL : 2 ∣ L) (x : TorusSite L d → κ × Finset n) :
    nearEnergy o e c M J 0 d (dvd_zero 2) q (liftConfig n d L o c x) =
      nearEnergy o e c M J L d hL q x := by
  rw [nearEnergy, ← map_originSites hq h, Finset.sum_map]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [show liftConfig n d L o c x (liftSite d L a) = x a from extendEmb_apply _ _ _ a]
  exact siteEnergies_siteEmb (fun v ↦ staggering_cubeLift hL c v) a (x a)

end Near

variable {d k : ℕ} {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
  {D : G →* Matrix n n ℂ} {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {o : κ} {f : κ → ℕ}
  {e : κ → ℝ} {M J θ gap lam δ γ η : ℝ}

variable (b) in
/-- **The local operators of bounded energy on the torus**: self-adjoint even operators on the sites
at a distance of at most `q` from the origin, with norm at most `m₀`, that commute with the gauge
transformations, conserve the number of quarks and the idle factors, and act between the states
with the local energy at most `M'`. -/
structure IsLowOperator {L : ℕ} [NeZero L] (r : (Fin d → ZMod L) ↪ ℕ) (o : κ) (e : κ → ℝ)
    (hL : 2 ∣ L) (c : ZMod 2) (M J : ℝ) (q : ℕ) (M' m₀ : ℝ)
    (T : ConfigL2 (TorusSite L d) (κ × Finset n) →L[ℂ] ConfigL2 (TorusSite L d) (κ × Finset n)) :
    Prop where
  region : T ∈ stringRegion (vertexParity (E := (Fin d → ZMod L) × Fin d) (κ := κ) (fockSign _ n) ∅)
    (vertexStrings _ (rankStrings r)) (originSites L d q)
  isSelfAdjoint : IsSelfAdjoint T
  norm_le : ‖T‖ ≤ m₀
  gauge : ∀ g, Commute (gaugeL2 b (FermionFock.basis n) (hypercubicTorus L d)
    (fun _ ↦ FermionFock.matter D) g) T
  label : ∀ x z, T (ketL2 z) x ≠ 0 → totalNumber Finset.card x = totalNumber Finset.card z ∧
    ∀ c', idleValue o ∅ c' x = idleValue o ∅ c' z
  low : ∀ x z, T (ketL2 z) x ≠ 0 →
    nearEnergy o e c M J L d hL q x ≤ M' ∧ nearEnergy o e c M J L d hL q z ≤ M'

/-- A matrix on the links of every torus of even period, for the two sublattices, an order of the
vertices and the couplings, such as the second order of perturbation theory. -/
abbrev LinkMatrix (d : ℕ) : Type :=
  ∀ (L : ℕ) [NeZero L], 2 ∣ L → ZMod 2 → ((Fin d → ZMod L) ↪ ℕ) → (PlaquetteIndex L d → ℂ) →
    ((Fin d → ZMod L) × Fin d → ℂ) → Matrix ((Fin d → ZMod L) × Fin d) ((Fin d → ZMod L) × Fin d) ℂ

variable (b) in
/-- **A frame of the band by the states of one hop**, on all tori of even period and for all
couplings of size at most `θ`. The energies of the band are within `δ` of `E_0 + λ` and the other
energies are at least `E_0 + γ`. For every bound `m₀` of the local operators the band has an
orthonormal basis `Φ_e`, labelled by the links, with

* `|⟨Φ_e, h_l Ψ_0⟩ - z δ_{e l}| ≤ η e^{-dist(e, l) / 4}` for the hops `h_l`, `√n / 2 ≤ |z| ≤ √n`;
* **the matrix `t'` of the Hamiltonian** in this basis is `E_0 + λ` up to `δ e^{-dist / 4}`, and
  `E_0 + λ + W` up to `ν e^{-dist / 4}`, for the given matrix `W` of the torus and the couplings;
* `|⟨Φ_e, T Ψ_0⟩| ≤ C(q, M', m₀) e^{-dist(0, e) / 4}` for the local operators `T` of bounded
  energy. -/
def HasHopFrame (d : ℕ) (o : κ) (e : κ → ℝ) (M J θ lam δ γ η ν : ℝ) (W : LinkMatrix d)
    (C : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ {L : ℕ} [NeZero L], 3 ≤ L → ∀ (hL : 2 ∣ L) (c : ZMod 2) (r : (Fin d → ZMod L) ↪ ℕ)
    (β : PlaquetteIndex L d → ℂ) (t : (Fin d → ZMod L) × Fin d → ℂ), (∀ p, ‖β p‖ ≤ θ) →
      (∀ l, ‖t l‖ ≤ θ) → ∃ (m : ℕ) (Ψ : Fin (m + 1) → ConfigL2 (TorusSite L d) (κ × Finset n))
        (E : Fin (m + 1) → ℝ)
        (Φ : (Fin d → ZMod L) × Fin d → ConfigL2 (TorusSite L d) (κ × Finset n))
        (t' : Matrix ((Fin d → ZMod L) × Fin d) ((Fin d → ZMod L) × Fin d) ℂ),
        IsIsolatedBand (neutralSubspace b (hypercubicTorus L d) o (staggering hL c))
          (fun x ↦ ∑ c', siteEnergies o e (staggering hL c) M J c' (x c'))
          (∑ i, latticeTerm b L d r β t i) Ψ E Φ t' (E 0 + γ) ∧
        (∀ k : Fin m, |E k.succ - E 0 - lam| ≤ δ) ∧
        ∀ m₀ : ℝ, 0 ≤ m₀ →
          ∃ (Φ' : (Fin d → ZMod L) × Fin d → ConfigL2 (TorusSite L d) (κ × Finset n)) (z : ℂ),
          Orthonormal ℂ Φ' ∧ Submodule.span ℂ (Set.range Φ') = Submodule.span ℂ (Set.range Φ) ∧
          Real.sqrt (Fintype.card n) / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ Real.sqrt (Fintype.card n) ∧
          (∀ e' l, ‖⟪Φ' e', linkHop b L d r l (Ψ 0)⟫_ℂ - if e' = l then z else 0‖ ≤
            η * Real.exp (-((hypercubicNeighbours L d).dist e'.1 l.1 / 4))) ∧
          (∃ T : Matrix ((Fin d → ZMod L) × Fin d) ((Fin d → ZMod L) × Fin d) ℂ,
            (∀ j x, ((∑ c', siteEnergies o e (staggering hL c) M J c' (x c') : ℝ) : ℂ) * Φ' j x +
              (∑ i, latticeTerm b L d r β t i) (Φ' j) x =
                ∑ i, T i j * Φ' i x + ((E 0 + lam : ℝ) : ℂ) * Φ' j x) ∧
            (∀ e' l, ‖T e' l‖ ≤ δ * Real.exp (-((hypercubicNeighbours L d).dist e'.1 l.1 / 4))) ∧
            ∀ e' l, ‖T e' l - W L hL c r β t e' l‖ ≤
              ν * Real.exp (-((hypercubicNeighbours L d).dist e'.1 l.1 / 4))) ∧
          ∀ q M' T, IsLowOperator b r o e hL c M J q M' m₀ T → ∀ e',
            ‖⟪Φ' e', T (Ψ 0)⟫_ℂ‖ ≤ C q M' m₀ *
              Real.exp (-((hypercubicNeighbours L d).dist 0 e'.1 / 4))

namespace IsQuarkSector

/-- **A local operator of `ℤ^d` between states of bounded energy is one on the tori.** -/
theorem isLowOperator_toTorus {L : ℕ} [NeZero L] (H : IsQuarkSector b d f o e M J θ gap)
    (c : ZMod 2) (h : CubeFits k L) (hL : 2 ∣ L) {r : (Fin d → ZMod 0) ↪ ℕ}
    (hr : ∀ v w, cubeNorm v < cubeNorm w → r v < r w) {q : ℕ} (hq : q + 1 ≤ k) {M' m₀ : ℝ}
    {A : ConfigL2 (TorusSite 0 d) (κ × Finset n) →L[ℂ] ConfigL2 (TorusSite 0 d) (κ × Finset n)}
    (hA : A ∈ (neutralNet b (hypercubicTorus 0 d) (mem_rankStrings_iff_notMem r) o).region
      (originSites 0 d q)) (hAs : IsSelfAdjoint A) (hAm : ‖A‖ ≤ m₀)
    (hlow : ∀ x z, A (ketL2 z) x ≠ 0 → nearEnergy o e c M J 0 d (dvd_zero 2) q x ≤ M' ∧
      nearEnergy o e c M J 0 d (dvd_zero 2) q z ≤ M') :
    IsLowOperator b ((cubeLift d L).trans r) o e hL c M J q M' m₀ (toTorus L o c A) := by
  obtain ⟨Y', hY', h1, -, h2, h3⟩ := exists_toTorus hr H.left H.right H.unitary hA
    (m := q) (fun a ha ↦ mem_originSites.1 ha) hq h c (staggering hL c)
  refine ⟨stringRegion_mono (fun a ha ↦ mem_originSites.2 (hY' a ha)) h1, ?_,
    (norm_compressTo_le A).trans hAm, h2, h3, fun x z hxz ↦ ?_⟩
  · rw [isSelfAdjoint_iff, star_compressTo, hAs.star_eq]
  · rw [compressTo_ketL2_apply] at hxz
    have h4 := hlow _ _ hxz
    exact ⟨(nearEnergy_lift hq h hL x).symm.trans_le h4.1,
      (nearEnergy_lift hq h hL z).symm.trans_le h4.2⟩

/-! ### Combinations of the states of hops on a torus -/

/-- The sum of the decay factors over the links. -/
def linkMass (d : ℕ) : ℝ := d * cubeMass d (1 / 8)

theorem linkMass_nonneg (d : ℕ) : 0 ≤ linkMass d :=
  mul_nonneg (Nat.cast_nonneg d) (cubeMass_pos d (by norm_num)).le

theorem sum_links_exp_le {L : ℕ} [NeZero L] [Fact (1 < L)] (x : Fin d → ZMod L) :
    ∑ e' : (Fin d → ZMod L) × Fin d, Real.exp (-((hypercubicNeighbours L d).dist x e'.1 / 8)) ≤
      linkMass d := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, linkMass]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
    (sum_exp_neg_dist_le_cubeMass (c := 1 / 8) (by norm_num) x)) (Nat.cast_nonneg d)
  exact Finset.sum_congr rfl fun y _ ↦ by congr 1; ring

section Combination

variable {L : ℕ} [NeZero L] [Fact (1 < L)] (H : IsQuarkSector b d f o e M J θ gap)
  {r : (Fin d → ZMod L) ↪ ℕ} {Ω : ConfigL2 (TorusSite L d) (κ × Finset n)} (hΩ : ‖Ω‖ = 1)
  {B : Submodule ℂ (ConfigL2 (TorusSite L d) (κ × Finset n))} [B.HasOrthogonalProjection]
  {Φ : (Fin d → ZMod L) × Fin d → ConfigL2 (TorusSite L d) (κ × Finset n)} {z : ℂ}
  (ho : Orthonormal ℂ Φ) (hB : B = Submodule.span ℂ (Set.range Φ))
  (hz : Real.sqrt (Fintype.card n) / 2 ≤ ‖z‖) (hz' : ‖z‖ ≤ Real.sqrt (Fintype.card n))
  (hhop : ∀ e' l, ‖⟪Φ e', linkHop b L d r l Ω⟫_ℂ - if e' = l then z else 0‖ ≤
    η * Real.exp (-((hypercubicNeighbours L d).dist e'.1 l.1 / 4)))

include H hΩ in
omit [NeZero L] [Fact (1 < L)] in
theorem norm_linkHop_le (l : (Fin d → ZMod L) × Fin d) :
    ‖linkHop b L d r l Ω‖ ≤ 2 * Fintype.card n := by
  have h2 := norm_latticeTerm_le (r := r) (β := fun _ ↦ 0) (t := fun _ ↦ 1) (θ := 1) H.unitary
    H.link (fun _ ↦ by simp) (fun _ ↦ by simp) (.inr l)
  rw [mul_one] at h2
  exact ((linkHop b L d r l).le_opNorm Ω).trans (by rwa [hΩ, mul_one])

omit [LinearOrder n] in
/-- The triangle inequality for the weights. -/
theorem exp_dist_mul_exp_le (x y z : Fin d → ZMod L) :
    Real.exp ((hypercubicNeighbours L d).dist x y / 8) *
      Real.exp (-((hypercubicNeighbours L d).dist y z / 4)) ≤
    Real.exp (-((hypercubicNeighbours L d).dist z y / 8)) *
      Real.exp ((hypercubicNeighbours L d).dist x z / 8) := by
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : (hypercubicNeighbours L d).dist x y ≤
      (hypercubicNeighbours L d).dist x z + (hypercubicNeighbours L d).dist z y :=
    (reachable_hypercubicNeighbours x z).dist_triangle_left y
  have h2 : ((hypercubicNeighbours L d).dist x y : ℝ) ≤
      (hypercubicNeighbours L d).dist x z + (hypercubicNeighbours L d).dist z y := by
    exact_mod_cast h1
  rw [SimpleGraph.dist_comm (u := y)]
  linarith

include H hΩ ho hB hz hhop in
/-- **The part in the band of a vector with decaying components** is a combination of the parts of
the states of the hops close to the origin. -/
theorem exists_hop_combination [Nonempty n] (hη : 0 ≤ η)
    (hηs : η * linkMass d ≤ Real.sqrt (Fintype.card n) / 4)
    {y : ConfigL2 (TorusSite L d) (κ × Finset n)} {C : ℝ} (hC : 0 ≤ C)
    (hy : ∀ e', ‖⟪Φ e', y⟫_ℂ‖ ≤ C * Real.exp (-((hypercubicNeighbours L d).dist 0 e'.1 / 4)))
    (R : ℕ) : ∃ c : (Fin d → ZMod L) × Fin d → ℂ,
      (∀ j, ‖c j‖ ≤ 4 * (C * linkMass d)) ∧
      ‖B.starProjection y - ∑ j ∈ Finset.univ.filter fun j ↦ cubeNorm j.1 ≤ R,
        c j • B.starProjection (linkHop b L d r j Ω)‖ ≤
          2 * Fintype.card n * (4 * (C * linkMass d)) / Real.exp (R / 8) := by
  classical
  have hn : 1 ≤ Real.sqrt (Fintype.card n) :=
    Real.one_le_sqrt.2 (by exact_mod_cast Fintype.card_pos (α := n))
  have hm : 0 < Real.sqrt (Fintype.card n) / 2 := by positivity
  have hS : 0 ≤ linkMass d := linkMass_nonneg d
  have hA : 2 * (C * linkMass d) / (Real.sqrt (Fintype.card n) / 2) ≤ 4 * (C * linkMass d) := by
    rw [div_le_iff₀ hm]
    nlinarith [mul_nonneg hC hS]
  set w : (Fin d → ZMod L) × Fin d → ℝ :=
    fun e' ↦ Real.exp ((hypercubicNeighbours L d).dist 0 e'.1 / 8) with hw
  have h1 : ∀ j, ∑ e', w e' * ‖⟪Φ e', linkHop b L d r j Ω⟫_ℂ - if e' = j then z else 0‖ ≤
      Real.sqrt (Fintype.card n) / 2 / 2 * w j := fun j ↦ by
    calc _ ≤ ∑ e' : (Fin d → ZMod L) × Fin d, η * w j *
          Real.exp (-((hypercubicNeighbours L d).dist j.1 e'.1 / 8)) := by
          refine Finset.sum_le_sum fun e' _ ↦ ?_
          have h2 := mul_le_mul_of_nonneg_left (hhop e' j) (Real.exp_pos
            ((hypercubicNeighbours L d).dist 0 e'.1 / 8)).le
          have h3 := mul_le_mul_of_nonneg_left (exp_dist_mul_exp_le 0 e'.1 j.1) hη
          calc _ ≤ _ := h2
            _ = η * (Real.exp ((hypercubicNeighbours L d).dist 0 e'.1 / 8) *
              Real.exp (-((hypercubicNeighbours L d).dist e'.1 j.1 / 4))) := by ring
            _ ≤ _ := h3
            _ = _ := by rw [hw]; ring
      _ = η * w j * ∑ e' : (Fin d → ZMod L) × Fin d,
          Real.exp (-((hypercubicNeighbours L d).dist j.1 e'.1 / 8)) := (Finset.mul_sum _ _ _).symm
      _ ≤ η * w j * linkMass d := mul_le_mul_of_nonneg_left (sum_links_exp_le j.1)
          (mul_nonneg hη (Real.exp_pos _).le)
      _ = η * linkMass d * w j := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have h2 : ∑ e', w e' * ‖⟪Φ e', y⟫_ℂ‖ ≤ C * linkMass d := by
    calc _ ≤ ∑ e' : (Fin d → ZMod L) × Fin d, C *
          Real.exp (-((hypercubicNeighbours L d).dist 0 e'.1 / 8)) := by
          refine Finset.sum_le_sum fun e' _ ↦ ?_
          refine (mul_le_mul_of_nonneg_left (hy e') (Real.exp_pos _).le).trans_eq ?_
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_links_exp_le 0) hC
  obtain ⟨c, hc, hcR⟩ := exists_finite_combination ho hB hm hz (fun _ ↦ Real.exp_pos _) h1
    (by positivity : (0 : ℝ) ≤ 2 * Fintype.card n) (H.norm_linkHop_le hΩ) h2
    (Real.exp_pos (R / 8)) (S := Finset.univ.filter fun j ↦ cubeNorm j.1 ≤ R) fun j hj ↦ by
      refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (by norm_num))
      have h3 : ¬cubeNorm j.1 ≤ R := fun h ↦ hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      have h4 := cubeNorm_le_add_dist (reachable_hypercubicNeighbours 0 j.1)
      have h5 : cubeNorm (0 : Fin d → ZMod L) = 0 := by simp [cubeNorm]
      exact_mod_cast (by omega : R ≤ (hypercubicNeighbours L d).dist 0 j.1)
  refine ⟨c, fun j ↦ ?_, hcR.trans ?_⟩
  · have h3 : 1 ≤ w j := Real.one_le_exp (by positivity)
    nlinarith [hc j, norm_nonneg (c j)]
  · gcongr

include ho hB hz' hhop in
/-- **The parts of the states of the hops are almost orthogonal.** -/
theorem norm_inner_hop_sub_le (hη : 0 ≤ η) (l l' : (Fin d → ZMod L) × Fin d) :
    ‖⟪B.starProjection (linkHop b L d r l Ω), B.starProjection (linkHop b L d r l' Ω)⟫_ℂ -
      if l = l' then ((‖z‖ ^ 2 : ℝ) : ℂ) else 0‖ ≤
    (2 * Real.sqrt (Fintype.card n) + η * linkMass d) * η *
      Real.exp (-((hypercubicNeighbours L d).dist l.1 l'.1 / 8)) := by
  classical
  have hS : 0 ≤ linkMass d := linkMass_nonneg d
  have hn0 := Real.sqrt_nonneg (Fintype.card n : ℝ)
  set X := fun e' l ↦ ⟪Φ e', linkHop b L d r l Ω⟫_ℂ with hX
  set ε := fun e' l ↦ X e' l - if e' = l then z else 0 with hε
  set w := Real.exp (-((hypercubicNeighbours L d).dist l.1 l'.1 / 8)) with hw
  have hw4 : ∀ x y, Real.exp (-((hypercubicNeighbours L d).dist x y / 4 : ℝ)) ≤
      Real.exp (-((hypercubicNeighbours L d).dist x y / 8)) := fun x y ↦ by
    refine Real.exp_le_exp.2 ?_
    have : (0 : ℝ) ≤ (hypercubicNeighbours L d).dist x y := Nat.cast_nonneg _
    linarith
  -- the scalar product in the frame
  have h1 : ⟪B.starProjection (linkHop b L d r l Ω), B.starProjection (linkHop b L d r l' Ω)⟫_ℂ =
      ∑ e', starRingEnd ℂ (X e' l) * X e' l' := by
    have hP := fun y ↦ starProjection_eq_sum ho hB y
    rw [hP, hP, sum_inner]
    refine Finset.sum_congr rfl fun e' _ ↦ ?_
    rw [inner_smul_left, ho.inner_right_fintype]
  have h2 : ∑ e', starRingEnd ℂ (X e' l) * X e' l' -
      (if l = l' then ((‖z‖ ^ 2 : ℝ) : ℂ) else 0) =
        starRingEnd ℂ z * ε l l' + starRingEnd ℂ (ε l' l) * z +
          ∑ e', starRingEnd ℂ (ε e' l) * ε e' l' := by
    have h3 : ∀ e', starRingEnd ℂ (X e' l) * X e' l' =
        (if e' = l then starRingEnd ℂ z * ε e' l' else 0) +
          (if e' = l' then starRingEnd ℂ (ε e' l) * z else 0) +
            starRingEnd ℂ (ε e' l) * ε e' l' +
              if e' = l then (if e' = l' then starRingEnd ℂ z * z else 0) else 0 := fun e' ↦ by
      have h4 : ∀ l, X e' l = ε e' l + if e' = l then z else 0 := fun l ↦ by rw [hε]; ring
      rw [h4 l, h4 l', map_add]
      split_ifs <;> (try simp only [map_zero, add_zero, zero_add]) <;> ring
    simp only [h3, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have h5 : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']
      push_cast
      rfl
    rw [h5]
    ring
  have hε' : ∀ e' l, ‖ε e' l‖ ≤ η * Real.exp (-((hypercubicNeighbours L d).dist e'.1 l.1 / 4)) :=
    hhop
  have h6 : ‖ε l l'‖ ≤ η * w := (hε' l l').trans (mul_le_mul_of_nonneg_left (hw4 _ _) hη)
  have h7 : ‖ε l' l‖ ≤ η * w := by
    refine (hε' l' l).trans (mul_le_mul_of_nonneg_left ?_ hη)
    rw [SimpleGraph.dist_comm]
    exact hw4 _ _
  have h8 : ∑ e', ‖ε e' l‖ * ‖ε e' l'‖ ≤ η * w * (η * linkMass d) := by
    calc _ ≤ ∑ e' : (Fin d → ZMod L) × Fin d, η * w * (η *
          Real.exp (-((hypercubicNeighbours L d).dist l.1 e'.1 / 8))) := by
          refine Finset.sum_le_sum fun e' _ ↦ (mul_le_mul (hε' e' l) (hε' e' l') (norm_nonneg _)
            (mul_nonneg hη (Real.exp_pos _).le)).trans ?_
          have h9 : ((hypercubicNeighbours L d).dist l.1 l'.1 : ℝ) ≤
              (hypercubicNeighbours L d).dist l.1 e'.1 +
                (hypercubicNeighbours L d).dist e'.1 l'.1 := by
            exact_mod_cast (reachable_hypercubicNeighbours l.1 e'.1).dist_triangle_left l'.1
          have h10 : Real.exp (-((hypercubicNeighbours L d).dist e'.1 l.1 / 4 : ℝ)) *
              Real.exp (-((hypercubicNeighbours L d).dist e'.1 l'.1 / 4)) ≤
                w * Real.exp (-((hypercubicNeighbours L d).dist l.1 e'.1 / 8)) := by
            rw [hw, ← Real.exp_add, ← Real.exp_add, SimpleGraph.dist_comm (u := e'.1) (v := l.1)]
            refine Real.exp_le_exp.2 ?_
            have : (0 : ℝ) ≤ (hypercubicNeighbours L d).dist e'.1 l'.1 := Nat.cast_nonneg _
            linarith
          nlinarith [mul_le_mul_of_nonneg_left h10 (mul_nonneg hη hη)]
      _ = η * w * (η * ∑ e' : (Fin d → ZMod L) × Fin d,
          Real.exp (-((hypercubicNeighbours L d).dist l.1 e'.1 / 8))) := by
          simp only [Finset.mul_sum]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_links_exp_le l.1) hη)
            (mul_nonneg hη (Real.exp_pos _).le)
  rw [h1, h2]
  have h11 : ‖∑ e', starRingEnd ℂ (ε e' l) * ε e' l'‖ ≤ ∑ e', ‖ε e' l‖ * ‖ε e' l'‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun e' _ ↦ by
      rw [norm_mul, RCLike.norm_conj])
  have h12 : ‖starRingEnd ℂ z * ε l l'‖ ≤ Real.sqrt (Fintype.card n) * (η * w) := by
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul hz' h6 (norm_nonneg _) hn0
  have h13 : ‖starRingEnd ℂ (ε l' l) * z‖ ≤ η * w * Real.sqrt (Fintype.card n) := by
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul h7 hz' (norm_nonneg _) (mul_nonneg hη (Real.exp_pos _).le)
  refine (norm_add₃_le).trans ((add_le_add (add_le_add h12 h13) (h11.trans h8)).trans_eq ?_)
  ring

end Combination

end IsQuarkSector

end MatterSites

end YangMills

end LGT

end
