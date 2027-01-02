/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MetastableString
import LGTLean.Examples.StringLifetimeTorus
import Mathlib.Algebra.CharP.Basic

/-!
# A metastable string of flux in `SU(N)` in every space dimension

`LGT.YangMills.exists_metastable_string_torus`: on the torus `(ℤ/L)^D`, `D ≥ 1`, `L` even, with the
gauge group `SU(N)`, `N ≥ 2`, one species of heavy staggered fermions and plaquettes, at strong
coupling and without a cutoff, there is a state with a straight string of flux between two static
charges that

* does not break or move before a time that is exponentially long in
  `min (M / (a C_F), a C_F / θ)`, whatever its length;
* is not the state of the lowest energy with these charges if the string is longer than about
  `2 M / (a C_F)`: a state in the same sector has less energy, and the difference grows with the
  length.

The first statement is `LGT.YangMills.exists_isMetastableString`. The upper bound of the energy is
that of two static charges that are screened by a fermion and a hole
(`LGT.YangMills.MatterSites.exists_screened_family`), and the lower bound for the string is
`LGT.YangMills.IsMetastableString.le_energyForm`. For `D = 1` and an open chain see
`LGTLean.Examples.MetastableString`.
-/

open Matrix ManyBody MeasureTheory Module LGT.CompactGroup LGT.FluxTail LGT.LocalCutoff
  LGT.SiteVacuum LGT.UniformTrotter
open scoped TensorProduct InnerProductSpace lp Kronecker

noncomputable section

namespace LGT

namespace YangMills

open MatterSites RepFunctions GaugeSystem Schwinger

/-! ### The transformation law of two static charges -/

section Sector

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  {R : IrrepFamily G d} {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)} {o : Σ J, d J × d J}
  {A : ι} {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] {Λ : Lattice V E}

/-- **The transformation law of two static charges** at different vertices of any finite lattice
gives a state of the sector. On the chain this is
`LGT.YangMills.MatterSites.isStringState_of_covariant`. -/
theorem isChargePair_of_covariant (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (φ : (mulVecRepresentation D).Equiv (mulVecRepresentation (R.rep A))) {X Y : V} (hXY : X ≠ Y)
    {Ψ : n × n → ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × Finset n)}
    (h : ∀ g k, MatterSites.gaugeL2 b (FermionFock.basis n) Λ (fun _ ↦ FermionFock.matter D) g
      (Ψ k) =
      ∑ j, ((D (g Y)⁻¹)ᵀ ⊗ₖ D (g X)) j k • Ψ j) (k : n × n) :
    IsChargePair R b (FermionFock.basis n) Λ (fun _ ↦ FermionFock.matter D) A X Y
      (φ.toLinearEquiv (Pi.single k.2 1)) (star (φ.toLinearEquiv (Pi.single k.1 1))) (Ψ k) := by
  have hone : ∀ w : n → ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × Finset n), ∀ i : n,
      ∑ i', (Pi.single i 1 : n → ℂ) i' • w i' = w i := fun w i ↦ by
    rw [Finset.sum_eq_single i (fun i' _ hi ↦ by rw [Pi.single_eq_of_ne hi, zero_smul])
      fun h ↦ (h (Finset.mem_univ i)).elim, Pi.single_eq_same, one_smul]
  refine ⟨fun v h3 h4 g ↦ ?_, ?_, ?_⟩
  · rw [h, Pi.mulSingle_eq_of_ne h3.symm, Pi.mulSingle_eq_of_ne h4.symm, inv_one, map_one,
      Matrix.transpose_one, Matrix.one_kronecker_one, Finset.sum_eq_single k (fun j _ hj ↦ by
        rw [Matrix.one_apply_ne hj, zero_smul]) fun h ↦ (h (Finset.mem_univ k)).elim,
      Matrix.one_apply_eq, one_smul]
  · have h3 := sum_smul_mem_transformsLike (A := D) (ψ := fun j ↦ Ψ (k.1, j))
      (U := fun g ↦ MatterSites.gaugeL2 b (FermionFock.basis n) Λ (fun _ ↦ FermionFock.matter D)
        (Pi.mulSingle X g)) (fun g j ↦ ?_) (Pi.single k.2 1)
    · rw [hone fun j ↦ Ψ (k.1, j)] at h3
      exact mem_transformsLike_equiv φ h3
    · rw [h, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hXY.symm, inv_one, map_one,
        Matrix.transpose_one, Fintype.sum_prod_type,
        Finset.sum_eq_single k.1 (fun i _ hi ↦ Finset.sum_eq_zero fun j' _ ↦ by
          rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hi, zero_mul, zero_smul])
          fun h ↦ (h (Finset.mem_univ _)).elim]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
  · have h3 := sum_smul_mem_transformsLike (A := conjRep D) (ψ := fun i ↦ Ψ (i, k.2))
      (U := fun g ↦ MatterSites.gaugeL2 b (FermionFock.basis n) Λ (fun _ ↦ FermionFock.matter D)
        (Pi.mulSingle Y g)) (fun g i ↦ ?_) (Pi.single k.1 1)
    · rw [hone fun i ↦ Ψ (i, k.2)] at h3
      refine mem_transformsLike_conjRep_equiv φ ?_
      rwa [Pi.star_single, star_one]
    · have h4 : ∀ i', D g⁻¹ i i' = star (D g i' i) := fun i' ↦ by
        have h5 : D g⁻¹ = star (D g) := by
          refine (left_inv_eq_right_inv (a := D g) ?_ ?_)
          · rw [← map_mul, inv_mul_cancel, map_one]
          · exact Matrix.mem_unitaryGroup_iff.1 (hU g)
        rw [h5]
        rfl
      rw [h, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hXY, map_one, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [Finset.sum_eq_single k.2 (fun j _ hj ↦ by
        rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hj, mul_zero, zero_smul])
          fun h ↦ (h (Finset.mem_univ _)).elim, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
        mul_one, Matrix.transpose_apply, h4]
      rfl

end Sector

/-! ### The staggered torus -/

section Torus

variable {dim L : ℕ}

/-- The mass of the fermions at a vertex that is full in the state without quarks is `-M`, and at
the other vertices it is `M`. -/
def fillingMass {V : Type*} (f : V → Bool) (M : ℝ) (v : V) : ℝ := if f v then -M else M

theorem abs_fillingMass {V : Type*} (f : V → Bool) {M : ℝ} (hM : 0 ≤ M) (v : V) :
    |fillingMass f M v| = M := by
  rw [fillingMass]
  split_ifs
  · rw [abs_neg, abs_of_nonneg hM]
  · exact abs_of_nonneg hM

/-- Every vertex is on both sublattices, or beside them. -/
theorem exists_torus_path {f : (Fin dim → ZMod L) → Bool} (hdim : 0 < dim)
    (hf : ∀ v i, f (v + Pi.single i 1) = !f v) (v : Fin dim → ZMod L) (s : Bool) :
    ∃ w, f w = s ∧
      (∃ p : (hypercubicTorus L dim).Path v w, p.links.card = p.length ∧ p.length ≤ 1) ∧
      ∃ p : (hypercubicTorus L dim).Path w v, p.links.card = p.length ∧ p.length ≤ 1 := by
  by_cases h : f v = s
  · exact ⟨v, h, ⟨.nil _, rfl, zero_le_one⟩, .nil _, rfl, zero_le_one⟩
  let e : (Fin dim → ZMod L) × Fin dim := (v, ⟨0, hdim⟩)
  refine ⟨(hypercubicTorus L dim).dst e, ?_,
    ⟨.forward (Λ := hypercubicTorus L dim) e (.nil _), by
      simp [Lattice.Path.links, Lattice.Path.length], by simp [Lattice.Path.length]⟩,
    .backward (Λ := hypercubicTorus L dim) e (.nil _), by
      simp [Lattice.Path.links, Lattice.Path.length], by simp [Lattice.Path.length]⟩
  have h1 : f ((hypercubicTorus L dim).dst e) = !f v := hf v _
  rw [h1]
  cases s <;> cases h3 : f v <;> simp_all

variable [NeZero L]

/-- The hopping terms at two vertices. -/
theorem hoppingCost_torus_le (N : ℕ) {t : (Fin dim → ZMod L) × Fin dim → ℂ}
    {θ : ℝ} (hθ : 0 ≤ θ) (ht : ∀ e, ‖t e‖ ≤ θ) (v w : Fin dim → ZMod L) :
    2 * (N : ℝ) * ∑ e with (hypercubicTorus L dim).src e = v ∨ (hypercubicTorus L dim).dst e = v ∨
      (hypercubicTorus L dim).src e = w ∨ (hypercubicTorus L dim).dst e = w, ‖t e‖ ≤
        8 * dim * N * θ := by
  have h1 : (Finset.univ.filter fun e ↦ (hypercubicTorus L dim).src e = v ∨
      (hypercubicTorus L dim).dst e = v ∨ (hypercubicTorus L dim).src e = w ∨
        (hypercubicTorus L dim).dst e = w).card ≤ 4 * dim := by
    refine (Finset.card_le_card (t := (Finset.univ.filter fun e ↦
      v = (hypercubicTorus L dim).src e ∨ v = (hypercubicTorus L dim).dst e) ∪
        Finset.univ.filter fun e ↦ w = (hypercubicTorus L dim).src e ∨
          w = (hypercubicTorus L dim).dst e) fun e he ↦ ?_).trans ((Finset.card_union_le _ _).trans
            ((add_le_add (card_filter_incident_hypercubicTorus_le v)
              (card_filter_incident_hypercubicTorus_le w)).trans (by omega)))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at he ⊢
    rcases he with h | h | h | h
    exacts [.inl (.inl h.symm), .inl (.inr h.symm), .inr (.inl h.symm), .inr (.inr h.symm)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ θ fun e _ ↦ ht e)
    (by positivity)).trans ?_
  rw [nsmul_eq_mul]
  have h2 : ((Finset.univ.filter fun e ↦ (hypercubicTorus L dim).src e = v ∨
      (hypercubicTorus L dim).dst e = v ∨ (hypercubicTorus L dim).src e = w ∨
        (hypercubicTorus L dim).dst e = w).card : ℝ) ≤ 4 * dim := by exact_mod_cast h1
  calc _ ≤ 2 * (N : ℝ) * (4 * dim * θ) := by gcongr
    _ = _ := by ring

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  {R : IrrepFamily G d} {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)}
  {h : (Σ J, d J × d J) → ℕ} {o : Σ J, d J × d J} {A : ι} {C : ι → ℝ}

omit [LinearOrder n] [TopologicalSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- The energies are those of the staggered masses up to a constant. -/
theorem torusEnergy_eq (f : (Fin dim → ZMod L) → Bool) (a M : ℝ)
    (z : TorusSite dim L → (Σ J, d J × d J) × Finset n) :
    torusEnergy n C f a M z = MatterLattice.latticeEnergy (fun k ↦ C k.1) (fun _ ↦ a)
      (fun v ν ↦ fillingMass f M v * ν.card) z +
        ∑ v, if f v then M * Fintype.card n else 0 := by
  rw [torusEnergy, MatterLattice.latticeEnergy, MatterLattice.latticeEnergy, add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [quarkCount, quarkDefect, fillingMass]
  split_ifs <;> ring

omit [LinearOrder n] [NeZero L] [TopologicalSpace G] [∀ J, Fintype (d J)]
  [∀ J, DecidableEq (d J)] in
/-- The states with idle factors in their idle states. -/
theorem mem_idleStates_iff {V E : Type*} {y : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × Finset n)} :
    y ∈ idleStates V E n o ↔ ∀ z, y z ≠ 0 → ∀ u, z ∈ idleSet o (∅ : Finset n) u := by
  refine forall₂_congr fun z _ ↦ ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨q, rfl⟩ (e | v) <;> rfl
  · refine ⟨(fun v ↦ (z (.inr v)).2, fun e ↦ (z (.inl e)).1), funext fun s ↦ ?_⟩
    rcases s with e | v
    · exact Prod.ext rfl (h (.inl e)).symm
    · exact Prod.ext (h (.inr v)).symm rfl

omit [TopologicalSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- The matrix units to the state without flux preserve the idle states. -/
theorem siteUnit_mem_idleStates {V E : Type*} [DecidableEq V] [DecidableEq E] [Finite V]
    [Finite E] (e : E) (k : (Σ J, d J × d J) × Finset n)
    {y : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × Finset n)} (hy : y ∈ idleStates V E n o) :
    siteUnit (Finsupp.basisSingleOne : Module.Basis ((Σ J, d J × d J) × Finset n) ℂ _) (.inl e)
      (o, ∅) k y ∈ idleStates V E n o := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite E
  refine mem_idleStates_iff.2 fun z hz ↦ ?_
  rw [siteUnit_apply] at hz
  split_ifs at hz with h
  swap
  · exact (hz rfl).elim
  have h1 := mem_idleStates_iff.1 hy _ hz
  intro u
  rcases u with e' | v
  · by_cases he : e' = e
    · change (z (.inl e')).2 = ∅
      rw [he, h]
    · have h3 : (Function.update z (.inl e) k (.inl e')).2 = ∅ := h1 (.inl e')
      rwa [Function.update_of_ne fun h0 ↦ he (Sum.inl_injective h0)] at h3
  · have h3 : (Function.update z (.inl e) k (.inr v)).1 = o := h1 (.inr v)
    rwa [Function.update_of_ne Sum.inr_ne_inl] at h3

/-- **The energy of the string grows with its length.** Let `E₀` be a lower bound of the energies of
all states of the torus with the idle factors in their idle states. Then the energy of a metastable
string of the length `ℓ` is at least `E₀ + ℓ (a C(A) (1 - K θ / (a C(A))) - 48 D² N θ)`. -/
theorem IsMetastableString.le_energyForm (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hUl : IsUnitaryLink b h (linkU D) (linkUrev D)) (hC : ∀ J, 0 ≤ C J) (hCo : C o.1 = 0)
    {f : (Fin dim → ZMod L) → Bool} {rk : (Fin dim → ZMod L) ↪ ℕ} {x₀ : Fin dim → ZMod L}
    {ν : Fin dim} {ℓ : ℕ} (hℓL : 2 * ℓ < L) (hL : 1 < L) {u u' : d A → ℂ} {a M θ w c K : ℝ}
    (ha : 0 ≤ a) (hM : 0 ≤ M) (hθ : 0 ≤ θ) {t : (Fin dim → ZMod L) × Fin dim → ℂ}
    {β : (Fin dim → ZMod L) × {μν : Fin dim × Fin dim // μν.1 < μν.2} → ℂ}
    (ht : ∀ e, ‖t e‖ ≤ θ) (hβ : ∀ p, ‖β p‖ ≤ θ)
    {hHs : IsSelfAdjoint
      (∑ i, quarkTerm b (hypercubicTorus L dim) (hypercubicSquares L dim) β t rk i)}
    {Φ : ConfigL2 (TorusSite dim L) ((Σ J, d J × d J) × Finset n)}
    (hΦ : IsMetastableString R b C o A f rk x₀ ν ℓ u u' a M θ w c K hHs Φ) {E₀ : ℝ}
    (hE : IsFormBound (idleStates (Fin dim → ZMod L) ((Fin dim → ZMod L) × Fin dim) n o)
      (torusEnergy n C f a M)
      (∑ i, quarkTerm b (hypercubicTorus L dim) (hypercubicSquares L dim) β t rk i) E₀) :
    E₀ + ℓ * (a * C A * (1 - K * (θ / (a * C A))) - 48 * dim ^ 2 * Fintype.card n * θ) ≤
      energyForm (torusEnergy n C f a M)
        (∑ i, quarkTerm b (hypercubicTorus L dim) (hypercubicSquares L dim) β t rk i) Φ := by
  classical
  have : Fact (1 < L) := ⟨hL⟩
  have : Nonempty (Σ J, d J × d J) := ⟨o⟩
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := Fin dim → ZMod L) hU
  have hq : ∀ v ν, 0 ≤ quarkCount (n := n) f v ν := fun v ν ↦ quarkDefect_nonneg _ _
  -- the energies are summable
  obtain ⟨φ, hφ⟩ := hΦ.domain
  have hd : Summable fun z ↦ torusEnergy n C f a M z * ‖Φ z‖ ^ 2 := by
    refine Summable.of_norm ?_
    refine ((lp.hasSum_inner (𝕜 := ℂ) Φ φ).summable.norm).congr fun z ↦ ?_
    rw [RCLike.inner_apply, hφ, norm_mul, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
      norm_pow, norm_norm]
    ring
  let S : Finset ((Fin dim → ZMod L) × Fin dim) := Finset.univ.image (torusString x₀ ν ℓ)
  have hS : S.card = ℓ := by
    rw [Finset.card_image_of_injective _
      (isStringPath_torus x₀ ν (by omega : ℓ < L)).link_injective, Finset.card_univ,
      Fintype.card_fin]
  have h1 := le_energyForm_links (Λ := hypercubicTorus L dim) (plaq := hypercubicSquares L dim)
    (β := β) (t := t) (o := o) hF hUl rk (∅ : Finset n) (ev := fun k ↦ C k.1) hCo
    (fun k ↦ hC _) (a := fun _ ↦ a) (fun _ ↦ ha)
    (M := fun v ν ↦ M * quarkCount f v ν) (fun v ν ↦ mul_nonneg hM (hq v ν)) S
    (fun e _ z hz k ↦ siteUnit_mem_idleStates e k hz) hE (mem_idleStates_iff.2 hΦ.idle)
    hΦ.norm_eq_one hd
  refine le_trans ?_ h1
  -- the terms on the string
  have h2 : ‖∑ i with ∃ e ∈ S, .inl e ∈ fermionSites (hypercubicSquares L dim) i,
      quarkTerm (n := n) b (hypercubicTorus L dim) (hypercubicSquares L dim) β t rk i‖ ≤
        ℓ * (24 * dim ^ 2 * Fintype.card n * θ) := by
    refine (norm_sum_le _ _).trans ?_
    have h3 : (Finset.univ.filter fun i ↦ ∃ e ∈ S, (.inl e : TorusSite dim L) ∈
        fermionSites (hypercubicSquares L dim) i).card ≤ ℓ * (12 * dim ^ 2) := by
      rw [← hS]
      refine (Finset.card_le_card (t := S.biUnion fun e ↦ Finset.univ.filter fun i ↦
        (.inl e : TorusSite dim L) ∈ quarkSites (hypercubicTorus L dim) (hypercubicSquares L dim) i)
        fun i hi ↦ ?_).trans (Finset.card_biUnion_le_card_mul _ _ _
          fun e _ ↦ card_filter_quarkSites_torus_le _)
      obtain ⟨e, he, hei⟩ := (Finset.mem_filter.1 hi).2
      exact Finset.mem_biUnion.2 ⟨e, he, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        fermionSites_subset_quarkSites i hei⟩⟩
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ ↦
      hF.norm_fermionCoupling_le' hUl rk hβ ht i).trans ?_
    rw [nsmul_eq_mul]
    have h4 : ((Finset.univ.filter fun i ↦ ∃ e ∈ S, (.inl e : TorusSite dim L) ∈
        fermionSites (hypercubicSquares L dim) i).card : ℝ) ≤ ℓ * (12 * dim ^ 2) := by
      exact_mod_cast h3
    refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans (le_of_eq (by ring))
  -- the electric energy of the string
  have h3 : ∀ e ∈ S, a * C A * (1 - K * (θ / (a * C A))) ≤
      ∑' k, a * C (k (.inl e)).1.1 * ‖Φ k‖ ^ 2 := fun e he ↦ by
    have he' : ∃ k, torusString x₀ ν ℓ k = e := by simpa [S] using he
    have h4 := hΦ.flux 0 le_rfl e A (.inl ⟨rfl, he'⟩)
    simp only [propagator_zero, mul_zero, zero_mul, add_zero] at h4
    set B := {z : TorusSite dim L → (Σ J, d J × d J) × Finset n | (z (.inl e)).1.1 ≠ A}
    have h5 := FluxTail.hasSum_norm_sq Φ
    rw [hΦ.norm_eq_one, one_pow] at h5
    have h6 : Summable fun k ↦ B.indicator
      (1 : (TorusSite dim L → (Σ J, d J × d J) × Finset n) → ℝ) k * ‖Φ k‖ ^ 2 :=
      .of_nonneg_of_le (fun k ↦ mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        (sq_nonneg _)) (fun k ↦ mul_le_of_le_one_left (sq_nonneg _)
          (Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _)) h5.summable
    have h7 : 0 ≤ a * C A := mul_nonneg ha (hC A)
    have h8 := ((h5.sub h6.hasSum).mul_left (a * C A))
    refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left h4 1) h7) ?_
    refine hasSum_le (fun k ↦ ?_) h8 (Summable.hasSum ?_)
    · by_cases hk : k ∈ B
      · rw [Set.indicator_of_mem hk, Pi.one_apply, one_mul, sub_self, mul_zero]
        exact mul_nonneg (mul_nonneg ha (hC _)) (sq_nonneg _)
      · rw [Set.indicator_of_notMem hk, zero_mul, sub_zero, show (k (.inl e)).1.1 = A from
          not_not.1 hk]
    · refine .of_nonneg_of_le (fun k ↦ mul_nonneg (mul_nonneg ha (hC _))
        (sq_nonneg _)) (fun k ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) hd
      exact (Finset.single_le_sum (f := fun e ↦ a * C (k (.inl e)).1.1)
        (fun e _ ↦ mul_nonneg ha (hC _)) (Finset.mem_univ e)).trans
          (le_add_of_nonneg_right (Finset.sum_nonneg fun v _ ↦ mul_nonneg hM (hq _ _)))
  have h4 := Finset.card_nsmul_le_sum S _ _ h3
  rw [nsmul_eq_mul, hS] at h4
  have h5 : E₀ + ℓ * (a * C A * (1 - K * (θ / (a * C A))) -
      48 * dim ^ 2 * Fintype.card n * θ) =
      E₀ + ℓ * (a * C A * (1 - K * (θ / (a * C A)))) -
        2 * (ℓ * (24 * dim ^ 2 * Fintype.card n * θ)) := by ring
  rw [h5]
  refine sub_le_sub (add_le_add_right h4 E₀) (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  convert h2

end Torus

/-- **The state with two screened charges on the torus.** There is a lower bound `E₁` of the
energies of the states with idle factors in their idle states, and for all vertices `x ≠ Y` there
is a unit vector `Ψ` in the sector of static charges in the fundamental representation at `x` and
its conjugate at `Y`, whose energy is at most `E₁ + 2 M + 2 a C_F + (16 D N + 1) θ`. -/
theorem exists_screened_state_torus {N dim L : ℕ} [NeZero L] (hN : 2 ≤ N) (hdim : 0 < dim)
    (hL : 1 < L)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    {μ : Measure (specialUnitaryGroup (Fin N) ℂ)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure]
    {ι : Type} {d : ι → Type} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    {R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T)
    {b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin N)))} {C : ι → ℝ}
    {o : Σ J, d J × d J} {A : ι}
    (hlb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem T b
      (fun k ↦ C k.1) o (fundamentalCasimir (Fin N)))
    (φ : (mulVecRepresentation (specialUnitaryHom (Fin N))).Equiv
      (mulVecRepresentation (R.rep A)))
    {a M θ : ℝ} {t : (Fin dim → ZMod L) × Fin dim → ℂ}
    {β : (Fin dim → ZMod L) × {μν : Fin dim × Fin dim // μν.1 < μν.2} → ℂ}
    (ha : 0 < a) (hM0 : 0 < M) (hθ0 : 0 < θ)
    (hθ : 160 * Real.exp 1 * dim * N * θ ≤ a * fundamentalCasimir (Fin N))
    (hθM : 160 * Real.exp 1 * dim * N * θ ≤ M) (ht : ∀ e, ‖t e‖ ≤ θ) (hβ : ∀ p, ‖β p‖ ≤ θ)
    {f : (Fin dim → ZMod L) → Bool} (hf : ∀ y i, f (y + Pi.single i 1) = !f y)
    (rk : (Fin dim → ZMod L) ↪ ℕ) :
    ∃ E₁ : ℝ, IsFormBound
      (idleStates (Fin dim → ZMod L) ((Fin dim → ZMod L) × Fin dim) (Fin N) o)
      (torusEnergy (Fin N) C f a M) (∑ i, quarkTerm b (hypercubicTorus L dim)
        (hypercubicSquares L dim) β t rk i) E₁ ∧
      ∀ x Y : Fin dim → ZMod L, x ≠ Y → ∃ (u u' : d A → ℂ)
        (Ψ : ConfigL2 (TorusSite dim L) ((Σ J, d J × d J) × Finset (Fin N))),
        u ≠ 0 ∧ u' ≠ 0 ∧
        IsChargePair R b (FermionFock.basis (Fin N)) (hypercubicTorus L dim)
          (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) A x Y u u' Ψ ∧
        ‖Ψ‖ = 1 ∧ (∀ z, Ψ z ≠ 0 → ∀ s, z ∈ idleSet o ∅ s) ∧ (Function.support Ψ).Finite ∧
        energyForm (torusEnergy (Fin N) C f a M) (∑ i, quarkTerm b (hypercubicTorus L dim)
          (hypercubicSquares L dim) β t rk i) Ψ ≤
          E₁ + 2 * M + 2 * (a * fundamentalCasimir (Fin N)) + (16 * dim * N + 1) * θ := by
  classical
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  have : Fact (1 < L) := ⟨hL⟩
  have hgap := hasLinkGap_specialUnitary hT
  have hCF := hT.sum_mul_self_eq_fundamentalCasimir
  set c := fundamentalCasimir (Fin N) with hc
  have hc0 : 0 < c := hgap.pos
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hUl := isUnitaryLink_linkU continuous_specialUnitaryHom specialUnitaryHom_mem μ
    hT hlb.haarInner_eq hgap.pos hlb.casimir_eq
      fun i j ↦ ⟨coeff_mem_casimirCutoff hCF i j, coeffInv_mem_casimirCutoff hCF i j⟩
  have hac : 0 < a * c := mul_pos ha hc0
  have hweak : 80 * Real.exp 1 * (2 * dim : ℕ) * (N * θ) ≤ min (a * c) M := by
    have h1 : 80 * Real.exp 1 * (2 * dim : ℕ) * (N * θ) = 160 * Real.exp 1 * dim * N * θ := by
      push_cast; ring
    rw [h1]
    exact le_min hθ hθM
  -- the state with two screened charges
  have hmass := abs_fillingMass f hM0.le
  obtain ⟨E₀, hE₀, hfam⟩ := exists_screened_family (Λ := hypercubicTorus L dim)
    (plaq := hypercubicSquares L dim) (β := β) (t := t) (m := fillingMass f M) hT
    (fun g ↦ (mem_specialUnitaryGroup_iff.1 g.property).2) (a₀ := a) (Δ := min (a * c) M)
    (v := N * θ) (q := 2 * (dim - 1)) (z := 2 * dim) hlb hgap hUl
    (lt_min hac hM0) (min_le_left _ _) (fun v ↦ (min_le_right _ _).trans (hmass v).ge)
    (by positivity)
    (fun p ↦ by rw [Fintype.card_fin]; exact mul_le_mul_of_nonneg_left (hβ p) hN0.le)
    (fun e ↦ by rw [Fintype.card_fin]; exact mul_le_mul_of_nonneg_left (ht e) hN0.le)
    length_hypercubicSquares_le card_filter_mem_links_hypercubicSquares_le
    card_filter_incident_hypercubicTorus_le (by omega) hweak hCF
    (fun i ↦ (mem_lieAlgebra_specialUnitary _).1 (T i).property) rk
  set W := ∑ i, quarkTerm (n := Fin N) b (hypercubicTorus L dim) (hypercubicSquares L dim) β t rk i
    with hW
  set e₀ : ℝ := ∑ v, if f v then M * Fintype.card (Fin N) else 0 with he₀
  have hbare : torusEnergy (d := d) (Fin N) C f a M = fun z ↦
      MatterLattice.latticeEnergy (fun k ↦ C k.1) (fun _ ↦ a)
        (fun v ν ↦ fillingMass f M v * ν.card) z + e₀ := funext (torusEnergy_eq f a M)
  have hbound : IsFormBound
      (idleStates (Fin dim → ZMod L) ((Fin dim → ZMod L) × Fin dim) (Fin N) o)
      (torusEnergy (Fin N) C f a M) W (E₀ + e₀) := fun y hy hyd ↦ by
    rw [hbare] at hyd ⊢
    have h1 : Summable fun z ↦ MatterLattice.latticeEnergy (fun k ↦ C k.1) (fun _ ↦ a)
        (fun v ν ↦ fillingMass f M v * ν.card) z * ‖y z‖ ^ 2 := by
      refine (hyd.sub ((FluxTail.hasSum_norm_sq y).summable.mul_left e₀)).congr fun z ↦ ?_
      ring
    rw [energyForm_add_const e₀ h1, add_mul]
    exact add_le_add_left (hE₀ y hy h1) _
  refine ⟨E₀ + e₀, hbound, fun x Y hxY ↦ ?_⟩
  obtain ⟨x', hx', ⟨p₁, hp₁, hp₁'⟩, -⟩ := exists_torus_path hdim hf Y true
  obtain ⟨y', hy', -, p₂, hp₂, hp₂'⟩ := exists_torus_path hdim hf x false
  obtain ⟨Ψ, hΨcov, hΨidle, hΨfin, hΨ0, hΨE⟩ := hfam (x := Y) (y := x) (x' := x') (y' := y')
    (by rw [fillingMass, hx']; simpa using hM0) (by rw [fillingMass, hy']; simpa using hM0)
    p₁ hp₁ p₂ hp₂ hθ0
  obtain ⟨k, hk0, hkE⟩ := exists_energyForm_le hΨ0 hΨE
  have hsingle : ∀ i : Fin N, φ.toLinearEquiv (Pi.single i 1) ≠ 0 := fun i h0 ↦ by
    have h1 := φ.toLinearEquiv.injective (h0.trans (map_zero φ.toLinearEquiv).symm)
    have h2 := congrFun h1 i
    rw [Pi.single_eq_same] at h2
    exact one_ne_zero h2
  -- the energy of the screened state
  have hp : (p₁.length : ℝ) + p₂.length ≤ 2 := by
    have : p₁.length + p₂.length ≤ 2 := by omega
    exact_mod_cast this
  have hcost := hoppingCost_torus_le N hθ0.le ht x' y'
  have hE1 : energyForm (torusEnergy (Fin N) C f a M) W (Ψ k) ≤
      (E₀ + e₀ + (2 * M + 2 * (a * c)) + (16 * dim * N + 1) * θ) * ‖Ψ k‖ ^ 2 := by
    rw [hbare, energyForm_add_const e₀ (summable_diag (hΨfin k) _)]
    have h1 : a * c * ((p₁.length : ℝ) + p₂.length) ≤ a * c * 2 :=
      mul_le_mul_of_nonneg_left hp hac.le
    rw [hmass, hmass, Fintype.card_fin] at hkE
    have h3 : ∀ q : ℝ, q ≤ 8 * dim * N * θ →
        E₀ + (M + M + a * c * ((p₁.length : ℝ) + p₂.length) + 2 * q) + θ ≤
          E₀ + (2 * M + 2 * (a * c)) + (16 * dim * N + 1) * θ := fun q hq ↦ by linarith
    have h2 := hkE.trans (mul_le_mul_of_nonneg_right (h3 _ (by convert hcost)) (sq_nonneg _))
    linarith
  have hn : ‖Ψ k‖ ≠ 0 := norm_ne_zero_iff.2 hk0
  refine ⟨_, _, ((‖Ψ k‖⁻¹ : ℝ) : ℂ) • Ψ k, hsingle k.2, star_ne_zero.2 (hsingle k.1),
    ?_, ?_, fun z hz ↦ ?_, ?_, ?_⟩
  · have h1 := isChargePair_of_covariant (R := R) (A := A) specialUnitaryHom_mem φ
      hxY hΨcov k
    exact (chargePairSpace R b (FermionFock.basis (Fin N)) (hypercubicTorus L dim)
      (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) A x Y _ _).smul_mem _ h1
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  · rw [lp.coeFn_smul, Pi.smul_apply] at hz
    exact mem_idleStates_iff.1 (hΨidle k) z (right_ne_zero_of_smul hz)
  · refine (hΨfin k).subset fun z hz h0 ↦ hz ?_
    rw [lp.coeFn_smul, Pi.smul_apply, h0, smul_zero]
  · refine (energy_smul _ _ _ _).trans_le ?_
    have h2 := mul_le_mul_of_nonneg_left hE1 (sq_nonneg ‖Ψ k‖⁻¹)
    refine h2.trans (le_of_eq ?_)
    field_simp
    ring

/-- **A metastable string in every space dimension.** Let `N ≥ 2` and `D ≥ 1`, and let `R` be a
complete family of irreducible unitary representations of `SU(N)`. There are the representation
basis `b` of the states of a link, which diagonalizes the electric energy, a label `A` of the
fundamental representation, and constants `x₀, c > 0`, `v, K ≥ 0` and `K₁`, with the following
property.

Consider the torus `(ℤ/L)^D` and one species of staggered fermions, with the Hamiltonian

`H = a ∑_e E_e² + M ∑_v n_v + ∑_e (t_e ψ† U_e ψ + h.c.) + ∑_p (β_p tr U_p + h.c.)`,
`|t_e|, |β_p| ≤ θ`,

where `n_v` is the number of quarks at `v`: in the state without quarks neighbouring vertices are
one full and one empty, so `L` is even. Let `0 < θ ≤ x₀ a C_F` and `θ ≤ x₀ M`, and let
`0 < ℓ < L / 2`. Then there are colour vectors `u`, `u'` of static charges at `x` and `x + ℓ e_ν` in
the fundamental representation and its conjugate, and two unit vectors `Φ` and `Ψ` in their sector,
such that

* `Φ` is a **metastable straight string** (`LGT.YangMills.IsMetastableString`): it is close to the
  bare straight string, and for all times `s ≥ 0` the mean number of quarks at every vertex, and the
  probability that a link has another representation than in the straight string, are at most
  `K (θ / (a C_F) + θ s (1 + v θ s)^D e^{-c min(M / (a C_F), a C_F / θ)})`;
* **`Ψ` has less energy if the string is long**:
  `⟨Ψ, H Ψ⟩ ≤ ⟨Φ, H Φ⟩ - (ℓ (a C_F - K₁ θ) - 2 M - 2 a C_F - K₁ θ)`.

The constants depend on `N` and `D` only, not on `ℓ`, `L`, `a`, `M` or `θ`, and there is no
cutoff of the electric field. So for `ℓ (a C_F - K₁ θ) > 2 M + 2 a C_F + K₁ θ` the string is not the
lowest state with its static charges, and it nevertheless keeps its form for a time that is
exponentially long in `min (M / (a C_F), a C_F / θ)`.

`Ψ` is a state in which the static charges are screened by a hole and a fermion at their vertices or
beside them. A quench from the bare string is not covered. The theorem does not say that the string
breaks later, or what the lowest state is, and the constants are not computed. The hypothesis
`hHs` always holds, by `LGT.YangMills.isSelfAdjoint_sum_quarkTerm`. -/
theorem exists_metastable_string_torus {N dim : ℕ} (hN : 2 ≤ N) (hdim : 0 < dim)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure]
    {ι : Type} {d : ι → Type} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin N)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (A : ι), IsIrrepBasis R b ∧
      IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem T b
        (fun k ↦ C k.1) o (fundamentalCasimir (Fin N)) ∧
      Nonempty ((mulVecRepresentation (specialUnitaryHom (Fin N))).Equiv
        (mulVecRepresentation (R.rep A))) ∧ C A = fundamentalCasimir (Fin N) ∧
      ∃ x₀ c v K K₁ : ℝ, 0 < x₀ ∧ 0 < c ∧ 0 ≤ v ∧ 0 ≤ K ∧ ∀ {L ℓ : ℕ} [NeZero L] {a M θ : ℝ}
        {t : (Fin dim → ZMod L) × Fin dim → ℂ}
        {β : (Fin dim → ZMod L) × {μν : Fin dim × Fin dim // μν.1 < μν.2} → ℂ},
        0 < ℓ → 2 * ℓ < L → 0 < a → 0 < θ → θ ≤ x₀ * (a * fundamentalCasimir (Fin N)) →
        θ ≤ x₀ * M → (∀ e, ‖t e‖ ≤ θ) → (∀ p, ‖β p‖ ≤ θ) →
        ∀ (f : (Fin dim → ZMod L) → Bool), (∀ y i, f (y + Pi.single i 1) = !f y) →
        ∀ (rk : (Fin dim → ZMod L) ↪ ℕ) (x : Fin dim → ZMod L) (ν : Fin dim)
          (hHs : IsSelfAdjoint (∑ i, quarkTerm (n := Fin N) b (hypercubicTorus L dim)
            (hypercubicSquares L dim) β t rk i)),
          ∃ (u u' : d A → ℂ)
            (Φ Ψ : ConfigL2 (TorusSite dim L) ((Σ J, d J × d J) × Finset (Fin N))),
            u ≠ 0 ∧ u' ≠ 0 ∧
            IsMetastableString R b C o A f rk x ν ℓ u u' a M θ (v * θ) c K hHs Φ ∧
            IsChargePair R b (FermionFock.basis (Fin N)) (hypercubicTorus L dim)
              (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) A x
              (x + Pi.single ν (ℓ : ZMod L)) u u' Ψ ∧
            ‖Ψ‖ = 1 ∧ (∀ z, Ψ z ≠ 0 → ∀ s, z ∈ idleSet o ∅ s) ∧ (Function.support Ψ).Finite ∧
            energyForm (torusEnergy (Fin N) C f a M) (∑ i, quarkTerm b (hypercubicTorus L dim)
                (hypercubicSquares L dim) β t rk i) Ψ ≤
              energyForm (torusEnergy (Fin N) C f a M) (∑ i, quarkTerm b (hypercubicTorus L dim)
                (hypercubicSquares L dim) β t rk i) Φ -
                (ℓ * (a * fundamentalCasimir (Fin N) - K₁ * θ) - 2 * M -
                  2 * (a * fundamentalCasimir (Fin N)) - K₁ * θ) := by
  classical
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  have hgap := hasLinkGap_specialUnitary hT
  have hCF := hT.sum_mul_self_eq_fundamentalCasimir
  obtain ⟨b, C, o, A, hb, hlb, ⟨φ⟩, hCA, x₀, c₀, v, K, hx₀, hc₀, hv, hK, H⟩ :=
    exists_metastable_string_specialUnitary hN hdim μ R hT
  set c := fundamentalCasimir (Fin N) with hc
  have hc0 : 0 < c := hgap.pos
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hD0 : (0 : ℝ) < dim := by exact_mod_cast hdim
  have hC : ∀ J, 0 ≤ C J := fun J ↦ by
    obtain ⟨α⟩ := nonempty_of_isIrreducible _ (R.irreducible J)
    by_cases h : (⟨J, α, α⟩ : Σ J, d J × d J) = o
    · have h1 := hlb.ev_vacuum
      rw [← h] at h1
      exact h1.ge
    · exact hc0.le.trans (hlb.le_ev _ h)
  have hUl := isUnitaryLink_linkU continuous_specialUnitaryHom specialUnitaryHom_mem μ
    hT hlb.haarInner_eq hgap.pos hlb.casimir_eq
      fun i j ↦ ⟨coeff_mem_casimirCutoff hCF i j, coeffInv_mem_casimirCutoff hCF i j⟩
  refine ⟨b, C, o, A, hb, hlb, ⟨φ⟩, hCA, min x₀ (1 / (160 * Real.exp 1 * dim * N)), c₀, v, K,
    K + 48 * dim ^ 2 * N + 16 * dim * N + 1, lt_min hx₀ (by positivity), hc₀, hv, hK, ?_⟩
  intro L ℓ _ a M θ t β hℓ hℓL ha hθ0 hθ hθM ht hβ f hf rk x ν hHs
  have : Fact (1 < L) := ⟨by omega⟩
  have hac : 0 < a * c := mul_pos ha hc0
  have hle : ∀ {y : ℝ}, θ ≤ min x₀ (1 / (160 * Real.exp 1 * dim * N)) * y → 0 ≤ y →
      160 * Real.exp 1 * dim * N * θ ≤ y := fun h1 hy ↦ by
    have h2 := h1.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hy)
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at h2
    linarith
  have hM0 : 0 < M := by
    by_contra h1
    have h2 : 0 ≤ min x₀ (1 / (160 * Real.exp 1 * dim * N)) := le_min hx₀.le (by positivity)
    exact absurd (hθM.trans (mul_nonpos_of_nonneg_of_nonpos h2 (not_lt.1 h1))) (not_le.2 hθ0)
  set Y : Fin dim → ZMod L := x + Pi.single ν (ℓ : ZMod L) with hY
  have hxY : x ≠ Y := fun h0 ↦ by
    have h1 : (Pi.single ν (ℓ : ZMod L) : Fin dim → ZMod L) = 0 := by
      rw [hY] at h0
      exact (left_eq_add.1 h0)
    have h2 := congrFun h1 ν
    rw [Pi.single_eq_same, Pi.zero_apply] at h2
    have h3 := CharP.natCast_injOn_Iio (ZMod L) L 
      (show ℓ ∈ Set.Iio L from Set.mem_Iio.2 (by omega))
      (show (0 : ℕ) ∈ Set.Iio L from Set.mem_Iio.2 (by omega))
      (by rw [h2, Nat.cast_zero])
    omega
  obtain ⟨E₁, hE₁, hscr⟩ := exists_screened_state_torus (R := R) (A := A) hN hdim (by omega) hT hlb
    φ ha hM0 hθ0 (hle hθ hac.le) (hle hθM hM0.le) ht hβ hf rk
  obtain ⟨u, u', Ψ, hu, hu', hΨ, hΨ1, hΨi, hΨf, hΨE⟩ := hscr x Y hxY
  obtain ⟨Φ, hΦ⟩ := H hℓ hℓL ha hM0.le hθ0
    (hθ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hac.le)) ht hβ f rk x ν hu hu' hHs
  have hlow := hΦ.le_energyForm specialUnitaryHom_mem hUl hC hlb.ev_vacuum hℓL
    (by omega) ha.le hM0.le hθ0.le ht hβ hE₁
  refine ⟨u, u', Φ, Ψ, hu, hu', hΦ, hΨ, hΨ1, hΨi, hΨf, hΨE.trans ?_⟩
  have h3 : a * c * (1 - K * (θ / (a * c))) = a * c - K * θ := by field_simp
  rw [hCA, h3, Fintype.card_fin] at hlow
  have h4 : (0 : ℝ) ≤ ℓ * ((16 * dim * N + 1) * θ) := by positivity
  have h6 : 0 ≤ K * θ := mul_nonneg hK hθ0.le
  have h7 : 0 ≤ 48 * (dim : ℝ) ^ 2 * N * θ := by positivity
  linarith

end YangMills

end LGT

end
