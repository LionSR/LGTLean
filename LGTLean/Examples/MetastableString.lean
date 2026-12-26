/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.ScreenedCharges
import LGTLean.Examples.StringMetastable

/-!
# A metastable string of flux in `SU(N)` on a chain

`LGT.YangMills.exists_metastable_string`: on an open chain with the gauge group `SU(N)`, `N ≥ 2`,
one species of staggered fermions of a mass `M`, strong coupling and no cutoff, there is a state
with a string of flux between two static charges that

* does not break before a time that is exponentially long in `M / (a C_F)`, whatever its length;
* is not the state of the lowest energy with these charges if the string is longer than about
  `2 M / (a C_F)`: a state in the same sector has less energy, and the difference grows with the
  length.

The upper bound of the energy is that of two static charges that are screened by a fermion and a
hole (`LGT.YangMills.MatterSites.exists_screened_family`), and the lower bound for the string is
`LGT.YangMills.MatterSites.IsLongLivedString.le_energyForm`.
-/

open Matrix ManyBody MeasureTheory Module LGT.CompactGroup LGT.FluxTail LGT.LocalCutoff
  LGT.SiteVacuum
open scoped TensorProduct InnerProductSpace lp Kronecker

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem Schwinger

/-! ### Equivalent representations -/

section Equiv

variable {G H k k' : Type*} [Group G] [Fintype k] [DecidableEq k] [Fintype k'] [DecidableEq k']
  [NormedAddCommGroup H] [NormedSpace ℂ H] {U : G → H →L[ℂ] H} {A : G →* Matrix k k ℂ}
  {B : G →* Matrix k' k' ℂ} (φ : (mulVecRepresentation A).Equiv (mulVecRepresentation B))
  {u : k → ℂ} {ψ : H}

theorem mulVec_equiv (g : G) (w : k → ℂ) :
    B g *ᵥ φ.toLinearEquiv w = φ.toLinearEquiv (A g *ᵥ w) :=
  (LinearMap.congr_fun (φ.toIntertwiningMap.isIntertwining' g) w).symm

/-- The transformation law in an equivalent representation. -/
theorem mem_transformsLike_equiv (hψ : ψ ∈ TransformsLike U A u) :
    ψ ∈ TransformsLike U B (φ.toLinearEquiv u) := fun c hc ↦ hψ c (by
  refine φ.toLinearEquiv.injective ?_
  rw [map_zero, ← hc, map_finsuppSum]
  exact Finsupp.sum_congr fun g _ ↦ by rw [map_smul, mulVec_equiv])

theorem conjRep_mulVec_star (g : G) (w : k → ℂ) : conjRep A g *ᵥ star w = star (A g *ᵥ w) := by
  funext i
  simp [Matrix.mulVec, dotProduct, conjRep]

/-- The transformation law of the conjugates of equivalent representations. -/
theorem mem_transformsLike_conjRep_equiv (hψ : ψ ∈ TransformsLike U (conjRep A) (star u)) :
    ψ ∈ TransformsLike U (conjRep B) (star (φ.toLinearEquiv u)) := fun c hc ↦ hψ c (by
  simp only [conjRep_mulVec_star, mulVec_equiv] at hc ⊢
  refine star_injective (φ.toLinearEquiv.injective ?_)
  rw [star_zero, map_zero, ← star_zero, ← hc, Finsupp.sum, Finsupp.sum, star_sum, star_sum, map_sum]
  exact Finset.sum_congr rfl fun g _ ↦ by rw [star_smul, star_smul, star_star, star_star, map_smul])

end Equiv

/-! ### Energies -/

section Energy

variable {X : Type*} {d : X → ℝ} {S : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

theorem energyForm_add_const (e : ℝ) {y : ℓ²(X, ℂ)} (hy : Summable fun x ↦ d x * ‖y x‖ ^ 2) :
    energyForm (fun x ↦ d x + e) S y = energyForm d S y + e * ‖y‖ ^ 2 := by
  have h1 := (hy.hasSum.add ((FluxTail.hasSum_norm_sq y).mul_left e)).tsum_eq
  have h2 : ∑' x, (d x + e) * ‖y x‖ ^ 2 = ∑' x, d x * ‖y x‖ ^ 2 + e * ‖y‖ ^ 2 :=
    (tsum_congr fun x ↦ add_mul _ _ _).trans h1
  rw [energyForm, energyForm, h2]
  ring

/-- One of finitely many vectors has at most the mean energy. -/
theorem exists_energyForm_le {K : Type*} [Fintype K] {Ψ : K → ℓ²(X, ℂ)} {B : ℝ}
    (h0 : 0 < ∑ k, ‖Ψ k‖ ^ 2) (h : ∑ k, energyForm d S (Ψ k) ≤ B * ∑ k, ‖Ψ k‖ ^ 2) :
    ∃ k, Ψ k ≠ 0 ∧ energyForm d S (Ψ k) ≤ B * ‖Ψ k‖ ^ 2 := by
  by_contra! h1
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0.ne'
  have h2 : ∀ k, B * ‖Ψ k‖ ^ 2 ≤ energyForm d S (Ψ k) := fun k ↦ by
    by_cases hk : Ψ k = 0
    · rw [hk]
      simp [energyForm]
    · exact (h1 k hk).le
  have h3 := Finset.sum_lt_sum (fun k (_ : k ∈ Finset.univ) ↦ h2 k)
    ⟨k₀, Finset.mem_univ _, h1 k₀ fun h ↦ hk₀ (by rw [h, norm_zero]; norm_num)⟩
  rw [← Finset.mul_sum] at h3
  exact absurd h (not_le.2 h3)

end Energy

/-! ### The staggered chain -/

section Chain

variable {L : ℕ} {σ : Fin (L + 1) → Bool}

/-- The mass of the fermions at a vertex that is full in the state without quarks is `-M`, and at
the other vertices it is `M`. -/
def staggeredMass (σ : Fin (L + 1) → Bool) (M : ℝ) (v : Fin (L + 1)) : ℝ := if σ v then -M else M

/-- Every vertex is on both sublattices, or beside them. -/
theorem exists_vertex_path (hL : 0 < L) (hσ : ∀ e : Fin L, σ e.succ = !σ e.castSucc)
    (v : Fin (L + 1)) (s : Bool) : ∃ w, σ w = s ∧
      (∃ p : (chain L).Path v w, p.links.card = p.length ∧ p.length ≤ 1) ∧
      ∃ p : (chain L).Path w v, p.links.card = p.length ∧ p.length ≤ 1 := by
  by_cases h : σ v = s
  · exact ⟨v, h, ⟨.nil _, rfl, zero_le_one⟩, .nil _, rfl, zero_le_one⟩
  have hflip : ∀ b : Bool, σ v ≠ s → b = !σ v → b = s := fun b h1 h2 ↦ by
    cases b <;> cases s <;> cases h3 : σ v <;> simp_all
  refine Fin.cases (motive := fun v ↦ σ v ≠ s → (∀ b : Bool, σ v ≠ s → b = !σ v → b = s) →
    ∃ w, σ w = s ∧ (∃ p : (chain L).Path v w, p.links.card = p.length ∧ p.length ≤ 1) ∧
      ∃ p : (chain L).Path w v, p.links.card = p.length ∧ p.length ≤ 1) ?_ ?_ v h hflip
  · intro h hflip
    let e : Fin L := ⟨0, hL⟩
    have he : e.castSucc = 0 := rfl
    rw [← he] at h hflip ⊢
    exact ⟨e.succ, hflip _ h (hσ e),
      ⟨.forward (Λ := chain L) e (.nil _), by simp [Lattice.Path.links, Lattice.Path.length],
        by simp [Lattice.Path.length]⟩,
      .backward (Λ := chain L) e (.nil _), by simp [Lattice.Path.links, Lattice.Path.length],
        by simp [Lattice.Path.length]⟩
  · intro e h hflip
    exact ⟨e.castSucc, hflip _ h (by rw [hσ e, Bool.not_not]),
      ⟨.backward (Λ := chain L) e (.nil _), by simp [Lattice.Path.links, Lattice.Path.length],
        by simp [Lattice.Path.length]⟩,
      .forward (Λ := chain L) e (.nil _), by simp [Lattice.Path.links, Lattice.Path.length],
        by simp [Lattice.Path.length]⟩

/-- A vertex of the chain is on at most two links. -/
theorem card_filter_ends_chain_le (v : Fin (L + 1)) :
    (Finset.univ.filter fun e ↦ v = (chain L).src e ∨ v = (chain L).dst e).card ≤ 2 := by
  refine le_trans (Finset.card_le_card fun e he ↦ ?_)
    (card_filter_mem_hopSites_chain_le (.inr v : Fin L ⊕ Fin (L + 1)))
  rw [Finset.mem_filter] at he ⊢
  exact ⟨he.1, inr_mem_hopSites.2 he.2⟩

/-- The hopping terms at two vertices. -/
theorem hoppingCost_chain_le {n : Type*} [Fintype n] {t : Fin L → ℂ} {θ : ℝ} (hθ : 0 ≤ θ)
    (ht : ∀ e, ‖t e‖ ≤ θ) (v w : Fin (L + 1)) :
    2 * Fintype.card n * ∑ e with (chain L).src e = v ∨ (chain L).dst e = v ∨
      (chain L).src e = w ∨ (chain L).dst e = w, ‖t e‖ ≤ 8 * Fintype.card n * θ := by
  have h1 : (Finset.univ.filter fun e ↦ (chain L).src e = v ∨ (chain L).dst e = v ∨
      (chain L).src e = w ∨ (chain L).dst e = w).card ≤ 4 := by
    refine (Finset.card_le_card (t := (Finset.univ.filter fun e ↦ v = (chain L).src e ∨
      v = (chain L).dst e) ∪ Finset.univ.filter fun e ↦ w = (chain L).src e ∨
        w = (chain L).dst e) fun e he ↦ ?_).trans ((Finset.card_union_le _ _).trans
          (add_le_add (card_filter_ends_chain_le v) (card_filter_ends_chain_le w)))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at he ⊢
    tauto
  have h2 := Finset.sum_le_card_nsmul (Finset.univ.filter fun e ↦ (chain L).src e = v ∨
    (chain L).dst e = v ∨ (chain L).src e = w ∨ (chain L).dst e = w) (fun e ↦ ‖t e‖) θ
      fun e _ ↦ ht e
  rw [nsmul_eq_mul] at h2
  have h3 : ((Finset.univ.filter fun e ↦ (chain L).src e = v ∨ (chain L).dst e = v ∨
      (chain L).src e = w ∨ (chain L).dst e = w).card : ℝ) * θ ≤ 4 * θ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hθ
  calc _ ≤ 2 * (Fintype.card n : ℝ) * (4 * θ) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
    _ = _ := by ring

end Chain

/-! ### The state with two screened charges -/

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  {R : IrrepFamily G d} {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)} {o : Σ J, d J × d J}
  {A : ι} {C : ι → ℝ} {L : ℕ}

/-- **The transformation law of two static charges** gives a state of the sector. -/
theorem isStringState_of_covariant (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (φ : (mulVecRepresentation D).Equiv (mulVecRepresentation (R.rep A))) {x y : ℕ} (hxy : x < y)
    {X Y : Fin (L + 1)} (hX : (X : ℕ) = x) (hY : (Y : ℕ) = y)
    {Ψ : n × n → ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n)}
    (h : ∀ g k, gaugeL2 b (FermionFock.basis n) (chain L) (fun _ ↦ FermionFock.matter D) g (Ψ k) =
      ∑ j, ((D (g Y)⁻¹)ᵀ ⊗ₖ D (g X)) j k • Ψ j) (k : n × n) :
    IsStringState R b (FermionFock.basis n) (fun _ ↦ FermionFock.matter D) A x y
      (φ.toLinearEquiv (Pi.single k.2 1)) (star (φ.toLinearEquiv (Pi.single k.1 1))) (Ψ k) := by
  have hXY : X ≠ Y := fun h ↦ by
    have := congrArg Fin.val h
    omega
  have hone : ∀ w : n → ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset n), ∀ i : n,
      ∑ i', (Pi.single i 1 : n → ℂ) i' • w i' = w i := fun w i ↦ by
    rw [Finset.sum_eq_single i (fun i' _ hi ↦ by rw [Pi.single_eq_of_ne hi, zero_smul])
      fun h ↦ (h (Finset.mem_univ i)).elim, Pi.single_eq_same, one_smul]
  refine ⟨fun v h1 h2 g ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · have h3 : v ≠ X := fun h0 ↦ h1 (by rw [h0, hX])
    have h4 : v ≠ Y := fun h0 ↦ h2 (by rw [h0, hY])
    rw [h, Pi.mulSingle_eq_of_ne h3.symm, Pi.mulSingle_eq_of_ne h4.symm, inv_one, map_one,
      Matrix.transpose_one, Matrix.one_kronecker_one, Finset.sum_eq_single k (fun j _ hj ↦ by
        rw [Matrix.one_apply_ne hj, zero_smul]) fun h ↦ (h (Finset.mem_univ k)).elim,
      Matrix.one_apply_eq, one_smul]
  · obtain rfl : v = X := Fin.ext (hv.trans hX.symm)
    have h3 := sum_smul_mem_transformsLike (A := D) (ψ := fun j ↦ Ψ (k.1, j))
      (U := fun g ↦ gaugeL2 b (FermionFock.basis n) (chain L) (fun _ ↦ FermionFock.matter D)
        (Pi.mulSingle v g)) (fun g j ↦ ?_) (Pi.single k.2 1)
    · rw [hone fun j ↦ Ψ (k.1, j)] at h3
      exact mem_transformsLike_equiv φ h3
    · rw [h, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hXY.symm, inv_one, map_one,
        Matrix.transpose_one, Fintype.sum_prod_type,
        Finset.sum_eq_single k.1 (fun i _ hi ↦ Finset.sum_eq_zero fun j' _ ↦ by
          rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hi, zero_mul, zero_smul])
          fun h ↦ (h (Finset.mem_univ _)).elim]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
  · obtain rfl : v = Y := Fin.ext (hv.trans hY.symm)
    have h3 := sum_smul_mem_transformsLike (A := conjRep D) (ψ := fun i ↦ Ψ (i, k.2))
      (U := fun g ↦ gaugeL2 b (FermionFock.basis n) (chain L) (fun _ ↦ FermionFock.matter D)
        (Pi.mulSingle v g)) (fun g i ↦ ?_) (Pi.single k.1 1)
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

/-- The energies of the string are those of the staggered masses up to a constant. -/
theorem bareEnergy_eq (σ : Fin (L + 1) → Bool) (a M : ℝ)
    (z : Fin L ⊕ Fin (L + 1) → (Σ J, d J × d J) × Finset n) :
    bareEnergy C σ a M z = MatterLattice.latticeEnergy (fun k ↦ C k.1) (fun _ ↦ a)
      (fun v ν ↦ staggeredMass σ M v * ν.card) z +
        ∑ v, if σ v then M * Fintype.card n else 0 := by
  rw [bareEnergy, MatterLattice.latticeEnergy, MatterLattice.latticeEnergy, add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [quarkDefect, staggeredMass]
  split_ifs <;> ring

end MatterSites

open MatterSites RepFunctions GaugeSystem Schwinger

/-- **A metastable string.** Let `N ≥ 2`, and let `R` be a complete family of irreducible unitary
representations of `SU(N)`. There are the representation basis `b` of the states of a link, which
diagonalizes the electric energy, a label `A` of the fundamental representation, and constants
`x₀ > 0`, `K ≥ 0` and `K₁`, with the following property.

Consider the open chain with `L` links and one species of staggered fermions with the Hamiltonian

`H = a ∑_e E_e² + M ∑_v n_v + ∑_e (t_e ψ†_e U_e ψ_{e+1} + h.c.)`,   `|t_e| ≤ θ`,

where `n_v` is the number of quarks at `v`: the vertices are full and empty in turn in the state
without quarks. Let `0 < θ ≤ x₀ a C_F` and `M ≥ a C_F / 4`, and let `x < y ≤ L`. Then there are
colour vectors `u`, `u'` of static charges at `x` and `y` in the fundamental representation and its
conjugate, and two unit vectors `Φ` and `Ψ` in their sector, such that

* `Φ` is a **long-lived string** (`LGT.YangMills.MatterSites.IsLongLivedString`): for all times
  `s ≥ 0` the mean number of quarks at every vertex, and the probability that a link has another
  representation than in the bare string, are at most
  `K (θ / (a C_F) + θ s (1 + θ s) e^{-2 M / (3 a C_F)})`;
* **`Ψ` has less energy if the string is long**:
  `⟨Ψ, H Ψ⟩ ≤ ⟨Φ, H Φ⟩ - ((y - x) (a C_F - K₁ θ) - 2 M - 2 a C_F - K₁ θ)`.

The constants depend on `N` only, not on the length `y - x` of the string, on `L`, `a`, `M` or `θ`,
and there is no cutoff of the electric field. So for `(y - x) (a C_F - K₁ θ) > 2 M + 2 a C_F + K₁ θ`
the string is not the lowest state with its static charges, and it nevertheless does not break
before a time that is exponentially long in `M / (a C_F)`.

`Ψ` is a state in which the static charges are screened by a hole and a fermion at their vertices or
beside them. The initial state is `Φ`, which is an eigenvector of `H` up to exponentially small
local terms (`LGT.YangMills.MatterSites.exists_dressed_string`); a quench from the bare string
is not covered. The theorem does not say that the string breaks later, or what the lowest state is,
and the constants are not computed. -/
theorem exists_metastable_string {N : ℕ} (hN : 2 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure]
    {ι : Type} {d : ι → Type} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin N)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (A : ι), IsIrrepBasis R b ∧
      IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b
        (fun k ↦ C k.1) o (fundamentalCasimir (Fin N)) ∧
      Nonempty ((mulVecRepresentation (specialUnitaryHom (Fin N))).Equiv
        (mulVecRepresentation (R.rep A))) ∧
      ∃ x₀ K K₁ : ℝ, 0 < x₀ ∧ 0 ≤ K ∧ ∀ {L x y : ℕ} {a M θ : ℝ} {t : Fin L → ℂ},
        IsStringCoupling L x y a M θ (fundamentalCasimir (Fin N)) t → 0 < θ →
        θ ≤ x₀ * (a * fundamentalCasimir (Fin N)) → ∀ (σ : Fin (L + 1) → Bool),
        (∀ e : Fin L, σ e.succ = !σ e.castSucc) → ∀ (r : Fin (L + 1) ↪ ℕ)
        (hHs : IsSelfAdjoint (∑ e, stringHop (n := Fin N) b t r e)),
        ∃ (u u' : d A → ℂ)
          (Φ Ψ : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset (Fin N))),
          u ≠ 0 ∧ u' ≠ 0 ∧
          IsStringState R b (FermionFock.basis (Fin N))
            (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) A x y u u' Φ ∧
          IsLongLivedString b C σ o A x y a M θ (fundamentalCasimir (Fin N)) K t r hHs Φ ∧
          IsStringState R b (FermionFock.basis (Fin N))
            (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) A x y u u' Ψ ∧
          ‖Ψ‖ = 1 ∧ Ψ ∈ idleSpace b L o ∧ (Function.support Ψ).Finite ∧
          energyForm (bareEnergy C σ a M) (∑ e, stringHop b t r e) Ψ ≤
            energyForm (bareEnergy C σ a M) (∑ e, stringHop b t r e) Φ -
              ((y - x : ℕ) * (a * fundamentalCasimir (Fin N) - K₁ * θ) - 2 * M -
                2 * (a * fundamentalCasimir (Fin N)) - K₁ * θ) := by
  classical
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  have hgap := hasLinkGap_specialUnitary hT
  have hCF := hT.sum_mul_self_eq_fundamentalCasimir
  obtain ⟨b, C, o, A, hb, hlb, ⟨φ⟩, hCA, x₀, K, hx₀, hK, H⟩ :=
    exists_isLongLivedString_specialUnitary hN μ R hT
  set c := fundamentalCasimir (Fin N) with hc
  have hc0 : 0 < c := hgap.pos
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hC : ∀ J, 0 ≤ C J := fun J ↦ by
    obtain ⟨α⟩ := nonempty_of_isIrreducible _ (R.irreducible J)
    by_cases h : (⟨J, α, α⟩ : Σ J, d J × d J) = o
    · have h1 := hlb.ev_vacuum
      rw [← h] at h1
      exact h1.ge
    · exact hc0.le.trans (hlb.le_ev _ h)
  have hUl := isUnitaryLink_linkU continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup μ
    hT hlb.haarInner_eq hgap.pos hlb.casimir_eq
      fun i j ↦ ⟨coeff_mem_casimirCutoff hCF i j, coeffInv_mem_casimirCutoff hCF i j⟩
  refine ⟨b, C, o, A, hb, hlb, ⟨φ⟩, min x₀ (1 / (640 * Real.exp 1 * N)), K, K + 21 * N,
    lt_min hx₀ (by positivity), hK, ?_⟩
  intro L x y a M θ t h hθ0 hθ σ hσ r hHs
  have ha := h.coupling_pos
  have hac : 0 < a * c := mul_pos ha hc0
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) h.le_mass
  have hL : 0 < L := by have := h.lt; have := h.le; omega
  have hθ1 : 640 * Real.exp 1 * N * θ ≤ a * c := by
    have h1 := hθ.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hac.le)
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at h1
    linarith
  have hweak : 80 * Real.exp 1 * (2 : ℕ) * (N * θ) ≤ min (a * c) M := by
    have h1 : 80 * Real.exp 1 * (2 : ℕ) * (N * θ) = 640 * Real.exp 1 * N * θ / 4 := by
      push_cast; ring
    have h2 : a * c / 4 ≤ a * c := by linarith
    rw [h1]
    exact le_min (by linarith) (by linarith [h.le_mass])
  let X : Fin (L + 1) := ⟨x, by have := h.lt; have := h.le; omega⟩
  let Y : Fin (L + 1) := ⟨y, by have := h.le; omega⟩
  -- the state with two screened charges
  have hmass : ∀ v, |staggeredMass σ M v| = M := fun v ↦ by
    rw [staggeredMass]
    split_ifs
    · rw [abs_neg, abs_of_pos hM0]
    · exact abs_of_pos hM0
  obtain ⟨E₀, hE₀, hfam⟩ := exists_screened_family (Λ := chain L) (P := Empty)
    (plaq := fun p ↦ p.elim) (β := fun p ↦ p.elim) (t := t) (m := staggeredMass σ M) hT
    (fun g ↦ g.2.2) (a₀ := a) (Δ := min (a * c) M) (v := N * θ) (q := 0) (z := 2) hlb hgap hUl
    (lt_min hac hM0) (min_le_left _ _) (fun v ↦ (min_le_right _ _).trans (hmass v).ge)
    (by positivity) (fun p ↦ p.elim)
    (fun e ↦ by rw [Fintype.card_fin]; exact mul_le_mul_of_nonneg_left (h.hop e) hN0.le)
    (fun p ↦ p.elim) (fun e ↦ by simp) (fun v ↦ card_filter_ends_chain_le v) (by norm_num)
    hweak hCF
    (fun i ↦ (mem_lieAlgebra_specialUnitary _).1 (T i).property) r
  obtain ⟨x', hx', ⟨p₁, hp₁, hp₁'⟩, -⟩ := exists_vertex_path hL hσ Y true
  obtain ⟨y', hy', -, p₂, hp₂, hp₂'⟩ := exists_vertex_path hL hσ X false
  obtain ⟨Ψ, hΨcov, hΨidle, hΨfin, hΨ0, hΨE⟩ := hfam (x := Y) (y := X) (x' := x') (y' := y')
    (by rw [staggeredMass, hx']; simpa using hM0) (by rw [staggeredMass, hy']; simpa using hM0)
    p₁ hp₁ p₂ hp₂ hθ0
  obtain ⟨k, hk0, hkE⟩ := exists_energyForm_le hΨ0 hΨE
  have hsingle : ∀ i : Fin N, φ.toLinearEquiv (Pi.single i 1) ≠ 0 := fun i h0 ↦ by
    have h1 := φ.toLinearEquiv.injective (h0.trans (map_zero φ.toLinearEquiv).symm)
    have h2 := congrFun h1 i
    rw [Pi.single_eq_same] at h2
    exact one_ne_zero h2
  -- the string
  obtain ⟨Φ, hΦs, hΦ⟩ := H h hθ0
    (hθ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hac.le)) σ r (hsingle k.2)
    (star_ne_zero.2 (hsingle k.1)) hHs
  have hsum : ∑ i : Empty ⊕ Fin L, quarkTerm b (chain L) (fun p : Empty ↦ p.elim)
      (fun p ↦ p.elim) t r i = ∑ e, stringHop (n := Fin N) b t r e := by
    rw [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    rfl
  rw [hsum] at hE₀ hkE
  set e₀ : ℝ := ∑ v, if σ v then M * Fintype.card (Fin N) else 0 with he₀
  have hbare : bareEnergy (n := Fin N) (d := d) C σ a M = fun z ↦
      MatterLattice.latticeEnergy (fun k ↦ C k.1) (fun _ ↦ a)
        (fun v ν ↦ staggeredMass σ M v * ν.card) z + e₀ := funext (bareEnergy_eq σ a M)
  have hidle : ∀ y : ConfigL2 (Fin L ⊕ Fin (L + 1)) ((Σ J, d J × d J) × Finset (Fin N)),
      y ∈ idleSpace b L o → y ∈ idleStates (Fin (L + 1)) (Fin L) (Fin N) o := fun y hy z hz ↦ by
    obtain ⟨h1, h2⟩ := idle_of_mem_idleSpace hy hz
    refine ⟨(fun v ↦ (z (.inr v)).2, fun e ↦ (z (.inl e)).1), funext fun s ↦ ?_⟩
    rcases s with e | v
    · exact Prod.ext rfl (h1 e).symm
    · exact Prod.ext (h2 v).symm rfl
  have hbound : IsFormBound (idleSpace b L o : Set _) (bareEnergy (n := Fin N) C σ a M)
      (∑ e, stringHop b t r e) (E₀ + e₀) := fun y hy hyd ↦ by
    rw [hbare] at hyd ⊢
    have h1 : Summable fun z ↦ MatterLattice.latticeEnergy (fun k ↦ C k.1) (fun _ ↦ a)
        (fun v ν ↦ staggeredMass σ M v * ν.card) z * ‖y z‖ ^ 2 := by
      refine (hyd.sub ((FluxTail.hasSum_norm_sq y).summable.mul_left e₀)).congr fun z ↦ ?_
      ring
    rw [energyForm_add_const e₀ h1, add_mul]
    exact add_le_add_left (hE₀ y (hidle y hy) h1) _
  have hlow := hΦ.le_energyForm specialUnitaryHom_mem_unitaryGroup hUl hC hlb.ev_vacuum h hbound
  -- the energy of the screened state
  have hp : (p₁.length : ℝ) + p₂.length ≤ 2 := by
    have : p₁.length + p₂.length ≤ 2 := by omega
    exact_mod_cast this
  have hcost := hoppingCost_chain_le (n := Fin N) hθ0.le h.hop x' y'
  have hE1 : energyForm (bareEnergy C σ a M) (∑ e, stringHop b t r e) (Ψ k) ≤
      (E₀ + e₀ + (2 * M + 2 * (a * c)) + (16 * N + 1) * θ) * ‖Ψ k‖ ^ 2 := by
    rw [hbare, energyForm_add_const e₀ (summable_diag (hΨfin k) _)]
    have h1 : a * c * ((p₁.length : ℝ) + p₂.length) ≤ a * c * 2 :=
      mul_le_mul_of_nonneg_left hp hac.le
    rw [hmass, hmass] at hkE
    rw [Fintype.card_fin] at hcost
    have h2 : E₀ + (M + M + a * c * (p₁.length + p₂.length) + 2 * (2 * (Fintype.card (Fin N) : ℝ) *
        ∑ e with (chain L).src e = x' ∨ (chain L).dst e = x' ∨ (chain L).src e = y' ∨
          (chain L).dst e = y', ‖t e‖)) + θ ≤
        E₀ + (2 * M + 2 * (a * c)) + (16 * N + 1) * θ := by
      rw [Fintype.card_fin]
      linarith
    refine (add_le_add_left (hkE.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))) _).trans
      (le_of_eq (by ring))
  have hn : ‖Ψ k‖ ≠ 0 := norm_ne_zero_iff.2 hk0
  refine ⟨_, _, Φ, ((‖Ψ k‖⁻¹ : ℝ) : ℂ) • Ψ k, hsingle k.2, star_ne_zero.2 (hsingle k.1), hΦs, hΦ,
    ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := isStringState_of_covariant (R := R) (A := A) specialUnitaryHom_mem_unitaryGroup φ
      h.lt (X := X) (Y := Y) rfl rfl hΨcov k
    exact (stringSector R b (FermionFock.basis (Fin N))
      (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) x y _ _).smul_mem _ h1
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  · refine Submodule.smul_mem _ _ (mem_idleSpace fun z hz ↦ ?_)
    obtain ⟨q, rfl⟩ := hΨidle k z hz
    exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  · refine (hΨfin k).subset fun z hz h0 ↦ hz ?_
    rw [lp.coeFn_smul, Pi.smul_apply, h0, smul_zero]
  · have h1 : energyForm (bareEnergy C σ a M) (∑ e, stringHop b t r e)
        (((‖Ψ k‖⁻¹ : ℝ) : ℂ) • Ψ k) ≤ E₀ + e₀ + (2 * M + 2 * (a * c)) + (16 * N + 1) * θ := by
      refine (energy_smul _ _ _ _).trans_le ?_
      have h2 := mul_le_mul_of_nonneg_left hE1 (sq_nonneg ‖Ψ k‖⁻¹)
      refine h2.trans (le_of_eq ?_)
      field_simp
    have h3 : a * c * (1 - K * (θ / (a * c))) = a * c - K * θ := by field_simp
    rw [hCA, h3, Fintype.card_fin] at hlow
    have h4 : (0 : ℝ) ≤ (y - x : ℕ) * (17 * N * θ) := by positivity
    have h5 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have h6 : 0 ≤ K * θ := mul_nonneg hK hθ0.le
    have h7 : θ ≤ N * θ := le_mul_of_one_le_left hθ0.le h5
    refine h1.trans ?_
    linarith

end YangMills

end LGT

end
