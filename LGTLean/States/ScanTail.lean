/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.ScanBounds

/-!
# The spectrum of the target for a vector with local terms

The scan of a collar selects typical eigenvectors of the state on the target. Their weight is at
least one half (`LGT.AreaLawInterface.typical_bounds`) if the tail of the surprisal is at most one
half, for the width `n^{3/5}`. Here this is proved for a vector with local terms whose data near the
region are at most powers of `log n`, at large scales. So the bundle
`LGT.AreaLawInterface.ScanTerms` needs the terms and the bounds of their data only.

*Proof.* The terms `far` act outside `S₀` and do not cross the cut of the target. So the budget of
the cut is that of the terms near the region (`LGT.ProductTerms.cutLogBudget_le`). The cut has at
most `4 n` edges, and the budget is at most `n` times a power of `log n`.

## Main results

* `LGT.AreaLawInterface.LocalTerms.surprisalTail_le` — the tail of the surprisal on a region inside
  `S₀`.
* `LGT.AreaLawInterface.eventually_nonempty_scanTerms` — **the terms of the scan** from local terms.
* `LGT.AreaLawInterface.truncatedLocalTerms` — the local terms of a family of truncated constraints.

The statements mention no gauge theory and belong in TNLean.
-/

open Matrix ManyBody Filter LGT.ProductTerms
open TNLean.PEPS.AreaLaw TNLean.PEPS.AreaLaw.Scan
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace AreaLawInterface

variable {Λ : Finset (ℤ × ℤ)} {q : ↥Λ → ℕ} {Ψ : EuclideanSpace ℂ (∀ v, Fin (q v))}
  {S₀ : Finset ↥Λ} {r₀ : ℕ} {κ κ' : Type} [Fintype κ] [Fintype κ'] {e g : ℝ}

/-- **The tail of the surprisal** of the state on a region `Q ⊆ S₀`, with the budget of the terms
near `S₀`. -/
theorem LocalTerms.surprisalTail_le (t : LocalTerms Ψ S₀ r₀ κ κ' e g) (hΨ : ‖Ψ‖ = 1) (hg : 0 < g)
    {Q : Finset ↥Λ} (hQ : Q ⊆ S₀) (w : ℝ) :
    Entropy.surprisalTail (regionState_isHermitian (X := fun v ↦ Fin (q v)) Q Ψ).eigenvalues
        (regionEntropy (X := fun v ↦ Fin (q v)) Ψ Q) w ≤
      2 * Real.exp (Real.exp 1 / 2) * Real.exp (-(w / (32 * √((1 + 1 / g) *
        cutLogBudget (fun i ↦ designatedSupport (planeDomainGraph Λ) S₀ r₀ (t.anchor i)) q
          Q)))) := by
  classical
  set D : κ ⊕ κ' → Finset ↥Λ :=
    Sum.elim (fun i ↦ designatedSupport (planeDomainGraph Λ) S₀ r₀ (t.anchor i)) fun _ ↦ S₀ᶜ with hD
  have hbudget : cutLogBudget D q Q =
      cutLogBudget (fun i ↦ designatedSupport (planeDomainGraph Λ) S₀ r₀ (t.anchor i)) q Q := by
    rw [hD, cutLogBudget_sumElim fun j ↦ ?_]
    exact notMem_crossingTerms_of_disjoint
      (Finset.disjoint_left.2 fun x hx hxQ ↦ Finset.mem_compl.1 hx (hQ hxQ))
  have hsum : ∑ i, (Sum.elim t.near t.far) i = ∑ i, t.near i + ∑ j, t.far j := by
    rw [Fintype.sum_sum_type]; rfl
  have h := Entropy.surprisalTail_cut_le (B := Q) (D := D) (h := Sum.elim t.near t.far)
    (n := q) (c₀ := 1) (E₀ := e) (g₀ := g) (Ψ := Ψ)
    (by
      rintro (i | j)
      · exact t.near_isSupportedOn i
      · exact t.far_mem j)
    (by
      rintro (i | j)
      · exact (Matrix.nonneg_iff_posSemidef.mp (t.near_nonneg i)).isHermitian
      · exact (Matrix.nonneg_iff_posSemidef.mp (t.far_nonneg j)).isHermitian)
    zero_le_one
    (by
      rintro (i | j)
      · exact Matrix.norm_le_one_of_nonneg_of_le_one (t.near_nonneg i) (t.near_le_one i)
      · exact Matrix.norm_le_one_of_nonneg_of_le_one (t.far_nonneg j) (t.far_le_one j))
    hΨ hg
    (by
      rw [hsum]
      exact WithLp.ofLp_injective 2 t.mulVec_eq)
    (by rw [hsum]; exact t.gap)
    (regionState_eq_partialTraceRight_cutVector Q Ψ).symm (regionState_isHermitian Q Ψ) w
  rw [hbudget] at h
  exact h.trans (min_le_right _ _)

/-- The tail for the width `n^{3/5}` is at most one half at large scales, for a budget that is at
most `n` times a power of `log n`. -/
theorem eventually_exp_tail_le_half (g C : ℝ) (k : ℕ) (hg : 0 < g) :
    ∀ᶠ n : ℕ in atTop, ∀ Y : ℝ, 1 ≤ Y → Y ≤ C * Real.log n ^ k * n →
      2 * Real.exp (Real.exp 1 / 2) * Real.exp (-((n : ℝ) ^ (3 / 5 : ℝ) /
        (32 * √((1 + 1 / g) * Y)))) ≤ 1 / 2 := by
  set m := Real.log (4 * Real.exp (Real.exp 1 / 2)) with hm
  have hm0 : 0 ≤ m := Real.log_nonneg (by
    have := Real.one_le_exp (by positivity : 0 ≤ Real.exp 1 / 2)
    linarith)
  have hP : PowLog (1 / 2) fun n ↦
      m * (32 * ((1 + 1 / g) * (C * Real.log n ^ k * n)) ^ (1 / 2 : ℝ)) :=
    ((((((((PowLog.log_pow k).const_mul C).mul PowLog.natCast).const_mul (1 + 1 / g)).rpow
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).const_mul 32).const_mul m)).of_le (by norm_num)
  filter_upwards [hP.eventually_le (by norm_num : (1 / 2 : ℝ) < 3 / 5)] with n hn Y hY1 hY
  have hY0 : 0 < (1 + 1 / g) * Y := by positivity
  have h1 : m * (32 * √((1 + 1 / g) * Y)) ≤ (n : ℝ) ^ (3 / 5 : ℝ) := by
    refine le_trans ?_ ((le_abs_self _).trans hn)
    rw [Real.sqrt_eq_rpow]
    gcongr
  have h2 : m ≤ (n : ℝ) ^ (3 / 5 : ℝ) / (32 * √((1 + 1 / g) * Y)) := by
    rwa [le_div_iff₀ (by positivity)]
  have h3 : Real.exp (-m) = (4 * Real.exp (Real.exp 1 / 2))⁻¹ := by
    rw [Real.exp_neg, hm, Real.exp_log (by positivity)]
  calc _ ≤ 2 * Real.exp (Real.exp 1 / 2) * Real.exp (-m) := by gcongr
    _ = 1 / 2 := by
      rw [h3]
      field_simp
      norm_num

/-- The cut of the target has at most `4 n` edges. -/
theorem card_interedges_target_le {A : Finset ↥Λ} {T : Finset (ℤ × ℤ)} (hT : T.Nonempty)
    {n L : ℕ} (hL : 1 ≤ L) (hrow : ∀ r, 1 ≤ r → r ≤ L →
      (ambientDilation T r \ ambientDilation T (r - 1)).card ≤ n)
    (hclear : ∀ t ∈ T, ∀ z ∈ boundaryEndpoints Λ A, 4 * L < supDist t z) :
    ((planeDomainGraph Λ).interedges (target A T) (target A T)ᶜ).card ≤ 4 * n := by
  refine (card_interedges_compl_le_card_edgeBoundary _).trans ?_
  have h := card_edgeBoundary_depthPrefix_le Λ T hT A (r₀ := 0) hL hrow
    (fun t ht z hz ↦ by
      have := hclear t ht z hz
      exact_mod_cast (by omega : 2 * L + 10 * 0 < supDist t z)) (j := ((0 : ℕ) : ℤ)) (by positivity)
  have h0 : depthPrefix A (fun x ↦ ambientDepth T hT x.val) ((0 : ℕ) : ℤ) = target A T := by
    ext x
    simp only [depthPrefix, target, Finset.mem_filter, ambientDepth_le_iff_mem_ambientDilation,
      ambientDilation_zero]
  rwa [h0] at h

/-- **The terms of the scan from local terms**, at large scales. The data near the region are at
most `B₀ (log n)^b` and the energy is at most `1/n`. The bound of the tail is proved. -/
theorem eventually_nonempty_scanTerms {g B₀ : ℝ} (b : ℕ) (hg : 0 < g) (hB₀ : 0 ≤ B₀) :
    ∀ᶠ n : ℕ in atTop, ∀ (Λ : Finset (ℤ × ℤ)) (q : ↥Λ → ℕ)
      (Ψ : EuclideanSpace ℂ (∀ v, Fin (q v))) (A : Finset ↥Λ) (T : Finset (ℤ × ℤ)) (L r₀ μ₀ : ℕ)
      (κ κ' : Type) [Fintype κ] [Fintype κ'] (e lam₀ : ℝ)
      (t : LocalTerms Ψ (target A (ambientDilation T L)) r₀ κ κ' e g), ‖Ψ‖ = 1 → T.Nonempty →
      1 ≤ L → (∀ r, 1 ≤ r → r ≤ L →
        (ambientDilation T r \ ambientDilation T (r - 1)).card ≤ n) →
      (∀ t ∈ T, ∀ z ∈ boundaryEndpoints Λ A, 4 * L < supDist t z) →
      1 ≤ r₀ → 1 ≤ μ₀ → (r₀ : ℝ) ≤ B₀ * Real.log n ^ b → (μ₀ : ℝ) ≤ B₀ * Real.log n ^ b →
      0 ≤ lam₀ → lam₀ ≤ B₀ * Real.log n ^ b →
      (∀ x, (Finset.univ.filter fun i ↦ t.anchor i = x).card ≤ μ₀) →
      (∀ v, (∃ y ∈ target A (ambientDilation T L),
        (planeDomainGraph Λ).edist v y ≤ (2 * r₀ : ℕ)) → Real.log (q v) ≤ lam₀) →
      e ≤ (n : ℝ) ^ (-1 : ℝ) → Nonempty (ScanTerms Ψ A T n L g B₀ b) := by
  classical
  filter_upwards [eventually_exp_tail_le_half g
      (41 * (1 + 4 * B₀ * (1 + 2 * B₀) ^ 2) * (B₀ + 1) ^ 6) (9 * b) hg, eventually_ge_atTop 3]
    with n htail hn Λ q Ψ A T L r₀ μ₀ κ κ' _ _ e lam₀ t hΨ hT hL hrow hclear hr1 hμ1 hr hμ hl0 hl
      hcount hdim he
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog : 1 ≤ Real.log n := Real.one_le_log_natCast_of_three_le hn
  have hq : ∀ v, NeZero (q v) := neZero_of_norm_eq_one hΨ
  have hXS : target A T ⊆ target A (ambientDilation T L) := fun x hx ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    refine Finset.mem_filter.2 ⟨h1, (ambientDepth_le_iff_mem_ambientDilation T hT _ _).1 ?_⟩
    have h3 : ambientDepth T hT x.val ≤ ((0 : ℕ) : ℤ) := by
      rw [ambientDepth_le_iff_mem_ambientDilation, ambientDilation_zero]
      exact h2
    exact h3.trans (by positivity)
  refine ⟨⟨r₀, μ₀, κ, κ', e, lam₀, t, hr1, hμ1, hr, hμ, hl0, hl, hcount, hdim, he, ?_⟩⟩
  refine (t.surprisalTail_le hΨ hg hXS _).trans (htail _ (Entropy.one_le_cutLogBudget _ _) ?_)
  have h1 := cutLogBudget_le (G := planeDomainGraph Λ) (r₀ := r₀) (a := t.anchor) hXS
    zero_le_two (Nat.cast_nonneg μ₀) card_graphBall_planeDomainGraph_le
    (fun x _ ↦ by exact_mod_cast hcount x) (fun x ↦ Nat.pos_of_ne_zero (NeZero.ne (q x))) hl0
    fun x ⟨y, hy, hxy⟩ ↦ hdim x ⟨y, hXS hy, by exact_mod_cast hxy⟩
  have h2 : (((planeDomainGraph Λ).interedges (target A T) (target A T)ᶜ).card : ℝ) ≤ 40 * n := by
    have := card_interedges_target_le hT hL hrow hclear
    have h3 : (((planeDomainGraph Λ).interedges (target A T) (target A T)ᶜ).card : ℝ) ≤ 4 * n := by
      exact_mod_cast this
    linarith
  refine h1.trans (le_trans ?_ (budget_le_log hB₀ hlog hl0 (Nat.cast_nonneg r₀) hn1 hμ hl hr))
  gcongr

/-! ### Truncated constraints -/

section Truncated

variable {G : SimpleGraph ↥Λ}

/-- A label whose designated support meets `S₀` has its anchor within distance `r₀` of `S₀` and the
truncation radius `r₀`. -/
theorem designatedSupport_of_not_disjoint (hG : G.Preconnected) {a : ↥Λ}
    (h : ¬ Disjoint (designatedSupport G S₀ r₀ a) S₀) :
    (∃ y ∈ S₀, G.edist a y ≤ r₀) ∧ truncationRadius r₀ (setEdist G S₀ a).toNat = r₀ := by
  obtain ⟨y, hyD, hy⟩ := Finset.not_disjoint_iff.1 h
  have hle : setEdist G S₀ a ≤ G.edist a y := setEdist_le_edist hy
  have htop : setEdist G S₀ a ≠ ⊤ := fun h0 ↦
    SimpleGraph.edist_ne_top_iff_reachable.2 (hG a y) (top_le_iff.1 (h0 ▸ hle))
  simp only [designatedSupport, htop, ite_false, mem_graphBall] at hyD
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 htop
  rw [← hd] at hyD hle ⊢
  simp only [ENat.toNat_natCast] at hyD ⊢
  have h1 : (d : ℕ∞) ≤ (truncationRadius r₀ d : ℕ) := hle.trans hyD
  have h2 : d ≤ max r₀ (d / 2) := by exact_mod_cast h1
  have h3 : truncationRadius r₀ d = r₀ := by
    unfold truncationRadius
    omega
  exact ⟨⟨y, hy, by rwa [h3] at hyD⟩, h3⟩

/-- **The local terms of a family of truncated constraints**: a term is near if its designated
support meets `S₀`. -/
def truncatedLocalTerms (hG : (planeDomainGraph Λ).Preconnected) (hS₀ : S₀.Nonempty) {ι : Type}
    [Fintype ι] (a : ι → ↥Λ) (k : ι → Matrix (∀ v, Fin (q v)) (∀ v, Fin (q v)) ℂ)
    (h01 : ∀ i,
      0 ≤ truncConstraint (X := fun v ↦ Fin (q v)) (planeDomainGraph Λ) S₀ r₀ (a i) (k i) ∧
      truncConstraint (X := fun v ↦ Fin (q v)) (planeDomainGraph Λ) S₀ r₀ (a i) (k i) ≤ 1)
    (he : 0 ≤ e)
    (heig : (∑ i, truncConstraint (X := fun v ↦ Fin (q v)) (planeDomainGraph Λ) S₀ r₀ (a i)
      (k i)) *ᵥ WithLp.ofLp Ψ = (e : ℂ) • WithLp.ofLp Ψ)
    (hgap : ((∑ i, truncConstraint (X := fun v ↦ Fin (q v)) (planeDomainGraph Λ) S₀ r₀ (a i)
      (k i)) - (e : ℂ) • 1 -
        (g : ℂ) • (1 - vecMulVec (WithLp.ofLp Ψ) (star (WithLp.ofLp Ψ)))).PosSemidef) :
    LocalTerms Ψ S₀ r₀
      {i // ¬ Disjoint (designatedSupport (planeDomainGraph Λ) S₀ r₀ (a i)) S₀}
      {i // ¬ ¬ Disjoint (designatedSupport (planeDomainGraph Λ) S₀ r₀ (a i)) S₀} e g :=
  have htop : ∀ x, setEdist (planeDomainGraph Λ) S₀ x ≠ ⊤ := fun x h0 ↦ by
    obtain ⟨y, hy⟩ := hS₀
    have hle := setEdist_le_edist (G := planeDomainGraph Λ) (x := x) hy
    exact SimpleGraph.edist_ne_top_iff_reachable.2 (hG x y) (top_le_iff.1 (h0 ▸ hle))
  have hsum := Fintype.sum_subtype_add_sum_subtype
    (fun i ↦ ¬ Disjoint (designatedSupport (planeDomainGraph Λ) S₀ r₀ (a i)) S₀)
    fun i ↦ truncConstraint (X := fun v ↦ Fin (q v)) (planeDomainGraph Λ) S₀ r₀ (a i) (k i)
  { anchor := fun i ↦ a i.val
    near := fun i ↦ truncConstraint (X := fun v ↦ Fin (q v)) (planeDomainGraph Λ) S₀ r₀ (a i.val)
      (k i.val)
    far := fun i ↦ truncConstraint (X := fun v ↦ Fin (q v)) (planeDomainGraph Λ) S₀ r₀ (a i.val)
      (k i.val)
    exists_edist_le := fun i ↦ (designatedSupport_of_not_disjoint hG i.property).1
    near_mem := fun i ↦ by
      have h := regionExpectation_mem_supportedOperators (X := fun v ↦ Fin (q v))
        (graphBall (planeDomainGraph Λ) (a i.val)
          (truncationRadius r₀ (setEdist (planeDomainGraph Λ) S₀ (a i.val)).toNat)) (k i.val)
      rw [truncConstraint, ite_eq_right (htop _)]
      rw [(designatedSupport_of_not_disjoint hG i.property).2] at h ⊢
      exact h
    far_mem := fun i ↦ by
      have h := regionExpectation_mem_supportedOperators (X := fun v ↦ Fin (q v))
        (graphBall (planeDomainGraph Λ) (a i.val)
          (truncationRadius r₀ (setEdist (planeDomainGraph Λ) S₀ (a i.val)).toNat)) (k i.val)
      have h1 := not_not.1 i.property
      rw [designatedSupport, ite_eq_right (htop _)] at h1
      rw [truncConstraint, ite_eq_right (htop _)]
      exact supportedOperators_mono (fun x hx ↦ Finset.mem_compl.2 (Finset.disjoint_left.1 h1 hx)) h
    near_nonneg := fun i ↦ (h01 i.val).1
    near_le_one := fun i ↦ (h01 i.val).2
    far_nonneg := fun i ↦ (h01 i.val).1
    far_le_one := fun i ↦ (h01 i.val).2
    eigen_nonneg := he
    mulVec_eq := by rw [hsum]; exact heig
    gap := by rw [hsum]; exact hgap }

end Truncated

end AreaLawInterface

end LGT
