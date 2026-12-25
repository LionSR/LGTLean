/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InvariantFilter.PatchMinimum
import LGTLean.Net.ProductTerms.BufferDiscount
import QICLean.ManyBody.Entropy.Filter.Regularized.ListCoordinates
import QICLean.ManyBody.Hamiltonian.GroundSpace
import QICLean.ManyBody.Sites.Lattice.IntegerRectangle
import QICLean.ManyBody.Sites.Lattice.RangeNestedPatches

/-!
# The energy of nested patch filters, without the local dimension

The proof that a gapped ground state in the plane is approximated by projected entangled pair states
uses filters on nested squares that minimize a regularized objective
(`ManyBody.regularizedPatchObjective`). The filtered state has an energy close to the ground energy,
and so its marginals are close to those of the ground state. In TNLean the bound of the energy is
`C q^(4R(R+1)) J κ²`, with `q` the number of states of a site, `J` a bound of all terms, `R` their
range and `κ` the total weight of the filters.

Here the terms across a cut are sums of at most `N²` products with a bound `J`, and nothing is
assumed about the on-site terms (`LGT.ProductTerms.HasProductTerms`). The bound is

`C(R) N² J κ²`

(`LGT.ProductTerms.rangeNestedPatch_minimizer_energy_le`). Neither the number of states of a site
nor the norm of the on-site terms enters.

The filters minimize **among the filters that are invariant under an on-site symmetry**
(`ManyBody.OnsiteSymmetry.invariantPatchDomain`), and `Ω` is invariant. For the trivial symmetry the
minimum is that over all filters. The Hamiltonian need not commute with the symmetry here.

The proof is that of TNLean, `PEPS/Approximation/NestedPatches/{NestedPatchEnergy,
RangeNestedPatchEnergy}.lean`, with `LGT.ProductTerms.re_inner_sub_le_of_chain` in place of the
bound with the dimension. The statements mention no gauge theory and belong in QICLean or TNLean.

## References

* OpenAI, *Polynomial PEPS approximation of gapped square-grid ground states*, September 24, 2026,
  Proposition 4.1, as formalized in TNLean. The manuscript was not consulted for this file; the
  number is that recorded in TNLean.
-/

open Matrix ManyBody
open scoped InnerProductSpace ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace ProductTerms

open Classical in
/-- **The energy of a minimizer of the regularized patch objective** among the invariant density
matrices on a chain of regions `D 0 ⊆ …
⊆ D (m - 1)` with equal weights `κ / m`, `0 < κ ≤ 1`: it is at most `E₀ + ∑ j, (κ / m)² k j N² J`,
with `k j` the number of terms that cross the boundary of `D j`, if the support of every term is
split by at most one region. -/
theorem regularizedPatch_minimizer_energy_le {V : Type*} [Fintype V] [LinearOrder V] {q m : ℕ}
    (hm : 0 < m) {ι : Type*} [Fintype ι] {T : ι → Matrix (V → Fin q) (V → Fin q) ℂ}
    {S : ι → Finset V} {J E₀ : ℝ} {N : ℕ} (hh : HasProductTerms (n := fun _ : V ↦ q) T S J N)
    (G : OnsiteSymmetry fun _ : V ↦ Fin q) (Ψ : EuclideanSpace ℂ (V → Fin q)) (hΨ : ‖Ψ‖ = 1)
    (hΨG : G.IsInvariantVector Ψ)
    (heig₀ : toEuclideanLin (∑ i, T i) Ψ = (E₀ : ℂ) • Ψ)
    (D : ℕ → Finset V) (hD : ∀ i j : Fin m, i ≤ j → D i ⊆ D j)
    (hsingle : ∀ i, ∀ j ∈ Entropy.splitIndices (S i) D m,
      ∀ k ∈ Entropy.splitIndices (S i) D m, j = k)
    {κ b : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hb : 0 < b)
    (x : ∀ j : Fin m, Matrix ((v : D j) → Fin q) ((v : D j) → Fin q) ℂ)
    (hx : x ∈ G.invariantPatchDomain (fun j : Fin m ↦ D j))
    (hmin : IsMinOn (regularizedPatchObjective (Out := fun _ : V ↦ Fin q)
      (fun j : Fin m ↦ D j) (fun _ ↦ κ / (m : ℝ)) b Ψ)
      (G.invariantPatchDomain (fun j : Fin m ↦ D j)) x) :
    let φ : EuclideanSpace ℂ (V → Fin q) :=
      normalizedRegularizedPatchOutput (Out := fun _ : V ↦ Fin q)
        (fun j : Fin m ↦ D j) (fun _ ↦ κ / (m : ℝ)) b Ψ x
    (inner ℂ φ (toEuclideanLin (∑ i, T i) φ)).re - E₀ ≤
      ∑ j : Fin m, (κ / (m : ℝ)) ^ 2 * ((crossingTerms S (D j)).card * (N ^ 2 * J)) := by
  intro φ
  let regions : Fin m → Finset V := fun j ↦ D j
  let a : Fin m → ℝ := fun _ ↦ κ / (m : ℝ)
  have ha : ∀ j, 0 < a j := fun _ ↦ div_pos hκ (Nat.cast_pos.mpr hm)
  have hφ : ‖φ‖ = 1 := norm_normalizedRegularizedPatchOutput
    (Out := fun _ : V ↦ Fin q) regions a (fun j ↦ (ha j).le) hb Ψ hΨ hx.1
  have hcl := OnsiteSymmetry.exists_clipped_filter_of_isMinOn_invariant
    (n := fun _ : V ↦ q) (regions := regions) hD ha hb hΨG hΨ hx hmin
  let K : (j : Fin m) → Matrix (RegionConfig (fun _ ↦ Fin q) (D j))
      (RegionConfig (fun _ ↦ Fin q) (D j)) ℂ :=
    fun j ↦ (x j + b • 1) ^ (-(a j) / 2)
  have hunit : ∀ j, IsUnit (K j).det := fun j ↦
    (Matrix.isUnit_iff_isUnit_det _).mp (((hx.1 j).1.add_smul_one_posDef hb).rpow _).isUnit
  have ha₁ : ∀ j, a j ≤ 1 := fun _ ↦
    (div_le_self hκ.le (by exact_mod_cast hm)).trans hκ₁
  have hφpatch := normalizedRegularizedPatchOutput_eq_patchState
    (n := fun _ : V ↦ q) (fun j : Fin m ↦ D j) a b Ψ x
  change φ = Entropy.patchState b
    (regularizedPatchFactorList (fun j : Fin m ↦ D j) a x) Ψ at hφpatch
  simp only [Entropy.patchState, Entropy.patchOutput,
    map_filter_regularizedPatchFactorList_eq_chainList] at hφpatch
  have hinv : Entropy.liftProdInv (Entropy.chainList D K fun _ ↦ True) *
      Entropy.liftProd (Entropy.chainList D K fun _ ↦ True) = 1 :=
    Entropy.liftProdInv_mul_liftProd_of_isUnit fun p hp ↦
      (List.mem_map.mp hp).elim fun i hi ↦ hi.2 ▸ hunit i
  have heig := Entropy.toEuclideanLin_conj_apply_eq heig₀ hinv
    (((‖toEuclideanLin (Entropy.liftProd (Entropy.chainList D K fun _ ↦ True)) Ψ‖⁻¹ : ℝ) : ℂ))
  rw [← hφpatch] at heig
  have hφne : φ ≠ 0 := norm_ne_zero_iff.mp (hφ.trans_ne one_ne_zero)
  obtain ⟨σ₀, _⟩ := Function.ne_iff.mp (show (φ : _ → ℂ) ≠ 0 from fun hzero ↦
    hφne (by simpa using congrArg (WithLp.toLp 2) hzero))
  exact re_inner_sub_le_of_chain hh D hD K hunit hφ a ha₁ hcl σ₀ hsingle heig

/-- The constant `18 s_R R 2^(2R(R+1)) N² J` of the energy of the patch filters, with
`s_R = 2 ⌈R / 2⌉`. It is TNLean's `rangePatchEnergyConstant` with `N²` in place of a power of the
number of states of a site. -/
def patchEnergyConstant (R N : ℕ) (J : ℝ) : ℝ :=
  18 * rangePatchSpacing R * R * 2 ^ (2 * R * (R + 1)) * (N ^ 2 * J)

theorem patchEnergyConstant_pos {R N : ℕ} {J : ℝ} (hR : 1 ≤ R) (hN : 1 ≤ N) (hJ : 0 < J) :
    0 < patchEnergyConstant R N J := by
  have hs : (0 : ℝ) < rangePatchSpacing R := by
    exact_mod_cast (show 0 < rangePatchSpacing R from
      lt_of_lt_of_le (by norm_num) (two_le_rangePatchSpacing hR))
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold patchEnergyConstant
  positivity

/-- At most `R (16 u + 4) 2^(2R(R+1))` supports of range `R` are split by one of the nested squares
of scale `u`. -/
theorem card_crossingTerms_rangeNestedPatch_le (Λ : Finset (ℤ × ℤ)) (R : ℕ) (c : ℝ × ℝ) {u : ℝ}
    (hu : 0 ≤ u) {j : ℕ} (hj : j < rangeNestedPatchCount R u) :
    ((crossingTerms (fun X : AdmissibleSupport Λ R ↦ X.val)
      (rangeNestedPatch Λ c R u j)).card : ℝ) ≤ R * (16 * u + 4) * 2 ^ (2 * R * (R + 1)) := by
  classical
  set D := rangeNestedPatch Λ c R u j
  set C := crossingTerms (fun X : AdmissibleSupport Λ R ↦ X.val) D
  set M := squareLayer Λ c (rangeNestedPatchRadius R u j) R
  have h := card_le_card_mul_of_forall_exists_mem (N := M) (S := C) fun X hX ↦ by
    obtain ⟨⟨v, hvX, hvD⟩, ⟨w, hwX, hwD⟩⟩ := mem_crossingTerms.1 hX
    exact ⟨v, mem_squareLayer_of_split
      (fun x hx y hy ↦ abs_squareRadius_sub_le_of_isAdmissibleSupport c X.property hx hy)
      hvX hvD hwX hwD, hvX⟩
  have hexp : 1 + 2 * R * (R + 1) - 1 = 2 * R * (R + 1) := by omega
  rw [hexp] at h
  have h' : (C.card : ℝ) ≤ (M.card : ℝ) * 2 ^ (2 * R * (R + 1)) := by exact_mod_cast h
  exact h'.trans (mul_le_mul_of_nonneg_right (card_squareLayer_rangeNestedPatch_le Λ c hu hj)
    (by positivity))

open Classical in
/-- **The energy of the optimal invariant filters on nested squares** is at most `E₀ + C κ²` with
`C = patchEnergyConstant R N J`, for a Hamiltonian of range `R` in the plane whose terms across a cut are
sums of at most `N²` products with the bound `J`, and an eigenvector with the eigenvalue `E₀`.
Neither the number `q` of states of a site nor the on-site terms enter. No gap is used. -/
theorem rangeNestedPatch_minimizer_energy_le {Λ : Finset (ℤ × ℤ)} {q R N : ℕ} {J E₀ : ℝ}
    (H : PlaneInteraction Λ q R)
    (hh : HasProductTerms (n := fun _ : ↥Λ ↦ q) H.term (fun X ↦ X.val) J N) (hR : 1 ≤ R)
    (Ψ : EuclideanSpace ℂ (↥Λ → Fin q)) (hΨ : ‖Ψ‖ = 1)
    (heig : toEuclideanLin H.hamiltonian Ψ = (E₀ : ℂ) • Ψ)
    (center : ℝ × ℝ) (u κ b : ℝ) (hu : 0 ≤ u) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hb : 0 < b) :
    letI : LinearOrder ↥Λ := (Fintype.equivFin ↥Λ).linearOrder
    let m := rangeNestedPatchCount R u
    let regions : Fin m → Finset ↥Λ := fun j ↦ rangeNestedPatch Λ center R u j
    let a : Fin m → ℝ := fun _ ↦ κ / (m : ℝ)
    ∀ (G : OnsiteSymmetry fun _ : ↥Λ ↦ Fin q), G.IsInvariantVector Ψ →
      ∀ x : ∀ j, Matrix ((v : regions j) → Fin q) ((v : regions j) → Fin q) ℂ,
      x ∈ G.invariantPatchDomain regions →
      IsMinOn (regularizedPatchObjective (Out := fun _ : ↥Λ ↦ Fin q) regions a b Ψ)
        (G.invariantPatchDomain regions) x →
      let φ : EuclideanSpace ℂ (↥Λ → Fin q) :=
        normalizedRegularizedPatchOutput (Out := fun _ : ↥Λ ↦ Fin q) regions a b Ψ x
      (inner ℂ φ (toEuclideanLin H.hamiltonian φ)).re - E₀ ≤ patchEnergyConstant R N J * κ ^ 2 := by
  intro m regions a G hΨG x hx hmin φ
  let : LinearOrder ↥Λ := (Fintype.equivFin ↥Λ).linearOrder
  let D : ℕ → Finset ↥Λ := rangeNestedPatch Λ center R u
  have henergy := regularizedPatch_minimizer_energy_le (rangeNestedPatchCount_pos R u) hh G Ψ hΨ hΨG
    heig
    D (fun _ _ hij ↦ rangeNestedPatch_mono Λ center R u hij)
    (fun X j hj k hk ↦ Fin.ext (rangeNestedPatch_split_unique
      (fun y hy z hz ↦ abs_squareRadius_sub_le_of_isAdmissibleSupport center X.property hy hz)
      (Entropy.mem_splitIndices.mp hj) (Entropy.mem_splitIndices.mp hk)))
    hκ hκ₁ hb x hx hmin
  have hNJ : (0 : ℝ) ≤ N ^ 2 * J := mul_nonneg (by positivity) hh.pos.le
  have hquad := rangeNestedPatch_quadratic_budget hR u κ
  have hP : (0 : ℝ) ≤ R * 2 ^ (2 * R * (R + 1)) * (N ^ 2 * J) := mul_nonneg (by positivity) hNJ
  change (inner ℂ φ (toEuclideanLin (∑ X : AdmissibleSupport Λ R, H.term X) φ)).re - E₀ ≤ _
  calc
    _ ≤ _ := henergy
    _ ≤ ∑ _j : Fin m, (κ / m) ^ 2 *
        (R * (16 * u + 4) * 2 ^ (2 * R * (R + 1)) * (N ^ 2 * J)) :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (card_crossingTerms_rangeNestedPatch_le Λ R center hu j.isLt) hNJ) (sq_nonneg _)
    _ = ((16 * u + 4) * ∑ _j : Fin m, (κ / m) ^ 2) *
        (R * 2 ^ (2 * R * (R + 1)) * (N ^ 2 * J)) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (18 * rangePatchSpacing R * κ ^ 2) * (R * 2 ^ (2 * R * (R + 1)) * (N ^ 2 * J)) :=
      mul_le_mul_of_nonneg_right hquad hP
    _ = _ := by
      unfold patchEnergyConstant
      ring

end ProductTerms

end LGT

end
