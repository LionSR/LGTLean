/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.FermionChain
import LGTLean.Models.YangMills.SpinHalfFermions
import LGTLean.Reduction.ColourChainBasis

/-!
# The ground state of the `SU(N)` lattice gauge theory with fermions on an open chain is unique

The Kogut–Susskind Hamiltonian of `SU(N)`, `N ≥ 1`, with one flavour of fermions in the defining
representation on an open chain, without a cutoff of the electric field:

`H = Σ_e κ_e E_e² + Σ_v m_v ψ†_v ψ_v + Σ_e (ε_e ψ†_e U_e ψ_{e+1} + h.c.)`.

`LGT.FermionChain.exists_unique_groundState`: for all real `κ_e`, `m_v` and all complex `ε_e ≠ 0`
the ground state among the gauge-invariant states with `K` fermions is unique, with a gap to the
other eigenvalues, if there are such states. At each end there may be a static charge, a site
without hops and with a fixed number of fermions. The cases without static charges and with the
string between a charge in the defining representation and one in its conjugate are
`LGT.FermionChain.exists_unique_groundState_mul` and
`LGT.FermionChain.exists_unique_groundState_string`.

**The proof.** After the elimination of the gauge field the gauge-invariant states with `N k`
fermions are the states with the colour charge of `k` full sites
(`LGT.FermionChain.mem_chargeSpace_iff`). They have an orthonormal basis that is numbered by the
chains of Young diagrams with at most `N` rows from the empty diagram to the rectangle with `N` rows
of length `k`, one vertical strip for each site (`LGT.ColourChain.exists_chainBasis`). The strip has
as many boxes as the site has fermions, and the diagram after a link is the electric flux through
it. In this basis the electric energy and the masses are diagonal, and all elements of the hops are
nonnegative, so that the theorem of Perron and Frobenius applies.

**Not covered.** Several flavours, closed chains and higher dimensions. The gap depends on the
length and on the couplings and is not bounded: this is no mass gap.
-/

open Matrix ManyBody
open scoped TensorProduct ComplexConjugate ComplexOrder

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace FermionChain

open RepFunctions YangMills ColourChain
open Schwinger (chain chainTree)

variable {L N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {t : ι → lieAlgebra (specialUnitaryHom (Fin N))}

/-- The creation operators of the chain. -/
abbrev chainCd (L N : ℕ) : Fin (L + 1) → Fin N →
    Module.End ℂ (⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin N)) :=
  jwCd (Fin (L + 1)) (specialUnitaryHom (Fin N))

/-- The annihilation operators of the chain. -/
abbrev chainC (L N : ℕ) : Fin (L + 1) → Fin N →
    Module.End ℂ (⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin N)) :=
  jwC (Fin (L + 1)) (specialUnitaryHom (Fin N))

theorem sum_siteEnd_oneBody (s : Finset (Fin (L + 1))) (X : Matrix (Fin N) (Fin N) ℂ) :
    ∑ v ∈ s, siteEnd v (FermionFock.oneBody X) =
      ∑ i, ∑ j, X i j • ∑ v ∈ s, chainCd L N v i * chainC L N v j := by
  simp only [FermionFock.oneBody_apply, map_sum, map_smul, jwCd_mul_jwC, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]

theorem partialCharge_eq (i j : Fin N) :
    partialCharge (chainCd L N) (chainC L N) (site L) (L + 1) i j =
      ∑ v, chainCd L N v i * chainC L N v j :=
  (sum_site fun v ↦ chainCd L N v i * chainC L N v j).symm

theorem numberAt_eq (v : Fin (L + 1)) :
    numberAt v = colourHop (chainCd L N) (chainC L N) v v := by
  have h1 := sum_siteEnd_oneBody (N := N) {v} 1
  simp only [Finset.sum_singleton] at h1
  rw [numberAt, h1, colourHop]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [Matrix.one_apply_ne hj.symm, zero_smul])
    fun h ↦ absurd (Finset.mem_univ i) h, Matrix.one_apply_eq, one_smul]

theorem matterHops_eq (ε : Fin L → ℂ) :
    matterHops N ε = StripPaths.hopTerms (left (chainCd L N) (chainC L N) (site L))
      (right (chainCd L N) (chainC L N) (site L)) (L + 1) (amplitude ε) := by
  rw [StripPaths.hopTerms, Nat.add_sub_cancel, ← Fin.sum_univ_eq_sum_range (fun v ↦
    amplitude ε v • left (chainCd L N) (chainC L N) (site L) v +
      conj (amplitude ε v) • right (chainCd L N) (chainC L N) (site L) v)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have g1 : amplitude ε e = ε e := by rw [amplitude, dite_eq_left e.is_lt]
  have g2 : site L e = e.castSucc := site_val e.castSucc
  have g3 : site L ((e : ℕ) + 1) = e.succ := site_val e.succ
  rw [g1, left, right, g2, g3]
  rfl

/-- **The square of the colour charge of `SU(N)`** is the one of `U(N)` without the square of the
number. -/
theorem leftChargeSquare_eq [NeZero N] (ht : IsColourBasis t) (e : Fin L) :
    leftChargeSquare t e = (1 / 2 : ℂ) • (chargeSquare (chainCd L N) (chainC L N) (site L) (e + 1) -
      (1 / N : ℂ) • ((∑ i, partialCharge (chainCd L N) (chainC L N) (site L) (e + 1) i i) *
        ∑ i, partialCharge (chainCd L N) (chainC L N) (site L) (e + 1) i i)) := by
  set Q := partialCharge (chainCd L N) (chainC L N) (site L) (e + 1) with hQ
  have h1 : ∀ a, ∑ v with v ≤ e.castSucc, siteEnd v
      (colourCharge (Fin (L + 1)) (specialUnitaryHom (Fin N)) v (t a)) =
        ∑ i, ∑ j, (t a).val i j • Q i j := fun a ↦ by
    simp only [colourCharge_apply]
    rw [sum_siteEnd_oneBody]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sum_site_le (fun v ↦ chainCd L N v i * chainC L N v j) e]
    rfl
  have hF := ht.fierz_of_trace fun X ↦ mem_lieAlgebra_specialUnitary X
  have h3 : ∀ a, (∑ i, ∑ j, (t a).val i j • Q i j) * (∑ i, ∑ j, (t a).val i j • Q i j) =
      ∑ i, ∑ j, ∑ k, ∑ l, ((t a).val i j * (t a).val k l) • (Q i j * Q k l) := fun a ↦ by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ smul_mul_smul_comm ..
  have h2 : (2 : ℂ) • leftChargeSquare t e = ∑ i, ∑ j, ∑ k, ∑ l,
      (2 * ∑ a, (t a).val i j * (t a).val k l) • (Q i j * Q k l) := by
    simp only [leftChargeSquare, h1, h3, Finset.mul_sum, Finset.sum_smul, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
  have h4 : ∀ i j, ∑ k, ∑ l, (2 * ∑ a, (t a).val i j * (t a).val k l) • (Q i j * Q k l) =
      Q i j * Q j i - if i = j then (1 / N : ℂ) • (Q i i * ∑ k, Q k k) else 0 := fun i j ↦ by
    simp only [hF, sub_smul, Finset.sum_sub_distrib, Fintype.card_fin]
    congr 1
    · rw [Finset.sum_eq_single j (fun k _ hk ↦ Finset.sum_eq_zero fun l _ ↦ by
          rw [ite_eq_right fun h ↦ hk h.2.symm, zero_smul]) fun h ↦ absurd (Finset.mem_univ j) h,
        Finset.sum_eq_single i (fun l _ hl ↦ by
          rw [ite_eq_right fun h ↦ hl h.1.symm, zero_smul]) fun h ↦ absurd (Finset.mem_univ i) h,
        ite_eq_left ⟨rfl, rfl⟩, one_smul]
    · split_ifs with hij
      · subst hij
        rw [Finset.mul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_eq_single k (fun l _ hl ↦ by
          rw [ite_eq_right (Ne.symm hl), mul_zero, zero_div, zero_smul])
            fun h ↦ absurd (Finset.mem_univ k) h, ite_eq_left rfl, mul_one]
      · simp
  have h5 : (2 : ℂ) • leftChargeSquare t e =
      chargeSquare (chainCd L N) (chainC L N) (site L) (e + 1) -
        (1 / N : ℂ) • ((∑ i, Q i i) * ∑ i, Q i i) := by
    rw [h2, Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ h4 i j]
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_mul, Finset.smul_sum]
    rfl
  rw [← h5, smul_smul]
  norm_num

/-! ### The occupation numbers -/

/-- The occupation of the state with the first `k` sites full. -/
def fullOccupation (L N k : ℕ) (v : Fin (L + 1)) : Finset (Fin N) :=
  if (v : ℕ) < k then Finset.univ else ∅

theorem siteEnd_occupationBasis (v : Fin (L + 1)) (A : Module.End ℂ (FermionFock.Fock (Fin N)))
    (S : Fin (L + 1) → Finset (Fin N)) :
    siteEnd v A (occupationBasis (Fin (L + 1)) S) = PiTensorProduct.tprod ℂ
      (Function.update (fun v ↦ FermionFock.basis (Fin N) (S v)) v
        (A (FermionFock.basis (Fin N) (S v)))) := by
  rw [occupationBasis, Basis.piTensorProduct_apply, siteEnd_tprod]

/-- The occupation basis diagonalizes the number of the fermions with one colour at one site. -/
theorem number_occupationBasis (v : Fin (L + 1)) (i : Fin N) (S : Fin (L + 1) → Finset (Fin N)) :
    (chainCd L N v i * chainC L N v i) (occupationBasis (Fin (L + 1)) S) =
      if i ∈ S v then occupationBasis (Fin (L + 1)) S else 0 := by
  rw [jwCd_mul_jwC, siteEnd_occupationBasis]
  have h2 : (FermionFock.cdag i * FermionFock.c i) (FermionFock.basis (Fin N) (S v)) =
      if i ∈ S v then FermionFock.basis (Fin N) (S v) else 0 := FermionFock.number_basis i _
  rw [h2]
  split_ifs
  · rw [Function.update_eq_self, occupationBasis, Basis.piTensorProduct_apply]
  · exact (PiTensorProduct.tprod ℂ).map_update_zero _ _

theorem isOccupation (k : ℕ) : IsOccupation (occupationBasis (Fin (L + 1))) (chainCd L N)
    (chainC L N) (site L) (L + 1) k (fun S p ↦ (S (site L p)).card)
      (occupationBasis (Fin (L + 1)) (fullOccupation L N k)) where
  number S p _ := by
    have h1 := fun i (_ : i ∈ Finset.univ) ↦ number_occupationBasis (site L p) i S
    rw [colourHop, LinearMap.sum_apply, Finset.sum_congr rfl h1, ← Finset.sum_filter,
      Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_smul_eq_nsmul ℂ]
  le S p _ := by
    rw [Fintype.card_fin]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
  top S hS := by
    congr 1
    funext v
    have h1 := hS v v.is_lt
    rw [site_val] at h1
    rw [fullOccupation]
    split_ifs at h1 ⊢ with h2
    · exact Finset.card_eq_iff_eq_univ _ |>.1 h1
    · exact Finset.card_eq_zero.1 h1

theorem isFull (k : ℕ) : IsFull (occupationBasis (Fin (L + 1))) (chainCd L N) (chainC L N)
    (site L) (L + 1) k (occupationBasis (Fin (L + 1)) (fullOccupation L N k)) where
  inner := by
    classical
    rw [basisInner_basis_left, Module.Basis.repr_self, Finsupp.single_eq_same]
  full p hp hpk i := by
    have h1 : siteEnd (site L p) (FermionFock.cdag i)
        (occupationBasis (Fin (L + 1)) (fullOccupation L N k)) = 0 := by
      rw [siteEnd_occupationBasis, FermionFock.cdag_basis_of_mem (by
        rw [fullOccupation, val_site hp, ite_eq_left hpk]
        exact Finset.mem_univ i)]
      exact (PiTensorProduct.tprod ℂ).map_update_zero _ _
    exact (congrArg ((matterSystem (fermions (Fin (L + 1)) (specialUnitaryHom (Fin N)))).jwString
      (fun _ ↦ FermionFock.parity) (site L p)) h1).trans (map_zero _)
  empty p hp hpk i := by
    have h1 : siteEnd (site L p) (FermionFock.c i)
        (occupationBasis (Fin (L + 1)) (fullOccupation L N k)) = 0 := by
      rw [siteEnd_occupationBasis, FermionFock.c_basis_of_notMem (by
        rw [fullOccupation, val_site hp, ite_eq_right (by omega)]
        exact Finset.notMem_empty i)]
      exact (PiTensorProduct.tprod ℂ).map_update_zero _ _
    exact (congrArg ((matterSystem (fermions (Fin (L + 1)) (specialUnitaryHom (Fin N)))).jwString
      (fun _ ↦ FermionFock.parity) (site L p)) h1).trans (map_zero _)

/-! ### The gauge-invariant states -/

/-- The state with the first `k` sites full is gauge invariant. -/
theorem fullOccupation_mem_matterInvariants (k : ℕ) :
    occupationBasis (Fin (L + 1)) (fullOccupation L N k) ∈
      matterInvariants (fermions (Fin (L + 1)) (specialUnitaryHom (Fin N))) := by
  refine (mem_sector_one_iff _ _).2 fun g ↦ ?_
  rw [MonoidHom.comp_apply, coe_gauge_matterSystem, occupationBasis, Basis.piTensorProduct_apply]
  refine (PiTensorProduct.map_tprod _ _).trans (congrArg _ (funext fun v ↦ ?_))
  have h1 : FermionFock.secondQ (specialUnitaryHom (Fin N) g)
      (FermionFock.basis (Fin N) (fullOccupation L N k v)) =
        FermionFock.basis (Fin N) (fullOccupation L N k v) := by
    rw [fullOccupation]
    split_ifs
    · rw [FermionFock.secondQ_basis_univ,
        show (specialUnitaryHom (Fin N) g).det = 1 from g.property.2, one_smul]
    · rw [FermionFock.basis_empty, FermionFock.secondQ_apply_one]
  exact h1

instance : FiniteDimensional ℂ (⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin N)) :=
  (occupationBasis (Fin (L + 1)) (n := Fin N)).finiteDimensional_of_finite

/-- The charges on the diagonal add up to the numbers. -/
theorem sum_partialCharge_self (n : ℕ) :
    ∑ i, partialCharge (chainCd L N) (chainC L N) (site L) n i i =
      ∑ p ∈ Finset.range n, colourHop (chainCd L N) (chainC L N) (site L p) (site L p) := by
  simp only [colourHop, partialCharge]
  rw [Finset.sum_comm]

theorem sum_numberAt : ∑ v : Fin (L + 1), (numberAt v : Module.End ℂ
    (⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin N))) =
      ∑ i, partialCharge (chainCd L N) (chainC L N) (site L) (L + 1) i i := by
  rw [sum_partialCharge_self, sum_site]
  exact Finset.sum_congr rfl fun p _ ↦ numberAt_eq _

/-- The gauge-invariant states of the matter have no charge. -/
theorem sum_partialCharge_eq_zero {χ : ⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin N)}
    (h1 : χ ∈ matterInvariants (fermions (Fin (L + 1)) (specialUnitaryHom (Fin N))))
    {X : Matrix (Fin N) (Fin N) ℂ} (hX : X.trace = 0) :
    ∑ i, ∑ j, X i j • partialCharge (chainCd L N) (chainC L N) (site L) (L + 1) i j χ = 0 := by
  have h4 := sum_charge_apply_eq_zero isCharge_fermions h1
    ⟨X, (mem_lieAlgebra_specialUnitary X).2 hX⟩
  simp only [colourCharge_apply] at h4
  rw [sum_siteEnd_oneBody] at h4
  simpa only [← partialCharge_eq, LinearMap.sum_apply, LinearMap.smul_apply] using h4

theorem partialCharge_off_diagonal {χ : ⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin N)}
    (h1 : χ ∈ matterInvariants (fermions (Fin (L + 1)) (specialUnitaryHom (Fin N)))) (i j : Fin N)
    (hij : i ≠ j) : partialCharge (chainCd L N) (chainC L N) (site L) (L + 1) i j χ = 0 := by
  have h4 := sum_partialCharge_eq_zero h1 (X := Matrix.single i j 1)
    (Matrix.trace_single_eq_of_ne _ _ _ hij)
  rwa [Finset.sum_eq_single i (fun i' _ hi ↦ Finset.sum_eq_zero fun j' _ ↦ by
      rw [Matrix.single_apply, ite_eq_right fun h ↦ hi h.1.symm, zero_smul])
      fun h ↦ absurd (Finset.mem_univ i) h,
    Finset.sum_eq_single j (fun j' _ hj ↦ by
      rw [Matrix.single_apply, ite_eq_right fun h ↦ hj h.2.symm, zero_smul])
      fun h ↦ absurd (Finset.mem_univ j) h, Matrix.single_apply, ite_eq_left ⟨rfl, rfl⟩,
    one_smul] at h4

theorem partialCharge_self_eq {χ : ⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin N)}
    (h1 : χ ∈ matterInvariants (fermions (Fin (L + 1)) (specialUnitaryHom (Fin N)))) (i j : Fin N) :
    partialCharge (chainCd L N) (chainC L N) (site L) (L + 1) i i χ =
      partialCharge (chainCd L N) (chainC L N) (site L) (L + 1) j j χ := by
  have h4 := sum_partialCharge_eq_zero h1
    (X := Matrix.diagonal (Pi.single i 1 - Pi.single j 1)) (by
    simp [Matrix.trace_diagonal])
  have h5 : ∀ a, ∑ b, (Matrix.diagonal (Pi.single i 1 - Pi.single j 1 : Fin N → ℂ)) a b •
      partialCharge (chainCd L N) (chainC L N) (site L) (L + 1) a b χ =
        (Pi.single i 1 - Pi.single j 1 : Fin N → ℂ) a •
          partialCharge (chainCd L N) (chainC L N) (site L) (L + 1) a a χ := fun a ↦ by
    rw [Finset.sum_eq_single a (fun b _ hb ↦ by
      rw [Matrix.diagonal_apply_ne _ hb.symm, zero_smul]) fun h ↦ absurd (Finset.mem_univ a) h,
      Matrix.diagonal_apply_eq]
  simp only [h5, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, Pi.single_apply, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h4
  exact sub_eq_zero.1 h4

/-- **The gauge-invariant states of the matter with `N k` fermions** are the states with the colour
charge of `k` full sites. -/
theorem mem_chargeSpace_iff [NeZero N] {k : ℕ} (hk : k ≤ L + 1)
    {χ : ⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin N)} :
    χ ∈ chargeSpace (chainCd L N) (chainC L N) (site L) (L + 1) k ↔
      χ ∈ matterInvariants (fermions (Fin (L + 1)) (specialUnitaryHom (Fin N))) ∧
        ∑ v, numberAt v χ = ((N * k : ℕ) : ℂ) • χ := by
  have hb := isAdjoint_jw (V := Fin (L + 1)) (D := specialUnitaryHom (Fin N))
  have hF := isFermion_jw (V := Fin (L + 1)) (D := specialUnitaryHom (Fin N))
  constructor
  · intro hχ
    refine ⟨?_, ?_⟩
    · rw [← range_words_eq hb hF injOn_site hk (isOccupation k) (isFull k)] at hχ
      obtain ⟨p, rfl⟩ := hχ
      induction p using Finsupp.induction_linear with
      | zero => rw [map_zero]; exact zero_mem _
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | single l z =>
        rw [words_single]
        refine Submodule.smul_mem _ _ ?_
        induction l with
        | nil => exact fullOccupation_mem_matterInvariants k
        | cons v l ih =>
          refine (mem_sector_one_iff _ _).2 fun g ↦ ?_
          have h1 := (mem_sector_one_iff _ _).1 ih g
          have h2 := (commute_gauge_jw_dotProduct
            (fermions (Fin (L + 1)) (specialUnitaryHom (Fin N)))
            (fun _ ↦ FermionFock.parity_mem_invariants _) g (site L (v.val + 1))
              (site L v.val)).eq
          rw [MonoidHom.comp_apply] at h1 ⊢
          have h3 := LinearMap.congr_fun h2 (word (right (chainCd L N) (chainC L N) (site L))
            (occupationBasis (Fin (L + 1)) (fullOccupation L N k)) l)
          rw [mul_apply_eq_comp, mul_apply_eq_comp] at h3
          refine h3.trans (congrArg _ h1)
    · rw [← LinearMap.sum_apply, sum_numberAt, LinearMap.sum_apply,
        Finset.sum_congr rfl fun i _ ↦ hχ.2 i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.cast_mul]
  · rintro ⟨h1, h2⟩
    have hoff := partialCharge_off_diagonal h1
    have hdiag := partialCharge_self_eq h1
    refine ⟨hoff, fun i ↦ ?_⟩
    have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
    have h4 : (N : ℂ) • partialCharge (chainCd L N) (chainC L N) (site L) (L + 1) i i χ =
        (N : ℂ) • (k : ℂ) • χ := by
      rw [← LinearMap.sum_apply, sum_numberAt, LinearMap.sum_apply,
        Finset.sum_congr rfl fun j _ ↦ hdiag j i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ] at h2
      rw [h2, smul_smul, Nat.cast_mul]
    exact smul_right_injective _ hN h4

/-! ### The ground state -/

/-- **The number of fermions of a gauge-invariant state is a multiple of `N`.** -/
theorem exists_eq_mul_of_mem_matterInvariants [NeZero N] {K : ℕ}
    {χ : ⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin N)}
    (h1 : χ ∈ matterInvariants (fermions (Fin (L + 1)) (specialUnitaryHom (Fin N))))
    (h2 : ∑ v, numberAt v χ = (K : ℂ) • χ) (h0 : χ ≠ 0) : ∃ k ≤ L + 1, K = N * k := by
  have hdiag := partialCharge_self_eq h1
  have h3 : (N : ℂ) • partialCharge (chainCd L N) (chainC L N) (site L) (L + 1) 0 0 χ =
      (K : ℂ) • χ := by
    rw [← h2, ← LinearMap.sum_apply, sum_numberAt, LinearMap.sum_apply,
      Finset.sum_congr rfl fun j _ ↦ hdiag j 0, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  obtain ⟨S, hS⟩ : ∃ S, (occupationBasis (Fin (L + 1))).repr χ S ≠ 0 := by
    by_contra h4
    push Not at h4
    exact h0 ((occupationBasis (Fin (L + 1))).repr.map_eq_zero_iff.1 (Finsupp.ext h4))
  have h4 : ∀ S : Fin (L + 1) → Finset (Fin N),
      partialCharge (chainCd L N) (chainC L N) (site L) (L + 1) 0 0
        (occupationBasis (Fin (L + 1)) S) =
          ((Finset.univ.filter fun v ↦ 0 ∈ S v).card : ℂ) • occupationBasis (Fin (L + 1)) S :=
    fun S ↦ by
      rw [partialCharge_eq, LinearMap.sum_apply,
        Finset.sum_congr rfl fun v _ ↦ number_occupationBasis v 0 S, ← Finset.sum_filter,
        Finset.sum_const, Nat.cast_smul_eq_nsmul ℂ]
  have h5 := congrArg (fun x ↦ (occupationBasis (Fin (L + 1))).repr x S) h3
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at h5
  rw [repr_of_diagonal h4, ← mul_assoc] at h5
  exact ⟨_, (Finset.card_le_univ _).trans_eq (Fintype.card_fin _),
    (by exact_mod_cast mul_right_cancel₀ hS h5 :
    N * (Finset.univ.filter fun v ↦ 0 ∈ S v).card = K).symm⟩

/-- **The ground state of the `SU(N)` lattice gauge theory with fermions on an open chain is
unique**, in every sector of the gauge-invariant states with a given number of fermions, without a
cutoff of the electric field and for all couplings: `N ≥ 1`, any real electric couplings `κ_e` and
masses `m_v`.

The amplitudes `ε_e` are different from zero on the links from `l` to `r` and vanish on the others,
of which there is at most one at each end. A site outside the interval has a conserved number `ν v`
of fermions; it is a static charge in the antisymmetric representation with `ν v` boxes, for
`ν v = 1` the defining one and for `ν v = N - 1` its conjugate. For `l = 0` and `r = L` there are no
such sites. If the sector is not zero, its lowest eigenvalue `E` is simple, and all other
eigenvalues are at least `E + Δ` with a `Δ > 0`, which depends on `L` and on the couplings. -/
theorem exists_unique_groundState [NeZero N] (ht : IsColourBasis t) (κ : Fin L → ℝ)
    (m : Fin (L + 1) → ℝ) {ε : Fin L → ℂ} {l r K : ℕ} {ν : ℕ → ℕ} (hl : l ≤ 1) (hr : r ≤ L)
    (hr' : L ≤ r + 1) (hε : ∀ e : Fin L, l ≤ e → (e : ℕ) < r → ε e ≠ 0)
    (hε0 : ∀ e : Fin L, (e : ℕ) < l ∨ r ≤ e → ε e = 0)
    (hne : physicalSector (N := N) L l r K ν ≠ ⊥) :
    ∃ (E Δ : ℝ) (Φ : (⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin N)) ⊗[ℂ]
        (⨂[ℂ] _ : Fin L, Space (specialUnitaryHom (Fin N)))), 0 < Δ ∧
      Φ ∈ physicalSector L l r K ν ∧ Φ ≠ 0 ∧ hamiltonian ht κ m ε Φ = (E : ℂ) • Φ ∧
      ∀ Ψ ∈ physicalSector L l r K ν, ∀ μ : ℂ, Ψ ≠ 0 → hamiltonian ht κ m ε Ψ = μ • Ψ →
        (μ = E ∧ Ψ ∈ Submodule.span ℂ {Φ}) ∨ ((E + Δ : ℝ) : ℂ) ≤ μ := by
  -- the number of fermions is `N k`
  obtain ⟨Ψ₀, hΨ₀, hΨ₀'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨χ₀, ⟨hχ₁, hχ₂, hχ₃⟩, hχ₀⟩ := mem_physicalSector.1 hΨ₀
  have hχ₀' : χ₀ ≠ 0 := fun h ↦ hΨ₀' (by rw [← hχ₀, h, map_zero])
  obtain ⟨k, hk, rfl⟩ := exists_eq_mul_of_mem_matterInvariants hχ₁ hχ₂ hχ₀'
  have hb := isAdjoint_jw (V := Fin (L + 1)) (D := specialUnitaryHom (Fin N))
  have hF := isFermion_jw (V := Fin (L + 1)) (D := specialUnitaryHom (Fin N))
  obtain ⟨φ, hφ, hspan, hsq⟩ := exists_chainBasis hb hF (injOn_site (L := L)) hk
    (isOccupation k) (isFull k)
  have hnum : ∀ p < L + 1, ∀ x, colourHop (chainCd L N) (chainC L N) (site L p) (site L p) (φ x) =
      ((x.val p).card : ℂ) • φ x := fun p hp x ↦ by
    have h1 := hφ.number p x
    rwa [ColourChain.number, ite_eq_left hp] at h1
  set A : Module.End ℂ (⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin N)) :=
    ∑ e, (κ e : ℂ) • leftChargeSquare t e + ∑ v, (m v : ℂ) • numberAt v with hAdef
  -- the electric energy and the masses are self-adjoint
  have hQ : ∀ n i j, IsAdjoint (occupationBasis (Fin (L + 1)))
      (partialCharge (chainCd L N) (chainC L N) (site L) n i j)
      (partialCharge (chainCd L N) (chainC L N) (site L) n j i) := fun n i j ↦
    IsAdjoint.sum _ fun p _ ↦ (hb _ i).symm.mul (hb _ j)
  have hA : IsAdjoint (occupationBasis (Fin (L + 1))) A A := by
    refine (IsAdjoint.sum _ fun e _ ↦ ?_).add (IsAdjoint.sum _ fun v _ ↦ ?_)
    · have h1 : IsAdjoint (occupationBasis (Fin (L + 1))) (leftChargeSquare t e)
          (leftChargeSquare t e) := by
        rw [leftChargeSquare_eq ht]
        have h2 : IsAdjoint (occupationBasis (Fin (L + 1)))
            (chargeSquare (chainCd L N) (chainC L N) (site L) (e + 1))
            (chargeSquare (chainCd L N) (chainC L N) (site L) (e + 1)) :=
          IsAdjoint.sum _ fun i _ ↦ IsAdjoint.sum _ fun j _ ↦ (hQ _ i j).mul (hQ _ j i)
        have h3 : IsAdjoint (occupationBasis (Fin (L + 1)))
            (∑ i, partialCharge (chainCd L N) (chainC L N) (site L) (e + 1) i i)
            (∑ i, partialCharge (chainCd L N) (chainC L N) (site L) (e + 1) i i) :=
          IsAdjoint.sum _ fun i _ ↦ hQ _ i i
        have h4 := (h2.add ((h3.mul h3).smul (-(1 / N : ℂ)))).smul (1 / 2 : ℂ)
        simpa [sub_eq_add_neg] using h4
      have h2 := h1.smul (κ e : ℂ)
      rwa [Complex.star_def, Complex.conj_ofReal] at h2
    · have h1 : IsAdjoint (occupationBasis (Fin (L + 1))) (numberAt v)
          (numberAt (N := N) v) := by
        rw [numberAt_eq]
        exact isAdjoint_colourHop hb v v
      have h2 := h1.smul (m v : ℂ)
      rwa [Complex.star_def, Complex.conj_ofReal] at h2
  -- they are diagonal in the basis of chains of diagrams
  have hA' : ∀ x, ∃ a : ℂ, A (φ x) = a • φ x := fun x ↦ by
    have h1 : ∀ e : Fin L, ∃ z : ℂ, leftChargeSquare t e (φ x) = z • φ x := fun e ↦ by
      have hz := hsq (e + 1) (by have := e.is_lt; omega) x
      generalize ((rowValue (StripPaths.count x.val ((e : ℕ) + 1)) : ℤ) : ℂ) = z at hz
      have h2 : (∑ i, partialCharge (chainCd L N) (chainC L N) (site L) (e + 1) i i) (φ x) =
          (∑ p ∈ Finset.range ((e : ℕ) + 1), ((x.val p).card : ℂ)) • φ x := by
        rw [sum_partialCharge_self, LinearMap.sum_apply, Finset.sum_smul]
        refine Finset.sum_congr rfl fun p hp ↦ hnum p ?_ x
        have h3 := Finset.mem_range.1 hp
        have := e.is_lt
        omega
      generalize ∑ p ∈ Finset.range ((e : ℕ) + 1), ((x.val p).card : ℂ) = s at h2
      refine ⟨1 / 2 * (z - 1 / N * (s * s)), ?_⟩
      rw [leftChargeSquare_eq ht, LinearMap.smul_apply, LinearMap.sub_apply, hz,
        LinearMap.smul_apply, mul_apply_eq_comp, h2, map_smul, h2]
      module
    choose z hz using h1
    refine ⟨∑ e, (κ e : ℂ) * z e + ∑ v : Fin (L + 1), (m v : ℂ) * (x.val v).card, ?_⟩
    rw [hAdef, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply, add_smul,
      Finset.sum_smul, Finset.sum_smul]
    congr 1
    · exact Finset.sum_congr rfl fun e _ ↦ by rw [LinearMap.smul_apply, hz, smul_smul]
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      have h2 := hnum v v.is_lt x
      rw [site_val] at h2
      rw [LinearMap.smul_apply, numberAt_eq, h2, smul_smul]
  -- the sector in the space of the matter
  have hmem : ∀ {χ : ⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin N)},
      χ ∈ Submodule.span ℂ (φ '' StripPaths.sectorChains (Fintype.card (Fin N)) (L + 1) k l r ν) ↔
        χ ∈ matterInvariants (fermions (Fin (L + 1)) (specialUnitaryHom (Fin N))) ∧
          ∑ v, numberAt v χ = ((N * k : ℕ) : ℂ) • χ ∧ ∀ v : Fin (L + 1), (v : ℕ) < l ∨ r < v →
            numberAt v χ = (ν v : ℂ) • χ := fun {χ} ↦ by
    have h1 : (∀ v < L + 1, v < l ∨ r < v → ColourChain.number (chainCd L N) (chainC L N) (site L)
        (L + 1) v χ = (ν v : ℂ) • χ) ↔ ∀ v : Fin (L + 1), (v : ℕ) < l ∨ r < v →
          numberAt v χ = (ν v : ℂ) • χ := by
      refine ⟨fun h v hv ↦ ?_, fun h v hv hv' ↦ ?_⟩
      · have h2 := h v v.is_lt hv
        rwa [ColourChain.number, ite_eq_left v.is_lt, site_val, ← numberAt_eq] at h2
      · have h2 := h (site L v) (by rwa [val_site hv])
        rw [val_site hv] at h2
        rwa [ColourChain.number, ite_eq_left hv, ← numberAt_eq]
    constructor
    · intro h
      have h2 : χ ∈ Submodule.span ℂ (Set.range φ) :=
        Submodule.span_mono (Set.image_subset_range _ _) h
      have h3 := (mem_chargeSpace_iff hk).1 (hspan ▸ h2)
      exact ⟨h3.1, h3.2, h1.1 ((hφ.mem_span_sector h2).1 h)⟩
    · rintro ⟨g1, g2, g3⟩
      have h2 : χ ∈ Submodule.span ℂ (Set.range φ) := hspan ▸ (mem_chargeSpace_iff hk).2 ⟨g1, g2⟩
      exact (hφ.mem_span_sector h2).2 (h1.2 g3)
  have hnonempty : (StripPaths.sectorChains (Fintype.card (Fin N)) (L + 1) k l r ν).Nonempty := by
    by_contra h
    have h1 := hmem.2 ⟨hχ₁, hχ₂, hχ₃⟩
    rw [Set.not_nonempty_iff_eq_empty.1 h, Set.image_empty, Submodule.span_empty,
      Submodule.mem_bot] at h1
    exact hχ₀' h1
  obtain ⟨E, Δ, χ, h1, h2, h3, h4, -, h5⟩ := hφ.exists_unique_groundState
    (isHopRep hb hF injOn_site) hl (by omega : r < L + 1) (by omega) (t := amplitude ε)
    (fun v hv hv' ↦ by
      rw [amplitude, dite_eq_left (by omega)]
      exact hε ⟨v, by omega⟩ hv hv')
    (fun v hv ↦ by
      rw [amplitude]
      split_ifs with h
      · exact hε0 ⟨v, h⟩ hv
      · rfl) hA hA' hnonempty
  have hH : A + StripPaths.hopTerms (left (chainCd L N) (chainC L N) (site L))
      (right (chainCd L N) (chainC L N) (site L)) (L + 1) (amplitude ε) =
        matterHamiltonian t κ m ε := by
    rw [matterHamiltonian, matterHops_eq]
  rw [hH] at h4 h5
  have hsector : ∀ {Ψ : (⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin N)) ⊗[ℂ]
      (⨂[ℂ] _ : Fin L, Space (specialUnitaryHom (Fin N)))},
      Ψ ∈ physicalSector L l r (N * k) ν ↔ ∃ χ ∈ Submodule.span ℂ
        (φ '' StripPaths.sectorChains (Fintype.card (Fin N)) (L + 1) k l r ν), dressed L χ = Ψ :=
    fun {Ψ} ↦ by
      rw [mem_physicalSector]
      exact exists_congr fun χ ↦ and_congr_left fun _ ↦ hmem.symm
  refine ⟨E, Δ, dressed L χ, h1, hsector.2 ⟨χ, h2, rfl⟩,
    fun h ↦ h3 (dressed_injective (h.trans (map_zero _).symm)), ?_, fun Ψ hΨ μ hΨ0 hμ ↦ ?_⟩
  · rw [hamiltonian_dressed ht κ m ε (hmem.1 h2).1, h4, map_smul]
  · obtain ⟨χ', hχ', rfl⟩ := hsector.1 hΨ
    rw [hamiltonian_dressed ht κ m ε (hmem.1 hχ').1, ← map_smul,
      dressed_injective.eq_iff] at hμ
    refine (h5 χ' hχ' μ (fun h ↦ hΨ0 (by rw [h, map_zero])) hμ).imp_left fun ⟨g1, g2⟩ ↦ ⟨g1, ?_⟩
    obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.1 g2
    exact Submodule.mem_span_singleton.2 ⟨z, (map_smul _ _ _).symm⟩

/-- A chain of diagrams with the given numbers at the ends shows that the sector is not zero. -/
theorem physicalSector_ne_bot [NeZero N] {l r k : ℕ} {ν : ℕ → ℕ} (hk : k ≤ L + 1)
    (hne : (StripPaths.sectorChains N (L + 1) k l r ν).Nonempty) :
    physicalSector (N := N) L l r (N * k) ν ≠ ⊥ := fun h ↦ by
  have hb := isAdjoint_jw (V := Fin (L + 1)) (D := specialUnitaryHom (Fin N))
  have hF := isFermion_jw (V := Fin (L + 1)) (D := specialUnitaryHom (Fin N))
  obtain ⟨φ, hφ, hspan, -⟩ := exists_chainBasis hb hF (injOn_site (L := L)) hk
    (isOccupation k) (isFull k)
  rw [← Fintype.card_fin N] at hne
  obtain ⟨x, hx⟩ := hne
  have h1 := (mem_chargeSpace_iff hk).1 (hspan ▸ Submodule.subset_span ⟨x, rfl⟩ :
    φ x ∈ chargeSpace (chainCd L N) (chainC L N) (site L) (L + 1) k)
  have h2 : dressed L (φ x) ∈ physicalSector (N := N) L l r (N * k) ν := by
    refine mem_physicalSector.2 ⟨_, ⟨h1.1, h1.2, fun v hv ↦ ?_⟩, rfl⟩
    have h3 := hφ.number v x
    rwa [ColourChain.number, ite_eq_left v.is_lt, site_val, ← numberAt_eq, hx v v.is_lt hv] at h3
  rw [h, Submodule.mem_bot] at h2
  have h3 := hφ.inner_self x
  rw [dressed_injective (h2.trans (map_zero _).symm), map_zero] at h3
  exact zero_ne_one h3

/-- **Without static charges**: for every number `N k` of fermions, at most the number of all
states, the ground state among the gauge-invariant states is unique. -/
theorem exists_unique_groundState_mul [NeZero N] (ht : IsColourBasis t) (κ : Fin L → ℝ)
    (m : Fin (L + 1) → ℝ) {ε : Fin L → ℂ} (hε : ∀ e, ε e ≠ 0) {k : ℕ} (hk : k ≤ L + 1) :
    ∃ (E Δ : ℝ) (Φ : (⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin N)) ⊗[ℂ]
        (⨂[ℂ] _ : Fin L, Space (specialUnitaryHom (Fin N)))), 0 < Δ ∧
      Φ ∈ physicalSector L 0 L (N * k) 0 ∧ Φ ≠ 0 ∧ hamiltonian ht κ m ε Φ = (E : ℂ) • Φ ∧
      ∀ Ψ ∈ physicalSector L 0 L (N * k) 0, ∀ μ : ℂ, Ψ ≠ 0 → hamiltonian ht κ m ε Ψ = μ • Ψ →
        (μ = E ∧ Ψ ∈ Submodule.span ℂ {Φ}) ∨ ((E + Δ : ℝ) : ℂ) ≤ μ :=
  exists_unique_groundState ht κ m (by omega) le_rfl (by omega) (fun e _ _ ↦ hε e)
    (fun e he ↦ by have := e.is_lt; omega)
    (physicalSector_ne_bot hk ⟨StripPaths.top hk, fun v hv hv' ↦ by omega⟩)

/-- **With static charges at the ends**: the first site has one fermion, a charge in the defining
representation, the last site has `N - 1` fermions, a charge in the conjugate representation, and
these two sites do not hop. There are `N (k + 1)` fermions in all, `N k` of them on the sites
between the charges, `k ≤ M`, `M` the number of these sites. The ground state of this sector, the
string between the two charges with all its breakings, is unique. -/
theorem exists_unique_groundState_string [NeZero N] {M : ℕ} (ht : IsColourBasis t)
    (κ : Fin (M + 1) → ℝ) (m : Fin (M + 1 + 1) → ℝ) {ε : Fin (M + 1) → ℂ}
    (hε : ∀ e : Fin (M + 1), 1 ≤ (e : ℕ) → (e : ℕ) < M → ε e ≠ 0)
    (hε0 : ∀ e : Fin (M + 1), (e : ℕ) < 1 ∨ M ≤ (e : ℕ) → ε e = 0) {k : ℕ} (hk : k ≤ M) :
    ∃ (E Δ : ℝ) (Φ : (⨂[ℂ] _ : Fin (M + 1 + 1), FermionFock.Fock (Fin N)) ⊗[ℂ]
        (⨂[ℂ] _ : Fin (M + 1), Space (specialUnitaryHom (Fin N)))), 0 < Δ ∧
      Φ ∈ physicalSector (M + 1) 1 M (N * (k + 1)) (fun v ↦ if v = 0 then 1 else N - 1) ∧ Φ ≠ 0 ∧
      hamiltonian ht κ m ε Φ = (E : ℂ) • Φ ∧
      ∀ Ψ ∈ physicalSector (M + 1) 1 M (N * (k + 1)) (fun v ↦ if v = 0 then 1 else N - 1),
        ∀ μ : ℂ, Ψ ≠ 0 → hamiltonian ht κ m ε Ψ = μ • Ψ →
          (μ = E ∧ Ψ ∈ Submodule.span ℂ {Φ}) ∨ ((E + Δ : ℝ) : ℂ) ≤ μ :=
  exists_unique_groundState ht κ m le_rfl (by omega) le_rfl hε hε0
    (physicalSector_ne_bot (by omega) ⟨⟨_, StripPaths.isChain_stringChain hk⟩,
      StripPaths.stringChain_mem M k⟩)

end FermionChain

end LGT

end
