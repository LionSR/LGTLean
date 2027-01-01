/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionGaussian.Covariance
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Gaussian vectors of the fermionic Fock space

A nonzero vector `v` of the Fock space of `|n|` fermionic modes is **Gaussian** when it is
annihilated by `|n|` linearly independent combinations `Σ_k (f_k α_k + g_k α†_k)` of the modes,
the largest possible number (`LGT.FermionFock.IsGaussian`): the space of all combinations
annihilating a nonzero vector is isotropic for the anticommutator
(`LGT.FermionFock.sum_mul_swap_eq_zero_of_mem_annihilators`). Such vectors are the pure Gaussian
states of the physics literature, the vacua of the quasi-particle modes of the quadratic
Hamiltonians.

* A vector is Gaussian if and only if its covariance matrix satisfies `Γ² = -1` in the Majorana
  form, or `Γ Γ† = 1/4` in the Dirac form (`LGT.FermionFock.isGaussian_iff_covMajorana`,
  `LGT.FermionFock.isGaussian_iff_covDirac`).
* **A Gaussian vector is determined up to a scalar by its covariance matrix**
  (`LGT.FermionFock.IsGaussian.exists_eq_smul`). The projections `1 - C` and `C` onto the kernel
  and the range of `C = ⟨X X†⟩` split every mode operator into one that annihilates every vector
  `w` with the covariance matrix of `v`, and one whose adjoint annihilates `v`. Moving the
  former through a word in the mode operators shows that `⟨v, X_{A₁} ⋯ X_{A_k} u⟩ = 0` for the
  component `u` of `w` orthogonal to `v`. The Fock space is irreducible under the mode operators
  (`LGT.FermionFock.eq_top_of_nambu_mem`), so `u = 0`.

Sources: Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837, `U1PEPS.tex`, lines 677–690
(`Γ† Γ ≤ 1` with equality for pure states), 1898–1899 (`Γ Γ† = 1/4`) and 1960–1964 ("Gaussian
states are completely classified by their covariance matrices"); Zohar and Cirac,
arXiv:1710.11013, `MC.tex`, line 420. Both papers refer to Bravyi for these facts and give no
definition of a Gaussian state; the definition here is by annihilation operators.

## Main definitions

* `LGT.FermionFock.field` — the operator `Σ_k (f_k α_k + g_k α†_k)`.
* `LGT.FermionFock.annihilators` — the combinations of the modes annihilating a vector.
* `LGT.FermionFock.IsGaussian`.

## Main results

* `LGT.FermionFock.IsGaussian.of_linearIndependent` — `|n|` independent annihilators suffice.
* `LGT.FermionFock.isGaussian_iff_corr`, `LGT.FermionFock.isGaussian_iff_covDirac`,
  `LGT.FermionFock.isGaussian_iff_covMajorana`.
* `LGT.FermionFock.IsGaussian.exists_eq_smul`.
* `LGT.FermionFock.isGaussian_one` — the vacuum is Gaussian.
* `LGT.FermionFock.IsGaussian.secondQ` — canonical transformations preserve Gaussian vectors.
* `LGT.FermionFock.IsGaussian.parity_eq_or` — a Gaussian vector is even or odd.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace LGT

namespace FermionFock

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Irreducibility of the Fock space -/

omit [DecidableEq n] in
/-- A vector annihilated by every `c_a` is a multiple of the vacuum. -/
theorem eq_smul_one_of_forall_c {y : Fock n} (h : ∀ a, c a y = 0) : y = fockInner n 1 y • 1 := by
  classical
  refine ext_fockInner fun u ↦ ?_
  induction u using cdag_induction with
  | h1 => simp
  | hadd x x' hx hx' => rw [map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hx']
  | hsmul r x hx => rw [map_smulₛₗ, LinearMap.smul_apply, LinearMap.smul_apply, hx]
  | hcdag a x _ => rw [fockInner_cdag_left, fockInner_cdag_left, h, map_smul, c_one, smul_zero]

omit [Fintype n] in
/-- **The Fock space is irreducible under the modes**: a subspace that contains a nonzero vector and
is mapped to itself by every `c_a` and `c†_a` is the whole space. -/
theorem eq_top_of_nambu_mem [Finite n] {K : Submodule ℂ (Fock n)} (hK : ∀ A, ∀ x ∈ K, nambu A x ∈ K)
    {x : Fock n} (hx : x ∈ K) (hx0 : x ≠ 0) : K = ⊤ := by
  have := Fintype.ofFinite n
  have h : ∀ s : Finset n, ∃ y ∈ K, y ≠ 0 ∧ ∀ a ∈ s, c a y = 0 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => exact ⟨x, hx, hx0, by simp⟩
    | insert a s _ ih =>
      obtain ⟨y, hy, hy0, hs⟩ := ih
      by_cases ha : c a y = 0
      · exact ⟨y, hy, hy0, fun b hb ↦ (Finset.mem_insert.mp hb).elim (fun h ↦ h ▸ ha) (hs b)⟩
      · refine ⟨c a y, hK (Sum.inr a) y hy, ha, fun b hb ↦ ?_⟩
        have hab := LinearMap.congr_fun (c_c b a) y
        simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.zero_apply] at hab
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact LinearMap.congr_fun (c_mul_self b) y
        · rwa [hs b hb, map_zero, add_zero] at hab
  obtain ⟨y, hy, hy0, hc⟩ := h Finset.univ
  have hy1 := eq_smul_one_of_forall_c fun a ↦ hc a (Finset.mem_univ a)
  have hz : fockInner n 1 y ≠ 0 := fun h ↦ hy0 (by rw [hy1, h, zero_smul])
  have h1 : (1 : Fock n) ∈ K := by
    rw [hy1] at hy
    exact (K.smul_mem_iff hz).mp hy
  refine (Submodule.eq_top_iff'.mpr fun z ↦ ?_)
  induction z using cdag_induction with
  | h1 => exact h1
  | hadd z z' hz hz' => exact K.add_mem hz hz'
  | hsmul r z hz => exact K.smul_mem r hz
  | hcdag a z hz => exact hK (Sum.inl a) z hz

/-! ### Linear combinations of the modes -/

/-- **The operator `Σ_k (f_k α_k + g_k α†_k)`** of a vector `(f, g)`, that is, `Σ_B w_B X_B†` for
`X = (α†, α)`. -/
def field : (n ⊕ n → ℂ) →ₗ[ℂ] Module.End ℂ (Fock n) :=
  Fintype.linearCombination ℂ fun B ↦ nambu B.swap

theorem field_apply (w : n ⊕ n → ℂ) : field w = ∑ B, w B • nambu B.swap :=
  rfl

theorem field_apply_apply (w : n ⊕ n → ℂ) (v : Fock n) :
    field w v = ∑ B, w B • nambu B.swap v := by
  rw [field_apply, LinearMap.sum_apply]
  rfl

theorem field_elim (f g : n → ℂ) :
    field (Sum.elim f g) = ∑ a, f a • c a + ∑ a, g a • cdag a := by
  rw [field_apply, Fintype.sum_sum_type]
  rfl

/-- `{Σ_B w_B X_B†, X_A} = w_A`. -/
theorem field_mul_nambu (w : n ⊕ n → ℂ) (A : n ⊕ n) :
    field w * nambu A + nambu A * field w = w A • (1 : Module.End ℂ (Fock n)) := by
  rw [field_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.sum_eq_single A]
  · rw [smul_mul_assoc, mul_smul_comm, ← smul_add, add_comm, nambu_mul_nambu_swap, ite_eq_left rfl]
  · intro B _ hB
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add, add_comm, nambu_mul_nambu_swap,
      ite_eq_right hB.symm, smul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ A) h

theorem field_nambu_apply (w : n ⊕ n → ℂ) (A : n ⊕ n) (x : Fock n) :
    field w (nambu A x) = w A • x - nambu A (field w x) := by
  have h := LinearMap.congr_fun (field_mul_nambu w A) x
  simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply,
    one_apply_eq_self] at h
  rw [← h, add_sub_cancel_right]

/-- **The anticommutator of two combinations of the modes**: `{φ(w), φ(w')} = Σ_A w_A w'_{A†}`. -/
theorem field_mul_field (w w' : n ⊕ n → ℂ) :
    field w * field w' + field w' * field w =
      (∑ A, w A.swap * w' A) • (1 : Module.End ℂ (Fock n)) := by
  rw [field_apply w', Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_smul]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_add, field_mul_nambu, smul_smul, mul_comm]

/-- **The combinations of the modes that annihilate a vector.** -/
def annihilators (v : Fock n) : Submodule ℂ (n ⊕ n → ℂ) :=
  LinearMap.ker ((LinearMap.applyₗ v).comp field)

theorem mem_annihilators {v : Fock n} {w : n ⊕ n → ℂ} : w ∈ annihilators v ↔ field w v = 0 :=
  Iff.rfl

/-- **The annihilators of a nonzero vector are isotropic** for the anticommutator. -/
theorem sum_mul_swap_eq_zero_of_mem_annihilators {v : Fock n} (hv : v ≠ 0) {w w' : n ⊕ n → ℂ}
    (hw : w ∈ annihilators v) (hw' : w' ∈ annihilators v) : ∑ A, w A.swap * w' A = 0 := by
  have h := LinearMap.congr_fun (field_mul_field w w') v
  simp only [LinearMap.add_apply, mul_apply_eq_comp, mem_annihilators.mp hw,
    mem_annihilators.mp hw', map_zero, add_zero, LinearMap.smul_apply, one_apply_eq_self] at h
  exact (smul_eq_zero.mp h.symm).resolve_right hv

/-- The annihilators are the kernel of `C`. -/
theorem annihilators_eq_ker {v : Fock n} (hv : v ≠ 0) :
    annihilators v = LinearMap.ker (corr v).mulVecLin := by
  ext w
  rw [mem_annihilators, LinearMap.mem_ker, mulVecLin_apply, corr_mulVec_eq_zero_iff hv,
    field_apply_apply]

/-! ### Gaussian vectors -/

/-- **Gaussian vectors**: a nonzero vector annihilated by `|n|` linearly independent combinations of
the `|n|` modes and their adjoints. These are the pure Gaussian states of arXiv:1507.08837
(lines 677–690) and arXiv:1710.11013 (line 420). -/
structure IsGaussian (v : Fock n) : Prop where
  ne_zero : v ≠ 0
  finrank_annihilators : Module.finrank ℂ (annihilators v) = Fintype.card n

/-- The dimensions of the kernels of `C` and `1 - C` agree. -/
private theorem finrank_ker_one_sub {v : Fock n} (hv : v ≠ 0) :
    Module.finrank ℂ (LinearMap.ker (1 - corr v).mulVecLin) =
      Module.finrank ℂ (LinearMap.ker (corr v).mulVecLin) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (corr v).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker (1 - corr v).mulVecLin
  have h3 : (1 - corr v).rank = (corr v).rank := by
    rw [one_sub_corr hv, rank_transpose]
    exact rank_submatrix (corr v) (Equiv.sumComm n n) (Equiv.sumComm n n)
  rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin] at h3
  omega

private theorem disjoint_ker {v : Fock n} :
    Disjoint (LinearMap.ker (corr v).mulVecLin) (LinearMap.ker (1 - corr v).mulVecLin) := by
  rw [Submodule.disjoint_def]
  intro w h1 h2
  rw [LinearMap.mem_ker, mulVecLin_apply] at h1 h2
  rwa [sub_mulVec, one_mulVec, h1, sub_zero] at h2

/-- At most `|n|` independent combinations of the modes annihilate a nonzero vector. -/
theorem finrank_annihilators_le {v : Fock n} (hv : v ≠ 0) :
    Module.finrank ℂ (annihilators v) ≤ Fintype.card n := by
  have h := Submodule.finrank_add_finrank_le_of_disjoint (disjoint_ker (v := v))
  rw [finrank_ker_one_sub hv, Module.finrank_fintype_fun_eq_card, Fintype.card_sum] at h
  rw [annihilators_eq_ker hv]
  omega

/-- **`|n|` linearly independent annihilators make a vector Gaussian.** -/
theorem IsGaussian.of_linearIndependent {v : Fock n} (hv : v ≠ 0) {κ : Type*} [Fintype κ]
    (hκ : Fintype.card κ = Fintype.card n) {w : κ → n ⊕ n → ℂ} (hw : LinearIndependent ℂ w)
    (h : ∀ i, field (w i) v = 0) : IsGaussian v where
  ne_zero := hv
  finrank_annihilators := by
    refine le_antisymm (finrank_annihilators_le hv) ?_
    rw [← hκ, ← finrank_span_eq_card hw]
    exact Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr h))

/-- **A vector is Gaussian if and only if `C² = C`.** -/
theorem isGaussian_iff_corr {v : Fock n} (hv : v ≠ 0) :
    IsGaussian v ↔ corr v * corr v = corr v := by
  have hdim := finrank_ker_one_sub hv
  have hdis := disjoint_ker (v := v)
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (corr v).mulVecLin)
    (LinearMap.ker (1 - corr v).mulVecLin)
  rw [disjoint_iff.mp hdis, finrank_bot, add_zero, hdim, ← annihilators_eq_ker hv] at hadd
  have hcard : Module.finrank ℂ (n ⊕ n → ℂ) = Fintype.card n + Fintype.card n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum]
  constructor
  · intro h
    have htop : annihilators v ⊔ LinearMap.ker (1 - corr v).mulVecLin = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [hadd, h.finrank_annihilators, hcard]
    have h0 : corr v * (1 - corr v) = 0 := by
      refine ext_of_mulVec_single fun A ↦ ?_
      obtain ⟨w, hw, w', hw', hww'⟩ :=
        Submodule.mem_sup.mp (htop.symm ▸ Submodule.mem_top (x := (Pi.single A 1 : n ⊕ n → ℂ)))
      rw [annihilators_eq_ker hv, LinearMap.mem_ker, mulVecLin_apply] at hw
      rw [LinearMap.mem_ker, mulVecLin_apply] at hw'
      rw [← hww', mulVec_add, ← mulVec_mulVec w', hw', mulVec_zero, add_zero, mul_sub, mul_one,
        sub_mulVec, ← mulVec_mulVec, hw, mulVec_zero, sub_zero, zero_mulVec]
    rw [mul_sub, mul_one, sub_eq_zero] at h0
    exact h0.symm
  · intro h
    have htop : annihilators v ⊔ LinearMap.ker (1 - corr v).mulVecLin = ⊤ := by
      refine Submodule.eq_top_iff'.mpr fun w ↦ Submodule.mem_sup.mpr
        ⟨(1 - corr v) *ᵥ w, ?_, corr v *ᵥ w, ?_, ?_⟩
      · rw [annihilators_eq_ker hv, LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, mul_sub,
          mul_one, h, sub_self, zero_mulVec]
      · rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, sub_mul, one_mul, h, sub_self,
          zero_mulVec]
      · rw [sub_mulVec, one_mulVec, sub_add_cancel]
    rw [htop, finrank_top, hcard] at hadd
    exact ⟨hv, by omega⟩

/-- **A vector is Gaussian if and only if `Γ Γ† = 1/4`** in the Dirac form. The
source states that a pure state has this property. Source: arXiv:1507.08837, lines 1898–1899. -/
theorem isGaussian_iff_covDirac {v : Fock n} (hv : v ≠ 0) :
    IsGaussian v ↔ covDirac v * (covDirac v)ᴴ = (1 / 4 : ℂ) • 1 := by
  rw [isGaussian_iff_corr hv, covDirac_mul_conjTranspose_eq_iff hv]

/-- **A vector is Gaussian if and only if `Γ² = -1`** in the Majorana form. The
source states that a pure state has this property. Source: arXiv:1507.08837, lines 682 and 690. -/
theorem isGaussian_iff_covMajorana {v : Fock n} (hv : v ≠ 0) :
    IsGaussian v ↔ covMajorana v * covMajorana v = -1 := by
  rw [isGaussian_iff_corr hv, covMajorana_mul_self_eq_iff hv]

namespace IsGaussian

theorem corr_mul_self {v : Fock n} (hv : IsGaussian v) : corr v * corr v = corr v :=
  (isGaussian_iff_corr hv.ne_zero).mp hv

/-- **The covariance matrix of a Gaussian vector is pure**: `Γ Γ† = 1/4`. Source:
arXiv:1507.08837, lines 1898–1899. -/
theorem covDirac_mul_conjTranspose {v : Fock n} (hv : IsGaussian v) :
    covDirac v * (covDirac v)ᴴ = (1 / 4 : ℂ) • 1 :=
  (isGaussian_iff_covDirac hv.ne_zero).mp hv

/-- **The Majorana covariance matrix of a Gaussian vector satisfies `Γ² = -1`.** Source:
arXiv:1507.08837, lines 682 and 690. -/
theorem covMajorana_mul_self {v : Fock n} (hv : IsGaussian v) :
    covMajorana v * covMajorana v = -1 :=
  (isGaussian_iff_covMajorana hv.ne_zero).mp hv

theorem smul {v : Fock n} (hv : IsGaussian v) {z : ℂ} (hz : z ≠ 0) : IsGaussian (z • v) :=
  (isGaussian_iff_corr (smul_ne_zero hz hv.ne_zero)).mpr (by
    rw [corr_smul hz, hv.corr_mul_self])

end IsGaussian

/-! ### A Gaussian vector is determined by its covariance matrix -/

/-- The span of the vectors `X_{A₁} ⋯ X_{A_j} u` with `j < k`. -/
private def wordSpan (u : Fock n) (k : ℕ) : Submodule ℂ (Fock n) :=
  Submodule.span ℂ {x | ∃ l : List (n ⊕ n), l.length < k ∧ (l.map nambu).prod u = x}

omit [Fintype n] in
private theorem nambu_mem_wordSpan {u : Fock n} {k : ℕ} (A : n ⊕ n) {x : Fock n}
    (hx : x ∈ wordSpan u k) : nambu A x ∈ wordSpan u (k + 1) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    exact Submodule.subset_span ⟨A :: l, by simpa using hl, by simp⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- A combination of the modes that annihilates `u` shortens the words applied to `u`. -/
private theorem field_mem_wordSpan {u : Fock n} {w : n ⊕ n → ℂ} (hw : field w u = 0) :
    ∀ l : List (n ⊕ n), field w ((l.map nambu).prod u) ∈ wordSpan u l.length
  | [] => by simp [hw]
  | A :: l => by
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, field_nambu_apply]
    exact Submodule.sub_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, by simp, rfl⟩))
      (nambu_mem_wordSpan A (field_mem_wordSpan hw l))

/-- **A Gaussian vector is orthogonal to no other vector with its annihilators**: if `C(v)² = C(v)`
and `u ⟂ v` is annihilated by the annihilators of `v`, then `u = 0`. -/
theorem IsGaussian.eq_zero_of_annihilators_le {v u : Fock n} (hv : IsGaussian v)
    (hu : annihilators v ≤ annihilators u) (hvu : fockInner n v u = 0) : u = 0 := by
  have hC := hv.corr_mul_self
  have hv0 := hv.ne_zero
  let φ : n ⊕ n → n ⊕ n → ℂ := fun A B ↦ (1 - corr v) B A
  let χ : n ⊕ n → n ⊕ n → ℂ := fun A B ↦ corr v B A
  have hφ : ∀ A, field (φ A) u = 0 := fun A ↦ by
    refine hu ?_
    rw [annihilators_eq_ker hv0, LinearMap.mem_ker, mulVecLin_apply]
    funext B
    have h : corr v * (1 - corr v) = 0 := by rw [mul_sub, mul_one, hC, sub_self]
    exact congrFun (congrFun h B) A
  have hχ : ∀ A y, fockInner n v (field (χ A) y) = 0 := fun A y ↦ by
    have h : (1 - corr v) *ᵥ χ A = 0 := by
      funext B
      have h : (1 - corr v) * corr v = 0 := by rw [sub_mul, one_mul, hC, sub_self]
      exact congrFun (congrFun h B) A
    rw [one_sub_corr_mulVec_eq_zero_iff hv0] at h
    have h' := congrArg (fun x ↦ fockInner n x y) h
    simp only [map_sum, map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply,
      fockInner_nambu_left, map_zero, LinearMap.zero_apply, starRingEnd_apply, star_star] at h'
    rw [field_apply_apply, map_sum]
    simpa only [map_smul] using h'
  have hsplit : ∀ A x, nambu A.swap x = field (φ A) x + field (χ A) x := fun A x ↦ by
    rw [← LinearMap.add_apply, ← map_add, field_apply_apply, Finset.sum_eq_single A]
    · simp [φ, χ]
    · intro B _ hB
      simp [φ, χ, hB]
    · exact fun h ↦ absurd (Finset.mem_univ A) h
  have key : ∀ k, ∀ l : List (n ⊕ n), l.length = k →
      fockInner n v ((l.map nambu).prod u) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rintro (_ | ⟨A, l⟩) hl
      · simpa using hvu
      · have hspan : ∀ x ∈ wordSpan u l.length, fockInner n v x = 0 := fun x hx ↦ by
          induction hx using Submodule.span_induction with
          | mem x hx =>
            obtain ⟨l', hl', rfl⟩ := hx
            exact ih l'.length (by rw [← hl, List.length_cons]; omega) l' rfl
          | zero => exact map_zero _
          | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
          | smul r x _ hx => rw [map_smul, hx, smul_zero]
        rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, ← Sum.swap_swap A, hsplit,
          map_add, hχ, add_zero]
        exact hspan _ (field_mem_wordSpan (hφ _) l)
  by_contra hu0
  let K : Submodule ℂ (Fock n) :=
    Submodule.span ℂ (Set.range fun l : List (n ⊕ n) ↦ (l.map nambu).prod u)
  have hK : K = ⊤ := by
    refine eq_top_of_nambu_mem (x := u) (fun A x hx ↦ ?_) (Submodule.subset_span ⟨[], by simp⟩) hu0
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      exact Submodule.subset_span ⟨A :: l, by simp⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx
  have hKv : K ≤ LinearMap.ker (fockInner n v) :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun l ↦ key _ l rfl)
  rw [hK] at hKv
  exact fockInner_self_ne_zero hv0 (hKv (Submodule.mem_top (x := v)))

/-- **A Gaussian vector is determined up to a scalar by its annihilators.** -/
theorem IsGaussian.exists_eq_smul_of_annihilators_le {v w : Fock n} (hv : IsGaussian v)
    (h : annihilators v ≤ annihilators w) : ∃ z : ℂ, w = z • v := by
  refine ⟨fockInner n v w / fockInner n v v, sub_eq_zero.mp ?_⟩
  refine hv.eq_zero_of_annihilators_le (fun x hx ↦ ?_) ?_
  · have h1 := mem_annihilators.mp hx
    have h2 := mem_annihilators.mp (h hx)
    rw [mem_annihilators, map_sub, map_smul, h1, h2, smul_zero, sub_zero]
  · rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ (fockInner_self_ne_zero hv.ne_zero),
      sub_self]

/-- **A Gaussian vector is determined up to a scalar by its covariance matrix.** Source:
arXiv:1507.08837, lines 1960–1966; arXiv:1710.11013, line 420. -/
theorem IsGaussian.exists_eq_smul {v w : Fock n} (hv : IsGaussian v) (hw : w ≠ 0)
    (h : covDirac v = covDirac w) : ∃ z : ℂ, z ≠ 0 ∧ w = z • v := by
  obtain ⟨z, hz⟩ := hv.exists_eq_smul_of_annihilators_le (w := w) (by
    rw [annihilators_eq_ker hv.ne_zero, annihilators_eq_ker hw,
      corr_eq_of_covDirac_eq hv.ne_zero hw h])
  exact ⟨z, fun h0 ↦ hw (by rw [hz, h0, zero_smul]), hz⟩

/-! ### Examples and closure properties -/

/-- **The vacuum is Gaussian.** -/
theorem isGaussian_one : IsGaussian (1 : Fock n) := by
  have h1 : (1 : Fock n) ≠ 0 := one_ne_zero
  refine IsGaussian.of_linearIndependent h1 rfl
    (w := fun a : n ↦ (Pi.single (Sum.inl a) 1 : n ⊕ n → ℂ)) ?_ fun a ↦ ?_
  · exact (Pi.linearIndependent_single_one (n ⊕ n) ℂ).comp _ Sum.inl_injective
  · rw [field_apply_apply, Finset.sum_eq_single (Sum.inl a)]
    · simp
    · intro B _ hB
      rw [Pi.single_eq_of_ne hB, zero_smul]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- **Canonical transformations preserve Gaussian vectors.** -/
theorem IsGaussian.secondQ {v : Fock n} (hv : IsGaussian v) {U : Matrix n n ℂ}
    (hU : U * Uᴴ = 1) : IsGaussian (secondQ U v) := by
  rw [isGaussian_iff_corr (secondQ_ne_zero hU hv.ne_zero)]
  have hW : (fromBlocks (U.map star) 0 0 U)ᴴ * fromBlocks (U.map star) 0 0 U = 1 := by
    have h : (U.map star)ᴴ * U.map star = 1 := by
      have h := congrArg (fun M : Matrix n n ℂ ↦ M.map (starRingEnd ℂ)) (mul_eq_one_comm.mp hU)
      simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h
      exact h
    rw [fromBlocks_conjTranspose, fromBlocks_multiply, h, mul_eq_one_comm.mp hU]
    simp
  rw [corr_secondQ hU]
  set W := fromBlocks (U.map star) 0 0 U
  calc W * corr v * Wᴴ * (W * corr v * Wᴴ) = W * corr v * (Wᴴ * W) * corr v * Wᴴ := by
        simp only [Matrix.mul_assoc]
    _ = W * corr v * Wᴴ := by
        rw [hW, Matrix.mul_one, Matrix.mul_assoc W, hv.corr_mul_self]

/-- **A Gaussian vector is even or odd.** -/
theorem IsGaussian.parity_eq_or {v : Fock n} (hv : IsGaussian v) :
    parity v = v ∨ parity v = -v := by
  have hp : ∀ x : Fock n, parity (parity x) = x := fun x ↦ LinearMap.congr_fun parity_mul_self x
  have hn : ∀ A (x : Fock n), nambu A (parity x) = -parity (nambu A x) := fun A x ↦ by
    rcases A with a | a
    · exact cdag_parity a x
    · exact c_parity a x
  obtain ⟨z, hz⟩ := hv.exists_eq_smul_of_annihilators_le (w := parity v) fun w hw ↦ by
    rw [mem_annihilators, field_apply_apply] at hw ⊢
    have h : ∑ B, w B • nambu B.swap (parity v) = -parity (∑ B, w B • nambu B.swap v) := by
      simp only [hn, smul_neg, Finset.sum_neg_distrib, map_smul, map_sum]
    rw [h, hw, map_zero, neg_zero]
  have hzz : (z * z) • v = (1 : ℂ) • v := by
    rw [mul_smul, ← hz, ← map_smul, ← hz, hp, one_smul]
  rcases mul_self_eq_one_iff.mp (smul_left_injective ℂ hv.ne_zero hzz) with rfl | rfl
  · exact Or.inl (by rw [hz, one_smul])
  · exact Or.inr (by rw [hz, neg_one_smul])

end FermionFock

end LGT
