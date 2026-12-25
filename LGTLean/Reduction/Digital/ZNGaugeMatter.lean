/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.Digital.GaugeMatter
import LGTLean.Realization.HardCoreFermion
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The abelian gauge–matter interaction as an exponential

For `ℤ_N` the source writes the interaction of a link with the fermion at its source as
`𝒰_W = e^{log Q ψ†ψ}` (line 856), where `Q` is the link variable and `ψ†ψ` the number operator
of the fermion. In the group-element basis of the link `Q = Σ_g c(g) P_g` for the character `c`
of the charge, so `log Q = Σ_g ℓ(g) P_g` for any choice of logarithms `e^{ℓ(g)} = c(g)`, for
instance the principal ones. Since `ψ†ψ` is idempotent and commutes with the `P_g`, the products
`P_g ψ†ψ` are orthogonal idempotents, and
`e^{log Q ψ†ψ} = Σ_g P_g (1 + (c(g) - 1) ψ†ψ) = Σ_g P_g c(g)^{ψ†ψ}`
(`LGT.GaugeSystem.exp_logLink_mul_matterEmb`).

The library defines the interaction as the controlled gauge transformation
`𝒰_W = Σ_g P_g θ_g` (`LGT.GaugeSystem.gaugeMatterUnit`). For a staggered fermion the gauge
transformation is `θ_g = c(g)^{ψ†ψ - s}`, with the background charge `s = 0` on even and `s = 1`
on odd vertices (lines 190–200 and 815–823), so the two forms differ by the link operator
`Σ_g c(g)^s P_g = Q^s`: `e^{log Q ψ†ψ} = Q^s 𝒰_W` (`LGT.GaugeSystem.exp_logU_mul_eq_U_pow_mul`).
On even vertices they agree; on odd ones the factor `Q = det D(g)` is diagonal in the
group-element basis of the link and commutes with the free tunnelling `H_t` and the gauge–matter
term `H_GM` of the link, so both interactions give `EqHGM`
(`LGT.GaugeSystem.exp_logLink_mul_matterEmb_mul_hoppingTerm`). The library keeps `Σ_g P_g θ_g`.

Two facts about exponentials of idempotents are proved on the way: `e^{z q} = 1 + (e^z - 1) q`
for an idempotent `q` (`LGT.Digital.exp_smul_of_isIdempotentElem`), and
`e^{Σ_i z_i q_i} = 1 + Σ_i (e^{z_i} - 1) q_i` for orthogonal idempotents
(`LGT.Digital.exp_sum_smul_of_orthogonal`).

Source: Zohar, Farace, Reznik and Cirac, arXiv:1607.08121, `DigSimLong_Final.tex`: the staggered
gauge transformation of the matter (lines 190–200), the `ℤ_N` operators and gauge
transformation (lines 806–823) and the `ℤ_N` gauge–matter interaction (lines 853–857).

**Local fix (definition of `𝒰_W`):** `e^{log Q ψ†ψ} = Q^s 𝒰_W`, with `Q^s` the phase `det D(g)`
of the odd vertices recorded in `LGTLean.Reduction.Digital.GaugeMatter`. Documented in
`docs/paper-gaps/zfrc16_stator_plaquette.tex`.

## Main results

* `LGT.Digital.exp_smul_of_isIdempotentElem` — `e^{z q} = 1 + (e^z - 1) q`.
* `LGT.Digital.exp_sum_smul_of_orthogonal` — the same for orthogonal idempotents.
* `LGT.HardCoreBoson.charge_eq` — `θ_g = c(g)^{-s} (1 + (c(g) - 1) n)` for a staggered site.
* `LGT.GaugeSystem.exp_logLink_mul_matterEmb` — `e^{log Q n} = Σ_g P_g (1 + (c(g) - 1) n)`.
* `LGT.GaugeSystem.exp_logLink_mul_matterEmb_eq` — `e^{log Q n} = (Σ_g a(g)⁻¹ P_g) 𝒰_W` when
  `θ_g = a(g) (1 + (c(g) - 1) n)`.
* `LGT.GaugeSystem.exp_logLink_mul_matterEmb_mul_hoppingTerm` — the source's interaction also
  gives `EqHGM`: `e^{log Q n} H_t = H_GM e^{log Q n}`.
* `LGT.GaugeSystem.exp_logU_mul_eq_U_pow_mul` — `e^{log Q ψ†ψ} = Q^s 𝒰_W` for an abelian charge,
  the source's interaction of line 856.
-/

open Matrix NormedSpace

noncomputable section

namespace LGT

namespace Digital

section Exp

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

/-- **The exponential of a multiple of an idempotent**: `e^{z q} = 1 + (e^z - 1) q`. -/
theorem exp_smul_of_isIdempotentElem {q : 𝔸} (hq : IsIdempotentElem q) (z : ℂ) :
    exp (z • q) = 1 + (Complex.exp z - 1) • q := by
  have h1 := exp_series_hasSum_exp' (𝕂 := ℂ) (z • q)
  have h2 := exp_series_hasSum_exp' (𝕂 := ℂ) z
  rw [← Complex.exp_eq_exp_ℂ] at h2
  have h3 := (h2.smul_const q).add (hasSum_ite_eq 0 (1 - q))
  refine h1.unique (h3.congr_fun ?_) |>.trans ?_
  · intro k
    rcases k with _ | k
    · simp
    · simp only [smul_pow, hq.pow_succ_eq, smul_smul, Nat.succ_ne_zero, ite_false, add_zero,
        smul_eq_mul]
  · rw [sub_smul, one_smul]
    abel

/-- **The exponential of a combination of orthogonal idempotents**:
`e^{Σ_i z_i q_i} = 1 + Σ_i (e^{z_i} - 1) q_i`. -/
theorem exp_sum_smul_of_orthogonal {ι : Type*} {q : ι → 𝔸} (hq : OrthogonalIdempotents q)
    (z : ι → ℂ) (s : Finset ι) :
    exp (∑ i ∈ s, z i • q i) = 1 + ∑ i ∈ s, (Complex.exp (z i) - 1) • q i := by
  classical
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hne : ∀ i ∈ s, a ≠ i := fun i hi h ↦ ha (h ▸ hi)
    have hc : Commute (z a • q a) (∑ i ∈ s, z i • q i) :=
      Commute.sum_right _ _ _ fun i hi ↦ by
        rw [Commute, SemiconjBy, smul_mul_smul, smul_mul_smul, hq.ortho (hne i hi),
          hq.ortho (hne i hi).symm, smul_zero, smul_zero]
    rw [Finset.sum_insert ha, exp_add_of_commute hc, ih, exp_smul_of_isIdempotentElem (hq.idem a),
      Finset.sum_insert ha, add_mul, one_mul, mul_add, mul_one, Finset.mul_sum]
    have h0 : ∀ i ∈ s, (Complex.exp (z a) - 1) • q a * ((Complex.exp (z i) - 1) • q i) = 0 :=
      fun i hi ↦ by rw [smul_mul_smul, hq.ortho (hne i hi), smul_zero]
    rw [Finset.sum_eq_zero h0]
    abel

end Exp

end Digital

/-! ### Staggered hard-core fermions -/

namespace HardCoreBoson

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G]

/-- The number operator of a two-state site is idempotent. -/
theorem isIdempotentElem_number : IsIdempotentElem (number 𝕜) := by
  rw [IsIdempotentElem, number, diagEnd_mul]
  congr 1
  funext o
  cases o <;> simp

/-- **The gauge transformation of a staggered site**: `θ_g = c(g)^{-s} (1 + (c(g) - 1) n)`, that
is `c(g)^{n - s}`, with the background charge `s`. Source: arXiv:1607.08121, lines 190–200
and 815–823. -/
theorem charge_eq (c : G →* 𝕜ˣ) (s : ℤ) (g : G) :
    ((matter c s).charge g : Module.End 𝕜 (Bool →₀ 𝕜)) =
      ((c g ^ (-s) : 𝕜ˣ) : 𝕜) • (1 + ((c g : 𝕜) - 1) • number 𝕜) := by
  change diagEnd (chargeChar c s g) = _
  refine ext_site fun o ↦ ?_
  cases o
  · simp [diagEnd_single, chargeChar, chargeOf]
  · simp only [diagEnd_single, chargeChar, chargeOf, ite_true, LinearMap.smul_apply,
      LinearMap.add_apply, Module.End.one_apply, number_single, Finsupp.smul_single,
      smul_eq_mul, mul_one, ← Finsupp.single_add]
    congr 1
    rw [sub_eq_add_neg, zpow_add, zpow_one, Units.val_mul, mul_comm]
    ring

end HardCoreBoson

/-! ### The interaction as an exponential -/

namespace GaugeSystem

variable {G : Type*} [Group G] [Fintype G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*} {𝒜 : Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] [CompleteSpace 𝒜] (S : GaugeSystem Λ D AL AM 𝒜)
  {e : E} {P : G → AL e} (hP : (S.link e).IsGroupElementBasis P)

omit [Fintype G] [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] [CompleteSpace 𝒜] in
theorem smul_linkEmb_eq_mul_algebraMap [Ring 𝒜] [Algebra ℂ 𝒜] (S : GaugeSystem Λ D AL AM 𝒜)
    (a : ℂ) (p : AL e) : a • S.linkEmb e p = S.linkEmb e p * algebraMap ℂ 𝒜 a := by
  rw [Algebra.smul_def, Algebra.commutes]

include hP in
/-- **The exponential of a function of the link times an idempotent of the matter**: for
`log Q = Σ_g ℓ(g) P_g` and an idempotent `n` at a vertex,
`e^{log Q n} = Σ_g P_g (1 + (e^{ℓ(g)} - 1) n)`. Source: arXiv:1607.08121, lines 853–857. -/
theorem exp_logLink_mul_matterEmb (x : V) {num : AM x} (hnum : IsIdempotentElem num)
    (ℓ : G → ℂ) :
    exp ((∑ g, ℓ g • S.linkEmb e (P g)) * S.matterEmb x num) =
      ∑ g, S.linkEmb e (P g) * S.matterEmb x (1 + (Complex.exp (ℓ g) - 1) • num) := by
  have hcom := hP.map_complete (S.linkEmb e)
  have hq : OrthogonalIdempotents fun g ↦ S.linkEmb e (P g) * S.matterEmb x num := by
    refine ⟨fun g ↦ ?_, fun g h hgh ↦ ?_⟩
    · rw [IsIdempotentElem, mul_assoc, ← mul_assoc (S.matterEmb x num),
        ← (S.link_matter_commute e x _ _).eq, mul_assoc, ← map_mul, hnum.eq, ← mul_assoc,
        ← map_mul, (hP.complete.idem g).eq]
    · change _ * _ * (_ * _) = 0
      rw [mul_assoc, ← mul_assoc (S.matterEmb x num), ← (S.link_matter_commute e x _ _).eq,
        mul_assoc, ← mul_assoc, ← map_mul, hP.complete.ortho hgh, map_zero, zero_mul]
  have hsum : (∑ g, ℓ g • S.linkEmb e (P g)) * S.matterEmb x num =
      ∑ g, ℓ g • (S.linkEmb e (P g) * S.matterEmb x num) := by
    rw [Finset.sum_mul]
    simp only [smul_mul_assoc]
  rw [hsum, Digital.exp_sum_smul_of_orthogonal hq]
  simp only [map_add, map_one, map_smul, mul_add, mul_one, Finset.sum_add_distrib, mul_smul_comm]
  rw [hcom.complete]

include hP in
/-- **The source's interaction and the controlled gauge transformation**: if the gauge
transformation of the matter at `x` is `θ_g = a(g) (1 + (c(g) - 1) n)` with `n` idempotent, then
`e^{log Q n} = (Σ_g a(g)⁻¹ P_g) 𝒰_W` for `log Q = Σ_g ℓ(g) P_g` with `e^{ℓ(g)} = c(g)`. The
factor `Σ_g a(g)⁻¹ P_g` acts on the link alone. Source: arXiv:1607.08121, lines 853–857. -/
theorem exp_logLink_mul_matterEmb_eq (x : V) {num : AM x} (hnum : IsIdempotentElem num)
    {a c ℓ : G → ℂ} (ha : ∀ g, a g ≠ 0)
    (hθ : ∀ g, ((S.matter x).charge g : AM x) = a g • (1 + (c g - 1) • num))
    (hℓ : ∀ g, Complex.exp (ℓ g) = c g) :
    exp ((∑ g, ℓ g • S.linkEmb e (P g)) * S.matterEmb x num) =
      (∑ g, (a g)⁻¹ • S.linkEmb e (P g)) * S.gaugeMatterUnit hP x := by
  rw [S.exp_logLink_mul_matterEmb hP x hnum, gaugeMatterUnit_val]
  simp only [S.smul_linkEmb_eq_mul_algebraMap]
  rw [Digital.sum_mul_sum_eq_of_orthogonal (hP.map_complete (S.linkEmb e)).toOrthogonalIdempotents
    fun g k ↦ Algebra.commutes _ _ |>.symm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [hθ, map_smul, ← Algebra.smul_def, smul_smul, inv_mul_cancel₀ (ha g), one_smul, hℓ]

omit [Fintype G] [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] [CompleteSpace 𝒜] in
/-- An operator of a link commutes with the free tunnelling between any two vertices. -/
theorem commute_linkEmb_hoppingTerm [Ring 𝒜] [Algebra ℂ 𝒜] (S : GaugeSystem Λ D AL AM 𝒜)
    [LinearOrder V] [Fintype V] (τ : ∀ v, AM v) (e' : E) (b : AL e') (t t' : ℂ) (e : E) :
    Commute (S.linkEmb e' b) (S.hoppingTerm τ t t' e) := by
  have h : ∀ x y, Commute (S.linkEmb e' b) (S.freeHopping τ x y) := fun x y ↦
    Commute.sum_right _ _ _ fun a _ ↦ (S.commute_linkEmb_jwCreation (τ := τ) e' b x a).mul_right
      (S.commute_linkEmb_jwAnnihilation (τ := τ) e' b y a)
  exact ((h _ _).smul_right t).add_right ((h _ _).smul_right t')

include hP in
/-- **The source's interaction also gauges the free tunnelling** (`EqHGM`): for the link `e` from
`x` to `y ≠ x` and the interaction `e^{log Q n}` of `e` with the matter at `x`, where
`θ_g = a(g) (1 + (c(g) - 1) n)` and `e^{ℓ(g)} = c(g)`, `e^{log Q n} H_t = H_GM e^{log Q n}`: the
link factor `Σ_g a(g)⁻¹ P_g` by which it differs from `𝒰_W` commutes with `H_t` and `H_GM`.
Source: arXiv:1607.08121, lines 640–648 and 853–857. -/
theorem exp_logLink_mul_matterEmb_mul_hoppingTerm [LinearOrder V] [Fintype V] (τ : ∀ v, AM v)
    (hτ : ∀ v, τ v ∈ (S.matter v).invariants) (he : Λ.src e ≠ Λ.dst e) {num : AM (Λ.src e)}
    (hnum : IsIdempotentElem num) {a c ℓ : G → ℂ} (ha : ∀ g, a g ≠ 0)
    (hθ : ∀ g, ((S.matter (Λ.src e)).charge g : AM (Λ.src e)) = a g • (1 + (c g - 1) • num))
    (hℓ : ∀ g, Complex.exp (ℓ g) = c g) (t t' : ℂ) :
    exp ((∑ g, ℓ g • S.linkEmb e (P g)) * S.matterEmb (Λ.src e) num) * S.hoppingTerm τ t t' e =
      S.gaugeMatterTerm τ t t' e *
        exp ((∑ g, ℓ g • S.linkEmb e (P g)) * S.matterEmb (Λ.src e) num) := by
  rw [S.exp_logLink_mul_matterEmb_eq hP (Λ.src e) hnum ha hθ hℓ]
  have hconj := (S.isGaugeMatterUnit_gaugeMatterUnit hP _).conj_hoppingTerm τ hτ he t t'
  rw [conjAlgEquiv_apply] at hconj
  set B := ∑ g, (a g)⁻¹ • S.linkEmb e (P g)
  set u := S.gaugeMatterUnit hP (Λ.src e)
  have hBl : B = S.linkEmb e (∑ g, (a g)⁻¹ • P g) := by simp [B, map_sum, map_smul]
  have hBu : Commute B (u : 𝒜) := (Digital.commute_ctrlUnit (fun g ↦ by
      rw [hBl]
      exact (hP.commute_sum _ g).map (S.linkEmb e))
    fun g ↦ by rw [hBl]; exact (S.link_matter_commute e _ _ _).symm).symm
  have hBt : Commute B (S.hoppingTerm τ t t' e) := by
    rw [hBl]
    exact S.commute_linkEmb_hoppingTerm τ e _ t t' e
  have hBGM : Commute B (S.gaugeMatterTerm τ t t' e) := by
    rw [← hconj]
    exact (hBu.mul_right hBt).mul_right hBu.units_inv_right
  calc B * u * S.hoppingTerm τ t t' e
      = B * ((u : 𝒜) * S.hoppingTerm τ t t' e * ↑u⁻¹) * u := by
        simp only [mul_assoc, Units.inv_mul, mul_one]
    _ = S.gaugeMatterTerm τ t t' e * (B * u) := by
        rw [hconj, hBGM.eq, mul_assoc]

omit [CompleteSpace 𝒜] in
include hP in
/-- The functions of the group element of a link multiply pointwise. -/
theorem sum_smul_linkEmb_mul_sum_smul_linkEmb (f f' : G → ℂ) :
    (∑ g, f g • S.linkEmb e (P g)) * ∑ g, f' g • S.linkEmb e (P g) =
      ∑ g, (f g * f' g) • S.linkEmb e (P g) := by
  simp only [S.smul_linkEmb_eq_mul_algebraMap]
  rw [Digital.sum_mul_sum_eq_of_orthogonal (hP.map_complete (S.linkEmb e)).toOrthogonalIdempotents
    fun g k ↦ Algebra.commutes _ _ |>.symm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [← map_mul]

/-- **The `ℤ_N` gauge–matter interaction of the source**, for an abelian charge `c` and a
staggered fermion with background charge `s` (`s = 0` on even and `s = 1` on odd vertices):
`e^{log Q ψ†ψ} = Q^s 𝒰_W`, where `Q = U_e` is the link variable, `log Q = Σ_g ℓ(g) P_g` with
`e^{ℓ(g)} = c(g)` (for instance the principal logarithm), and `𝒰_W = Σ_g P_g θ_g`. On even
vertices the two interactions agree. Source: arXiv:1607.08121, lines 815–823 and 853–857. -/
theorem exp_logU_mul_eq_U_pow_mul {c : G →* ℂˣ} {S : GaugeSystem Λ (AbelianFlux.charRep c) AL AM 𝒜}
    {P : G → AL e} (hP : (S.link e).IsGroupElementBasis P) (x : V) {num : AM x}
    (hnum : IsIdempotentElem num) (s : ℕ)
    (hθ : ∀ g, ((S.matter x).charge g : AM x) = ((c g ^ (-(s : ℤ)) : ℂˣ) : ℂ) •
      (1 + ((c g : ℂ) - 1) • num))
    {ℓ : G → ℂ} (hℓ : ∀ g, Complex.exp (ℓ g) = c g) :
    exp ((∑ g, ℓ g • S.linkEmb e (P g)) * S.matterEmb x num) =
      S.U e () () ^ s * S.gaugeMatterUnit hP x := by
  rw [S.exp_logLink_mul_matterEmb_eq hP x hnum (fun g ↦ Units.ne_zero _) hθ hℓ]
  congr 1
  have hU : S.U e () () = ∑ g, (c g : ℂ) • S.linkEmb e (P g) := by
    rw [S.linkEmb_U_apply hP]
    rfl
  have hcoef : ∀ g, ((c g ^ (-(s : ℤ)) : ℂˣ) : ℂ)⁻¹ = (c g : ℂ) ^ s := fun g ↦ by
    simp [zpow_neg, zpow_natCast]
  simp only [hcoef, hU]
  clear hθ hcoef
  induction s with
  | zero => simpa using (hP.map_complete (S.linkEmb e)).complete
  | succ s ih =>
    rw [pow_succ, ← ih, S.sum_smul_linkEmb_mul_sum_smul_linkEmb hP]
    simp only [pow_succ]

/-- **The `ℤ_N` gauge–matter interaction with a hard-core fermion and the principal logarithm**:
if the matter at `x` is the staggered fermion `HardCoreBoson.matter c s` read through an
algebra map `ι` (so that `θ_g` and `ψ†ψ` are the images of those of the site), then
`e^{Log Q ψ†ψ} = Q^s 𝒰_W` with `Log Q = Σ_g Log c(g) P_g`. Source: arXiv:1607.08121,
lines 815–823 and 853–857. -/
theorem exp_log_mul_number_eq_U_pow_mul {c : G →* ℂˣ}
    {S : GaugeSystem Λ (AbelianFlux.charRep c) AL AM 𝒜} {P : G → AL e}
    (hP : (S.link e).IsGroupElementBasis P) (x : V) (s : ℕ)
    (ι : Module.End ℂ (Bool →₀ ℂ) →ₐ[ℂ] AM x)
    (hθ : ∀ g, ((S.matter x).charge g : AM x) =
      ι ((HardCoreBoson.matter c (s : ℤ)).charge g)) :
    exp ((∑ g, Complex.log (c g) • S.linkEmb e (P g)) *
        S.matterEmb x (ι (HardCoreBoson.number ℂ))) =
      S.U e () () ^ s * S.gaugeMatterUnit hP x := by
  refine S.exp_logU_mul_eq_U_pow_mul hP x (HardCoreBoson.isIdempotentElem_number.map ι) s
    (fun g ↦ ?_) fun g ↦ Complex.exp_log (Units.ne_zero _)
  rw [hθ, HardCoreBoson.charge_eq, map_smul, map_add, map_one, map_smul]

end GaugeSystem

end LGT
