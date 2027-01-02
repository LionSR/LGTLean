/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.Parity

/-!
# Normalized Gaussian sums increase with the group of summation

Let `A` be a positive definite real matrix on `ℝ^ι`, `ι` finite. For a subgroup `M` of `ℤ^ι` and
`x ∈ ℝ^ι` let `subgroupMass M A x = ∑_{k ∈ M} exp (-π (k-x)·A(k-x))` and
`subgroupRatio M A x = subgroupMass M A x / subgroupMass M A 0`. We prove:

* if `M ≤ N`, then `subgroupRatio M A x ≤ subgroupRatio N A x` for every `x`;
* for two subgroups `M, N`, the centred sums `ρ` satisfy `ρ(M) ρ(N) ≤ ρ(M ∩ N) ρ(M + N)`.
  Equivalently, for `M, N` contained in `L`, the events `k ∈ M` and `k ∈ N` are positively
  correlated under the centred Gaussian on `L`.

The sum over `M + N` is split into the cosets of `M`, with representatives `b ∈ N`, and each
representative is used together with its opposite. On each pair of cosets one applies
`f(x) f(y) ≤ (f(x+y) + f(x-y)) / 2` for `f = subgroupRatio M A`
(`ManyBody.IntegerGaussian.subgroupRatio_mul_le`). The index may be infinite. Without the
normalization by the centred sum the first statement is trivial, since all terms are positive.

See Regev and Stephens-Davidowitz, arXiv:1502.04796v3, lines 954–1002. The statements mention no
gauge field; they are kept here while the interface for additive constraints is unsettled.

## Main results

* `ManyBody.IntegerGaussian.subgroupRatio_mono`: monotonicity in the group.
* `ManyBody.IntegerGaussian.subgroupMass_mul_le_inf_sup`,
  `ManyBody.IntegerGaussian.subgroupMass_correlation`: positive correlation of two subgroups.
-/

open Matrix

noncomputable section

namespace ManyBody.IntegerGaussian

variable {ι : Type*}
    (M N : AddSubgroup (ι → ℤ))

/-- The cosets of `M` in `M ⊔ N`, indexed by the quotient of `N` by `M ∩ N`. This is the indexing
set for the last two sums in arXiv:1502.04796v3, lines 993–1000. -/
abbrev CosetIndex := N ⧸ M.addSubgroupOf N

private def cosetPair (p : CosetIndex M N × M) : ↥(M ⊔ N) :=
  ⟨p.2.val + p.1.out.val, AddSubgroup.mem_sup.mpr
    ⟨_, p.2.property, _, p.1.out.property, rfl⟩⟩

private theorem cosetPair_bijective : Function.Bijective (cosetPair M N) := by
  constructor
  · rintro ⟨c, m⟩ ⟨d, k⟩ h
    have e : m.val + c.out.val = k.val + d.out.val := congrArg Subtype.val h
    have hc : c = d := by
      have hc' : (↑c.out : CosetIndex M N) = ↑d.out := by
        apply QuotientAddGroup.eq_iff_sub_mem.mpr
        apply AddSubgroup.mem_addSubgroupOf.mpr
        change c.out.val - d.out.val ∈ M
        have hsub : c.out.val - d.out.val = k.val - m.val := by
          calc
            _ = m.val + c.out.val - m.val - d.out.val := by abel
            _ = _ := by rw [e]; abel
        rw [hsub]
        exact M.sub_mem k.property m.property
      exact (Quotient.out_eq c).symm.trans (hc'.trans (Quotient.out_eq d))
    subst d
    exact Prod.ext rfl (Subtype.ext (add_right_cancel e))
  · rintro ⟨x, hx⟩
    obtain ⟨m, hm, k, hk, rfl⟩ := AddSubgroup.mem_sup.mp hx
    let a : N := ⟨k, hk⟩
    let c : CosetIndex M N := ↑a
    have e : (↑a : CosetIndex M N) = ↑c.out := (Quotient.out_eq c).symm
    have hd : k - c.out.val ∈ M :=
      AddSubgroup.mem_addSubgroupOf.mp (QuotientAddGroup.eq_iff_sub_mem.mp e)
    refine ⟨(c, ⟨_, M.add_mem hm hd⟩), Subtype.ext ?_⟩
    change m + (k - c.out.val) + c.out.val = m + k
    abel

variable [Fintype ι] {A : Matrix ι ι ℝ}

/-- The displaced sum over a subgroup is an even function of the displacement. -/
theorem subgroupMass_neg (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    subgroupMass M A (-x) = subgroupMass M A x := by
  unfold subgroupMass
  rw [← (Equiv.neg M).tsum_eq (fun k : M ↦ offset A (-x) k)]
  refine tsum_congr fun k ↦ ?_
  have h : embed ((Equiv.neg M k).val) - -x = -(embed k - x) := by
    ext i
    simp [embed]
    ring
  simp only [offset, h, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

private theorem hasSum_split {α β γ : Type*} (e : α × β ≃ γ)
    {f : γ → ℝ} (hf : Summable f) (g : α → β → ℝ)
    (hg : ∀ a b, g a b = f (e (a, b))) :
    HasSum (fun a ↦ ∑' b, g a b) (∑' t, f t) := by
  have he : Summable (f ∘ e) := e.summable_iff.mpr hf
  have h : (fun a ↦ ∑' b, g a b) = (fun a ↦ ∑' b, (f ∘ e) (a, b)) := by
    funext a
    exact tsum_congr fun b ↦ hg a b
  have he' : (∑' t, f t) = ∑' a, ∑' b, (f ∘ e) (a, b) :=
    (e.tsum_eq f).symm.trans he.tsum_prod
  rw [h, he']
  exact he.prod.hasSum

private theorem offset_shift (A : Matrix ι ι ℝ) (x : ι → ℝ) (a b : ι → ℤ) :
    offset A (x - embed b) a = offset A x (a + b) := by
  have e : embed a - (x - embed b) = embed (a + b) - x := by
    ext i
    simp [embed]
    ring
  simp only [offset, e]

/-- The sum over `M ⊔ N` displaced by `x` is the sum over the cosets of `M` of the sums over `M`
displaced by `x - b`, with representatives `b ∈ N`. See arXiv:1502.04796v3, lines 963–970 and
993–1000. -/
theorem hasSum_subgroupMass_sub (hA : A.PosDef) (x : ι → ℝ) :
    HasSum (fun c : CosetIndex M N ↦ subgroupMass M A (x - embed c.out))
      (subgroupMass (M ⊔ N) A x) := by
  unfold subgroupMass
  let e : (CosetIndex M N × M) ≃ ↥(M ⊔ N) :=
    Equiv.ofBijective (cosetPair M N) (cosetPair_bijective M N)
  have he (c : CosetIndex M N) (k : M) :
      (e (c, k)).val = k.val + c.out.val := rfl
  refine hasSum_split (α := CosetIndex M N) (β := ↥M) (γ := ↥(M ⊔ N)) e
    (f := fun z ↦ offset A x z.val) (summable_subgroupOffset (M ⊔ N) hA x)
    (fun c k ↦ offset A (x - embed c.out.val) k.val) ?_
  intro c k
  rw [he]
  exact offset_shift A x k.val c.out.val

/-- The decomposition of the sum over `M ⊔ N` into cosets of `M` with the opposite
representatives, hence with displacements `x + b`. See arXiv:1502.04796v3, lines 963–970. -/
theorem hasSum_subgroupMass_add (hA : A.PosDef) (x : ι → ℝ) :
    HasSum (fun c : CosetIndex M N ↦ subgroupMass M A (x + embed c.out))
      (subgroupMass (M ⊔ N) A x) := by
  have h := hasSum_subgroupMass_sub M N hA (-x)
  have he (y : ι → ℝ) : -x - y = -(x + y) := by abel
  simpa only [he, subgroupMass_neg] using h

/-- The sum of `subgroupRatio M A b` over representatives `b ∈ N` of the cosets of `M` in `M ⊔ N`
is the quotient of the centred sums over `M ⊔ N` and over `M`. See arXiv:1502.04796v3,
lines 993–1000. -/
theorem hasSum_subgroupRatio (hA : A.PosDef) :
    HasSum (fun c : CosetIndex M N ↦ subgroupRatio M A (embed c.out))
      (subgroupMass (M ⊔ N) A 0 / subgroupMass M A 0) := by
  simpa only [zero_add, subgroupRatio] using
    (hasSum_subgroupMass_add M N hA 0).div_const (subgroupMass M A 0)

/-- **Monotonicity in the group.** If `M ≤ N`, then `subgroupRatio M A x ≤ subgroupRatio N A x`
for every displacement `x`. Regev and Stephens-Davidowitz, arXiv:1502.04796v3, lines 954–971. -/
theorem subgroupRatio_mono {M N : AddSubgroup (ι → ℤ)}
    (hA : A.PosDef) (h : M ≤ N) (x : ι → ℝ) :
    subgroupRatio M A x ≤ subgroupRatio N A x := by
  have hp := (hasSum_subgroupMass_add M N hA x).div_const (subgroupMass M A 0)
  have hm := (hasSum_subgroupMass_sub M N hA x).div_const (subgroupMass M A 0)
  have hx := hasSum_le (fun c : CosetIndex M N ↦
    subgroupRatio_mul_le M hA x (embed c.out))
    ((hasSum_subgroupRatio M N hA).mul_left (subgroupRatio M A x))
    ((hp.add hm).div_const 2)
  rw [sup_of_le_right h, add_self_div_two] at hx
  have hM := subgroupMass_pos M hA 0
  have hN := subgroupMass_pos N hA 0
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right hM] at hx
  exact (le_div_iff₀ hN).mpr hx

/-- For two subgroups, the product of the centred sums over `M` and `N` is at most the product of
the centred sums over `M ⊓ N` and `M ⊔ N`. See arXiv:1502.04796v3, lines 993–1000. -/
theorem subgroupMass_mul_le_inf_sup (hA : A.PosDef) :
    subgroupMass M A 0 * subgroupMass N A 0 ≤
      subgroupMass (M ⊓ N) A 0 * subgroupMass (M ⊔ N) A 0 := by
  have he : (M ⊓ N).addSubgroupOf N = M.addSubgroupOf N := by
    ext x
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, x.property⟩⟩
  have h := hasSum_subgroupRatio (M ⊓ N) N hA
  unfold CosetIndex at h
  rw [he, sup_eq_right.mpr inf_le_right] at h
  have hle := hasSum_le (fun c : CosetIndex M N ↦
    subgroupRatio_mono hA (inf_le_left (a := M) (b := N)) (embed c.out)) h
    (hasSum_subgroupRatio M N hA)
  rw [div_le_div_iff₀ (subgroupMass_pos _ hA 0) (subgroupMass_pos _ hA 0)] at hle
  rwa [mul_comm (subgroupMass M A 0), mul_comm (subgroupMass (M ⊓ N) A 0)]

/-- If `M ≤ N`, the displaced sum over `M` is at most the one over `N`. -/
theorem subgroupMass_mono {M N : AddSubgroup (ι → ℤ)} (hA : A.PosDef)
    (h : M ≤ N) (x : ι → ℝ) : subgroupMass M A x ≤ subgroupMass N A x :=
  Summable.tsum_le_tsum_of_inj (AddSubgroup.inclusion h)
    (AddSubgroup.inclusion_injective h) (fun k _ ↦ (offset_pos A x k).le)
    (fun _ ↦ le_rfl) (summable_subgroupOffset M hA x) (summable_subgroupOffset N hA x)

/-- For subgroups `M, N ≤ L` of `ℤ^ι`, the events `k ∈ M` and `k ∈ N` are positively correlated
under the centred Gaussian on `L`. Regev and Stephens-Davidowitz, arXiv:1502.04796v3,
lines 980–1002. -/
theorem subgroupMass_correlation (hA : A.PosDef) {L : AddSubgroup (ι → ℤ)}
    (hM : M ≤ L) (hN : N ≤ L) :
    subgroupMass M A 0 / subgroupMass L A 0 * (subgroupMass N A 0 / subgroupMass L A 0) ≤
      subgroupMass (M ⊓ N) A 0 / subgroupMass L A 0 := by
  have hp := subgroupMass_pos L hA 0
  have h := (subgroupMass_mul_le_inf_sup M N hA).trans
    (mul_le_mul_of_nonneg_left (subgroupMass_mono hA (sup_le hM hN) 0)
      (subgroupMass_pos _ hA 0).le)
  field_simp
  rwa [mul_comm (subgroupMass L A 0)]

end ManyBody.IntegerGaussian
