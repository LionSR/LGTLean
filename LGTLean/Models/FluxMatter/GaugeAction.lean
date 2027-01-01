/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.InvariantOperators

/-!
# Gauge transformations of abelian gauge theory with hard-core matter on product basis states

For the abelian gauge theory with hard-core matter of `LGT.FluxMatter`, with fluxes in an additive
group `F` paired with the gauge group through `χ`, this file computes the action of a gauge
transformation `k : V → G` on a product basis state `|occ, l⟩`: it multiplies the state by
`Π_v χ_{d_v}(k_v)`, where `d_v = q_v u - div_v l` is the *Gauss defect* of the vertex `v`, the
charge `q_v = occ_v - s_v` of the matter times the flux `u` raised by a link variable, minus the
divergence of the fluxes. The Gauss law says that the defect vanishes; for `ℤ_N` it is the clock
Gauss law `G_n = Π_{l+} P†_{l+} Π_{l-} P_{l-}` of arXiv:1503.02312v2, lines 871–884, with the
static charges replaced by dynamical matter.

Two consequences describe the operators commuting with every gauge transformation.

* An operator sending every product basis state to a multiple of a product basis state with the
  same Gauss defects (`LGT.FluxMatter.IsMonomialShift` with shift zero) commutes with every gauge
  transformation (`LGT.FluxMatter.commute_gauge_of_isMonomialShift`). Wilson loops and strings
  `ψ†_x U(p) ψ_y` are of this kind, and so are products of them and diagonal operators.
* Conversely, when the pairing `χ` is injective (for `ℤ_N`: the character takes a primitive
  `N`-th root of unity), every nonzero matrix element of an operator commuting with every gauge
  transformation connects states with the same Gauss defects
  (`LGT.FluxMatter.gaussDefect_eq_of_commute_gauge`).

The shift predicate is stated for any function `Q` of the product basis labels, so that it also
records conservation of the particle number.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, file `progrep.tex`, lines 749–760 (the
abelian Gauss law in the flux basis) and lines 871–884 (the `ℤ_N` Gauss law); the gauge
transformations of the library are those of Zohar and Burrello, arXiv:1409.3085v2, `gaugetr`,
lines 356–358.

## Main definitions

* `LGT.FluxMatter.gaussDefect` — the charge times `u` minus the divergence of the fluxes.
* `LGT.FluxMatter.IsMonomialShift` — an operator sending product basis states to multiples of
  product basis states, shifting a function of the labels by a fixed amount.

## Main results

* `LGT.FluxMatter.gauge_tensorBasis` — **a gauge transformation multiplies a product basis state
  by `Π_v χ_{d_v}(k_v)`**.
* `LGT.FluxMatter.IsMonomialShift.commute` — an operator that keeps `Q` commutes with every
  function of `Q`.
* `LGT.FluxMatter.commute_gauge_of_mem_span` — linear combinations of products of generators that
  keep the Gauss defects, after diagonal operators, commute with every gauge transformation.
* `LGT.FluxMatter.gaussDefect_eq_of_commute_gauge` — the converse statement on matrix elements.
* `LGT.FluxMatter.isMonomialShift_wilsonLoop`, `LGT.FluxMatter.isMonomialShift_hopping` — Wilson
  loops and strings keep the Gauss defects.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace FluxMatter

open AbelianFlux HardCoreBoson

section Shift

/-! ### Operators shifting a function of the product basis labels -/

variable {𝕜 : Type*} [CommRing 𝕜] {F V E : Type*} {M : Type*} [AddCommGroup M]

/-- An operator `H` is a *monomial shift by `δ` along `Q`* when it sends every product basis
state `|p⟩` to a multiple `κ |q⟩` of a product basis state and, when `κ ≠ 0`, the value of `Q`
changes by `δ`: `Q q = Q p + δ`. For `Q` the Gauss defects and `δ = 0` these operators commute
with every gauge transformation; for `Q` the particle number and `δ = 0`, with the particle
number. -/
def IsMonomialShift (Q : (V → Bool) × (E → F) → M) (δ : M)
    (H : Module.End 𝕜 (StateSpace 𝕜 F V E)) : Prop :=
  ∀ p : (V → Bool) × (E → F), ∃ (κ : 𝕜) (q : (V → Bool) × (E → F)),
    H (tensorBasis 𝕜 p.1 p.2) = κ • tensorBasis 𝕜 q.1 q.2 ∧ (κ ≠ 0 → Q q = Q p + δ)

variable {Q : (V → Bool) × (E → F) → M}

theorem IsMonomialShift.of_apply {δ : M} {H : Module.End 𝕜 (StateSpace 𝕜 F V E)}
    (σ : (V → Bool) × (E → F) → (V → Bool) × (E → F)) (κ : (V → Bool) × (E → F) → 𝕜)
    (hH : ∀ p, H (tensorBasis 𝕜 p.1 p.2) = κ p • tensorBasis 𝕜 (σ p).1 (σ p).2)
    (hσ : ∀ p, κ p ≠ 0 → Q (σ p) = Q p + δ) : IsMonomialShift Q δ H :=
  fun p ↦ ⟨κ p, σ p, hH p, hσ p⟩

theorem isMonomialShift_one : IsMonomialShift (𝕜 := 𝕜) Q 0 1 :=
  fun p ↦ ⟨1, p, by rw [one_apply_eq_self, one_smul], fun _ ↦ (add_zero _).symm⟩

theorem isMonomialShift_of_mem_diagonalOps {D : Module.End 𝕜 (StateSpace 𝕜 F V E)}
    (hD : D ∈ diagonalOps 𝕜 F V E) : IsMonomialShift Q 0 D := fun p ↦
  let ⟨a, ha⟩ := hD p.1 p.2
  ⟨a, p, ha, fun _ ↦ (add_zero _).symm⟩

theorem IsMonomialShift.mul {δ₁ δ₂ : M} {H₁ H₂ : Module.End 𝕜 (StateSpace 𝕜 F V E)}
    (h₁ : IsMonomialShift Q δ₁ H₁) (h₂ : IsMonomialShift Q δ₂ H₂) :
    IsMonomialShift Q (δ₁ + δ₂) (H₁ * H₂) := fun p ↦ by
  obtain ⟨κ₂, q₂, hq₂, h₂'⟩ := h₂ p
  obtain ⟨κ₁, q₁, hq₁, h₁'⟩ := h₁ q₂
  refine ⟨κ₂ * κ₁, q₁, ?_, fun h ↦ ?_⟩
  · rw [mul_apply_eq_comp, hq₂, map_smul, hq₁, smul_smul]
  · rw [h₁' (right_ne_zero_of_mul h), h₂' (left_ne_zero_of_mul h)]
    abel

theorem isMonomialShift_list_prod {δ : M} (L : List (Module.End 𝕜 (StateSpace 𝕜 F V E)))
    (hL : ∀ H ∈ L, IsMonomialShift Q δ H) : IsMonomialShift Q (L.length • δ) L.prod := by
  induction L with
  | nil => simpa using isMonomialShift_one (𝕜 := 𝕜) (Q := Q)
  | cons H L ih =>
    rw [List.prod_cons, List.length_cons, succ_nsmul']
    exact (hL H List.mem_cons_self).mul (ih fun H' h ↦ hL H' (List.mem_cons_of_mem _ h))

/-- The products of generators that keep `Q` keep `Q`. -/
theorem isMonomialShift_of_mem_closure {S : Set (Module.End 𝕜 (StateSpace 𝕜 F V E))}
    (hS : ∀ W ∈ S, IsMonomialShift Q 0 W) {W : Module.End 𝕜 (StateSpace 𝕜 F V E)}
    (hW : W ∈ Submonoid.closure S) : IsMonomialShift Q 0 W := by
  induction hW using Submonoid.closure_induction with
  | mem W hW => exact hS W hW
  | one => exact isMonomialShift_one
  | mul W W' _ _ h h' => simpa using h.mul h'

variable [Finite V] [Finite E]

/-- **An operator that keeps `Q` commutes with every function of `Q`.** -/
theorem IsMonomialShift.commute {H D : Module.End 𝕜 (StateSpace 𝕜 F V E)}
    (hH : IsMonomialShift Q 0 H) (f : M → 𝕜)
    (hD : ∀ p : (V → Bool) × (E → F), D (tensorBasis 𝕜 p.1 p.2) = f (Q p) • tensorBasis 𝕜 p.1 p.2) :
    Commute H D := by
  refine (tensorBasisBasis 𝕜 (fun _ : V ↦ Bool) (fun _ : E ↦ F)).ext fun p ↦ ?_
  obtain ⟨κ, q, hq, hQ⟩ := hH p
  simp only [tensorBasisBasis_apply, mul_apply_eq_comp, hD, map_smul, hq, smul_smul]
  by_cases h : κ = 0
  · simp [h]
  · rw [hQ h, add_zero, mul_comm]

/-- **Linear combinations of products of generators that keep `Q`, after diagonal operators,
commute with every function of `Q`.** -/
theorem commute_of_mem_span_closureDiagSet {S : Set (Module.End 𝕜 (StateSpace 𝕜 F V E))}
    (hS : ∀ W ∈ S, IsMonomialShift Q 0 W) {T D : Module.End 𝕜 (StateSpace 𝕜 F V E)}
    (hT : T ∈ Submodule.span 𝕜 (closureDiagSet S)) (f : M → 𝕜)
    (hD : ∀ p : (V → Bool) × (E → F), D (tensorBasis 𝕜 p.1 p.2) = f (Q p) • tensorBasis 𝕜 p.1 p.2) :
    Commute T D := by
  induction hT using Submodule.span_induction with
  | mem T hT =>
    obtain ⟨W, hW, D', hD', rfl⟩ := hT
    have h := (isMonomialShift_of_mem_closure hS hW).mul (isMonomialShift_of_mem_diagonalOps hD')
    rw [add_zero] at h
    exact h.commute f hD
  | zero => exact Commute.zero_left _
  | add T T' _ _ h h' => exact h.add_left h'
  | smul a T _ h => exact h.smul_left a

end Shift

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {F : Type*} [AddCommGroup F]
  (χ : Multiplicative F →* G →* 𝕜ˣ) (u : F) {c : G →* 𝕜ˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E] (Λ : Lattice V E) (s : V → ℤ)

/-- The *Gauss defect* of the vertex `v` in the product basis state `|occ, l⟩`: the charge
`occ v - s v` of the matter times the flux `u` raised by a link variable, minus the divergence of
the fluxes. The Gauss law says that it vanishes. For integer flux and `u = 1` it is minus the
eigenvalue of `LGT.FluxMatter.gaussOp`; for `ℤ_N` it is the residue of the clock Gauss law
of arXiv:1503.02312v2, lines 871–884, with dynamical matter in place of the static charges. -/
def gaussDefect (occ : V → Bool) (l : E → F) (v : V) : F :=
  chargeOf (s v) (occ v) • u - Λ.divergence l v

omit [DecidableEq E] in
/-- The Gauss defect changes by the change of the charges times `u` minus the divergence of the
change of the fluxes. -/
theorem gaussDefect_eq_iff (occ occ' : V → Bool) (l l' : E → F) (v : V) :
    gaussDefect u Λ s occ' l' v = gaussDefect u Λ s occ l v ↔
      Λ.divergence (l' - l) v =
        ((if occ' v then 1 else 0 : ℤ) - if occ v then 1 else 0) • u := by
  simp only [gaussDefect, chargeOf, Lattice.divergence_sub, sub_smul]
  constructor <;> intro h
  · rw [← sub_eq_zero] at h ⊢
    rw [← neg_eq_zero, ← h]
    abel
  · rw [← sub_eq_zero] at h ⊢
    rw [← neg_eq_zero, ← h]
    abel

/-- The phase `χ_a(g)` as a function of the flux `a`: a homomorphism to the units. -/
theorem pairing_add (a b : F) (g : G) :
    χ (Multiplicative.ofAdd (a + b)) g =
      χ (Multiplicative.ofAdd a) g * χ (Multiplicative.ofAdd b) g := by
  rw [ofAdd_add, map_mul, MonoidHom.mul_apply]

theorem pairing_sum {ι : Type*} (t : Finset ι) (a : ι → F) (g : G) :
    χ (Multiplicative.ofAdd (∑ i ∈ t, a i)) g = ∏ i ∈ t, χ (Multiplicative.ofAdd (a i)) g := by
  rw [ofAdd_sum, map_prod, MonoidHom.finsetProd_apply]

theorem pairing_neg (a : F) (g : G) :
    χ (Multiplicative.ofAdd (-a)) g = (χ (Multiplicative.ofAdd a) g)⁻¹ := by
  rw [ofAdd_neg, map_inv, MonoidHom.inv_apply]

include hc in
theorem pairing_zsmul (m : ℤ) (g : G) :
    χ (Multiplicative.ofAdd (m • u)) g = c g ^ m := by
  rw [ofAdd_zsmul, map_zpow, hc, MonoidHom.zpow_apply]

omit [DecidableEq E] in
/-- The product over the vertices of the phases of minus the divergence of the fluxes, as a product
over the links of the left and right translations. -/
theorem prod_pairing_neg_divergence [Fintype V] (k : V → G) (l : E → F) :
    ∏ v, χ (Multiplicative.ofAdd (-Λ.divergence l v)) (k v) =
      ∏ e, ((χ (Multiplicative.ofAdd (l e)) (k (Λ.src e)))⁻¹ *
        χ (Multiplicative.ofAdd (l e)) (k (Λ.dst e))) := by
  simp only [sub_eq_add_neg, pairing_add,
    Finset.prod_mul_distrib, Lattice.divergence, neg_add, neg_neg, pairing_sum, pairing_neg]
  simp only [Finset.prod_inv_distrib]
  rw [Finset.prod_comm, Finset.prod_comm (f := fun v e ↦ χ _ (k v))]
  have h : ∀ (w : E → V) (e : E), ∏ v, χ (Multiplicative.ofAdd (if w e = v then l e else 0)) (k v) =
      χ (Multiplicative.ofAdd (l e)) (k (w e)) := fun w e ↦ by
    rw [Finset.prod_eq_single (w e) (fun v _ hv ↦ by simp [Ne.symm hv]) (by simp)]
    simp
  simp only [h]

omit [DecidableEq E] in
include hc in
/-- The product of the phases of the Gauss defects over the vertices, as a product over the
vertices of the matter phases and over the links of the left and right translations. -/
theorem prod_pairing_gaussDefect [Fintype V] (k : V → G) (occ : V → Bool) (l : E → F) :
    ∏ v, χ (Multiplicative.ofAdd (gaussDefect u Λ s occ l v)) (k v) =
      (∏ v, c (k v) ^ chargeOf (s v) (occ v)) *
        ∏ e, ((χ (Multiplicative.ofAdd (l e)) (k (Λ.src e)))⁻¹ *
          χ (Multiplicative.ofAdd (l e)) (k (Λ.dst e))) := by
  rw [← prod_pairing_neg_divergence, ← Finset.prod_mul_distrib]
  simp only [gaussDefect, sub_eq_add_neg, pairing_add, pairing_zsmul χ u hc]

/-- **A gauge transformation multiplies a product basis state by the phases of its Gauss
defects**: `k |occ, l⟩ = Π_v χ_{d_v}(k_v) |occ, l⟩` with `d_v` the Gauss defect of `v`. -/
theorem gauge_tensorBasis [Fintype V] (k : V → G) (occ : V → Bool) (l : E → F) :
    ((system χ u hc Λ s).gauge k : Module.End 𝕜 (StateSpace 𝕜 F V E)) (tensorBasis 𝕜 occ l) =
      ((∏ v, χ (Multiplicative.ofAdd (gaussDefect u Λ s occ l v)) (k v) : 𝕜ˣ) : 𝕜) •
        tensorBasis 𝕜 occ l := by
  unfold tensorBasis basisVec
  erw [GaugeSystem.tensor_gauge_tprod]
  have hm : ∀ v, ((HardCoreBoson.matter c (s v)).charge (k v) : Module.End 𝕜 (Bool →₀ 𝕜))
      (Finsupp.single (occ v) 1) =
      ((c (k v) ^ chargeOf (s v) (occ v) : 𝕜ˣ) : 𝕜) • Finsupp.single (occ v) 1 := by
    intro v
    simp [HardCoreBoson.matter, chargeChar, diagEnd_single, Finsupp.smul_single]
  have hl : ∀ e, ((gaugeLink χ u hc).leftRight (k (Λ.src e), k (Λ.dst e)) :
        Module.End 𝕜 (F →₀ 𝕜)) (Finsupp.single (l e) 1) =
      (((χ (Multiplicative.ofAdd (l e)) (k (Λ.src e)))⁻¹ *
          χ (Multiplicative.ofAdd (l e)) (k (Λ.dst e)) : 𝕜ˣ) : 𝕜) •
        Finsupp.single (l e) 1 := by
    intro e
    rw [GaugeLink.leftRight_apply, Units.val_mul, mul_apply_eq_comp]
    change diagEnd (fluxChar χ (k (Λ.src e))⁻¹)
      (diagEnd (fluxChar χ (k (Λ.dst e))) (Finsupp.single (l e) 1)) = _
    simp [diagEnd_single, fluxChar, Finsupp.smul_single, mul_comm]
  simp only [hm, hl, MultilinearMap.map_smul_univ, RingHom.id_apply,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
  congr 1
  rw [prod_pairing_gaussDefect χ u hc Λ s, Units.val_mul, Units.coe_prod, Units.coe_prod,
    mul_comm]

/-- The labels `p ↦ (v ↦ d_v)` of the Gauss defects of a product basis state. -/
abbrev gaussDefects (p : (V → Bool) × (E → F)) : V → F :=
  gaussDefect u Λ s p.1 p.2

/-- **An operator that keeps the Gauss defects commutes with every gauge transformation.** -/
theorem commute_gauge_of_isMonomialShift [Fintype V] {H : Module.End 𝕜 (StateSpace 𝕜 F V E)}
    (hH : IsMonomialShift (gaussDefects u Λ s) 0 H) (k : V → G) :
    Commute H ((system χ u hc Λ s).gauge k : Module.End 𝕜 (StateSpace 𝕜 F V E)) := by
  exact hH.commute (fun d ↦ ((∏ v, χ (Multiplicative.ofAdd (d v)) (k v) : 𝕜ˣ) : 𝕜))
    fun p ↦ gauge_tensorBasis χ u hc Λ s k p.1 p.2

/-- **Linear combinations of products of generators that keep the Gauss defects, after diagonal
operators, commute with every gauge transformation.** -/
theorem commute_gauge_of_mem_span [Fintype V] {S : Set (Module.End 𝕜 (StateSpace 𝕜 F V E))}
    (hS : ∀ W ∈ S, IsMonomialShift (gaussDefects u Λ s) 0 W)
    {T : Module.End 𝕜 (StateSpace 𝕜 F V E)} (hT : T ∈ Submodule.span 𝕜 (closureDiagSet S))
    (k : V → G) :
    Commute T ((system χ u hc Λ s).gauge k : Module.End 𝕜 (StateSpace 𝕜 F V E)) := by
  exact commute_of_mem_span_closureDiagSet hS hT
    (fun d ↦ ((∏ v, χ (Multiplicative.ofAdd (d v)) (k v) : 𝕜ˣ) : 𝕜))
    fun p ↦ gauge_tensorBasis χ u hc Λ s k p.1 p.2

/-- **A nonzero matrix element of an operator commuting with every gauge transformation connects
product basis states with the same Gauss defects**, when the pairing `χ` of fluxes and gauge
group elements is injective. -/
theorem gaussDefect_eq_of_commute_gauge [Fintype V] [IsDomain 𝕜] (hχ : Function.Injective χ)
    {T : Module.End 𝕜 (StateSpace 𝕜 F V E)}
    (hT : ∀ k : V → G,
      Commute T ((system χ u hc Λ s).gauge k : Module.End 𝕜 (StateSpace 𝕜 F V E)))
    {p q : (V → Bool) × (E → F)}
    (hpq : (tensorBasisBasis 𝕜 (fun _ : V ↦ Bool) (fun _ : E ↦ F)).repr
      (T (tensorBasis 𝕜 p.1 p.2)) q ≠ 0) (v : V) :
    gaussDefect u Λ s q.1 q.2 v = gaussDefect u Λ s p.1 p.2 v := by
  set b := tensorBasisBasis 𝕜 (fun _ : V ↦ Bool) (fun _ : E ↦ F)
  have hg : ∀ g : G, χ (Multiplicative.ofAdd (gaussDefect u Λ s q.1 q.2 v)) g =
      χ (Multiplicative.ofAdd (gaussDefect u Λ s p.1 p.2 v)) g := fun g ↦ by
    set k : V → G := Pi.mulSingle v g
    set ev : (V → Bool) × (E → F) → 𝕜 :=
      fun r ↦ ((∏ w, χ (Multiplicative.ofAdd (gaussDefect u Λ s r.1 r.2 w)) (k w) : 𝕜ˣ) : 𝕜)
    have hG : ∀ r, ((system χ u hc Λ s).gauge k : Module.End 𝕜 _) (b r) = ev r • b r :=
      fun r ↦ by
        rw [tensorBasisBasis_apply]
        exact gauge_tensorBasis χ u hc Λ s k r.1 r.2
    have h1 := b.repr_apply_eq_mul_of_apply_eq_smul _ ev hG (T (tensorBasis 𝕜 p.1 p.2)) q
    have h2 : ((system χ u hc Λ s).gauge k : Module.End 𝕜 _) (T (tensorBasis 𝕜 p.1 p.2)) =
        ev p • T (tensorBasis 𝕜 p.1 p.2) := by
      rw [← mul_apply_eq_comp, ← (hT k).eq, mul_apply_eq_comp, ← tensorBasisBasis_apply,
        hG, map_smul]
    rw [h2, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
    have h3 : (ev p - ev q) * b.repr (T (tensorBasis 𝕜 p.1 p.2)) q = 0 := by
      rw [sub_mul, h1, sub_self]
    have h4 := sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hpq)
    have hsingle : ∀ r, ev r = (χ (Multiplicative.ofAdd (gaussDefect u Λ s r.1 r.2 v)) g : 𝕜) :=
      fun r ↦ by
        simp only [ev, k]
        rw [Finset.prod_eq_single v (fun w _ hw ↦ by simp [Pi.mulSingle_eq_of_ne hw]) (by simp),
          Pi.mulSingle_eq_same]
    rw [hsingle, hsingle] at h4
    exact Units.val_injective h4.symm
  exact Multiplicative.ofAdd.injective (hχ (MonoidHom.ext hg))

/-- **A Wilson loop keeps the Gauss defects.** -/
theorem isMonomialShift_wilsonLoop {x : V} (p : Λ.Path x x) :
    IsMonomialShift (gaussDefects u Λ s) 0
      ((system χ u hc Λ s).wilsonLoop p : Module.End 𝕜 (StateSpace 𝕜 F V E)) :=
  IsMonomialShift.of_apply (fun q ↦ (q.1, fun e ↦ q.2 e + p.flow e • u)) (fun _ ↦ 1)
    (fun q ↦ by rw [wilsonLoop_tensorBasis, one_smul]) fun q _ ↦ funext fun v ↦ by
      rw [add_zero]
      refine (gaussDefect_eq_iff u Λ s _ _ _ _ v).mpr ?_
      have h : (fun e ↦ q.2 e + p.flow e • u) - q.2 = fun e ↦ p.flow e • u := by
        funext e
        simp
      rw [h, Lattice.divergence_zsmul_right, p.divergence_flow_loop, sub_self, zero_smul]

omit [AddCommGroup F] [DecidableEq V] [DecidableEq E] [Fintype E] in
/-- A hop with nonzero amplitude starts from an occupied `y` and an empty `x`. -/
theorem occ_of_hopAmp_ne_zero {x y : V} {occ : V → Bool} (h : hopAmp 𝕜 x y occ ≠ 0) :
    occ x = false ∧ occ y = true := by
  constructor <;> by_contra h' <;> simp [hopAmp, h'] at h

omit [AddCommGroup F] [DecidableEq E] [Fintype E] in
/-- The change of the occupations by a hop from `y` to `x`. -/
theorem hopCfg_sub {x y : V} (hxy : x ≠ y) {occ : V → Bool} (hx : occ x = false)
    (hy : occ y = true) (v : V) :
    ((if hopCfg x y occ v then 1 else 0 : ℤ) - if occ v then 1 else 0) =
      (if x = v then 1 else 0) - if y = v then 1 else 0 := by
  by_cases hvx : x = v
  · subst hvx
    simp [hopCfg, hxy.symm, hx]
  · by_cases hvy : y = v
    · subst hvy
      simp [hopCfg, hxy, hxy.symm, hy]
    · simp [hopCfg, hvx, hvy, Ne.symm hvx, Ne.symm hvy]

/-- **A string `ψ†_x U(p) ψ_y` keeps the Gauss defects.** -/
theorem isMonomialShift_hopping {x y : V} (hxy : x ≠ y) (p : Λ.Path x y) :
    IsMonomialShift (gaussDefects u Λ s) 0
      ((system χ u hc Λ s).hopping p : Module.End 𝕜 (StateSpace 𝕜 F V E)) :=
  IsMonomialShift.of_apply (fun q ↦ (hopCfg x y q.1, fun e ↦ q.2 e + p.flow e • u))
    (fun q ↦ hopAmp 𝕜 x y q.1) (fun q ↦ hopping_tensorBasis χ u hc Λ s hxy p q.1 q.2)
    fun q hq ↦ funext fun v ↦ by
      obtain ⟨hx, hy⟩ := occ_of_hopAmp_ne_zero hq
      have h : (fun e ↦ q.2 e + p.flow e • u) - q.2 = fun e ↦ p.flow e • u :=
        funext fun e ↦ add_sub_cancel_left _ _
      rw [add_zero]
      refine (gaussDefect_eq_iff u Λ s _ _ _ _ v).mpr ?_
      rw [h, Lattice.divergence_zsmul_right, p.divergence_flow, hopCfg_sub hxy hx hy]

end FluxMatter

end LGT
