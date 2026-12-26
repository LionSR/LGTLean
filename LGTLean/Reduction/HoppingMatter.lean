/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.LocalParitySign
import LGTLean.Reduction.ClusterInvariance
import LGTLean.Reduction.ClusterMatter
import LGTLean.Reduction.HypercubicGauge

/-!
# Lattice gauge theories with hopping fermions at strong coupling and large mass

Consider a lattice gauge theory with fermions on a finite graph, with the same link space at every
link and the same matter at every vertex (`LGT.GaugeSystem.IsUniformTheory`), in the product basis
of the states of the vertices and links. The hopping term of a link `e` contains the Jordan–Wigner
strings of the two ends of `e`. In the product basis they are signs, so that the matrix elements are
those of the term without strings (`LGT.GaugeSystem.localHopping`) times the sign of the strings
(`LGT.GaugeSystem.IsUniform.repr_fermionHopping`).

Suppose that the link variable changes the parity of a label `par` of the link, such as `2 j` for
`SU(2)`. Then the signs `θ` of `LGTLean/Gauge/LocalParitySign.lean` make the signs of the hops
local, and the theory is a system of weakly coupled matter and links in the sense of
`LGTLean/Reduction/ClusterMatter.lean`, if the hopping amplitudes and the magnetic couplings are
small compared with the electric energy of an excited link and the mass energy of a vertex that is
not in its state `y₀` of lowest energy (`LGT.GaugeSystem.IsUniformTheory.isWeaklyCoupledMatter`).
This gives the uniqueness of the ground state and a gap uniform in the volume, without truncation of
the links. The parity of the static charges is conserved and additive over the excitations
(`LGT.GaugeSystem.parityCharge`).

The elimination of the strings by signs that depend on the fluxes near a link is due to Zohar and
Cirac, arXiv:1805.05347; the statement in a product basis and the reduction to a convergent
expansion are the library's own.

## Main definitions

* `LGT.GaugeSystem.localHopping` — the hopping term without strings.
* `LGT.GaugeSystem.parityCharge` — the parity of the static charge.

## Main results

* `LGT.GaugeSystem.fermionHopping_eq_jwString_mul`, `LGT.GaugeSystem.IsUniform.repr_localHopping`,
  `LGT.GaugeSystem.IsUniform.repr_fermionHopping` — the matrix elements of a hopping term.
* `LGT.GaugeSystem.IsUniform.isColumnBounded_fermionHopping` — the columns of a hopping term.
* `LGT.GaugeSystem.IsUniformTheory.isWeaklyCoupledMatter` — **a gauge theory with fermions at strong
  coupling and large mass is weakly coupled**.
-/

open ManyBody Matrix Finset

noncomputable section

namespace LGT

namespace GaugeSystem

open FluxTail

/-! ### Hopping without strings -/

section Hopping

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*}
  {AM : V → Type*} {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] (S : GaugeSystem Λ D AL AM 𝒜) (τ : ∀ v, AM v)

/-- **The hopping term of a link without Jordan–Wigner strings**, `Σ_{ij} a†_i U_{ij} a_j` with the
operators `a†`, `a` of the two ends of the link. -/
def localHopping (e : E) : 𝒜 :=
  ∑ i, ∑ j, S.creation (Λ.src e) i * (S.U e i j * S.annihilation (Λ.dst e) j)

/-- **The hopping term of a link** is the one without strings between the strings of its ends. -/
theorem fermionHopping_eq_jwString_mul [LinearOrder V] [Fintype V] (e : E) :
    S.fermionHopping τ (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)) =
      S.jwString τ (Λ.src e) * S.localHopping e * S.jwString τ (Λ.dst e) := by
  simp only [fermionHopping, wilsonLine_forward, wilsonLine_nil, Matrix.mul_one, dotProduct, mulVec,
    localHopping, mul_sum, sum_mul]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  have h1 : S.U e i j * S.jwString τ (Λ.dst e) = S.jwString τ (Λ.dst e) * S.U e i j :=
    S.commute_linkEmb_jwStringOn e ((S.link e).U i j) _
  have h2 : S.jwString τ (Λ.dst e) * S.annihilation (Λ.dst e) j =
      S.annihilation (Λ.dst e) j * S.jwString τ (Λ.dst e) :=
    S.commute_jwString_matterEmb τ le_rfl ((S.matter (Λ.dst e)).ψ j)
  rw [jwCreation, jwAnnihilation]
  simp only [mul_assoc]
  rw [h2]

end Hopping

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [DecidableEq V] [DecidableEq E] {Λ : Lattice V E} {AL AM Y Z M : Type*} [Ring AL]
  [Algebra ℂ AL] [Ring AM] [Algebra ℂ AM] [AddCommGroup M] [Module ℂ M]
  {S : GaugeSystem Λ D (fun _ ↦ AL) (fun _ ↦ AM) (Module.End ℂ M)}
  {b : Module.Basis ((V → Y) × (E → Z)) ℂ M} {ℓ : GaugeLink D AL} {μ : Matter D AM}
  {ρ : AL → Z → Z →₀ ℂ} {η : AM → Y → Y →₀ ℂ} {τ : AM} {ε : Y → ℂ}

namespace IsUniform

/-! ### Matrix elements -/

section Elements

variable (h : S.IsUniform b ℓ μ ρ η)

include h

open Classical in
/-- The matrix elements of an operator of a vertex. -/
theorem repr_matterEmb (v : V) (a : AM) (x x' : (V → Y) × (E → Z)) :
    b.repr (S.matterEmb v a (b x')) x =
      if (∀ u ≠ v, x.1 u = x'.1 u) ∧ x.2 = x'.2 then η a (x'.1 v) (x.1 v) else 0 := by
  split_ifs with h1
  · rw [← h.repr_matterEmb_basis]
    congr 1
    refine Prod.ext (funext fun u ↦ ?_) h1.2
    by_cases hu : u = v
    · subst hu
      simp
    · simp [hu, h1.1 u hu]
  · rw [h.matterEmb, map_finsuppSum, Finsupp.sum, Finsupp.finsetSum_apply]
    refine sum_eq_zero fun y _ ↦ ?_
    rw [map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne, smul_zero]
    rintro rfl
    exact h1 ⟨fun u hu ↦ by simp [hu], rfl⟩

open Classical in
/-- The matrix elements of a product of operators of two vertices and a link. -/
theorem repr_matterEmb_mul_linkEmb_mul {v w : V} (hvw : v ≠ w) (e : E) (a c : AM) (u : AL)
    (x x' : (V → Y) × (E → Z)) :
    b.repr ((S.matterEmb v a * (S.linkEmb e u * S.matterEmb w c)) (b x')) x =
      if (∀ s, s ≠ v → s ≠ w → x.1 s = x'.1 s) ∧ ∀ f ≠ e, x.2 f = x'.2 f then
        η a (x'.1 v) (x.1 v) * (ρ u (x'.2 e) (x.2 e) * η c (x'.1 w) (x.1 w)) else 0 := by
  simp only [Module.End.mul_apply, h.matterEmb w, h.linkEmb, map_smul, Finsupp.sum,
    Finsupp.finsetSum_apply, map_sum, Finsupp.smul_apply, smul_eq_mul, h.repr_matterEmb,
    Function.update_of_ne hvw]
  split_ifs with h1
  · rw [sum_eq_single (x.1 w), sum_eq_single (x.2 e)]
    · rw [ite_eq_left]
      · ring
      · refine ⟨fun s hs ↦ ?_, funext fun f ↦ ?_⟩
        · by_cases hsw : s = w
          · subst hsw
            simp
          · simp [hsw, h1.1 s hs hsw]
        · by_cases hf : f = e
          · subst hf
            simp
          · simp [hf, h1.2 f hf]
    · intro z _ hz
      rw [ite_eq_right, mul_zero]
      rintro ⟨-, h2⟩
      exact hz (by simpa using (congrFun h2 e).symm)
    · intro hz
      rw [Finsupp.notMem_support_iff.1 hz, zero_mul]
    · intro y _ hy
      rw [sum_eq_zero, mul_zero]
      intro z _
      rw [ite_eq_right, mul_zero]
      rintro ⟨h2, -⟩
      exact hy (by simpa using (h2 w hvw.symm).symm)
    · intro hy
      rw [Finsupp.notMem_support_iff.1 hy, zero_mul]
  · refine sum_eq_zero fun y _ ↦ ?_
    rw [sum_eq_zero, mul_zero]
    intro z _
    rw [ite_eq_right, mul_zero]
    rintro ⟨h2, h3⟩
    refine h1 ⟨fun s hs hsw ↦ ?_, fun f hf ↦ ?_⟩
    · rw [h2 s hs, Function.update_of_ne hsw]
    · rw [h3, Function.update_of_ne hf]

open Classical in
/-- **The matrix elements of the hopping term without strings.** -/
theorem repr_localHopping {e : E} (he : Λ.src e ≠ Λ.dst e) (x x' : (V → Y) × (E → Z)) :
    b.repr (S.localHopping e (b x')) x =
      if (∀ s, s ≠ Λ.src e → s ≠ Λ.dst e → x.1 s = x'.1 s) ∧ ∀ f ≠ e, x.2 f = x'.2 f then
        ∑ i, ∑ j, η (μ.ψdag i) (x'.1 (Λ.src e)) (x.1 (Λ.src e)) *
          (ρ (ℓ.U i j) (x'.2 e) (x.2 e) * η (μ.ψ j) (x'.1 (Λ.dst e)) (x.1 (Λ.dst e))) else 0 := by
  simp only [localHopping, LinearMap.sum_apply, map_sum, Finsupp.finsetSum_apply, h.creation_apply,
    h.U_apply, h.annihilation_apply, h.repr_matterEmb_mul_linkEmb_mul he]
  split_ifs
  · rfl
  · simp

end Elements

/-! ### The signs of the hops -/

section Signs

variable [LinearOrder V] [Fintype V] [Fintype E] (h : S.IsUniform b ℓ μ ρ η)
  (hτ : ∀ y, η τ y = Finsupp.single y (ε y)) (hJ : μ.IsJWString τ) {occ : Y → ℤ}
  (hocc : ∀ y, ε y = (-1) ^ occ y) {par : Z → ℤ}
  (hpar : ∀ i j z z', ρ (ℓ.U i j) z z' ≠ 0 → Odd (par z' - par z))

include h hτ hocc

omit [LinearOrder V] [Fintype V] [Fintype E] in
/-- An operator of a vertex that anticommutes with the string element changes the parity of the
occupation. -/
theorem odd_occ_sub {v : V} {a : AM} (ha : τ * a = -(a * τ)) {x' : (V → Y) × (E → Z)} {y : Y}
    (hy : η a (x'.1 v) y ≠ 0) : Odd (occ y - occ (x'.1 v)) := by
  have h1 := h.sign_eq_neg hτ ha hy
  rw [hocc, hocc] at h1
  by_contra h2
  rw [Int.not_odd_iff_even] at h2
  rw [← sub_add_cancel (occ y) (occ (x'.1 v)), zpow_add₀ (by norm_num), h2.neg_one_zpow, one_mul,
    self_eq_neg] at h1
  exact zpow_ne_zero _ (by norm_num) h1

omit [Fintype E] in
/-- **The matrix elements of a hopping term**: the sign of the strings times the matrix element
without strings. -/
theorem repr_fermionHopping (e : E) (x x' : (V → Y) × (E → Z)) :
    b.repr (S.fermionHopping (fun _ ↦ τ)
        (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)) (b x')) x =
      Λ.stringSign e (fun v ↦ occ (x.1 v)) (fun v ↦ occ (x'.1 v)) *
        b.repr (S.localHopping e (b x')) x := by
  have h1 : ∀ v x, S.jwString (fun _ ↦ τ) v (b x) =
      ((-1 : ℂ) ^ ∑ u with u < v, occ (x.1 u)) • b x := fun v x ↦ by
    refine (h.jwStringOn_basis hτ _ x).trans ?_
    congr 1
    induction univ.filter (· < v) using Finset.induction_on with
    | empty => simp
    | insert u s hu ih => rw [prod_insert hu, sum_insert hu, ih, hocc, zpow_add₀ (by norm_num)]
  rw [S.fermionHopping_eq_jwString_mul, Module.End.mul_apply, Module.End.mul_apply, h1, map_smul,
    map_smul, map_smul, Finsupp.smul_apply, repr_of_diagonal (h1 _), Lattice.stringSign,
    zpow_add₀ (by norm_num), smul_eq_mul]
  ring

include hJ hpar

/-- **A hop changes the parities of the ends of the link and of the label of the link.** -/
theorem isHop_of_ne_zero {e : E} (he : Λ.src e ≠ Λ.dst e) {x x' : (V → Y) × (E → Z)}
    (hx : b.repr (S.localHopping e (b x')) x ≠ 0) :
    Λ.IsHop e (fun v ↦ occ (x.1 v)) (fun v ↦ occ (x'.1 v)) (fun f ↦ par (x.2 f))
      fun f ↦ par (x'.2 f) := by
  rw [h.repr_localHopping he] at hx
  split_ifs at hx with h1
  · obtain ⟨i, _, h2⟩ := exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨j, _, h3⟩ := exists_ne_zero_of_sum_ne_zero h2
    have h4 := h.odd_occ_sub hτ hocc (hJ.anticomm_ψdag i) (left_ne_zero_of_mul h3)
    have h5 := h.odd_occ_sub hτ hocc (hJ.anticomm_ψ j)
      (right_ne_zero_of_mul (right_ne_zero_of_mul h3))
    refine ⟨fun u ↦ ?_, hpar i j _ _ (left_ne_zero_of_mul (right_ne_zero_of_mul h3)), fun f hf ↦ ?_⟩
    · by_cases hu : u = Λ.src e
      · subst hu
        rw [ite_eq_left rfl, ite_eq_right he.symm, sub_zero]
        exact h4.sub_odd odd_one
      · by_cases hu' : u = Λ.dst e
        · subst hu'
          rw [ite_eq_right he, ite_eq_left rfl, zero_sub]
          exact h5.sub_odd odd_one.neg
        · rw [h1.1 u hu hu', ite_eq_right (Ne.symm hu), ite_eq_right (Ne.symm hu')]
          simp
    · rw [h1.2 f hf]
  · exact absurd rfl hx

variable {P : Type*} {C : P → Finset E} {θ : (V → ℤ) → (E → ℤ) → ℂ} {N : P ⊕ E → Finset E}

/-- **The hopping terms with local signs of the basis states are local.** -/
theorem phasedElement_fermionHopping_congr (hθ : Λ.IsLocalSign C θ N) {e : E}
    (he : Λ.src e ≠ Λ.dst e) {x x' y y' : (V → Y) × (E → Z)}
    (hL : b.repr (S.localHopping e (b y')) y = b.repr (S.localHopping e (b x')) x)
    (h1 : y.1 (Λ.src e) = x.1 (Λ.src e)) (h2 : y'.1 (Λ.src e) = x'.1 (Λ.src e))
    (h3 : y.1 (Λ.dst e) = x.1 (Λ.dst e)) (h4 : y'.1 (Λ.dst e) = x'.1 (Λ.dst e))
    (hN : ∀ f ∈ N (.inr e), y.2 f = x.2 f ∧ y'.2 f = x'.2 f) :
    phasedElement b (fun x ↦ θ (fun v ↦ occ (x.1 v)) fun f ↦ par (x.2 f))
        (S.fermionHopping (fun _ ↦ τ)
          (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e))) y y' =
      phasedElement b (fun x ↦ θ (fun v ↦ occ (x.1 v)) fun f ↦ par (x.2 f))
        (S.fermionHopping (fun _ ↦ τ)
          (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e))) x x' := by
  rw [phasedElement, phasedElement, h.repr_fermionHopping hτ hocc, h.repr_fermionHopping hτ hocc,
    hL]
  by_cases h0 : b.repr (S.localHopping e (b x')) x = 0
  · rw [h0]
    ring
  · have h5 := hθ.hop e _ _ _ _ _ _ _ _ (h.isHop_of_ne_zero hτ hJ hocc hpar he (hL.trans_ne h0))
      (h.isHop_of_ne_zero hτ hJ hocc hpar he h0) (by rw [h1]) (by rw [h2]) (by rw [h3])
      (by rw [h4]) fun f hf ↦ ⟨by rw [(hN f hf).1], by rw [(hN f hf).2]⟩
    linear_combination b.repr (S.localHopping e (b x')) x * h5

/-- The matrix elements of a hopping term with local signs do not depend on the labels of the other
vertices. -/
theorem phasedElement_fermionHopping_update_fst (hθ : Λ.IsLocalSign C θ N) {e : E}
    (he : Λ.src e ≠ Λ.dst e) {x x' : (V → Y) × (E → Z)} {w : V}
    (hw : w ∉ ({Λ.src e, Λ.dst e} : Finset V)) (hx : x.1 w = x'.1 w) (y : Y) :
    phasedElement b (fun x ↦ θ (fun v ↦ occ (x.1 v)) fun f ↦ par (x.2 f))
        (S.fermionHopping (fun _ ↦ τ)
          (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)))
        (Function.update x.1 w y, x.2) (Function.update x'.1 w y, x'.2) =
      phasedElement b (fun x ↦ θ (fun v ↦ occ (x.1 v)) fun f ↦ par (x.2 f))
        (S.fermionHopping (fun _ ↦ τ)
          (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e))) x x' := by
  rw [mem_insert, mem_singleton, not_or] at hw
  have h1 : ∀ k : V → Y, Function.update k w y (Λ.src e) = k (Λ.src e) := fun k ↦
    Function.update_of_ne (Ne.symm hw.1) _ _
  have h2 : ∀ k : V → Y, Function.update k w y (Λ.dst e) = k (Λ.dst e) := fun k ↦
    Function.update_of_ne (Ne.symm hw.2) _ _
  refine h.phasedElement_fermionHopping_congr hτ hJ hocc hpar hθ he ?_ (h1 _) (h1 _) (h2 _) (h2 _)
    fun f _ ↦ ⟨rfl, rfl⟩
  have h3 : ((∀ s, s ≠ Λ.src e → s ≠ Λ.dst e →
      Function.update x.1 w y s = Function.update x'.1 w y s) ∧ ∀ f ≠ e, x.2 f = x'.2 f) ↔
        (∀ s, s ≠ Λ.src e → s ≠ Λ.dst e → x.1 s = x'.1 s) ∧ ∀ f ≠ e, x.2 f = x'.2 f := by
    refine and_congr (forall₃_congr fun s _ _ ↦ ?_) Iff.rfl
    by_cases hs : s = w
    · subst hs
      simp [hx]
    · simp [hs]
  rw [h.repr_localHopping he, h.repr_localHopping he]
  simp only [h1, h2]
  split_ifs with h4 h5 h5
  · rfl
  · exact absurd (h3.1 h4) h5
  · exact absurd (h3.2 h5) h4
  · rfl

/-- The matrix elements of a hopping term with local signs do not depend on the labels of the other
links, except for those near the link. -/
theorem phasedElement_fermionHopping_update_snd (hθ : Λ.IsLocalSign C θ N) {e : E}
    (he : Λ.src e ≠ Λ.dst e) {x x' : (V → Y) × (E → Z)} {f : E}
    (hf : f ∉ {e} ∪ N (.inr e)) (hx : x.2 f = x'.2 f) (z : Z) :
    phasedElement b (fun x ↦ θ (fun v ↦ occ (x.1 v)) fun f ↦ par (x.2 f))
        (S.fermionHopping (fun _ ↦ τ)
          (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)))
        (x.1, Function.update x.2 f z) (x'.1, Function.update x'.2 f z) =
      phasedElement b (fun x ↦ θ (fun v ↦ occ (x.1 v)) fun f ↦ par (x.2 f))
        (S.fermionHopping (fun _ ↦ τ)
          (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e))) x x' := by
  rw [mem_union, mem_singleton, not_or] at hf
  have h1 : ∀ k : E → Z, Function.update k f z e = k e := fun k ↦
    Function.update_of_ne (Ne.symm hf.1) _ _
  refine h.phasedElement_fermionHopping_congr hτ hJ hocc hpar hθ he ?_ rfl rfl rfl rfl
    fun f' hf' ↦ ?_
  · have h3 : ((∀ s, s ≠ Λ.src e → s ≠ Λ.dst e → x.1 s = x'.1 s) ∧
        ∀ f' ≠ e, Function.update x.2 f z f' = Function.update x'.2 f z f') ↔
          (∀ s, s ≠ Λ.src e → s ≠ Λ.dst e → x.1 s = x'.1 s) ∧ ∀ f ≠ e, x.2 f = x'.2 f := by
      refine and_congr Iff.rfl (forall₂_congr fun s _ ↦ ?_)
      by_cases hs : s = f
      · subst hs
        simp [hx]
      · simp [hs]
    rw [h.repr_localHopping he, h.repr_localHopping he]
    simp only [h1]
    split_ifs with h4 h5 h5
    · rfl
    · exact absurd (h3.1 h4) h5
    · exact absurd (h3.2 h5) h4
    · rfl
  · have h2 : f' ≠ f := fun h2 ↦ hf.2 (h2 ▸ hf')
    exact ⟨Function.update_of_ne h2 _ _, Function.update_of_ne h2 _ _⟩

end Signs

/-! ### Columns -/

section Columns

variable [LinearOrder V] [Fintype V] (h : S.IsUniform b ℓ μ ρ η)
  (hτ : ∀ y, η τ y = Finsupp.single y (ε y)) (hε : ∀ y, ‖ε y‖ = 1)

include h

omit [LinearOrder V] [Fintype V] in
/-- The columns of an operator of a vertex are those of the operator on the one vertex. -/
theorem isColumnBounded_matterEmb {a : AM} {c : ℝ}
    (ha : ∀ y, ∑ y' ∈ (η a y).support, ‖η a y y'‖ ≤ c) (v : V) :
    IsColumnBounded b (S.matterEmb v a) c := fun x ↦ by
  rw [h.matterEmb, Finsupp.sum]
  refine (normOne_sum_le _ _).trans ((sum_le_sum fun y _ ↦ ?_).trans (ha (x.1 v)))
  rw [normOne_smul, normOne_basis, mul_one]

include hτ hε

/-- **The columns of a hopping term** along a path: `r² c` for the dimension `r` of the
representation, if those of the entries of the Wilson line are at most `c` and those of the
operators of a vertex at most one. -/
theorem isColumnBounded_fermionHopping
    (hψ : ∀ i y, ∑ y' ∈ (η (μ.ψ i) y).support, ‖η (μ.ψ i) y y'‖ ≤ 1)
    (hψ' : ∀ i y, ∑ y' ∈ (η (μ.ψdag i) y).support, ‖η (μ.ψdag i) y y'‖ ≤ 1) {x y : V}
    (p : Λ.Path x y) {c : ℝ} (hc : 0 ≤ c) (hp : ∀ i j, IsColumnBounded b (S.wilsonLine p i j) c) :
    IsColumnBounded b (S.fermionHopping (fun _ ↦ τ) p) (Fintype.card n ^ 2 * c) := by
  have h1 : ∀ v, IsColumnBounded b (S.jwString (fun _ ↦ τ) v) 1 := fun v x ↦ by
    rw [jwString, h.jwStringOn_basis hτ, normOne_smul, normOne_basis, mul_one, norm_prod]
    exact (prod_eq_one fun u _ ↦ hε _).le
  have h2 : ∀ v i, IsColumnBounded b (S.jwCreation (fun _ ↦ τ) v i) 1 := fun v i ↦ by
    have h3 := (h1 v).mul zero_le_one (h.isColumnBounded_matterEmb (hψ' i) v)
    rw [one_mul, ← h.creation_apply] at h3
    exact h3
  have h2' : ∀ v i, IsColumnBounded b (S.jwAnnihilation (fun _ ↦ τ) v i) 1 := fun v i ↦ by
    have h3 := (h1 v).mul zero_le_one (h.isColumnBounded_matterEmb (hψ i) v)
    rw [one_mul, ← h.annihilation_apply] at h3
    exact h3
  have h4 := IsColumnBounded.sum univ fun i _ ↦ (h2 x i).mul zero_le_one
    (IsColumnBounded.sum univ fun j _ ↦ (hp i j).mul hc (h2' y j))
  refine h4.mono (le_of_eq ?_)
  simp only [sum_const, card_univ, nsmul_eq_mul]
  ring

end Columns

/-! ### The magnetic terms -/

section Magnetic

variable (h : S.IsUniform b ℓ μ ρ η) {P : Type*} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ}

include h

/-- The magnetic terms do not see the matter. -/
theorem commute_magneticOp_setLabel (p : P) (y₁ : V → Y) :
    Commute (S.magneticOp plaq β p) (setLabel b y₁) := by
  have h1 : ∀ e a, Commute (S.linkEmb e a) (setLabel b y₁) := fun e a ↦ b.ext fun x ↦ by
    rw [Module.End.mul_apply, Module.End.mul_apply, setLabel_basis, h.linkEmb, h.linkEmb,
      Finsupp.sum, Finsupp.sum, map_sum]
    exact sum_congr rfl fun z _ ↦ by rw [map_smul, setLabel_basis]
  exact commute_magneticOp_of_commute (fun e i j ↦ h1 e _) (fun e i j ↦ h1 e _) p

/-- The matrix elements of a magnetic term do not depend on the labels of the matter. -/
theorem repr_magneticOp_of_eq {p : P} {x x' : (V → Y) × (E → Z)} (hx : x.1 = x'.1)
    (hy : ∀ s s', b.repr (S.magneticOp plaq β p (b s')) s ≠ 0 → s.1 = s'.1) (y₁ : V → Y) :
    b.repr (S.magneticOp plaq β p (b (y₁, x'.2))) (y₁, x.2) =
      b.repr (S.magneticOp plaq β p (b x')) x := by
  have h1 := LinearMap.congr_fun
    (h.commute_magneticOp_setLabel (plaq := plaq) (β := β) p y₁).eq (b x')
  rw [Module.End.mul_apply, Module.End.mul_apply, setLabel_basis] at h1
  rw [h1, repr_setLabel (y₀ := x'.1) (fun s hs ↦ hy s x' hs), ← hx]

variable [LinearOrder V] [Fintype V] [Fintype E] {occ : Y → ℤ} {par : Z → ℤ}
  (hpar : ∀ i j z z', ρ (ℓ.U i j) z z' ≠ 0 → Odd (par z' - par z))
  (hadj : ∀ e i j, IsAdjoint b (S.Urev e i j) (S.U e j i))
  {θ : (V → ℤ) → (E → ℤ) → ℂ} {N : P ⊕ E → Finset E}

include hpar hadj

omit [LinearOrder V] [Fintype V] in
/-- The magnetic terms do not change the labels of the matter, and conserve the divergence of the
labels of the links modulo two. -/
theorem fst_eq_and_even_of_magneticOp {p : P} {x x' : (V → Y) × (E → Z)}
    (hx : b.repr (S.magneticOp plaq β p (b x')) x ≠ 0) : x.1 = x'.1 ∧
      ∀ u, Even (Λ.divergence (fun f ↦ par (x.2 f)) u - Λ.divergence (fun f ↦ par (x'.2 f)) u) := by
  have h1 := h.elementsIn_magneticOp hadj (π := fun z ↦ (par z : ZMod 2)) (a₀ := 1)
    (fun i j z z' hz ↦ by
      have h2 := (ZMod.intCast_eq_one_iff_odd).2 (hpar i j z z' hz)
      rw [Int.cast_sub] at h2
      rw [← h2, add_sub_cancel]) p x x' hx
  refine ⟨h1.1, fun u ↦ ?_⟩
  have h3 : ∀ l : E → ℤ, ((Λ.divergence l u : ℤ) : ZMod 2) =
      Λ.divergence (fun f ↦ (l f : ZMod 2)) u := fun l ↦ by
    simp only [Lattice.divergence]
    push_cast
    rfl
  rw [← ZMod.intCast_eq_zero_iff_even, Int.cast_sub, h3, h3, sub_eq_zero]
  exact congrFun h1.2 u

variable [DecidableEq Z] (hunit : ∀ e z z', ∃ a, S.linkEmb e a = indexUnit b e z z')
  (hθ : Λ.IsLocalSign (fun p ↦ (plaq p).2.links) θ N)

include hunit

omit [Fintype V] in
/-- The parities of the labels of the links before and after a magnetic term. -/
theorem isLoopChange_of_magneticOp {p : P} {x x' : (V → Y) × (E → Z)}
    (hx : b.repr (S.magneticOp plaq β p (b x')) x ≠ 0) :
    Λ.IsLoopChange (plaq p).2.links (fun f ↦ par (x.2 f)) fun f ↦ par (x'.2 f) :=
  ⟨fun f hf ↦ congrArg par
    (eq_of_commute_indexUnit (commute_magneticOp_indexUnit hadj hunit hf) hx), fun u ↦ by
      convert (h.fst_eq_and_even_of_magneticOp hpar hadj hx).2 u using 1
      congr!⟩

include hθ

/-- The matrix elements of a magnetic term with local signs do not depend on the labels of the
matter. -/
theorem phasedElement_magneticOp_update_fst {p : P} {x x' : (V → Y) × (E → Z)} {w : V}
    (hx : x.1 w = x'.1 w) (y : Y) :
    phasedElement b (fun x ↦ θ (fun v ↦ occ (x.1 v)) fun f ↦ par (x.2 f)) (S.magneticOp plaq β p)
        (Function.update x.1 w y, x.2) (Function.update x'.1 w y, x'.2) =
      phasedElement b (fun x ↦ θ (fun v ↦ occ (x.1 v)) fun f ↦ par (x.2 f))
        (S.magneticOp plaq β p) x x' := by
  have hy : ∀ s s', b.repr (S.magneticOp plaq β p (b s')) s ≠ 0 → s.1 = s'.1 := fun s s' hs ↦
    (h.fst_eq_and_even_of_magneticOp hpar hadj hs).1
  by_cases h1 : x.1 = x'.1
  · have h2 := h.repr_magneticOp_of_eq h1 hy (Function.update x'.1 w y)
    rw [phasedElement, phasedElement, h1, h2]
    by_cases h0 : b.repr (S.magneticOp plaq β p (b x')) x = 0
    · rw [h0]
      ring
    · have h3 := h.isLoopChange_of_magneticOp hpar hadj hunit h0
      have h4 := hθ.loop p (fun v ↦ occ (Function.update x'.1 w y v)) (fun v ↦ occ (x'.1 v)) _ _ _ _
        h3 h3 fun f _ ↦ ⟨rfl, rfl⟩
      linear_combination b.repr (S.magneticOp plaq β p (b x')) x * h4
  · have h2 : Function.update x.1 w y ≠ Function.update x'.1 w y := fun h2 ↦ h1 (funext fun u ↦ by
      by_cases hu : u = w
      · rw [hu, hx]
      · simpa [hu] using congrFun h2 u)
    have h3 : ∀ s s' : (V → Y) × (E → Z), s.1 ≠ s'.1 →
        phasedElement b (fun x ↦ θ (fun v ↦ occ (x.1 v)) fun f ↦ par (x.2 f))
          (S.magneticOp plaq β p) s s' = 0 := fun s s' hs ↦
      by_contra fun h3 ↦ hs (hy _ _ (phasedElement_ne_zero h3))
    rw [h3 _ _ h1, h3 _ _ h2]

/-- The matrix elements of a magnetic term with local signs do not depend on the labels of the links
that are not near the plaquette. -/
theorem phasedElement_magneticOp_update_snd {p : P} {x x' : (V → Y) × (E → Z)} {f : E}
    (hf : f ∉ (plaq p).2.links ∪ N (.inl p)) (hx : x.2 f = x'.2 f) (z : Z) :
    phasedElement b (fun x ↦ θ (fun v ↦ occ (x.1 v)) fun f ↦ par (x.2 f)) (S.magneticOp plaq β p)
        (x.1, Function.update x.2 f z) (x'.1, Function.update x'.2 f z) =
      phasedElement b (fun x ↦ θ (fun v ↦ occ (x.1 v)) fun f ↦ par (x.2 f))
        (S.magneticOp plaq β p) x x' := by
  rw [mem_union, not_or] at hf
  have h1 := repr_update_of_commute_indexUnit (x := x) (x' := x')
    (commute_magneticOp_indexUnit (β := β) hadj hunit hf.1) hx z
  rw [phasedElement, phasedElement, h1]
  by_cases h0 : b.repr (S.magneticOp plaq β p (b x')) x = 0
  · rw [h0]
    ring
  · have h3 := h.isLoopChange_of_magneticOp hpar hadj hunit h0
    have h3' := h.isLoopChange_of_magneticOp hpar hadj hunit (h1.trans_ne h0)
    have h4 := hθ.loop p (fun v ↦ occ (x'.1 v)) (fun v ↦ occ (x'.1 v)) _ _ _ _ h3' h3
      fun f' hf' ↦ by
      have h5 : f' ≠ f := fun h5 ↦ hf.2 (h5 ▸ hf')
      simp only [Function.update_of_ne h5, and_self]
    have h6 := (h.fst_eq_and_even_of_magneticOp hpar hadj h0).1
    rw [h6]
    linear_combination b.repr (S.magneticOp plaq β p (b x')) x * h4

end Magnetic

end IsUniform

/-! ### The gauge theory with fermions as a weakly coupled system -/

section Coupled

variable [LinearOrder V] [Fintype V] [Fintype E] [DecidableEq Y] [DecidableEq Z] {P : Type*}
  [Fintype P] {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {z₀ : Z}

omit [DecidableEq V] [DecidableEq E] [LinearOrder V] [Fintype V] [DecidableEq Y] [DecidableEq Z] in
variable (Λ) in
/-- **The parity of the static charge** relative to the occupations `y₀`: the number of fermions
minus the divergence of the labels of the links, modulo two. -/
def parityCharge (occ : Y → ℤ) (par : Z → ℤ) (y₀ : V → Y) (x : (V → Y) × (E → Z)) : V → ZMod 2 :=
  fun v ↦ ((occ (x.1 v) - occ (y₀ v) - Λ.divergence (fun e ↦ par (x.2 e)) v : ℤ) : ZMod 2)

omit [DecidableEq E] [LinearOrder V] [Fintype V] [DecidableEq Y] [DecidableEq Z] in
theorem parityCharge_eq_of_even {occ : Y → ℤ} {par : Z → ℤ} {y₀ : V → Y}
    {x x' : (V → Y) × (E → Z)}
    (hx : ∀ v, Even ((occ (x.1 v) - Λ.divergence (fun e ↦ par (x.2 e)) v) -
      (occ (x'.1 v) - Λ.divergence (fun e ↦ par (x'.2 e)) v))) :
    parityCharge Λ occ par y₀ x = parityCharge Λ occ par y₀ x' := funext fun v ↦ by
  rw [parityCharge, parityCharge, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_eq_zero_iff_even]
  convert hx v using 1
  ring

omit [DecidableEq V] [DecidableEq E] [Fintype E] [DecidableEq Y] [DecidableEq Z] [Fintype P] in
/-- The matrix elements of a hopping term and its adjoint, with phases of the basis states. -/
theorem phasedElement_interactionOp_inr
    (hadj : ∀ e, IsAdjoint b (S.fermionHopping (fun _ ↦ τ)
      (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e))) (S.fermionHopping (fun _ ↦ τ)
        (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e))))
    (Θ : (V → Y) × (E → Z) → ℂ) (e : E) (x x' : (V → Y) × (E → Z)) :
    phasedElement b Θ (S.interactionOp (fun _ ↦ τ) plaq β t (.inr e)) x x' =
      t e * phasedElement b Θ (S.fermionHopping (fun _ ↦ τ)
        (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e))) x x' +
      star (t e * phasedElement b Θ (S.fermionHopping (fun _ ↦ τ)
        (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e))) x' x) := by
  simp only [phasedElement, interactionOp, Sum.elim_inr, LinearMap.add_apply, LinearMap.smul_apply,
    map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, star_mul', star_star]
  rw [isAdjoint_iff_repr.1 (hadj e) x x']
  ring

/-- **A lattice gauge theory with fermions at strong coupling and large mass is weakly coupled**
matter and links in the sense of `LGT.IsWeaklyCoupledMatter`. The theory is uniform
(`LGT.GaugeSystem.IsUniformTheory`); the parity element of a vertex is `(-1)^{occ}`; the link
variable changes the parity of the label `par` of a link; and `θ` are signs of the configurations
that make the signs of the terms local. The mass energy of the vertex `w` is zero in the state
`y₀(w)` and at least `Δ` in all others, and so is the electric energy `φ` in the state `z₀` of a
link. Every term acts on at most `k` vertices and links, those in its support and those that
determine its sign, and every vertex and link is in at most `N'` of these sets. -/
theorem IsUniformTheory.isWeaklyCoupledMatter (h : S.IsUniformTheory b ℓ μ ρ η τ ε z₀)
    {occ : Y → ℤ} (hocc : ∀ y, ε y = (-1) ^ occ y) {par : Z → ℤ}
    (hpar : ∀ i j z z', ρ (ℓ.U i j) z z' ≠ 0 → Odd (par z' - par z)) (hpar₀ : par z₀ = 0)
    {θ : (V → ℤ) → (E → ℤ) → ℂ} {N : P ⊕ E → Finset E}
    (hθ : Λ.IsLocalSign (fun p ↦ (plaq p).2.links) θ N) (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
    {c : ℝ} (hc : 1 ≤ Fintype.card n * c)
    (hU : ∀ i j z, ∑ z' ∈ (ρ (ℓ.U i j) z).support, ‖ρ (ℓ.U i j) z z'‖ ≤ c)
    (hUrev : ∀ i j z, ∑ z' ∈ (ρ (ℓ.Urev i j) z).support, ‖ρ (ℓ.Urev i j) z z'‖ ≤ c)
    (hψ : ∀ i y, ∑ y' ∈ (η (μ.ψ i) y).support, ‖η (μ.ψ i) y y'‖ ≤ 1)
    (hψ' : ∀ i y, ∑ y' ∈ (η (μ.ψdag i) y).support, ‖η (μ.ψdag i) y y'‖ ≤ 1)
    {y₀ : V → Y} {m : V → Y → ℝ} {φ : Z → ℝ} {Δ : ℝ} (hΔ : 0 < Δ) (hm₀ : ∀ w, m w (y₀ w) = 0)
    (hm : ∀ w y, y ≠ y₀ w → Δ ≤ m w y) (hφ₀ : φ z₀ = 0) (hφ : ∀ z ≠ z₀, Δ ≤ φ z) {k₀ : ℕ}
    (hp : ∀ p, 0 < (plaq p).2.length) (hpk : ∀ p, (plaq p).2.length ≤ k₀) {β₀ t₀ v : ℝ}
    (hβ₀ : 0 ≤ β₀) (hβ : ∀ p, ‖β p‖ ≤ β₀) (ht : ∀ e, ‖t e‖ ≤ t₀)
    (hv : 2 * (Fintype.card n * c) ^ k₀ * β₀ ≤ v) (hv' : 2 * (Fintype.card n ^ 2 * c) * t₀ ≤ v)
    {k N' : ℕ} (hk : ∀ p, ((plaq p).2.links ∪ N (.inl p)).card ≤ k)
    (hk' : ∀ e, 2 + ({e} ∪ N (.inr e)).card ≤ k) (hk₀ : 0 < k)
    (hN : ∀ w, (univ.filter fun e ↦ Λ.src e = w ∨ Λ.dst e = w).card ≤ N')
    (hN' : ∀ f, (univ.filter fun i ↦ f ∈ linkSupport plaq i ∪ N i).card ≤ N')
    (hsmall : 2 * (k + 2) * Real.exp 1 * N' * v < Δ) :
    IsWeaklyCoupledMatter b (S.interactionOp (fun _ ↦ τ) plaq β t)
      (fun x ↦ θ (fun w ↦ occ (x.1 w)) fun e ↦ par (x.2 e))
      (Sum.elim (fun _ ↦ ∅) fun e ↦ {Λ.src e, Λ.dst e}) (fun i ↦ linkSupport plaq i ∪ N i) m φ
      (parityCharge Λ occ par y₀) y₀ z₀ v Δ N' k := by
  have hu := h.toIsUniform
  have hτ := h.string_basis
  have hJ := h.isJWString
  have hadjU := h.isAdjoint_Urev
  have hadj : ∀ e, IsAdjoint b (S.fermionHopping (fun _ ↦ τ)
      (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e))) (S.fermionHopping (fun _ ↦ τ)
        (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e))) := fun e ↦
    S.isAdjoint_fermionHopping (τ := fun _ ↦ τ) h.isAdjoint_string h.isAdjoint_creation hadjU _
  have hε : ∀ y, ‖ε y‖ = 1 := fun y ↦ by rw [hocc, norm_zpow, norm_neg, norm_one, _root_.one_zpow]
  have hc0 : 0 ≤ c := by
    by_contra h1
    have h2 : (Fintype.card n : ℝ) * c ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_le.1 h1).le
    linarith
  -- a hopping term has a matrix element only with a hop
  have hhop : ∀ e x x', b.repr (S.interactionOp (fun _ ↦ τ) plaq β t (.inr e) (b x')) x ≠ 0 →
      b.repr (S.localHopping e (b x')) x ≠ 0 ∨ b.repr (S.localHopping e (b x)) x' ≠ 0 :=
    fun e x x' hx ↦ by
      by_contra h1
      rw [not_or, not_not, not_not] at h1
      refine hx ?_
      simp only [interactionOp, Sum.elim_inr, LinearMap.add_apply, LinearMap.smul_apply, map_add,
        map_smul, Finsupp.add_apply, Finsupp.smul_apply]
      rw [← isAdjoint_iff_repr.1 (hadj e) x x', hu.repr_fermionHopping hτ hocc,
        hu.repr_fermionHopping hτ hocc, h1.1, h1.2]
      simp
  have hoff : ∀ e x x', b.repr (S.localHopping e (b x')) x ≠ 0 →
      (∀ s, s ≠ Λ.src e → s ≠ Λ.dst e → x.1 s = x'.1 s) ∧ ∀ f ≠ e, x.2 f = x'.2 f :=
    fun e x x' hx ↦ by
      rw [hu.repr_localHopping (hloop e)] at hx
      by_contra h1
      exact hx (ite_eq_right h1)
  have hoff' : ∀ e x x', b.repr (S.interactionOp (fun _ ↦ τ) plaq β t (.inr e) (b x')) x ≠ 0 →
      (∀ s, s ≠ Λ.src e → s ≠ Λ.dst e → x.1 s = x'.1 s) ∧ ∀ f ≠ e, x.2 f = x'.2 f :=
    fun e x x' hx ↦ by
      rcases hhop e x x' hx with h1 | h1
      · exact hoff e x x' h1
      · have h2 := hoff e x' x h1
        exact ⟨fun s hs hs' ↦ (h2.1 s hs hs').symm, fun f hf ↦ (h2.2 f hf).symm⟩
  exact
  { norm_phase := fun x ↦ hθ.norm_eq_one _ _
    fst_eq := fun i x x' hx w hw ↦ by
      rcases i with p | e
      · exact congrFun (hu.fst_eq_and_even_of_magneticOp hpar hadjU hx).1 w
      · simp only [Sum.elim_inr, mem_insert, mem_singleton, not_or] at hw
        exact (hoff' e x x' hx).1 w hw.1 hw.2
    snd_eq := fun i x x' hx f hf ↦ by
      rw [mem_union, not_or] at hf
      rcases i with p | e
      · exact eq_of_commute_indexUnit (commute_magneticOp_indexUnit hadjU h.exists_linkEmb hf.1) hx
      · exact (hoff' e x x' hx).2 f fun h1 ↦ hf.1 (mem_singleton.2 h1)
    update_fst := fun i x x' w hw hx y ↦ by
      rcases i with p | e
      · exact hu.phasedElement_magneticOp_update_fst hpar hadjU h.exists_linkEmb hθ hx y
      · rw [phasedElement_interactionOp_inr hadj, phasedElement_interactionOp_inr hadj,
          hu.phasedElement_fermionHopping_update_fst hτ hJ hocc hpar hθ (hloop e) hw hx y,
          hu.phasedElement_fermionHopping_update_fst hτ hJ hocc hpar hθ (hloop e) hw hx.symm y]
    update_snd := fun i x x' f hf hx z ↦ by
      rcases i with p | e
      · exact hu.phasedElement_magneticOp_update_snd hpar hadjU h.exists_linkEmb hθ hf hx z
      · rw [phasedElement_interactionOp_inr hadj, phasedElement_interactionOp_inr hadj,
          hu.phasedElement_fermionHopping_update_snd hτ hJ hocc hpar hθ (hloop e) hf hx z,
          hu.phasedElement_fermionHopping_update_snd hτ hJ hocc hpar hθ (hloop e) hf hx.symm z]
    charge_eq := fun i x x' hx ↦ by
      refine parityCharge_eq_of_even fun u ↦ ?_
      rcases i with p | e
      · have h1 := hu.fst_eq_and_even_of_magneticOp hpar hadjU hx
        rw [h1.1, sub_sub_sub_cancel_left, ← neg_sub]
        convert (h1.2 u).neg using 3
      · rcases hhop e x x' hx with h1 | h1
        · convert (hu.isHop_of_ne_zero hτ hJ hocc hpar (hloop e) h1).even_charge u using 4
        · rw [← neg_sub]
          convert ((hu.isHop_of_ne_zero hτ hJ hocc hpar (hloop e) h1).even_charge u).neg using 5
    charge_add := fun x C C' ↦ by
      funext w
      have h1 : Λ.divergence (fun e ↦ par (x.2 e)) w =
          Λ.divergence (fun e ↦ par (C'.piecewise x.2 (fun _ ↦ z₀) e)) w +
            Λ.divergence (fun e ↦ par (C'.piecewise (fun _ ↦ z₀) x.2 e)) w := by
        rw [← Lattice.divergence_add]
        congr 1
        funext e
        by_cases he : e ∈ C' <;> simp [he, hpar₀]
      rw [Pi.add_apply, parityCharge, parityCharge, parityCharge, ← Int.cast_add, h1]
      congr 1
      by_cases hw : w ∈ C <;> simp [hw] <;> ring
    isAdjoint := fun i ↦ by
      rcases i with p | e
      · exact isAdjoint_magneticOp hadjU p
      · have h2 := ((hadj e).smul (t e)).add ((hadj e).symm.smul (star (t e)))
        rw [star_star, add_comm (star (t e) • _)] at h2
        exact h2
    isColumnBounded := fun i ↦ by
      have hU' : ∀ e i j, IsColumnBounded b (S.U e i j) c := fun e i j ↦
        hu.U_apply e i j ▸ hu.isColumnBounded_linkEmb (hU i j) e
      have hUrev' : ∀ e i j, IsColumnBounded b (S.Urev e i j) c := fun e i j ↦
        hu.Urev_apply e i j ▸ hu.isColumnBounded_linkEmb (hUrev i j) e
      rcases i with p | e
      · exact (isColumnBounded_magneticOp hc hU' hUrev' (hp p) (hpk p) (hβ p)).mono hv
      · have h1 := hu.isColumnBounded_fermionHopping hτ hε hψ hψ'
          (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)) hc0 fun i j ↦ by
            rw [wilsonLine_forward, wilsonLine_nil, Matrix.mul_one]
            exact hU' e i j
        have h2 := hu.isColumnBounded_fermionHopping hτ hε hψ hψ'
          (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e)) hc0 fun i j ↦ by
            rw [wilsonLine_backward, wilsonLine_nil, Matrix.mul_one]
            exact hUrev' e i j
        refine ((h1.smul (t e)).add (h2.smul (star (t e)))).mono (le_trans ?_ hv')
        rw [norm_star]
        have h3 : 0 ≤ (Fintype.card n : ℝ) ^ 2 * c := by positivity
        nlinarith [mul_le_mul_of_nonneg_right (ht e) h3]
    mass_vacuum := hm₀
    le_mass := hm
    energy_zero := hφ₀
    le_energy := hφ
    card_le := fun i ↦ by
      rcases i with p | e
      · simpa [linkSupport] using hk p
      · exact (Nat.add_le_add_right (card_le_two) _).trans (hk' e)
    card_filter_fst_le := fun w ↦ by
      refine (card_le_card fun i hi ↦ ?_).trans ((card_map Function.Embedding.inr).le.trans (hN w))
      rcases i with p | e
      · simp at hi
      · have h1 := (mem_filter.1 hi).2
        simp only [Sum.elim_inr, mem_insert, mem_singleton] at h1
        exact mem_map_of_mem Function.Embedding.inr
          (mem_filter.2 ⟨mem_univ e, h1.imp Eq.symm Eq.symm⟩)
    card_filter_snd_le := hN'
    gap_pos := hΔ
    card_pos := hk₀
    zero_le := le_trans (by positivity) hv
    small := hsmall }

end Coupled

end GaugeSystem

end LGT
