/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.ChargeDistance
import LGTLean.Models.YangMills.GradedBasis
import LGTLean.Reduction.ProductVacuum.SectorEnergy
import LGTLean.Rep.StaticComponents

/-!
# A lower bound of the static potential with dynamical matter

Consider a compact gauge group with fermions at the vertices, on any finite lattice and without a
cutoff of the links, at strong coupling (`LGT.YangMills.IsWeaklyCoupled`). A link with electric
energy costs at least `σ`, and a vertex outside of its lowest state at least `M`. Let a central
element `z` of the group act on two static charges at `x ≠ y` by the numbers `ξ ≠ 1` and `ξ⁻¹`. Then

`E(x, y) - E₀ ≥ (1 - 4 e η d) min(σ r, 2 M)`,

where `r` is the distance of `x` and `y` and `η` the size of the plaquette and hopping terms in
units of `min(σ, M)` (`LGT.YangMills.IsWeaklyCoupled.add_min_mul_le_minMaxValue_static`). The energy
grows linearly until two vertices can be excited instead. The two scales `σ` and `M` need not be
comparable, and the bound has no additive constant.

*Proof.* The element `z` at one vertex is a gauge transformation that commutes with the Hamiltonian.
In a suitable basis (`LGT.YangMills.exists_isLinkBasis_central`) it is diagonal, so the state of the
links and vertices has a central charge at every vertex, the opposite of the static one
(`LGT.YangMills.centralCharge`): the divergence of the central flux of the links plus the charge of
the vertex. If at most one vertex is excited, no vertex has a central charge of its own, since the
charges add up to zero; then the central flux leads from `x` to `y`, and at least `r` links are
excited (`LGT.YangMills.min_le_sum_excited`). The rest is
`LGT.ProductVacuum.IsRelativePerturbationOn.add_mul_le_re_basisInner`.

The lattice is finite and its spacing is fixed; the constants do not depend on its size. Nothing is
claimed about the continuum theory.
-/

open Matrix ManyBody MeasureTheory LGT.RepFunctions
open scoped TensorProduct

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

namespace LGT

/-! ### The central charge of a configuration -/

/-- The number of a central charge, for charges written additively. -/
def chargeNumber (a : Additive ℂˣ) : ℂ := (a.toMul : ℂˣ)

@[simp]
theorem chargeNumber_zero : chargeNumber 0 = 1 := rfl

theorem chargeNumber_add (a b : Additive ℂˣ) :
    chargeNumber (a + b) = chargeNumber a * chargeNumber b := rfl

theorem chargeNumber_injective : Function.Injective chargeNumber :=
  Units.val_injective.comp Additive.toMul.injective

theorem chargeNumber_sum {ι : Type*} (s : Finset ι) (f : ι → Additive ℂˣ) :
    chargeNumber (∑ i ∈ s, f i) = ∏ i ∈ s, chargeNumber (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, chargeNumber_add, ih]

namespace YangMills

open GaugeSystem GaugeSystem.KogutSusskind ProductVacuum

section Charge

variable {V E : Type*} [DecidableEq V] [Fintype E] (Λ : Lattice V E) {κM : V → Type u}
  {κL : E → Type u}

/-- **The central charge of a configuration at a vertex**: the charge `ρ` of the state of the vertex
plus the divergence of the central flux `l` of the links. -/
def centralCharge (ρ : ∀ v, κM v → Additive ℂˣ) (l : ∀ e, κL e → Additive ℂˣ)
    (y : Config (SiteLabel κM κL)) (x : V) : Additive ℂˣ :=
  ρ x (y (.inl x)) + Λ.divergence (fun e ↦ l e (y (.inr e))) x

variable {Λ} {ρ : ∀ v, κM v → Additive ℂˣ} {l : ∀ e, κL e → Additive ℂˣ}
  {o : Config (SiteLabel κM κL)}

/-- The central charge is additive over disjoint excitations. -/
theorem centralCharge_join (hρ : ∀ v, ρ v (o (.inl v)) = 0) (hl : ∀ e, l e (o (.inr e)) = 0)
    {x y : Config (SiteLabel κM κL)} (h : Apart o x y) :
    centralCharge Λ ρ l (join o x y) = centralCharge Λ ρ l x + centralCharge Λ ρ l y := by
  have h1 : ∀ v, ρ v (join o x y (.inl v)) = ρ v (x (.inl v)) + ρ v (y (.inl v)) := fun v ↦ by
    by_cases hx : x (.inl v) = o (.inl v)
    · rw [show join o x y (.inl v) = y (.inl v) from ite_eq_left hx, hx, hρ, zero_add]
    · rw [show join o x y (.inl v) = x (.inl v) from ite_eq_right hx,
        (h (.inl v)).resolve_left hx, hρ, add_zero]
  have h2 : (fun e ↦ l e (join o x y (.inr e))) =
      (fun e ↦ l e (x (.inr e))) + fun e ↦ l e (y (.inr e)) := funext fun e ↦ by
    by_cases hx : x (.inr e) = o (.inr e)
    · rw [Pi.add_apply, show join o x y (.inr e) = y (.inr e) from ite_eq_left hx, hx, hl, zero_add]
    · rw [Pi.add_apply, show join o x y (.inr e) = x (.inr e) from ite_eq_right hx,
        (h (.inr e)).resolve_left hx, hl, add_zero]
  funext v
  rw [Pi.add_apply, centralCharge, centralCharge, centralCharge, h1, h2, Lattice.divergence_add]
  exact add_add_add_comm _ _ _ _

theorem sum_ite_eq_card_mul {J : Type*} [Fintype J] (p : J → Prop) (i₁ i₂ : DecidablePred p)
    (m : ℝ) :
    (∑ v, @ite _ (p v) (i₁ v) m 0) = ((@Finset.filter _ p i₂ Finset.univ).card : ℝ) * m := by
  obtain rfl : i₁ = i₂ := Subsingleton.elim _ _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- **The energy of a pair of central charges**: with the charges `a ≠ 0` at `x` and `-a` at `y`,
and an energy `σ` of an excited link and `M` of an excited vertex, a configuration has at least the
energy `min(σ r, 2 M)`, if every path from `x` to `y` has at least `r` links. -/
theorem min_le_sum_excited [Fintype V] [DecidableEq E] (hρ : ∀ v, ρ v (o (.inl v)) = 0)
    (hl : ∀ e, l e (o (.inr e)) = 0) {x y : V} {a : Additive ℂˣ} (ha : a ≠ 0)
    {c : Config (SiteLabel κM κL)} (hc : centralCharge Λ ρ l c = Lattice.pairCharge x y a)
    {r : ℕ} (hr : ∀ p : Λ.Path x y, r ≤ p.length) {σ M : ℝ} (hσ : 0 ≤ σ) (hM : 0 ≤ M) :
    min (σ * r) (2 * M) ≤ ∑ s with c s ≠ o s, Sum.elim (fun _ : V ↦ M) (fun _ : E ↦ σ) s := by
  classical
  have h0 : ∀ s, 0 ≤ Sum.elim (fun _ : V ↦ M) (fun _ : E ↦ σ) s := by
    rintro (v | e)
    exacts [hM, hσ]
  set S : Finset V := {v | c (.inl v) ≠ o (.inl v)} with hS
  set L : Finset E := {e | c (.inr e) ≠ o (.inr e)} with hL
  have hsum : ∑ s with c s ≠ o s, Sum.elim (fun _ : V ↦ M) (fun _ : E ↦ σ) s =
      S.card * M + L.card * σ := by
    rw [Finset.sum_filter, Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) (sum_ite_eq_card_mul _ _ _ M) (sum_ite_eq_card_mul _ _ _ σ)
  rw [hsum]
  have hcS : 0 ≤ (S.card : ℝ) * M := by positivity
  have hcL : 0 ≤ (L.card : ℝ) * σ := by positivity
  rcases Nat.lt_or_ge S.card 2 with h2 | h2
  · -- the charges of the vertices vanish
    have hρ0 : ∀ v ∉ S, ρ v (c (.inl v)) = 0 := fun v hv ↦ by
      have h3 : c (.inl v) = o (.inl v) := by
        by_contra h4
        exact hv (Finset.mem_filter.2 ⟨Finset.mem_univ _, h4⟩)
      rw [h3, hρ]
    have htot : ∑ v, ρ v (c (.inl v)) = 0 := by
      have h3 : ∑ v, centralCharge Λ ρ l c v = 0 := by
        rw [hc]
        simp [Lattice.pairCharge, Finset.sum_sub_distrib]
      simpa only [centralCharge, Finset.sum_add_distrib, Lattice.sum_divergence, add_zero] using h3
    have hρc : ∀ v, ρ v (c (.inl v)) = 0 := fun v ↦ by
      by_cases hv : v ∈ S
      · rwa [Finset.sum_eq_single v (fun w _ hw ↦ hρ0 w fun h4 ↦
          hw (Finset.card_le_one.1 (Nat.lt_succ_iff.1 h2) w h4 v hv))
          fun h ↦ absurd (Finset.mem_univ v) h] at htot
      · exact hρ0 v hv
    have hdiv : Λ.divergence (fun e ↦ l e (c (.inr e))) = Lattice.pairCharge x y a := by
      rw [← hc]
      funext v
      rw [centralCharge, hρc, zero_add]
    have h3 := Lattice.le_card_support_of_divergence_eq ha hdiv hr
    have h4 : r ≤ L.card := h3.trans (Finset.card_le_card fun e he ↦ by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h5 ↦ (Finset.mem_filter.1 he).2 ?_⟩
      rw [h5, hl])
    have h5 : (r : ℝ) ≤ L.card := by exact_mod_cast h4
    refine (min_le_left _ _).trans ?_
    nlinarith
  · have h3 : (2 : ℝ) ≤ S.card := by exact_mod_cast h2
    refine (min_le_right _ _).trans ?_
    nlinarith

end Charge

/-! ### The action of a central element at a vertex -/

section Gauge

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] {MM : V → Type*}
  [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] {κM : V → Type u}
  {bM : ∀ v, Module.Basis (κM v) ℂ (MM v)} {Λ : Lattice V E}
  {matter : ∀ v, Matter D (Module.End ℂ (MM v))} {κ : Type u} {b : Module.Basis κ ℂ (Space D)}
  {z : G}

/-- A central element at one end of a link acts on a function with a definite central flux by a
number, and at both ends trivially. -/
theorem leftRight_central (hz : z ∈ Subgroup.center G) {f : Space D} {a : Additive ℂˣ}
    (hf : leftHom D z f = chargeNumber a • f) (p q : Prop) [Decidable p] [Decidable q] :
    ((gaugeLink D).leftRight (if p then z else 1, if q then z else 1) : Module.End ℂ (Space D)) f =
      chargeNumber ((if p then a else 0) - if q then a else 0) • f := by
  have h1 : ∀ x, f.val (z⁻¹ * x) = chargeNumber a * f.val x := fun x ↦
    congrArg (fun f : Space D ↦ f.val x) hf
  have h2 : ∀ x, f.val (x * z) = chargeNumber (-a) * f.val x := fun x ↦ by
    have h3 := h1 (z * x)
    rw [inv_mul_cancel_left] at h3
    rw [Subgroup.mem_center_iff.1 hz x, h3, ← mul_assoc, ← chargeNumber_add, neg_add_cancel,
      chargeNumber_zero, one_mul]
  refine RepFunctions.ext fun x ↦ ?_
  change f.val ((if p then z else 1)⁻¹ * x * (if q then z else 1)) = _ * f.val x
  split_ifs
  · rw [mul_assoc, h1, h2, ← mul_assoc, ← chargeNumber_add, sub_self, add_neg_cancel]
  · rw [mul_one, h1, sub_zero]
  · rw [inv_one, one_mul, h2, zero_sub]
  · simp

/-- A central element at a vertex is diagonal in the product basis. -/
theorem gauge_single_productBasis (hz : z ∈ Subgroup.center G) {ρ : ∀ v, κM v → Additive ℂˣ}
    (hρ : ∀ v k, ((matter v).charge z : Module.End ℂ (MM v)) (bM v k) =
      chargeNumber (ρ v k) • bM v k) {l : κ → Additive ℂˣ}
    (hl : ∀ k, leftHom D z (b k) = chargeNumber (l k) • b k) (x : V)
    (m : ∀ v, κM v) (k : E → κ) :
    ((system Λ matter).gauge fun v ↦ if v = x then z else 1).val
        (productBasis bM (fun _ ↦ b) (m, k)) =
      chargeNumber (ρ x (m x) + Λ.divergence (fun e ↦ l (k e)) x) •
        productBasis bM (fun _ ↦ b) (m, k) := by
  set g : V → G := fun v ↦ if v = x then z else 1 with hg
  have hM : (fun v ↦ ((matter v).charge (g v) : Module.End ℂ (MM v)) (bM v (m v))) =
      fun v ↦ chargeNumber (if v = x then ρ v (m v) else 0) • bM v (m v) := by
    funext v
    by_cases hv : v = x
    · simp only [g, hv, ↓reduceIte]
      exact hρ v _
    · simp only [g, hv, ↓reduceIte, map_one, chargeNumber_zero, one_smul]
      rfl
  have hL : (fun e ↦ ((gaugeLink D).leftRight (g (Λ.src e), g (Λ.dst e)) :
      Module.End ℂ (Space D)) (b (k e))) = fun e ↦
        chargeNumber ((if Λ.src e = x then l (k e) else 0) -
          if Λ.dst e = x then l (k e) else 0) • b (k e) :=
    funext fun e ↦ leftRight_central hz (hl _) _ _
  have h1 : chargeNumber (ρ x (m x) + Λ.divergence (fun e ↦ l (k e)) x) =
      (∏ v, chargeNumber (if v = x then ρ v (m v) else 0)) *
        ∏ e, chargeNumber ((if Λ.src e = x then l (k e) else 0) -
          if Λ.dst e = x then l (k e) else 0) := by
    rw [← chargeNumber_sum, ← chargeNumber_sum, ← chargeNumber_add, Finset.sum_sub_distrib,
      Finset.sum_ite_eq' Finset.univ x, ite_eq_left (Finset.mem_univ x)]
    rfl
  rw [productBasis_apply]
  refine (GaugeSystem.tensor_gauge_tprod Λ (fun _ ↦ gaugeLink D) matter g _ _).trans ?_
  rw [hM, hL, MultilinearMap.map_smul_univ, MultilinearMap.map_smul_univ, h1]
  exact TensorProduct.smul_tmul_smul _ _ _ _

/-- **A central element at a vertex is diagonal**, with the number of the central charge of the
vertex. -/
theorem gauge_single_vertexLinkBasis (hz : z ∈ Subgroup.center G) {ρ : ∀ v, κM v → Additive ℂˣ}
    (hρ : ∀ v k, ((matter v).charge z : Module.End ℂ (MM v)) (bM v k) =
      chargeNumber (ρ v k) • bM v k) {l : κ → Additive ℂˣ}
    (hl : ∀ k, leftHom D z (b k) = chargeNumber (l k) • b k) (x : V)
    (y : Config (SiteLabel κM fun _ : E ↦ κ)) :
    ((system Λ matter).gauge fun v ↦ if v = x then z else 1).val
        (vertexLinkBasis bM (fun _ ↦ b) y) =
      chargeNumber (centralCharge Λ ρ (fun _ ↦ l) y x) • vertexLinkBasis bM (fun _ ↦ b) y := by
  rw [vertexLinkBasis_apply]
  exact gauge_single_productBasis hz hρ hl x _ _

/-- A central element at a vertex as a diagonal operator. -/
theorem gauge_single_eq_diagonalEnd (hz : z ∈ Subgroup.center G)
    {ρ : ∀ v, κM v → Additive ℂˣ}
    (hρ : ∀ v k, ((matter v).charge z : Module.End ℂ (MM v)) (bM v k) =
      chargeNumber (ρ v k) • bM v k) {l : κ → Additive ℂˣ}
    (hl : ∀ k, leftHom D z (b k) = chargeNumber (l k) • b k) (x : V) :
    ((system Λ matter).gauge fun v ↦ if v = x then z else 1).val =
      diagonalEnd (vertexLinkBasis bM fun _ : E ↦ b)
        fun c ↦ chargeNumber (centralCharge Λ ρ (fun _ ↦ l) c x) :=
  (vertexLinkBasis bM fun _ : E ↦ b).ext fun c ↦ by
    rw [gauge_single_vertexLinkBasis hz hρ hl, diagonalEnd_basis]

/-- **The central charge of the components of a gauge-invariant state** is the opposite of the
static one. -/
theorem centralCharge_eq_neg {W : V → Type*} [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]
    {κW : V → Type*} {bW : ∀ v, Module.Basis (κW v) ℂ (W v)} {R : ∀ v, G →* Module.End ℂ (W v)}
    (hz : z ∈ Subgroup.center G) {ρ : ∀ v, κM v → Additive ℂˣ}
    (hρ : ∀ v k, ((matter v).charge z : Module.End ℂ (MM v)) (bM v k) =
      chargeNumber (ρ v k) • bM v k) {l : κ → Additive ℂˣ}
    (hl : ∀ k, leftHom D z (b k) = chargeNumber (l k) • b k) {q : V → Additive ℂˣ}
    (hR : ∀ v u, R v z u = chargeNumber (q v) • u)
    {Φ : (⨂[ℂ] v, (MM v ⊗[ℂ] W v)) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
    (hΦ : Φ ∈ (system Λ fun v ↦ (matter v).withStatic (R v)).physical) (m : ∀ v, κW v)
    {c : Config (SiteLabel κM fun _ : E ↦ κ)}
    (hc : (vertexLinkBasis bM fun _ : E ↦ b).repr
      (staticComponent (fun _ : E ↦ Space D) MM bW m Φ) c ≠ 0) :
    centralCharge Λ ρ (fun _ ↦ l) c = -q := by
  refine funext fun x ↦ ?_
  have hω : ∀ v (u : W v), R v (if v = x then z else 1) u =
      (if v = x then chargeNumber (q v) else 1) • u := fun v u ↦ by
    split_ifs
    · exact hR v u
    · rw [map_one, one_smul]
      rfl
  have h1 : (∏ v, if v = x then chargeNumber (q v) else 1) •
      ((system Λ matter).gauge fun v ↦ if v = x then z else 1).val
        (staticComponent (fun _ : E ↦ Space D) MM bW m Φ) =
          staticComponent (fun _ : E ↦ Space D) MM bW m Φ :=
    prod_smul_gauge_staticComponent bW m hω hΦ
  rw [Finset.prod_ite_eq' Finset.univ x, ite_eq_left (Finset.mem_univ x),
    gauge_single_eq_diagonalEnd hz hρ hl x] at h1
  have h2 := congrArg (fun f ↦ (vertexLinkBasis bM fun _ : E ↦ b).repr f c) h1
  beta_reduce at h2
  rw [LinearEquiv.map_smul, Finsupp.smul_apply, repr_diagonalEnd, smul_eq_mul, ← mul_assoc] at h2
  have h4 := mul_right_cancel₀ hc (h2.trans (one_mul _).symm)
  rw [← chargeNumber_add, ← chargeNumber_zero] at h4
  exact eq_neg_of_add_eq_zero_right (chargeNumber_injective h4)

end Gauge

/-! ### The lower bound -/

section Bound

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] {MM W : V → Type*}
  [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] [∀ v, AddCommGroup (W v)]
  [∀ v, Module ℂ (W v)] {κM : V → Type u} {κW : V → Type*} [∀ v, Fintype (κM v)]
  [∀ v, Fintype (κW v)] {bM : ∀ v, Module.Basis (κM v) ℂ (MM v)}
  {bW : ∀ v, Module.Basis (κW v) ℂ (W v)} {R : ∀ v, G →* Module.End ℂ (W v)}
  [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  (μ : Measure G) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
  {Λ : Lattice V E} {matter : ∀ v, Matter D (Module.End ℂ (MM v))} (hD : Continuous D)
  (hU : ∀ g, D g ∈ unitaryGroup n ℂ) {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra D} {P H : Type*} [Fintype P] [Fintype H]
  {K : (system Λ matter).KogutSusskind P H} {τ : ∀ v, Module.End ℂ (MM v)}
  {oM : ∀ v, κM v} {t : ∀ v, κM v → ℂ} {w : ∀ v, κM v → ℝ} {a : E → ℝ}
  {c Δ v : ℝ} {k d : ℕ}

section Basis

variable {κ : Type u} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ}

omit [∀ v, Fintype (κM v)] in
/-- The loops and hopping terms are small compared with the energies of the links and vertices, as
a perturbation with two scales. -/
theorem IsWeaklyCoupled.isRelativePerturbationOn
    (h : IsWeaklyCoupled K T bM τ oM t w a c Δ v k d) (hb : IsLinkBasis μ hD hU T b ev o c)
    {σ M : ℝ} (hσ : ∀ e, σ ≤ a e * c) (hM : ∀ v m, m ≠ oM v → w v (oM v) + M ≤ w v m)
    (hΔσ : Δ ≤ σ) (hΔM : Δ ≤ M) (hweak : Real.exp 1 * (√2 ^ k * v / Δ) * d * (3 * k + 4) ≤ 1) :
    IsRelativePerturbationOn (vertexLinkBasis bM fun _ : E ↦ b)
      (siteExchange t oM fun _ ↦ o) (siteEnergy oM (fun _ ↦ o) w fun e k ↦ a e * ev k)
      (fun i : P ⊕ H ↦ K.support (.inr (.inr i))) (K.couplingTerm τ)
      (Sum.elim (fun _ ↦ M) fun _ ↦ σ) Δ v k d := by
  have hS := isUnitary_of_isFermionSite (Λ := Λ) μ hb.haarInner_eq
    fun v ↦ (h.site v).toIsFermionSite
  have hg := isGappedSites_of_isGappedSite (o := o) hb.casimir_eq hb.ev_vacuum hb.le_ev
    h.isWeak.gap_pos.le h.link_gap.pos h.electric_eq h.le_link h.site
  have hw := h.isWeak.isWeakPerturbationOn hS hg (hS.isAdjoint_sum_couplings h.isHermitian)
  exact
    { energy_vacuum := hw.energy_vacuum
      le_energy := fun s ↦ match s with
        | .inl v => fun m hm ↦ by
          have h1 := hM v m hm
          change M ≤ w v m - w v (oM v)
          linarith
        | .inr e => fun m hm ↦ by
          change σ ≤ a e * ev m - a e * ev o
          rw [hb.ev_vacuum, mul_zero, sub_zero]
          have h1 : 0 ≤ a e := (pos_of_mul_pos_left (h.isWeak.gap_pos.trans_le (h.le_link e))
            h.link_gap.pos.le).le
          exact (hσ e).trans (mul_le_mul_of_nonneg_left (hb.le_ev m hm) h1)
      gap_pos := hw.gap_pos
      le_gap := by
        rintro (v | e)
        exacts [hΔM, hΔσ]
      card_support_le := hw.card_support_le
      one_le := hw.one_le
      card_terms_le := hw.card_terms_le
      nonneg := h.isWeak.nonneg
      weak := hweak
      mem_localAlgebra := hw.mem_localAlgebra
      bounded := hw.bounded
      isAdjoint := hw.isAdjoint }

variable {z : G} {ρ : ∀ v, κM v → Additive ℂˣ} {l : κ → Additive ℂˣ}

omit [∀ v, Fintype (κM v)] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [CompactSpace G] [DecidableEq ι] in
/-- The loops and hopping terms preserve the central charges. -/
theorem centralCharge_eq_of_repr_ne_zero (hτ : ∀ v, τ v ∈ (matter v).invariants)
    (hz : z ∈ Subgroup.center G)
    (hρ : ∀ v m, ((matter v).charge z : Module.End ℂ (MM v)) (bM v m) =
      chargeNumber (ρ v m) • bM v m)
    (hl : ∀ k, leftHom D z (b k) = chargeNumber (l k) • b k) (i : P ⊕ H)
    (c c' : Config (SiteLabel κM fun _ : E ↦ κ))
    (hcc : (vertexLinkBasis bM fun _ : E ↦ b).repr
      (K.couplingTerm τ i (vertexLinkBasis bM (fun _ ↦ b) c')) c ≠ 0) :
    centralCharge Λ ρ (fun _ ↦ l) c = centralCharge Λ ρ (fun _ ↦ l) c' := by
  funext x'
  have h1 := commute_gauge_fermionicTerm K hτ (fun v ↦ if v = x' then z else 1) (.inr (.inr i))
  rw [gauge_single_eq_diagonalEnd hz hρ hl x'] at h1
  have h2 := congrArg (fun f ↦ (vertexLinkBasis bM fun _ : E ↦ b).repr f c)
    (LinearMap.congr_fun h1.eq (vertexLinkBasis bM (fun _ ↦ b) c'))
  beta_reduce at h2
  rw [mul_apply_eq_comp, mul_apply_eq_comp, repr_diagonalEnd, diagonalEnd_basis, map_smul,
    map_smul, Finsupp.smul_apply, smul_eq_mul] at h2
  exact chargeNumber_injective (mul_right_cancel₀ hcc h2)

/-- The energy of the states without static charges that have the central charges of a pair. -/
theorem IsWeaklyCoupled.add_min_mul_le_re_of_centralCharge (hT : IsColourBasis T)
    (h : IsWeaklyCoupled K T bM τ oM t w a c Δ v k d) (hb : IsLinkBasis μ hD hU T b ev o c)
    {σ M : ℝ} (hσ : ∀ e, σ ≤ a e * c) (hM : ∀ v m, m ≠ oM v → w v (oM v) + M ≤ w v m)
    (hΔσ : Δ ≤ σ) (hΔM : Δ ≤ M) (hweak : Real.exp 1 * (√2 ^ k * v / Δ) * d * (3 * k + 4) ≤ 1)
    (hz : z ∈ Subgroup.center G)
    (hρ : ∀ v m, ((matter v).charge z : Module.End ℂ (MM v)) (bM v m) =
      chargeNumber (ρ v m) • bM v m)
    (hl : ∀ k, leftHom D z (b k) = chargeNumber (l k) • b k)
    {x y : V} {α : Additive ℂˣ} (hα : α ≠ 0) (hxy : Lattice.pairCharge x y α ≠ 0) {r : ℕ}
    (hr : ∀ p : Λ.Path x y, r ≤ p.length)
    {ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
    (hψ : ∀ c, (vertexLinkBasis bM fun _ : E ↦ b).repr ψ c ≠ 0 →
      centralCharge Λ ρ (fun _ ↦ l) c = Lattice.pairCharge x y α) :
    (minMaxValue bM μ (K.fermionicHamiltonian τ) (system Λ matter).physical 0 +
        (1 - 4 * Real.exp 1 * (√2 ^ k * v / Δ) * d) * min (σ * r) (2 * M)) *
        (basisInner (productBasis bM fun _ : E ↦ b) ψ ψ).re ≤
      (basisInner (productBasis bM fun _ : E ↦ b) ψ (K.fermionicHamiltonian τ ψ)).re := by
  classical
  have hS := isUnitary_of_isFermionSite (Λ := Λ) μ hb.haarInner_eq
    fun v ↦ (h.site v).toIsFermionSite
  have hg := isGappedSites_of_isGappedSite (o := o) hb.casimir_eq hb.ev_vacuum hb.le_ev
    h.isWeak.gap_pos.le h.link_gap.pos h.electric_eq h.le_link h.site
  have hH := hS.isAdjoint_sum_couplings h.isHermitian
  have hrel := h.isRelativePerturbationOn μ hD hU hb hσ hM hΔσ hΔM hweak
  have hlo : l o = 0 := chargeNumber_injective (by
    obtain ⟨r₀, hr₀⟩ := hb.vacuum
    have h1 : leftHom D z (b o) = b o := by
      rw [hr₀]
      exact RepFunctions.ext fun _ ↦ rfl
    have h2 : (chargeNumber (l o) - 1) • b o = 0 := by
      rw [sub_smul, one_smul, ← hl, h1, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right (b.ne_zero o)))
  have hρo : ∀ v, ρ v (oM v) = 0 := fun v ↦ chargeNumber_injective (by
    have h2 : (chargeNumber (ρ v (oM v)) - 1) • bM v (oM v) = 0 := by
      rw [sub_smul, one_smul, ← hρ, (h.site v).charge_apply, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right ((bM v).ne_zero _)))
  have key := hrel.add_mul_le_re_basisInner (x := ψ) (m := min (σ * r) (2 * M))
    (q := fun c ↦ (centralCharge Λ ρ (fun _ ↦ l) c, parity (siteParity t oM) c))
    (P := {c | c.1 = Lattice.pairCharge x y α}) (fun c c' hc ↦ Prod.ext
      (centralCharge_join (o := siteConfig oM fun _ ↦ o) hρo (fun _ ↦ hlo) hc)
      (parity_join (siteParity_siteConfig t oM fun _ ↦ o) hc))
    (fun c hc ↦ isCentral_fermionic (siteParity_siteConfig t oM fun _ ↦ o)
      (isOddOrder_siteParity t oM) (congrArg Prod.snd hc))
    (fun i c c' hcc ↦ Prod.ext (centralCharge_eq_of_repr_ne_zero
      (fun v ↦ (h.site v).string.mem_invariants) hz hρ hl i c c' hcc) (hg.parity_eq hS i c c' hcc))
    (fun h0 ↦ hxy (Eq.symm h0)) (fun c hc ↦ min_le_sum_excited (o := siteConfig oM fun _ ↦ o) hρo
      (fun _ ↦ hlo) hα hc hr (h.isWeak.gap_pos.le.trans hΔσ) (h.isWeak.gap_pos.le.trans hΔM)) hψ
  have htop : (⊤ : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))) ≠ ⊥ := fun h0 ↦
    (vertexLinkBasis bM fun _ : E ↦ b).ne_zero (siteConfig oM fun _ ↦ o)
      ((Submodule.mem_bot ℂ).1 (h0 ▸ Submodule.mem_top))
  have hE : minMaxValue bM μ (K.fermionicHamiltonian τ) (system Λ matter).physical 0 = _ :=
    ((h.minMaxValue_gap μ hD hU hT).1.trans (by
      rw [minMaxValue, rayleighBounds_eq bM μ hD hU hb.haarInner_eq]
      rfl)).trans (h.isWeak.minMaxValueOn_zero_eq hS hg hH htop)
  have hK : K.fermionicHamiltonian τ = _ := hg.fermionicHamiltonian_eq
  rw [hE, ← basisInner_vertexLinkBasis, hK, LinearMap.add_apply, map_add,
    Complex.add_re, LinearMap.smul_apply, one_apply_eq_self, map_smul, smul_eq_mul,
    Complex.re_ofReal_mul]
  linarith [key]

end Basis

include hD hU in
/-- **The energy of two static charges of opposite central charge, with dynamical matter**: the
quadratic form of the Hamiltonian on the gauge-invariant states with the charges. See the module
docstring. -/
theorem IsWeaklyCoupled.add_min_mul_le_re_latticeInner (hT : IsColourBasis T)
    (h : IsWeaklyCoupled K T bM τ oM t w a c Δ v k d) {σ M : ℝ} (hσ : ∀ e, σ ≤ a e * c)
    (hM : ∀ v m, m ≠ oM v → w v (oM v) + M ≤ w v m) (hΔσ : Δ ≤ σ) (hΔM : Δ ≤ M)
    (hweak : Real.exp 1 * (√2 ^ k * v / Δ) * d * (3 * k + 4) ≤ 1) {z : G}
    (hz : z ∈ Subgroup.center G) {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hzζ : D z = ζ • 1)
    {ρ : ∀ v, κM v → Additive ℂˣ} (hρ : ∀ v m,
      ((matter v).charge z : Module.End ℂ (MM v)) (bM v m) = chargeNumber (ρ v m) • bM v m)
    {x y : V} (hxy : x ≠ y) {α : Additive ℂˣ} (hα : α ≠ 0) (hR : ∀ v u, R v z u =
      chargeNumber (Lattice.pairCharge x y α v) • u) {r : ℕ} (hr : ∀ p : Λ.Path x y, r ≤ p.length)
    {Φ : (⨂[ℂ] v, (MM v ⊗[ℂ] W v)) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
    (hΦ : Φ ∈ (system Λ fun v ↦ (matter v).withStatic (R v)).physical) :
    (minMaxValue bM μ (K.fermionicHamiltonian τ) (system Λ matter).physical 0 +
        (1 - 4 * Real.exp 1 * (√2 ^ k * v / Δ) * d) * min (σ * r) (2 * M)) *
        (latticeInner (fun v ↦ (bM v).tensorProduct (bW v)) μ Φ Φ).re ≤
      (latticeInner (fun v ↦ (bM v).tensorProduct (bW v)) μ Φ
        ((K.withStatic R).fermionicHamiltonian (fun v ↦ (τ v).rTensor (W v)) Φ)).re := by
  classical
  obtain ⟨κ, b, ev, o, q₀, hb, hq₀⟩ := exists_isLinkBasis_central.{u} μ hD hU hT h.link_gap hζ hzζ
  have hζ0 : ζ ≠ 0 := fun h ↦ by simp [h] at hζ
  have hl : ∀ k, leftHom D z (b k) =
      chargeNumber (Additive.ofMul (Units.mk0 ζ hζ0 ^ q₀ k)) • b k := fun k ↦ by
    rw [hq₀, chargeNumber]
    simp
  have hpc : -Lattice.pairCharge x y α = Lattice.pairCharge x y (-α) := by
    funext v
    rw [Pi.neg_apply, Lattice.pairCharge_apply, Lattice.pairCharge_apply]
    split_ifs <;> simp
  have hpc0 : Lattice.pairCharge x y (-α) ≠ 0 := fun h0 ↦ hα (by
    have h1 := congrFun h0 x
    rw [Lattice.pairCharge_apply, ite_eq_left rfl, ite_eq_right (Ne.symm hxy), sub_zero] at h1
    exact neg_eq_zero.1 h1)
  have hJ : ∀ v, (matter v).IsJWString (τ v) := fun v ↦ (h.site v).string
  have hsum : ∀ Φ', (latticeInner (fun v ↦ (bM v).tensorProduct (bW v)) μ Φ Φ').re =
      ∑ m, (basisInner (productBasis bM fun _ : E ↦ b)
        (staticComponent (fun _ : E ↦ Space D) MM bW m Φ)
        (staticComponent (fun _ : E ↦ Space D) MM bW m Φ')).re := fun Φ' ↦ by
    rw [latticeInner_eq_basisInner _ μ hD hU hb.haarInner_eq, ← sum_basisInner_staticComponent,
      Complex.re_sum]
  rw [hsum, hsum, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [← fermionicHamiltonian_staticComponent bW m K hJ]
  exact h.add_min_mul_le_re_of_centralCharge μ hD hU hT hb hσ hM hΔσ hΔM hweak hz hρ hl
    (neg_ne_zero.2 hα) hpc0 hr fun c hc ↦ (centralCharge_eq_neg hz hρ hl hR hΦ m hc).trans hpc

include hD hU in
/-- **The static potential with dynamical matter grows linearly until the string can break**: see
the module docstring. The constants do not depend on the size of the lattice, on the distance `r`,
or on the ratio of `σ` and `M`. -/
theorem IsWeaklyCoupled.add_min_mul_le_minMaxValue_static (hT : IsColourBasis T)
    (h : IsWeaklyCoupled K T bM τ oM t w a c Δ v k d) {σ M : ℝ} (hσ : ∀ e, σ ≤ a e * c)
    (hM : ∀ v m, m ≠ oM v → w v (oM v) + M ≤ w v m) (hΔσ : Δ ≤ σ) (hΔM : Δ ≤ M)
    (hweak : Real.exp 1 * (√2 ^ k * v / Δ) * d * (3 * k + 4) ≤ 1) {z : G}
    (hz : z ∈ Subgroup.center G) {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hzζ : D z = ζ • 1)
    {ρ : ∀ v, κM v → Additive ℂˣ} (hρ : ∀ v m,
      ((matter v).charge z : Module.End ℂ (MM v)) (bM v m) = chargeNumber (ρ v m) • bM v m)
    {x y : V} (hxy : x ≠ y) {α : Additive ℂˣ} (hα : α ≠ 0) (hR : ∀ v u, R v z u =
      chargeNumber (Lattice.pairCharge x y α v) • u) {r : ℕ} (hr : ∀ p : Λ.Path x y, r ≤ p.length)
    (hne : (system Λ fun v ↦ (matter v).withStatic (R v)).physical ≠ ⊥) :
    minMaxValue bM μ (K.fermionicHamiltonian τ) (system Λ matter).physical 0 +
        (1 - 4 * Real.exp 1 * (√2 ^ k * v / Δ) * d) * min (σ * r) (2 * M) ≤
      minMaxValue (fun v ↦ (bM v).tensorProduct (bW v)) μ
        ((K.withStatic R).fermionicHamiltonian fun v ↦ (τ v).rTensor (W v))
        (system Λ fun v ↦ (matter v).withStatic (R v)).physical 0 := by
  obtain ⟨Ψ, hΨ, hΨ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine le_csInf (rayleighBounds_nonempty _ μ hD hU _
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hΨ) (finrank_span_singleton hΨ0)) fun e he ↦ ?_
  obtain ⟨κ, b, ev, o, hb, -⟩ := exists_vacuum_eigenbasis.{u} μ hD hU h.link_gap hT
  rw [rayleighBounds_eq _ μ hD hU hb] at he
  refine le_of_mem_minMaxBoundsOn (fun Φ hΦ ↦ ?_) he
  have h1 := h.add_min_mul_le_re_latticeInner (bW := bW) μ hD hU hT hσ hM hΔσ hΔM hweak hz hζ hzζ hρ
    hxy hα hR hr hΦ
  rwa [latticeInner_eq_basisInner _ μ hD hU hb, latticeInner_eq_basisInner _ μ hD hU hb] at h1

end Bound

end YangMills

end LGT

end
