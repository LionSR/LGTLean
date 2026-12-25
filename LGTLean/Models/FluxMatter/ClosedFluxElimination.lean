/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Forest
import LGTLean.Models.FluxMatter.ChargeTransport
import LGTLean.Rep.Intertwiner

/-!
# Elimination of the gauge constraints on an arbitrary lattice

In the abelian gauge theory of `LGT.SpeciesMatter` a product basis state `|s⟩ ⊗ |l⟩` satisfies the
Gauss law when the divergence of the fluxes `l` is the charge `Q(s)` of the matter. Let
`T : (V → ℤ) → (E → ℤ)` be additive with `div T(q) = q` for all charges `q` of total charge zero,
for example the sum of the charges times the flows of paths to a root. Then the fluxes are
`l = T(Q(s)) u + z` with a divergence-free flux `z`, and the states that satisfy the Gauss law are
described by the pairs `(s, z)`, without any constraint. The map `W` sends `(s, z)` to
`|s⟩ ⊗ |T(Q(s)) u + z⟩`, and `H ∘ W = W ∘ H_eff`, where in `H_eff`

* the electric energy is `Σ_e f_e(T(Q(s))_e u + z_e)`, an interaction of the charges with one
  another and with `z`;
* a closed path shifts `z` by its flow;
* a hop across the link `e` shifts `z` by `±(δ_e - T(∂δ_e)) u`, the closed flux along `e` and back
  through `T`.

This holds on every lattice, for matter with any number of species of one charge and any sites, over
every commutative ring and with fluxes in every additive group. On a tree `z = 0`, and the open
chain is the case of `LGTLean.Models.Schwinger.Species`. On the torus `z` is given by integer
heights of the plaquettes modulo constants and two windings (`LGT.SquareTorus.heightEquiv`).

Source: Bender, Emonts and Cirac, arXiv:2304.05916, section II, lines 100–156 (the Hamiltonian and
the Gauss law); the change to variables without constraint is that of Bender and Zohar, cited there
at line 233, extended from plaquettes to all closed fluxes. The states are treated here in the flux
basis, for finitely supported wave functions.

## Main definitions

* `LGT.SpeciesMatter.rootFlux` — `T(q) = Σ_v q_v flow(path v → root)`.
* `LGT.SpeciesMatter.ClosedFlux` — the divergence-free fluxes.
* `LGT.SpeciesMatter.closedEmbed` — the map `W`.
* `LGT.SpeciesMatter.shiftOp` — an operator of the matter combined with a shift of `z`.
* `LGT.SpeciesMatter.closedHamiltonian` — `H_eff`.

## Main results

* `LGT.SpeciesMatter.divergence_rootFlux` — `div T(q) = q` when the total charge is zero.
* `LGT.SpeciesMatter.closedEmbed_injective`.
* `LGT.SpeciesMatter.hamiltonian_comp_closedEmbed` — **`H ∘ W = W ∘ H_eff`**.
* `LGT.SpeciesMatter.mem_range_closedEmbed_iff` — **the states that satisfy the Gauss law are the
  images under `W` of the states of total charge zero**, for integer fluxes.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace SpeciesMatter

open AbelianFlux

/-! ### Fluxes with given charges -/

section Flux

variable {V E : Type*} [DecidableEq V] [Fintype E] (Λ : Lattice V E)

/-- The flux `Σ_v q_v flow(p v)` for paths `p v` from every vertex to a root. -/
def rootFlux [Fintype V] [DecidableEq E] {Λ : Lattice V E} {r : V} (p : ∀ v, Λ.Path v r) :
    (V → ℤ) →+ (E → ℤ) where
  toFun q := ∑ v, q v • (p v).flow
  map_zero' := by simp
  map_add' q q' := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem divergence_rootFlux [Fintype V] [DecidableEq E] {Λ : Lattice V E} {r : V}
    (p : ∀ v, Λ.Path v r) {q : V → ℤ} (hq : ∑ v, q v = 0) : Λ.divergence (rootFlux p q) = q :=
  funext (Lattice.divergence_sum_zsmul_flow p hq)

/-- **The divergence-free fluxes** with values in `F`. -/
def ClosedFlux (F : Type*) [AddCommGroup F] : AddSubgroup (E → F) where
  carrier := {z | Λ.IsDivergenceFree z}
  zero_mem' := fun v ↦ Lattice.divergence_zero v
  add_mem' {z z'} h h' := fun v ↦ by rw [Lattice.divergence_add, h v, h' v, add_zero]
  neg_mem' {z} h := fun v ↦ by rw [Lattice.divergence_neg, h v, neg_zero]

variable {F : Type*} [AddCommGroup F] (u : F)

/-- The flow of a closed path, in units of `u`. -/
def loopShift [DecidableEq E] {x : V} (p : Λ.Path x x) : ClosedFlux Λ F :=
  ⟨fun e ↦ p.flow e • u, fun v ↦ by
    rw [Lattice.divergence_zsmul_right, p.divergence_flow_loop, zero_smul]⟩

variable {Λ} [Fintype V] {T : (V → ℤ) →+ (E → ℤ)}
  (hT : ∀ q : V → ℤ, ∑ v, q v = 0 → Λ.divergence (T q) = q)

/-- **The closed flux of a hop across the link `e`**: one unit along `e` and back through `T`. -/
def hopShift [DecidableEq E] (e : E) : ClosedFlux Λ F :=
  ⟨fun e' ↦ ((Pi.single e 1 : E → ℤ) - T (Pi.single (Λ.src e) 1 - Pi.single (Λ.dst e) 1)) e' • u,
    fun v ↦ by
      have h1 : Λ.divergence (Pi.single e 1 : E → ℤ) =
          Pi.single (Λ.src e) 1 - Pi.single (Λ.dst e) 1 := funext fun w ↦ by
        have h := Lattice.Path.divergence_flow
          (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)) w
        simpa [Lattice.Path.flow, Pi.single_apply, eq_comm] using h
      rw [Lattice.divergence_zsmul_right, Lattice.divergence_sub, h1,
        hT _ (by simp [Finset.sum_sub_distrib]), sub_self, zero_smul]⟩

end Flux

/-! ### The map `W` for arbitrary matter -/

section Embed

variable {𝕜 : Type*} [CommRing 𝕜] {S H : Type*} [AddCommGroup H] [Module 𝕜 H]
  {V E : Type*} [DecidableEq V] [Fintype E] {Λ : Lattice V E} {F : Type*} [AddCommGroup F]
  (b : S → (E → F) → H) (T : (V → ℤ) →+ (E → ℤ)) (Q : S → V → ℤ) (u : F)

/-- The fluxes of the pair `(s, z)`: those that `T` assigns to the charges of `s`, plus `z`. -/
def closedFluxes (p : S × ClosedFlux Λ F) (e : E) : F :=
  T (Q p.1) e • u + p.2.val e

/-- **The map `W`** from the pairs of a matter configuration and a closed flux to the gauge
theory. -/
def closedEmbed : (S × ClosedFlux Λ F →₀ 𝕜) →ₗ[𝕜] H :=
  Finsupp.linearCombination 𝕜 fun p ↦ b p.1 (closedFluxes T Q u p)

theorem closedEmbed_single (p : S × ClosedFlux Λ F) (a : 𝕜) :
    closedEmbed b T Q u (Finsupp.single p a) = a • b p.1 (closedFluxes T Q u p) := by
  rw [closedEmbed, Finsupp.linearCombination_single]

theorem closedFluxes_injective : Function.Injective fun p : S × ClosedFlux Λ F ↦
    (p.1, closedFluxes T Q u p) := by
  rintro ⟨s, z⟩ ⟨s', z'⟩ h
  obtain ⟨rfl, h2⟩ := Prod.ext_iff.mp h
  exact Prod.ext rfl (Subtype.ext (funext fun e ↦ add_left_cancel (congrFun h2 e)))

/-- `W` is injective when the states `b s l` are linearly independent. -/
theorem closedEmbed_injective (hb : LinearIndependent 𝕜 fun p : S × (E → F) ↦ b p.1 p.2) :
    Function.Injective (closedEmbed (𝕜 := 𝕜) (Λ := Λ) b T Q u) :=
  hb.comp _ (closedFluxes_injective T Q u)

/-- **The operator `A` of the matter combined with the shift of the closed flux by `a`**. -/
def shiftOp {Z : Type*} [Add Z] (A : Module.End 𝕜 (S →₀ 𝕜)) (a : Z) :
    Module.End 𝕜 (S × Z →₀ 𝕜) :=
  Finsupp.linearCombination 𝕜 fun p ↦
    (A (Finsupp.single p.1 1)).mapDomain fun s ↦ (s, p.2 + a)

theorem shiftOp_single {Z : Type*} [Add Z] (A : Module.End 𝕜 (S →₀ 𝕜)) (a : Z) (p : S × Z)
    (x : 𝕜) : shiftOp A a (Finsupp.single p x) =
      x • (A (Finsupp.single p.1 1)).mapDomain fun s ↦ (s, p.2 + a) := by
  rw [shiftOp, Finsupp.linearCombination_single]

variable {b T Q u} {K : Module.End 𝕜 H} {A : Module.End 𝕜 (S →₀ 𝕜)}

/-- **`K ∘ W = W ∘ (A, shift by a)`** when `K` acts as `A` on the matter and adds `k` to the
fluxes, `A` moves the charge `δ`, and `k = T(δ) u + a`. -/
theorem comp_closedEmbed {k : E → F} {δ : V → ℤ} {a : ClosedFlux Λ F}
    (hK : Lifts b (fun l e ↦ l e + k e) K A) (hA : Transports Q δ A)
    (hk : ∀ e, k e = T δ e • u + a.val e) :
    K ∘ₗ closedEmbed (Λ := Λ) b T Q u = closedEmbed b T Q u ∘ₗ shiftOp A a := by
  refine Finsupp.lhom_ext fun p x ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, closedEmbed_single, map_smul, shiftOp_single,
    map_smul, hK, closedEmbed, Finsupp.linearCombination_mapDomain,
    Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  congr 1
  refine Finsupp.sum_congr fun s' hs' ↦ ?_
  simp only [Function.comp_apply]
  congr 2
  funext e
  simp only [closedFluxes, hA p.1 s' (Finsupp.mem_support_iff.mp hs'), map_add, Pi.add_apply,
    add_smul, hk, AddSubgroup.coe_add]
  abel

/-- A function of the fluxes acts as the function of the fluxes of `(s, z)`. -/
theorem comp_closedEmbed_flux {f : (E → F) → 𝕜} (hK : ∀ s l, K (b s l) = f l • b s l) :
    K ∘ₗ closedEmbed (Λ := Λ) b T Q u =
      closedEmbed b T Q u ∘ₗ diagEnd fun p ↦ f (closedFluxes T Q u p) := by
  refine Finsupp.lhom_ext fun p x ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, diagEnd_single, closedEmbed_single,
    closedEmbed_single, map_smul, hK, smul_smul, mul_comm]

end Embed

/-! ### The elimination -/

section Elimination

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {F : Type*} [AddCommGroup F]
  (χ : Multiplicative F →* G →* 𝕜ˣ) (u : F) {c : G →* 𝕜ˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  {V E : Type*} [DecidableEq V] [DecidableEq E] (Λ : Lattice V E) {n : Type*} [Fintype n]
  [DecidableEq n] {X : V → Type*}
  (site : ∀ v, Matter (scalarRep c n) (Module.End 𝕜 (X v →₀ 𝕜)))
  [LinearOrder V] [Fintype V] [Fintype E] (τ : ∀ v, Module.End 𝕜 (X v →₀ 𝕜))
  (q : ∀ v, X v → ℤ) {T : (V → ℤ) →+ (E → ℤ)}
  (hT : ∀ q : V → ℤ, ∑ v, q v = 0 → Λ.divergence (T q) = q) {P : Type*} [Fintype P]

/-- **The Hamiltonian without gauge constraints**, on the configurations of the matter and the
closed fluxes. -/
def closedHamiltonian (plaq : P → Σ x : V, Λ.Path x x) (β : P → 𝕜) (f : E → F → 𝕜)
    (M : ∀ v, Module.End 𝕜 (X v →₀ 𝕜)) (t t' : E → Matrix n n 𝕜) :
    Module.End 𝕜 ((∀ v, X v) × ClosedFlux Λ F →₀ 𝕜) :=
  diagEnd (fun p ↦ ∑ e, f e (closedFluxes T (siteCharge q) u p e)) +
    (∑ v, shiftOp (siteOp v (M v)) 0 +
      (∑ p, β p • shiftOp ((Fintype.card n : 𝕜) • 1) (loopShift Λ u (plaq p).2) +
        (∑ e, shiftOp (∑ b, ∑ a, t e a b • ((matterAlone site).jwCreation τ (Λ.src e) a *
            (matterAlone site).jwAnnihilation τ (Λ.dst e) b)) (hopShift u hT e) +
          ∑ e, shiftOp (∑ b, ∑ a, t' e a b • ((matterAlone site).jwCreation τ (Λ.dst e) a *
            (matterAlone site).jwAnnihilation τ (Λ.src e) b)) (-hopShift u hT e))))

variable {site τ q}

/-- **Elimination of the gauge constraints**: `H ∘ W = W ∘ H_eff`, on every lattice and for all
couplings, when the operators of the sites are neutral. Source: arXiv:2304.05916, the Hamiltonian at
lines 118–127 and the Gauss law at lines 143–155. -/
theorem hamiltonian_comp_closedEmbed (hq : ∀ v, IsCharge (site v) (τ v) (q v))
    (plaq : P → Σ x : V, Λ.Path x x) (β : P → 𝕜) (f : E → F → 𝕜)
    {M : ∀ v, Module.End 𝕜 (X v →₀ 𝕜)} (hM : ∀ v, Transports (q v) 0 (M v))
    (t t' : E → Matrix n n 𝕜) :
    hamiltonian χ u hc Λ site τ plaq β f M t t' ∘ₗ
        closedEmbed (Λ := Λ) (tensorBasis 𝕜) T (siteCharge q) u =
      closedEmbed (tensorBasis 𝕜) T (siteCharge q) u ∘ₗ
        closedHamiltonian u Λ site τ q hT plaq β f M t t' := by
  rw [hamiltonian, closedHamiltonian, diagEnd_sum]
  refine intertwine_add (intertwine_sum _ fun e _ ↦ ?_) (intertwine_add
    (intertwine_sum _ fun v _ ↦ ?_) (intertwine_add (intertwine_sum _ fun p _ ↦ ?_)
      (intertwine_add (intertwine_sum _ fun e _ ↦ ?_) (intertwine_sum _ fun e _ ↦ ?_))))
  · exact comp_closedEmbed_flux (f := fun l ↦ f e (l e)) fun s l ↦
      fluxOperator_tensorBasis χ u hc Λ site e (f e) s l
  · refine comp_closedEmbed (k := 0) (δ := 0) ?_ (transports_siteOp_of_neutral (hM v)) (by simp)
    have h := lifts_matterEmb χ u hc Λ site v (M v)
    simp only [Pi.zero_apply, add_zero]
    exact h
  · rw [LinearMap.smul_comp, LinearMap.comp_smul]
    congr 1
    exact comp_closedEmbed (δ := 0) (lifts_wilsonLoop χ u hc Λ site (plaq p).2)
      (Transports.one.smul _) (by simp [loopShift])
  · refine comp_closedEmbed (k := fun e' ↦ (Pi.single e 1 : E → ℤ) e' • u)
      (δ := Pi.single (Λ.src e) 1 - Pi.single (Λ.dst e) 1) ?_ (Transports.sum _ fun b _ ↦
      Transports.sum _ fun a _ ↦ Transports.smul ?_ _) (by simp [hopShift, sub_smul])
    · convert lifts_diracHopping_forward χ u hc Λ site τ (t e) e using 1
      funext l e'
      by_cases he : e' = e
      · subst he; simp
      · simp [he]
    · rw [sub_eq_add_neg]
      exact (transports_jwCreation hq _ a).mul (transports_jwAnnihilation hq _ b)
  · refine comp_closedEmbed (k := fun e' ↦ (-Pi.single e 1 : E → ℤ) e' • u)
      (δ := Pi.single (Λ.dst e) 1 - Pi.single (Λ.src e) 1) ?_ (Transports.sum _ fun b _ ↦
      Transports.sum _ fun a _ ↦ Transports.smul ?_ _) ?_
    · convert lifts_diracHopping_backward χ u hc Λ site τ (t' e) e using 1
      funext l e'
      by_cases he : e' = e
      · subst he; simp [sub_eq_add_neg]
      · simp [he]
    · rw [sub_eq_add_neg]
      exact (transports_jwCreation hq _ a).mul (transports_jwAnnihilation hq _ b)
    · intro e'
      simp only [hopShift, map_sub, Pi.sub_apply, Pi.neg_apply, AddSubgroup.coe_neg, sub_smul,
        neg_smul]
      abel

/-- Every eigenvalue of `H_eff` is an eigenvalue of the gauge theory. -/
theorem hasEigenvalue_hamiltonian_of_closed (hq : ∀ v, IsCharge (site v) (τ v) (q v))
    (plaq : P → Σ x : V, Λ.Path x x) (β : P → 𝕜) (f : E → F → 𝕜)
    {M : ∀ v, Module.End 𝕜 (X v →₀ 𝕜)} (hM : ∀ v, Transports (q v) 0 (M v))
    (t t' : E → Matrix n n 𝕜) {μ : 𝕜} (hμ : Module.End.HasEigenvalue
      (closedHamiltonian u Λ site τ q hT plaq β f M t t') μ) :
    Module.End.HasEigenvalue (hamiltonian χ u hc Λ site τ plaq β f M t t') μ :=
  LinearMap.hasEigenvalue_of_comp_eq
    (hamiltonian_comp_closedEmbed χ u hc Λ hT hq plaq β f hM t t')
    (closedEmbed_injective _ _ _ _ linearIndependent_tensorBasis) hμ

end Elimination

/-! ### The Gauss law -/

section GaussLaw

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {χ : Multiplicative ℤ →* G →* 𝕜ˣ}
  {c : G →* 𝕜ˣ} (hc : χ (Multiplicative.ofAdd 1) = c)
  {V E : Type*} [DecidableEq V] [DecidableEq E] (Λ : Lattice V E) {n : Type*} [Fintype n]
  [DecidableEq n] {X : V → Type*}
  (site : ∀ v, Matter (scalarRep c n) (Module.End 𝕜 (X v →₀ 𝕜))) [Fintype E]
  (q : ∀ v, X v → ℤ)

/-- **The Gauss operator** `G_v = Σ_{e from v} E_e - Σ_{e to v} E_e - Q_v` of the vertex `v`, with
the integer flux operators `E_e` and the charge `Q_v` of the site.
Source: arXiv:2304.05916, equation `eq:gauss_operator`. -/
def gaussOp (v : V) : Module.End 𝕜 (StateSpace 𝕜 ℤ X E) :=
  Λ.divergence (fun e ↦ (system χ 1 hc Λ site).linkEmb e (fluxOperator fun l ↦ (l : 𝕜))) v -
    (system χ 1 hc Λ site).matterEmb v (diagEnd fun x ↦ (q v x : 𝕜))

/-- A product basis state is an eigenvector of the Gauss operator, with the eigenvalue
`div l - Q(s)`. -/
theorem gaussOp_tensorBasis [Finite V] (v : V) (s : ∀ v, X v) (l : E → ℤ) :
    gaussOp hc Λ site q v (tensorBasis 𝕜 s l) =
      ((Λ.divergence l v - siteCharge q s v : ℤ) : 𝕜) • tensorBasis 𝕜 s l := by
  have h1 : (system χ 1 hc Λ site).matterEmb v (diagEnd fun x ↦ (q v x : 𝕜)) (tensorBasis 𝕜 s l) =
      (siteCharge q s v : 𝕜) • tensorBasis 𝕜 s l := by
    rw [lifts_matterEmb χ 1 hc Λ site v _ s l, siteOp_single, diagEnd_single, mul_one,
      Finsupp.mapDomain_single, Function.update_eq_self, Finsupp.linearCombination_single]
    rfl
  have h2 : ∀ (R : E → Prop) [DecidablePred R], (∑ e, if R e then
      (system χ 1 hc Λ site).linkEmb e (fluxOperator fun l ↦ (l : 𝕜)) else 0) (tensorBasis 𝕜 s l) =
      ((∑ e, if R e then l e else 0 : ℤ) : 𝕜) • tensorBasis 𝕜 s l := fun R _ ↦ by
    rw [LinearMap.sum_apply, Int.cast_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs
    · exact fluxOperator_tensorBasis χ 1 hc Λ site e _ s l
    · simp
  rw [gaussOp, Lattice.divergence, LinearMap.sub_apply, LinearMap.sub_apply, h1, h2, h2,
    Lattice.divergence, Int.cast_sub, Int.cast_sub]
  module

variable {q} [Fintype V] {T : (V → ℤ) →+ (E → ℤ)}
  (hT : ∀ q : V → ℤ, ∑ v, q v = 0 → Λ.divergence (T q) = q)

include hT in
/-- **The states that satisfy the Gauss law are the images under `W` of the states of total charge
zero**, for integer fluxes over a domain of characteristic zero. Source: arXiv:2304.05916,
equation `eq:gauss_phys`, for `q_v = 0`; other static charges are included in the charges of the
sites. -/
theorem mem_range_closedEmbed_iff [IsDomain 𝕜] [CharZero 𝕜] (ψ : StateSpace 𝕜 ℤ X E) :
    (∀ v, gaussOp hc Λ site q v ψ = 0) ↔
      ∃ φ : (∀ v, X v) × ClosedFlux Λ ℤ →₀ 𝕜, (∀ p ∈ φ.support, ∑ v, siteCharge q p.1 v = 0) ∧
        closedEmbed (tensorBasis 𝕜) T (siteCharge q) 1 φ = ψ := by
  constructor
  · intro h
    set B := tensorBasisBasis 𝕜 X fun _ : E ↦ ℤ
    have hsupp : ∀ p ∈ (B.repr ψ).support, Λ.divergence p.2 = siteCharge q p.1 := fun p hp ↦ by
      funext v
      have h1 := B.repr_apply_eq_mul_of_apply_eq_smul (gaussOp hc Λ site q v)
        (fun p ↦ ((Λ.divergence p.2 v - siteCharge q p.1 v : ℤ) : 𝕜)) (fun p ↦ by
          simp only [B, tensorBasisBasis_apply]
          exact gaussOp_tensorBasis hc Λ site q v p.1 p.2) ψ p
      rw [h v, map_zero, Finsupp.zero_apply, eq_comm, mul_eq_zero] at h1
      exact sub_eq_zero.mp (Int.cast_eq_zero.mp (h1.resolve_right (Finsupp.mem_support_iff.mp hp)))
    have hneutral : ∀ p ∈ (B.repr ψ).support, ∑ v, siteCharge q p.1 v = 0 := fun p hp ↦ by
      rw [← hsupp p hp, Lattice.sum_divergence]
    have hz : ∀ p ∈ (B.repr ψ).support, p.2 - T (siteCharge q p.1) ∈ ClosedFlux Λ ℤ :=
        fun p hp v ↦ by
      rw [Lattice.divergence_sub, hsupp p hp, hT _ (hneutral p hp), sub_self]
    refine ⟨∑ p ∈ (B.repr ψ).support.attach,
      Finsupp.single (p.val.1, ⟨_, hz p.val p.property⟩) (B.repr ψ p.val), fun p hp ↦ ?_, ?_⟩
    · classical
      obtain ⟨p', -, hp'⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hp)
      have := Finset.mem_singleton.mp (Finsupp.support_single_subset hp')
      rw [this]
      exact hneutral p'.val p'.property
    · conv_rhs => rw [← B.linearCombination_repr ψ, Finsupp.linearCombination_apply, Finsupp.sum,
        ← Finset.sum_attach]
      rw [map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [closedEmbed_single]
      simp only [B, tensorBasisBasis_apply]
      congr 2
      funext e
      simp [closedFluxes]
  · rintro ⟨φ, hφ, rfl⟩ v
    rw [closedEmbed, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hl : closedFluxes T (siteCharge q) (1 : ℤ) p = T (siteCharge q p.1) + p.2.val :=
      funext fun e ↦ by simp [closedFluxes]
    rw [map_smul, gaussOp_tensorBasis, hl, Lattice.divergence_add, hT _ (hφ p hp), p.2.property v,
      add_zero, sub_self, Int.cast_zero, zero_smul, smul_zero]

end GaussLaw

end SpeciesMatter

end LGT

end
