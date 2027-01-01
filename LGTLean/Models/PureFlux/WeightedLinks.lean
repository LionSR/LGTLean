/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FluxTube
import LGTLean.Gauge.WilsonAdjoint
import LGTLean.Models.FluxMatter.GaugeAction
import LGTLean.Models.PureFlux.Defs
import LGTLean.Realization.CutoffFlux
import LGTLean.Rep.Basic

/-!
# Pure abelian gauge theory with link operators that depend on the flux

The pure abelian theory of `LGTLean/Models/PureFlux/Defs.lean` with the links of
`LGT.AbelianFlux.weightedLink`: the link variable of the link `e` sends `|m⟩` to
`w_e(m) |m + u⟩` and its reverse sends `|m⟩` to `w'_e(m) |m - u⟩`. Examples are

* the links truncated to a set of fluxes, `w` the indicator of the transitions within the set
  (`LGT.AbelianFlux.cutoffLink`);
* the spin links `L₊ / √(ℓ(ℓ+1))` of the spin-gauge model (`LGT.SpinGauge.link`);
* quantum links with spin operators, or with hard-core particles that carry the flux, in the basis
  of the electric field.

The weights are functions of the flux, so the theory is gauge invariant for all of them
(`LGT.PureFlux.commute_gauge_weightedHamiltonian`), and the gauge-invariant states are the wave
functions of the divergence-free fluxes (`LGT.PureFlux.weightedSystem_physical`). The Wilson line
of a path sends `|l⟩` to
`c(l) |l + u f⟩`, `f` the flow of the path, where `c(l)` is a product of weights along the path
(`LGT.PureFlux.pathWeight`, `LGT.PureFlux.weightedSystem_wilsonLine_single`). It depends only on the
fluxes of the links of the path, it is bounded by one if the weights are, and the weight of the
reverse path is the complex conjugate if the reverse link variables are the adjoints of the link
variables.

Source of the links: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 1867–1898 (spin links);
Zohar and Burrello, arXiv:1409.3085v2, lines 569–573 (truncated links).

## Main definitions

* `LGT.PureFlux.systemOf` — the gauge system of a pure abelian theory with given links.
* `LGT.PureFlux.weightedSystem`, `LGT.PureFlux.weightedHamiltonian` — the theory with weighted
  links.
-/

open ManyBody LGT.AbelianFlux
open scoped TensorProduct

noncomputable section

namespace LGT

namespace PureFlux

section SystemOf

variable {𝕜 : Type*} [CommRing 𝕜] {F V E : Type*} [Finite V] [Finite E] {G : Type*} [Group G]
  [DecidableEq V] [DecidableEq E] {c : G →* 𝕜ˣ}

/-- **The gauge system of a pure abelian theory with given links** on the finitely supported
functions of the fluxes. For the untruncated links `LGT.AbelianFlux.gaugeLink` this is
`LGT.PureFlux.system`. -/
def systemOf (Λ : Lattice V E) (ℓ : E → GaugeLink (charRep c) (Module.End 𝕜 (F →₀ 𝕜))) :
    GaugeSystem Λ (charRep c) (fun _ : E ↦ Module.End 𝕜 (F →₀ 𝕜))
      (fun _ : V ↦ Module.End 𝕜 (Unit →₀ 𝕜)) (Module.End 𝕜 ((E → F) →₀ 𝕜)) :=
  (GaugeSystem.tensor (ML := fun _ ↦ F →₀ 𝕜) (MM := fun _ ↦ Unit →₀ 𝕜) Λ ℓ
    (fun _ ↦ Matter.trivial (charRep c) _)).map ((fluxEquiv 𝕜 F V E).conjAlgEquiv 𝕜).toAlgHom

variable (Λ : Lattice V E) (ℓ : E → GaugeLink (charRep c) (Module.End 𝕜 (F →₀ 𝕜)))

/-- A link operator sending `|l e⟩` to `a |y⟩` sends `|l⟩` to `a |l'⟩`, with `l'` equal to `l`
except for the flux `y` on `e`. -/
theorem systemOf_linkEmb_single (e : E) (K : Module.End 𝕜 (F →₀ 𝕜)) (l : E → F) (y : F) (a : 𝕜)
    (hK : K (Finsupp.single (l e) 1) = Finsupp.single y a) :
    (systemOf Λ ℓ).linkEmb e K (Finsupp.single l 1) =
      Finsupp.single (Function.update l e y) a := by
  change fluxEquiv 𝕜 F V E (GaugeSystem.tensor (ML := fun _ ↦ F →₀ 𝕜) (MM := fun _ ↦ Unit →₀ 𝕜)
    Λ ℓ (fun _ ↦ Matter.trivial (charRep c) _) |>.linkEmb e K
      ((fluxEquiv 𝕜 F V E).symm (Finsupp.single l 1))) = _
  rw [fluxEquiv_symm_single, one_smul, GaugeSystem.tensor_linkEmb_tensorBasis (XL := fun _ ↦ F)
    (XM := fun _ ↦ Unit) _ _ _ e K _ l y a hK, map_smul, fluxEquiv_tensorBasis,
    Finsupp.smul_single_one]

/-- **An electric term is diagonal in the flux basis**: the function `f` of the flux of `e`. -/
theorem systemOf_linkEmb_fluxOperator [AddCommGroup F] (e : E) (f : F → 𝕜) :
    (systemOf Λ ℓ).linkEmb e (fluxOperator f) = diagEnd fun l ↦ f (l e) :=
  Finsupp.lhom_ext' fun l ↦ LinearMap.ext_ring <| by
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, diagEnd_single, mul_one]
    rw [systemOf_linkEmb_single Λ ℓ e _ l (l e) (f (l e))
      (by simp only [fluxOperator, diagEnd_single, mul_one]), Function.update_eq_self]

end SystemOf

/-! ### The weight of a path -/

section PathWeight

variable {𝕜 : Type*} [CommRing 𝕜] {F V E : Type*} [AddCommGroup F] [DecidableEq E]
  {Λ : Lattice V E} (u : F) (w w' : E → F → 𝕜)

/-- **The weight of a path** at the fluxes `l`: the product of the matrix elements of its link
variables, in the order of the path from the end to the beginning, each at the flux left by the
previous ones. -/
def pathWeight : ∀ {x y : V}, Λ.Path x y → (E → F) → 𝕜
  | _, _, .nil _, _ => 1
  | _, _, .forward e p, l => w e (l e + p.flow e • u) * pathWeight p l
  | _, _, .backward e p, l => w' e (l e + p.flow e • u) * pathWeight p l

/-- The weight of a path depends on the fluxes of its links only. -/
theorem pathWeight_congr : ∀ {x y : V} (p : Λ.Path x y) {l l' : E → F},
    (∀ e ∈ p.links, l e = l' e) → pathWeight u w w' p l = pathWeight u w w' p l'
  | _, _, .nil _, _, _, _ => rfl
  | _, _, .forward e p, l, l', h => by
    rw [pathWeight, pathWeight, h e (Finset.mem_insert_self _ _),
      pathWeight_congr p fun e he ↦ h e (Finset.mem_insert_of_mem he)]
  | _, _, .backward e p, l, l', h => by
    rw [pathWeight, pathWeight, h e (Finset.mem_insert_self _ _),
      pathWeight_congr p fun e he ↦ h e (Finset.mem_insert_of_mem he)]

/-- The weight of a concatenation. -/
theorem pathWeight_append : ∀ {x y z : V} (p : Λ.Path x y) (q : Λ.Path y z) (l : E → F),
    pathWeight u w w' (p.append q) l =
      pathWeight u w w' p (l + fun e ↦ q.flow e • u) * pathWeight u w w' q l
  | _, _, _, .nil _, q, l => by simp [Lattice.Path.append, pathWeight]
  | _, _, _, .forward e p, q, l => by
    rw [Lattice.Path.append, pathWeight, pathWeight, pathWeight_append p q, mul_assoc,
      Lattice.Path.flow_append, Pi.add_apply, Pi.add_apply, add_smul, add_comm (_ • u), add_assoc]
  | _, _, _, .backward e p, q, l => by
    rw [Lattice.Path.append, pathWeight, pathWeight, pathWeight_append p q, mul_assoc,
      Lattice.Path.flow_append, Pi.add_apply, Pi.add_apply, add_smul, add_comm (_ • u), add_assoc]

/-- **The weight of the reverse path** is the conjugate of the weight of the path, at the fluxes
which the path leaves, if the reverse link variables are the adjoints of the link variables. -/
theorem pathWeight_reverse [StarRing 𝕜] {u : F} {w w' : E → F → 𝕜}
    (h : ∀ e m, w' e (m + u) = star (w e m)) :
    ∀ {x y : V} (p : Λ.Path x y) (l : E → F),
      pathWeight u w w' p.reverse (l + fun e ↦ p.flow e • u) = star (pathWeight u w w' p l)
  | _, _, .nil _, _ => (star_one _).symm
  | _, _, .forward e p, l => by
    have h1 : (l + fun e' ↦ (Lattice.Path.forward e p).flow e' • u) + (fun e' ↦
        (Lattice.Path.backward e (.nil _) : Λ.Path _ _).flow e' • u) =
        l + fun e' ↦ p.flow e' • u := by
      funext e'
      simp only [Lattice.Path.flow, Pi.add_apply, Pi.neg_apply, add_smul, neg_smul, Pi.zero_apply,
        zero_smul]
      abel
    rw [Lattice.Path.reverse, pathWeight_append, h1, pathWeight_reverse h p, pathWeight, pathWeight,
      pathWeight, star_mul, mul_one, ← h]
    congr 2
    simp [Lattice.Path.flow, add_smul]
    abel
  | _, _, .backward e p, l => by
    have h1 : (l + fun e' ↦ (Lattice.Path.backward e p).flow e' • u) + (fun e' ↦
        (Lattice.Path.forward e (.nil _) : Λ.Path _ _).flow e' • u) =
        l + fun e' ↦ p.flow e' • u := by
      funext e'
      simp only [Lattice.Path.flow, Pi.add_apply, Pi.neg_apply, add_smul, neg_smul, Pi.zero_apply,
        zero_smul]
      abel
    rw [Lattice.Path.reverse, pathWeight_append, h1, pathWeight_reverse h p, pathWeight, pathWeight,
      pathWeight, star_mul, mul_one]
    congr 1
    have h2 := h e (l e + p.flow e • u - u)
    rw [sub_add_cancel] at h2
    rw [h2, star_star]
    congr 1
    simp [Lattice.Path.flow, add_smul]
    abel

/-- **The weight of a path is bounded by one** if the weights of the links are. -/
theorem norm_pathWeight_le_one {w w' : E → F → ℂ} (hw : ∀ e m, ‖w e m‖ ≤ 1)
    (hw' : ∀ e m, ‖w' e m‖ ≤ 1) :
    ∀ {x y : V} (p : Λ.Path x y) (l : E → F), ‖pathWeight u w w' p l‖ ≤ 1
  | _, _, .nil _, _ => by rw [pathWeight, norm_one]
  | _, _, .forward e p, l => by
    rw [pathWeight, norm_mul]
    exact (mul_le_mul (hw _ _) (norm_pathWeight_le_one hw hw' p l) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  | _, _, .backward e p, l => by
    rw [pathWeight, norm_mul]
    exact (mul_le_mul (hw' _ _) (norm_pathWeight_le_one hw hw' p l) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul 1)

end PathWeight

/-! ### The theory with weighted links -/

section Weighted

variable {𝕜 : Type*} [CommRing 𝕜] {F V E : Type*} [Finite V] [Finite E] {G : Type*} [Group G]
  [AddCommGroup F] [DecidableEq V] [DecidableEq E] (χ : Multiplicative F →* G →* 𝕜ˣ) (u : F)
  {c : G →* 𝕜ˣ} (hc : χ (Multiplicative.ofAdd u) = c) (Λ : Lattice V E) (w w' : E → F → 𝕜)

/-- **The gauge system of a pure abelian theory with weighted links**: the link variable of `e`
sends `|m⟩` to `w_e(m) |m + u⟩`, the reverse link variable sends it to `w'_e(m) |m - u⟩`. -/
abbrev weightedSystem : GaugeSystem Λ (charRep c) (fun _ : E ↦ Module.End 𝕜 (F →₀ 𝕜))
    (fun _ : V ↦ Module.End 𝕜 (Unit →₀ 𝕜)) (Module.End 𝕜 ((E → F) →₀ 𝕜)) :=
  systemOf Λ fun e ↦ weightedLink χ u hc (w e) (w' e)

theorem weightedSystem_U_single (e : E) (l : E → F) :
    (weightedSystem χ u hc Λ w w').U e () () (Finsupp.single l 1) =
      Finsupp.single (Function.update l e (l e + u)) (w e (l e)) :=
  systemOf_linkEmb_single Λ _ e (raiseW u (w e)) l _ _ (by rw [raiseW_single, mul_one])

theorem weightedSystem_Urev_single (e : E) (l : E → F) :
    (weightedSystem χ u hc Λ w w').Urev e () () (Finsupp.single l 1) =
      Finsupp.single (Function.update l e (l e - u)) (w' e (l e)) :=
  systemOf_linkEmb_single Λ _ e (lowerW u (w' e)) l _ _ (by rw [lowerW_single, mul_one])

/-- **The Wilson line of a path** shifts the fluxes by `u` times its flow, with the weight of the
path. -/
theorem weightedSystem_wilsonLine_single : ∀ {x y : V} (p : Λ.Path x y) (l : E → F),
    (weightedSystem χ u hc Λ w w').wilsonLine p () () (Finsupp.single l 1) =
      Finsupp.single (l + fun e ↦ p.flow e • u) (pathWeight u w w' p l)
  | _, _, .nil x, l => by
    rw [GaugeSystem.wilsonLine_nil, Matrix.one_apply_eq, one_apply_eq_self]
    congr 1
    funext e
    simp [Lattice.Path.flow]
  | _, _, .forward e p, l => by
    rw [GaugeSystem.wilsonLine_forward, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton,
      mul_apply_eq_comp]
    change (weightedSystem χ u hc Λ w w').U e () ()
      ((weightedSystem χ u hc Λ w w').wilsonLine p () () _) = _
    rw [weightedSystem_wilsonLine_single p l, ← mul_one (pathWeight u w w' p l), ← smul_eq_mul,
      ← Finsupp.smul_single, map_smul, weightedSystem_U_single, Finsupp.smul_single, smul_eq_mul,
      pathWeight, mul_comm]
    congr 1
    funext e'
    by_cases h : e' = e
    · subst h
      simp [Lattice.Path.flow, add_smul, add_comm, add_left_comm]
    · simp [Lattice.Path.flow, h]
  | _, _, .backward e p, l => by
    rw [GaugeSystem.wilsonLine_backward, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton,
      mul_apply_eq_comp]
    change (weightedSystem χ u hc Λ w w').Urev e () ()
      ((weightedSystem χ u hc Λ w w').wilsonLine p () () _) = _
    rw [weightedSystem_wilsonLine_single p l, ← mul_one (pathWeight u w w' p l), ← smul_eq_mul,
      ← Finsupp.smul_single, map_smul, weightedSystem_Urev_single, Finsupp.smul_single, smul_eq_mul,
      pathWeight, mul_comm]
    congr 1
    funext e'
    by_cases h : e' = e
    · subst h
      simp only [Lattice.Path.flow, Function.update_self, Pi.add_apply, Pi.neg_apply, add_smul,
        neg_smul, Pi.single_eq_same, one_smul]
      abel
    · simp [Lattice.Path.flow, h]

/-- **The Wilson loop of a closed path** on the flux basis. -/
theorem weightedSystem_wilsonLoop_single {x : V} (p : Λ.Path x x) (l : E → F) :
    (weightedSystem χ u hc Λ w w').wilsonLoop p (Finsupp.single l 1) =
      Finsupp.single (l + fun e ↦ p.flow e • u) (pathWeight u w w' p l) := by
  rw [GaugeSystem.wilsonLoop, Matrix.trace, Finset.univ_unique, Finset.sum_singleton,
    Matrix.diag_apply]
  exact weightedSystem_wilsonLine_single χ u hc Λ w w' p l

variable {P : Type*} (plaq : P → Σ x : V, Λ.Path x x) (β : P → 𝕜) (f : E → F → 𝕜)

/-- The Kogut–Susskind couplings of the pure theory with weighted links: closed paths `plaq p` with
couplings `β p`, and the electric energy `f e` of the flux on the link `e`. -/
def weightedCouplings : (weightedSystem χ u hc Λ w w').KogutSusskind P Empty where
  electric e := fluxOperator (f e)
  electric_mem e := fluxOperator_mem_invariants_weighted χ u hc _ _ (f e)
  mass _ := 0
  mass_mem _ := zero_mem _
  plaquette := plaq
  plaquetteCoupling := β
  hop := Empty.elim
  hopCoupling := Empty.elim

variable [Fintype V] [Fintype E] [Fintype P]

/-- **The Kogut–Susskind Hamiltonian of the pure abelian theory with weighted links.** -/
def weightedHamiltonian : Module.End 𝕜 ((E → F) →₀ 𝕜) :=
  (weightedCouplings χ u hc Λ w w' plaq β f).interaction.hamiltonian

/-- **The Hamiltonian is gauge invariant**, for all weights. -/
theorem commute_gauge_weightedHamiltonian (g : V → G) :
    Commute ((weightedSystem χ u hc Λ w w').gauge g : Module.End 𝕜 ((E → F) →₀ 𝕜))
      (weightedHamiltonian χ u hc Λ w w' plaq β f) :=
  (weightedCouplings χ u hc Λ w w' plaq β f).commute_gauge_hamiltonian g

/-- **The Hamiltonian in the flux basis**: the diagonal electric energy plus the Wilson loops. -/
theorem weightedHamiltonian_eq : weightedHamiltonian χ u hc Λ w w' plaq β f =
    diagEnd (fun l ↦ ∑ e, f e (l e)) +
      ∑ p, β p • (weightedSystem χ u hc Λ w w').wilsonLoop (plaq p).2 := by
  simp only [weightedHamiltonian, LocalNet.Interaction.hamiltonian,
    GaugeSystem.KogutSusskind.interaction, Fintype.sum_sum_type,
    GaugeSystem.KogutSusskind.term, weightedCouplings, map_zero, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero, Finset.sum_const_zero, zero_add, systemOf_linkEmb_fluxOperator]
  congr 1
  refine Finsupp.lhom_ext fun l a ↦ ?_
  simp only [LinearMap.sum_apply, diagEnd_single, ← Finsupp.single_finsetSum, Finset.sum_mul]

end Weighted

section Physical

variable {𝕜 : Type*} [CommRing 𝕜] {F V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] {G : Type*} [Group G] [AddCommGroup F] {χ : Multiplicative F →* G →* 𝕜ˣ}
  {u : F} {c : G →* 𝕜ˣ} {hc : χ (Multiplicative.ofAdd u) = c} {Λ : Lattice V E} {w w' : E → F → 𝕜}

/-! ### The physical states -/

/-- **A gauge transformation multiplies the state of the fluxes** `l` by `∏_v χ_{-div l(v)}(g_v)`,
for all weights. -/
theorem weightedSystem_gauge_single (g : V → G) (l : E → F) :
    ((weightedSystem χ u hc Λ w w').gauge g : Module.End 𝕜 ((E → F) →₀ 𝕜)) (Finsupp.single l 1) =
      ((∏ v, χ (Multiplicative.ofAdd (-Λ.divergence l v)) (g v) : 𝕜ˣ) : 𝕜) •
        Finsupp.single l 1 := by
  rw [weightedSystem, systemOf, GaugeSystem.coe_map_gauge]
  change fluxEquiv 𝕜 F V E (((GaugeSystem.tensor (ML := fun _ ↦ F →₀ 𝕜) (MM := fun _ ↦ Unit →₀ 𝕜)
    Λ (fun e ↦ weightedLink χ u hc (w e) (w' e)) (fun _ ↦ Matter.trivial (charRep c) _)).gauge g :
      Module.End 𝕜 _) ((fluxEquiv 𝕜 F V E).symm (Finsupp.single l 1))) = _
  rw [fluxEquiv_symm_single, one_smul, ← fluxEquiv_tensorBasis (𝕜 := 𝕜) (fun _ : V ↦ ()) l,
    ← map_smul]
  congr 1
  unfold tensorBasis basisVec
  erw [GaugeSystem.tensor_gauge_tprod]
  have hl : ∀ e, ((weightedLink χ u hc (w e) (w' e)).leftRight (g (Λ.src e), g (Λ.dst e)) :
      Module.End 𝕜 (F →₀ 𝕜)) (Finsupp.single (l e) 1) =
      (((χ (Multiplicative.ofAdd (l e)) (g (Λ.src e)))⁻¹ *
        χ (Multiplicative.ofAdd (l e)) (g (Λ.dst e)) : 𝕜ˣ) : 𝕜) • Finsupp.single (l e) 1 := by
    intro e
    simp [GaugeLink.leftRight_apply, weightedLink, fluxChar, diagEnd_single, Finsupp.smul_single]
  simp only [hl, MultilinearMap.map_smul_univ, TensorProduct.tmul_smul]
  rw [FluxMatter.prod_pairing_neg_divergence, Units.coe_prod]
  rfl

/-- **The physical states are the wave functions of the divergence-free fluxes**, for all weights,
if the characters of the nonzero fluxes are not trivial. -/
theorem weightedSystem_physical [IsDomain 𝕜] (hχ : ∀ m, χ (Multiplicative.ofAdd m) = 1 → m = 0) :
    (weightedSystem χ u hc Λ w w').physical =
      Finsupp.supported 𝕜 𝕜 {l : E → F | Λ.divergence l = 0} := by
  have key : ∀ (g : V → G) (x : (E → F) →₀ 𝕜) (l : E → F),
      ((weightedSystem χ u hc Λ w w').gauge g : Module.End 𝕜 ((E → F) →₀ 𝕜)) x l =
        ((∏ v, χ (Multiplicative.ofAdd (-Λ.divergence l v)) (g v) : 𝕜ˣ) : 𝕜) * x l := by
    intro g x l
    rw [← diagEnd_apply (f := fun l ↦
      ((∏ v, χ (Multiplicative.ofAdd (-Λ.divergence l v)) (g v) : 𝕜ˣ) : 𝕜))]
    refine DFunLike.congr_fun (LinearMap.congr_fun (Finsupp.lhom_ext' fun l ↦
      LinearMap.ext_ring ?_) x) l
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, weightedSystem_gauge_single,
      diagEnd_single, Finsupp.smul_single, smul_eq_mul]
  ext x
  rw [GaugeSystem.mem_physical_iff, Finsupp.mem_supported]
  constructor
  · intro hx l hl
    refine funext fun v ↦ neg_eq_zero.1 (hχ _ (MonoidHom.ext fun a ↦ Units.ext ?_))
    have h := DFunLike.congr_fun (hx (Pi.mulSingle v a)) l
    rw [key, Finset.prod_eq_single v (fun v' _ hv ↦ by rw [Pi.mulSingle_eq_of_ne hv, map_one])
      (fun h ↦ absurd (Finset.mem_univ v) h), Pi.mulSingle_eq_same] at h
    exact mul_right_cancel₀ (Finsupp.mem_support_iff.1 hl) (h.trans (one_mul _).symm)
  · intro hx g
    ext l
    rw [key]
    by_cases hl : x l = 0
    · rw [hl, mul_zero]
    · rw [show Λ.divergence l = 0 from hx (Finsupp.mem_support_iff.2 hl)]
      simp

end Physical

end PureFlux

end LGT

end
