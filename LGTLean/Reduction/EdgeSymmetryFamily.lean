/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PositionTerms
import LGTLean.Reduction.EdgeSymmetryFactors

/-!
# The local symmetry of a system with a `ℤ₂` field on a graph of positions

Let a family of products of unitary operators of single sites be given for a system, such as the
gauge transformations at the vertices. Together with the signs of the idle factors, the Gauss laws
of the auxiliary field and the fluxes (`LGT.PositionParity.enlargedFamily`) it is a family of
products of unitary operators of single sites and edges that commute with each other and with the
dressed terms (`LGT.PositionParity.isUnitaryProductFamily_enlarged`). The functions that they fix
are the states without strings (`LGT.PositionParity.mem_dressedSubspace_iff_family`).
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff LGT.YangMills.MatterSites
open scoped lp InnerProductSpace TensorProduct

noncomputable section

namespace LGT

namespace PositionParity

variable {S α P F : Type*} [Fintype S] [DecidableEq S] [Fintype F] [DecidableEq F]
  [LinearOrder P] [Fintype P] {M : Type*} [AddCommGroup M] [Module ℂ M] {B : Module.Basis α ℂ M}
  {Γ : Lattice P F}

local notation "𝐂" => configBasisL2 (S ⊕ F) (α × Bool)

/-! ### Diagonal operators and dressed terms -/

omit [Fintype S] [DecidableEq S] [Fintype F] [DecidableEq F] in
/-- An operator commutes with a diagonal one if it connects configurations with equal values
only. -/
theorem commute_diagonalEnd_of_repr {X N : Type*} [AddCommGroup N] [Module ℂ N]
    {C : Module.Basis X ℂ N} {s : X → ℂ} {T : Module.End ℂ N}
    (h : ∀ K J, C.repr (T (C K)) J ≠ 0 → s J = s K) : Commute (diagonalEnd C s) T :=
  C.ext fun K ↦ C.repr.injective (Finsupp.ext fun J ↦ by
    rw [repr_diagonalEnd_mul, mul_apply_eq_comp, diagonalEnd_basis, map_smul, map_smul,
      Finsupp.smul_apply, smul_eq_mul]
    by_cases h0 : C.repr (T (C K)) J = 0
    · rw [h0, mul_zero, mul_zero]
    · rw [h K J h0])

/-- **The configurations that a dressed term connects.** -/
theorem repr_dressedEnd_ne_zero {Y : Module.End ℂ ((S → α) →₀ ℂ)} {R Z : Finset F}
    {K J : S ⊕ F → α × Bool} (h : (𝐂).repr ((liftEnd F Y * edgeEnd S α R Z) (𝐂 K)) J ≠ 0) :
    (∀ s, (J (.inl s)).2 = (K (.inl s)).2) ∧ (∀ f, (J (.inr f)).1 = (K (.inr f)).1) ∧
      edgeBits J = addBits (edgeBits K) (bitsOf R) ∧
      (configBasisL2 S α).repr (Y (configBasisL2 S α fun s ↦ (K (.inl s)).1))
        (fun s ↦ (J (.inl s)).1) ≠ 0 := by
  rw [mul_apply_eq_comp, edgeEnd_basis, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul,
    repr_liftEnd] at h
  have h0 := right_ne_zero_of_mul h
  have h1 : (frameEquiv J).1 = (frameEquiv (flipEdges R K)).1 := by
    by_contra h1
    exact h0 (ite_eq_right h1)
  rw [ite_eq_left h1] at h0
  have h3 : ∀ f, J (.inr f) = flipEdges R K (.inr f) := fun f ↦ congrFun (congrArg Prod.snd h1) f
  exact ⟨fun s ↦ congrFun (congrArg Prod.fst h1) s, fun f ↦ by rw [h3]; rfl,
    funext fun f ↦ by rw [edgeBits, h3]; rfl, h0⟩

variable {w : P → (S → α) → ℂ} {o : α}

/-- **The signs of the idle factors commute with the dressed terms.** -/
theorem commute_idleEnd_dressedEnd (Y : Module.End ℂ ((S → α) →₀ ℂ)) (R Z : Finset F)
    (y : S ⊕ F) : Commute (idleEnd o y) (liftEnd F Y * edgeEnd S α R Z) :=
  commute_diagonalEnd_of_repr fun K J h ↦ by
    classical
    obtain ⟨h1, h2, -, -⟩ := repr_dressedEnd_ne_zero h
    have h3 : IsIdleAt o y (J y) ↔ IsIdleAt o y (K y) := by
      rcases y with s | f
      · change (J (.inl s)).2 = false ↔ (K (.inl s)).2 = false
        rw [h1]
      · change (J (.inr f)).1 = o ↔ (K (.inr f)).1 = o
        rw [h2]
    rw [idleSignAt, idleSignAt]
    exact if_congr h3 rfl rfl

/-- **The Gauss laws of the auxiliary field commute with the dressed terms.** -/
theorem commute_gaussEnd_dressedEnd {Y : Module.End ℂ ((S → α) →₀ ℂ)} {C : ℝ}
    (hY : IsL2Bounded (configBasisL2 S α) Y C) {R : Finset F} (Z : Finset F)
    (hs : ShiftsParity Γ w (bitsOf R) (extendL2 (configBasisL2 S α) Y)) (x : P) :
    Commute (gaussEnd Γ w x) (liftEnd F Y * edgeEnd S α R Z) :=
  commute_diagonalEnd_of_repr fun K J h ↦ by
    obtain ⟨-, -, h3, h4⟩ := repr_dressedEnd_ne_zero h
    have h5 := hs _ _ (by rwa [← toL2_configBasisL2, extendL2_toL2 hY, toL2_apply]) x
    rw [gaussSign, gaussSign, h3, vertexSign_addBits, h5]
    linear_combination (w x fun s ↦ (K (.inl s)).1) * vertexSign Γ (edgeBits K) x *
      vertexSign_mul_self (Λ := Γ) (bitsOf R) x

theorem edgeEnd_empty : edgeEnd S α (∅ : Finset F) ∅ = 1 :=
  (𝐂).ext fun K ↦ by
    rw [edgeEnd_basis, Finset.prod_empty, one_smul, one_apply_eq_self]
    exact congrArg _ (funext fun y ↦ by
      rcases y with s | f
      · rfl
      · exact Prod.ext rfl (by simp [flipEdges, bitsOf]))

/-! ### The family -/

/-- The factorizations of an operator into unitary operators of the sites in `T`. -/
def unitaryPairs (B : Module.Basis α ℂ M) (X : Module.End ℂ ((S ⊕ F → α × Bool) →₀ ℂ))
    (T : Finset (S ⊕ F)) : Set (Module.End ℂ ((S ⊕ F → α × Bool) →₀ ℂ) ×
      (S ⊕ F → Module.End ℂ (M ⊗[ℂ] (Bool →₀ ℂ)))) :=
  {a | a.1 = X ∧ ∃ A', IsUnitaryFactors B X T a.2 A'}

omit [DecidableEq S] [DecidableEq F] in
theorem mem_unitaryPairs {X : Module.End ℂ ((S ⊕ F → α × Bool) →₀ ℂ)} {T : Finset (S ⊕ F)}
    {A A' : S ⊕ F → Module.End ℂ (M ⊗[ℂ] (Bool →₀ ℂ))} (h : IsUnitaryFactors B X T A A') :
    (X, A) ∈ unitaryPairs B X T :=
  ⟨rfl, A', h⟩

variable {I Q : Type*}

variable (B Γ w o) in
/-- **The family of the conditions on the states without strings.** -/
def enlargedFamily (pos : S → P) (plaq : Q → Σ x : P, Γ.Path x x)
    (𝒜 : I → Set (Module.End ℂ ((S → α) →₀ ℂ) × (S → Module.End ℂ M))) :
    I ⊕ ((S ⊕ F) ⊕ (P ⊕ Q)) → Set (Module.End ℂ ((S ⊕ F → α × Bool) →₀ ℂ) ×
      (S ⊕ F → Module.End ℂ (M ⊗[ℂ] (Bool →₀ ℂ)))) :=
  Sum.elim (fun i ↦ (fun a ↦ (liftEnd F a.1, liftFactors F a.2)) '' 𝒜 i)
    (Sum.elim (fun y ↦ unitaryPairs B (idleEnd o y) {y})
      (Sum.elim (fun x ↦ unitaryPairs B (gaussEnd Γ w x) (gaussSitesAt Γ pos x))
        fun p ↦ unitaryPairs B (fluxEnd S α Γ (pathBits (plaq p).2))
          ((touchingEdges Γ (plaq p).2.links).map Function.Embedding.inr)))

/-- The sites of the members of the family. -/
def enlargedSites (Γ : Lattice P F) (pos : S → P) (plaq : Q → Σ x : P, Γ.Path x x)
    (Sg : I → Finset S) : I ⊕ ((S ⊕ F) ⊕ (P ⊕ Q)) → Finset (S ⊕ F) :=
  Sum.elim (fun i ↦ (Sg i).map Function.Embedding.inl)
    (Sum.elim (fun y ↦ {y}) (Sum.elim (fun x ↦ gaussSitesAt Γ pos x)
      fun p ↦ (touchingEdges Γ (plaq p).2.links).map Function.Embedding.inr))

theorem rTensor_mul_eq_one {A A' : Module.End ℂ M} (h : A * A' = 1) :
    A.rTensor (Bool →₀ ℂ) * A'.rTensor (Bool →₀ ℂ) = 1 := by
  have h1 := congrArg (Module.End.rTensorAlgHom ℂ M (Bool →₀ ℂ)) h
  rwa [map_mul, map_one] at h1

omit [Fintype F] [LinearOrder P] [Fintype P] in
/-- An edge that a path contains an odd number of times belongs to it. -/
theorem mem_links_of_pathBits {x y : P} (p : Γ.Path x y) {f : F} (hf : pathBits p f = true) :
    f ∈ p.links := by
  have key : ∀ (e : F) (q : F → Bool) (T : Finset F), (q f = true → f ∈ T) →
      addBits (oneBit e) q f = true → f ∈ insert e T := fun e q T hq h ↦ by
    by_cases h1 : f = e
    · exact h1 ▸ Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hq (by simpa [addBits, oneBit, h1] using h))
  induction p with
  | nil v => exact absurd hf (by simp [pathBits])
  | forward e p ih => exact key e _ _ ih hf
  | backward e p ih => exact key e _ _ ih hf

variable [Fintype I] [Fintype Q] {pos : S → P} {plaq : Q → Σ x : P, Γ.Path x x}
  {𝒜 : I → Set (Module.End ℂ ((S → α) →₀ ℂ) × (S → Module.End ℂ M))} {Sg : I → Finset S}
  {Pt : Type*} {Y Y' : Pt → Module.End ℂ ((S → α) →₀ ℂ)} {R : Pt → Finset F} {z : Pt → ℂ}

/-- **The family is a local symmetry of the dressed Hamiltonian.** `𝒜` is a family of products of
unitary operators for the system itself, stated here for a Hamiltonian without interaction terms,
whose members do not change the parities and commute with the terms `Y_p`, `Y'_p`. -/
theorem isUnitaryProductFamily_enlarged {D₀ D : PlanarBounds} {Λ' : Finset (ℤ × ℤ)}
    {ps : S → ↥Λ'} {ps' : S ⊕ F → ↥Λ'} {f : α → ℕ} {u : S → α → ℝ} {uF : F → α → ℝ}
    {T₀ : Empty → ConfigL2 S α →L[ℂ] ConfigL2 S α}
    (h₀ : IsUnitaryProductFamily B D₀ ps T₀ f u 𝒜 Sg)
    {A : Pt → Finset S} {C : ℝ} {N : ℕ} (hY : ∀ p, IsSiteTerm f (A p) (Y p) (Y' p) C N)
    (hYs : ∀ p, ShiftsParity Γ w (bitsOf (R p)) (extendL2 (configBasisL2 S α) (Y p)) ∧
      ShiftsParity Γ w (bitsOf (R p)) (extendL2 (configBasisL2 S α) (Y' p)))
    (hR : ∀ p, R p = ∅ ∨ ∃ f, R p = {f})
    (h𝒜Y : ∀ i, ∀ a ∈ 𝒜 i, ∀ p, Commute a.1 (Y p) ∧ Commute a.1 (Y' p))
    (h𝒜s : ∀ i, ∀ a ∈ 𝒜 i,
      ShiftsParity Γ w (fun _ ↦ false) (extendL2 (configBasisL2 S α) a.1))
    (hplaq : ∀ p, ∃ f, pathBits (plaq p).2 f = true) (hedge : ∀ x, ∃ f, Γ.src f = x ∨ Γ.dst f = x)
    (hdist : ∀ i, ∀ y ∈ enlargedSites Γ pos plaq Sg i, ∀ y' ∈ enlargedSites Γ pos plaq Sg i,
      (planeDomainGraph Λ').edist (ps' y) (ps' y') ≤ D.R)
    (hcard : ∀ y, (Finset.univ.filter fun i ↦ y ∈ enlargedSites Γ pos plaq Sg i).card ≤ D.n) :
    IsUnitaryProductFamily (qubitBasis B) D ps'
      (fun p ↦ hermitianTerm (z p) (liftEnd F (Y p) * edgeEnd S α (R p) ((R p).biUnion Γ.dressing))
        (liftEnd F (Y' p) * edgeEndAdjoint S α (R p) ((R p).biUnion Γ.dressing)))
      (fun l : α × Bool ↦ f l.1) (fun y l ↦ Sum.elim u uF y l.1)
      (enlargedFamily B Γ w o pos plaq 𝒜) (enlargedSites Γ pos plaq Sg) := by
  classical
  have hclosed : ∀ p x, vertexSign Γ (pathBits (plaq p).2) x = 1 := fun p x ↦ by
    rw [vertexSign_pathBits, Bool.xor_self]; rfl
  -- the members are isometries
  have hb₀ : ∀ i, ∀ a ∈ 𝒜 i, IsL2Bounded (configBasisL2 S α) a.1 1 := fun i a ha ↦ by
    obtain ⟨a', ha', h1⟩ := h₀.adjoint i a ha
    exact (h₀.product i a ha).isL2Bounded (h₀.product i a' ha') (fun s ↦ (h1 s).1)
      fun s ↦ (h1 s).2.1
  have hb : ∀ {X T A A'}, IsUnitaryFactors (S := S) (F := F) B X T A A' → IsL2Bounded 𝐂 X 1 :=
    fun h ↦ h.product.isL2Bounded h.product_adjoint h.isAdjoint h.adjoint_mul
  -- a member that commutes with the two operators of a term
  have hterm : ∀ {X : Module.End ℂ ((S ⊕ F → α × Bool) →₀ ℂ)}, IsL2Bounded 𝐂 X 1 →
      (∀ p, Commute X (liftEnd F (Y p) * edgeEnd S α (R p) ((R p).biUnion Γ.dressing)) ∧
        Commute X (liftEnd F (Y' p) * edgeEnd S α (R p) ((R p).biUnion Γ.dressing))) →
      ∀ p, Commute (extendL2 𝐂 X) (hermitianTerm (z p)
        (liftEnd F (Y p) * edgeEnd S α (R p) ((R p).biUnion Γ.dressing))
        (liftEnd F (Y' p) * edgeEndAdjoint S α (R p) ((R p).biUnion Γ.dressing))) := by
    intro X hX hc p
    have hd := isSiteTerm_dressedEnd (F := F) (R := R p) (Z := (R p).biUnion Γ.dressing) (hY p)
    have h2 := hd.isL2Bounded_smul_add (z p)
    have h3 : Commute X (liftEnd F (Y' p) *
        edgeEndAdjoint S α (R p) ((R p).biUnion Γ.dressing)) := by
      rw [edgeEndAdjoint, mul_smul_comm]
      exact (hc p).2.smul_right _
    have h4 := ((hc p).1.smul_right (z p)).add_right (h3.smul_right (star (z p)))
    have h5 : 0 ≤ 2 * C * ‖z p‖ :=
      mul_nonneg (mul_nonneg zero_le_two (hY p).nonneg) (norm_nonneg _)
    rw [Commute, SemiconjBy, hermitianTerm, ← extendL2_mul zero_le_one hX h2, h4.eq,
      extendL2_mul h5 h2 hX]
  -- the operators that a pair of factors belongs to
  have hpair : ∀ {X T} {a : Module.End ℂ ((S ⊕ F → α × Bool) →₀ ℂ) × _},
      a ∈ unitaryPairs B X T → ∃ A', IsUnitaryFactors B a.1 T a.2 A' := fun ha ↦ by
    obtain ⟨h1, h2⟩ := ha
    rw [h1]; exact h2
  have hsnd : ∀ v, ∀ a ∈ Sum.elim (fun y ↦ unitaryPairs B (idleEnd (S := S) (F := F) o y) {y})
      (Sum.elim (fun x ↦ unitaryPairs B (gaussEnd Γ w x) (gaussSitesAt Γ pos x))
        fun p ↦ unitaryPairs B (fluxEnd S α Γ (pathBits (plaq p).2))
          ((touchingEdges Γ (plaq p).2.links).map Function.Embedding.inr)) v,
      ∃ A', IsUnitaryFactors B a.1 (enlargedSites Γ pos plaq Sg (.inr v)) a.2 A' := by
    rintro (y | x | p) a ha <;> exact hpair ha
  have hsndadj : ∀ v a, a ∈ enlargedFamily B Γ w o pos plaq 𝒜 (.inr v) → ∀ A',
      IsUnitaryFactors B a.1 (enlargedSites Γ pos plaq Sg (.inr v)) a.2 A' →
        (a.1, A') ∈ enlargedFamily B Γ w o pos plaq 𝒜 (.inr v) := by
    rintro (y | x | p) a ha A' hA' <;> obtain ⟨h1, -⟩ := ha <;>
      exact ⟨h1, a.2, by have := hA'.symm; rwa [h1] at this⟩
  -- the operators commute with each other
  have hdiag : ∀ (s s' : (S ⊕ F → α × Bool) → ℂ), Commute (diagonalEnd 𝐂 s) (diagonalEnd 𝐂 s') :=
    commute_diagonalEnd
  have hlift : ∀ i, ∀ a ∈ 𝒜 i, ∀ v,
      ∀ a' ∈ enlargedFamily B Γ w o pos plaq 𝒜 (.inr v), Commute (liftEnd F a.1) a'.1 := by
    intro i a ha v a' ha'
    have h2 : liftEnd F a.1 = liftEnd F a.1 * edgeEnd S α (∅ : Finset F) ∅ := by
      rw [edgeEnd_empty, mul_one]
    have h0 : bitsOf (∅ : Finset F) = fun _ ↦ false := funext fun f ↦ by simp [bitsOf]
    rcases v with y | x | p
    · obtain ⟨h1, -⟩ := ha'
      rw [h1, h2]
      exact (commute_idleEnd_dressedEnd _ _ _ y).symm
    · obtain ⟨h1, -⟩ := ha'
      rw [h1, h2]
      exact (commute_gaussEnd_dressedEnd (hb₀ i a ha) ∅ (by rw [h0]; exact h𝒜s i a ha) x).symm
    · obtain ⟨h1, -⟩ := ha'
      rw [h1]
      exact commute_liftEnd_fluxEnd _ _
  have hsndc : ∀ v v', ∀ a ∈ enlargedFamily B Γ w o pos plaq 𝒜 (.inr v),
      ∀ a' ∈ enlargedFamily B Γ w o pos plaq 𝒜 (.inr v'), Commute a.1 a'.1 := by
    rintro (y | x | p) (y' | x' | p') a ⟨h1, -⟩ a' ⟨h2, -⟩ <;> rw [h1, h2]
    exacts [hdiag _ _, hdiag _ _, (commute_fluxEnd_idleEnd _ _).symm, hdiag _ _, hdiag _ _,
      (commute_fluxEnd_gaussEnd (hclosed p') _).symm, commute_fluxEnd_idleEnd _ _,
      commute_fluxEnd_gaussEnd (hclosed p) _, commute_fluxEnd _ _]
  exact
  { product := by
      rintro (i | v) a ha
      · obtain ⟨a₀, ha₀, rfl⟩ := ha
        exact isSiteProduct_liftEnd (h₀.product i a₀ ha₀)
      · obtain ⟨A', h1⟩ := hsnd v a ha
        exact h1.product
    adjoint := by
      rintro (i | v) a ha
      · obtain ⟨a₀, ha₀, rfl⟩ := ha
        obtain ⟨a', ha', h1⟩ := h₀.adjoint i a₀ ha₀
        refine ⟨_, ⟨a', ha', rfl⟩, fun y ↦ ?_⟩
        rcases y with s | f
        · exact ⟨(h1 s).1.rTensor _, rTensor_mul_eq_one (h1 s).2.1, rTensor_mul_eq_one (h1 s).2.2⟩
        · exact ⟨.one, one_mul 1, one_mul 1⟩
      · obtain ⟨A', h1⟩ := hsnd v a ha
        exact ⟨(a.1, A'), hsndadj v a ha A' h1, fun y ↦
          ⟨h1.isAdjoint y, h1.adjoint_mul y, h1.mul_adjoint y⟩⟩
    eq_of_ne_zero := by
      rintro (i | v) a ha y l l' hl
      · obtain ⟨a₀, ha₀, rfl⟩ := ha
        rcases y with s | f
        · change (qubitBasis B).repr ((a₀.2 s).rTensor _ (qubitBasis B l')) l ≠ 0 at hl
          rw [repr_rTensor] at hl
          exact h₀.eq_of_ne_zero i a₀ ha₀ s _ _ (ite_ne_right_iff.1 hl).2
        · change (qubitBasis B).repr (qubitBasis B l') l ≠ 0 at hl
          rw [Module.Basis.repr_self, Finsupp.single_apply] at hl
          rw [(ite_ne_right_iff.1 hl).1]
          exact ⟨rfl, rfl⟩
      · obtain ⟨A', h1⟩ := hsnd v a ha
        rw [h1.fst_eq y l l' hl]
        exact ⟨rfl, rfl⟩
    eq_one := by
      rintro (i | v) a ha y hy
      · obtain ⟨a₀, ha₀, rfl⟩ := ha
        rcases y with s | f
        · change (a₀.2 s).rTensor _ = 1
          rw [h₀.eq_one i a₀ ha₀ s fun h ↦ hy (Finset.mem_map_of_mem _ h)]
          exact map_one (Module.End.rTensorAlgHom ℂ M (Bool →₀ ℂ))
        · rfl
      · obtain ⟨A', h1⟩ := hsnd v a ha
        exact h1.eq_one y hy
    commute := by
      rintro (i | v) (i' | v') hne a ha a' ha'
      · obtain ⟨a₀, ha₀, rfl⟩ := ha
        obtain ⟨a₁, ha₁, rfl⟩ := ha'
        exact (h₀.commute i i' (fun h ↦ hne (congrArg _ h)) a₀ ha₀ a₁ ha₁).liftEnd
      · obtain ⟨a₀, ha₀, rfl⟩ := ha
        exact hlift i a₀ ha₀ v' a' ha'
      · obtain ⟨a₁, ha₁, rfl⟩ := ha'
        exact (hlift i' a₁ ha₁ v a ha).symm
      · exact hsndc v v' a ha a' ha'
    commute_term := by
      rintro (i | y | x | p') a ha
      · obtain ⟨a₀, ha₀, rfl⟩ := ha
        exact hterm (isL2Bounded_liftEnd zero_le_one (hb₀ i a₀ ha₀)) fun p ↦
          ⟨((h𝒜Y i a₀ ha₀ p).1.liftEnd).mul_right (commute_liftEnd_edgeEnd _),
            ((h𝒜Y i a₀ ha₀ p).2.liftEnd).mul_right (commute_liftEnd_edgeEnd _)⟩
      · obtain ⟨A', h1⟩ := hsnd (.inl y) a ha
        refine hterm (hb h1) fun p ↦ ?_
        rw [ha.1]
        exact ⟨commute_idleEnd_dressedEnd _ _ _ y, commute_idleEnd_dressedEnd _ _ _ y⟩
      · obtain ⟨A', h1⟩ := hsnd (.inr (.inl x)) a ha
        refine hterm (hb h1) fun p ↦ ?_
        rw [ha.1]
        exact ⟨commute_gaussEnd_dressedEnd (hY p).isL2Bounded _ (hYs p).1 x,
          commute_gaussEnd_dressedEnd (hY p).isL2Bounded_adjoint _ (hYs p).2 x⟩
      · obtain ⟨A', h1⟩ := hsnd (.inr (.inr p')) a ha
        refine hterm (hb h1) fun p ↦ ?_
        rw [ha.1]
        have h2 := commute_fluxEnd_edgeEnd (S := S) (α := α) (hclosed p') (hR p)
        exact ⟨(commute_liftEnd_fluxEnd _ _).symm.mul_right h2,
          (commute_liftEnd_fluxEnd _ _).symm.mul_right h2⟩
    nonempty := by
      rintro (i | y | x | p)
      · exact (h₀.nonempty i).map
      · exact Finset.singleton_nonempty y
      · obtain ⟨f, hf⟩ := hedge x
        exact ⟨.inr f, Finset.inr_mem_disjSum.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hf⟩)⟩
      · obtain ⟨f, hf⟩ := hplaq p
        exact ⟨.inr f, Finset.mem_map_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, f,
          mem_links_of_pathBits _ hf, Γ.touches_self f⟩)⟩
    edist_le := hdist
    card_le := hcard }

omit [DecidableEq S] in
/-- A function is fixed by all factorizations of an operator if and only if it is fixed by the
operator, if there is a factorization. -/
theorem forall_unitaryPairs_iff {X : Module.End ℂ ((S ⊕ F → α × Bool) →₀ ℂ)} {T : Finset (S ⊕ F)}
    (h0 : ∃ A A', IsUnitaryFactors B X T A A') (φ : ConfigL2 (S ⊕ F) (α × Bool)) :
    (∀ a ∈ unitaryPairs B X T, extendL2 𝐂 a.1 φ = φ) ↔ extendL2 𝐂 X φ = φ := by
  obtain ⟨A, A', h1⟩ := h0
  refine ⟨fun h ↦ h (X, A) (mem_unitaryPairs h1), fun h a ha ↦ ?_⟩
  rw [ha.1, h]

omit [Fintype I] [Fintype Q] in
/-- The four kinds of members of the family. -/
theorem forall_enlargedFamily_iff {pr : Module.End ℂ ((S ⊕ F → α × Bool) →₀ ℂ) → Prop} :
    (∀ v, ∀ a ∈ enlargedFamily B Γ w o pos plaq 𝒜 v, pr a.1) ↔
      (∀ a : Σ i, ↥(𝒜 i), pr (liftEnd F a.2.val.1)) ∧
      (∀ y, ∀ a ∈ unitaryPairs B (idleEnd (S := S) (F := F) o y) {y}, pr a.1) ∧
      (∀ x, ∀ a ∈ unitaryPairs B (gaussEnd Γ w x) (gaussSitesAt Γ pos x), pr a.1) ∧
      ∀ p, ∀ a ∈ unitaryPairs B (fluxEnd S α Γ (pathBits (plaq p).2))
        ((touchingEdges Γ (plaq p).2.links).map Function.Embedding.inr), pr a.1 := by
  constructor
  · intro h
    exact ⟨fun a ↦ h (.inl a.1) _ ⟨a.2.val, a.2.property, rfl⟩, fun y ↦ h (.inr (.inl y)),
      fun x ↦ h (.inr (.inr (.inl x))), fun p ↦ h (.inr (.inr (.inr p)))⟩
  · rintro ⟨h1, h2, h3, h4⟩ (i | y | x | p)
    · rintro _ ⟨a, ha, rfl⟩
      exact h1 ⟨i, a, ha⟩
    · exact h2 y
    · exact h3 x
    · exact h4 p

omit [Fintype I] [Fintype Q] in
/-- **The states without strings are those that the family fixes.** -/
theorem mem_dressedSubspace_iff_family {σ : P → ℂ} (hσ : ∀ x, σ x * σ x = 1) {q : S → α → ℂ}
    (hq : ∀ s a, q s a * q s a = 1) (hb₀ : ∀ i, ∀ a ∈ 𝒜 i, IsL2Bounded (configBasisL2 S α) a.1 1)
    (hplaq : ∀ p, ∃ f, pathBits (plaq p).2 f = true) (hedge : ∀ x, ∃ f, Γ.src f = x ∨ Γ.dst f = x)
    {φ : ConfigL2 (S ⊕ F) (α × Bool)} :
    φ ∈ dressedSubspace Γ (siteParity σ pos q) o plaq
        (fun a : Σ i, ↥(𝒜 i) ↦ extendL2 𝐂 (liftEnd F a.2.val.1)) ↔
      ∀ v, ∀ a ∈ enlargedFamily B Γ (siteParity σ pos q) o pos plaq 𝒜 v,
        extendL2 𝐂 a.1 φ = φ := by
  have hw : ∀ x k, siteParity σ pos q x k * siteParity σ pos q x k = 1 := fun x k ↦ by
    have h1 : (∏ s, if pos s = x then q s (k s) else 1) *
        ∏ s, (if pos s = x then q s (k s) else 1) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun s _ ↦ by split_ifs; exacts [hq _ _, one_mul 1]
    rw [siteParity]
    linear_combination (∏ s, if pos s = x then q s (k s) else 1) *
      (∏ s, if pos s = x then q s (k s) else 1) * hσ x + h1
  choose fp hfp using hplaq
  rw [mem_dressedSubspace_iff_fixed (N := P) (nx := id) hfp hw (fun x h ↦ absurd rfl (h x))
    fun a ↦ commute_liftEnd_dress zero_le_one (hb₀ a.1 _ a.2.property)]
  rw [forall_enlargedFamily_iff (pr := fun X ↦ extendL2 𝐂 X φ = φ),
    forall_congr' fun y ↦ forall_unitaryPairs_iff (exists_idleFactors (B := B) o y) φ,
    forall_congr' fun x ↦ forall_unitaryPairs_iff
      (exists_gaussFactors (B := B) (pos := pos) hσ hq (hedge x).choose_spec) φ,
    forall_congr' fun p ↦ forall_unitaryPairs_iff
      (exists_fluxFactors (S := S) (B := B) (plaq p).2 (hfp p)) φ]
  generalize (∀ y, extendL2 𝐂 (idleEnd o y) φ = φ) = p₁
  tauto

end PositionParity

end LGT

end
