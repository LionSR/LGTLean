/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FreeVertexSymmetry
import LGTLean.Models.YangMills.EvenReordering
import LGTLean.Reduction.FamilyAverage

/-!
# The symmetries of the lattice on the local operators of fermions

A symmetry of the lattice acts on the states of the fermions by a permutation of the sites and the
sign of the change of the order of the vertices
(`LGT.YangMills.MatterSites.fockSymmetry`).

* The operators form a representation:
  `W_σ W_σ' = W_{σ σ'}` (`LGT.YangMills.MatterSites.fockSymmetry_mul`), without a sign. So
  `W^m = 1` if the permutations have the order `m`.
* `W A W^*` is a local operator on `π X` if `A` is one on `X`
  (`LGT.YangMills.MatterSites.fockSymmetry_conj_mem_freeSpace`).

These are the hypotheses of the average of a family of local operators over a translation,
`LGTLean/Reduction/FamilyAverage.lean`.
-/

open ManyBody LGT.FluxTail LGT.PatternGap LGT.ProductVacuum
open scoped lp TensorProduct InnerProductSpace

noncomputable section

namespace LGT

/-! ### Permutations of the sites on the net of the even operators -/

section Relabel

variable {𝔼 κ : Type*}

theorem relabelL2_ketL2 (π : Equiv.Perm 𝔼) (y : 𝔼 → κ) :
    (relabelL2 π (ketL2 y) : ConfigL2 𝔼 κ) = ketL2 (y ∘ π.symm) := by
  classical
  refine lp.ext (funext fun x ↦ ?_)
  rw [relabelL2_apply, ketL2_apply, ketL2_apply]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro rfl
    exact funext fun e ↦ by simp
  · rintro rfl
    exact funext fun e ↦ by simp

theorem relabelL2_mul_symm (π : Equiv.Perm 𝔼) :
    (relabelL2 π * relabelL2 π.symm : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) = 1 :=
  ContinuousLinearMap.ext fun φ ↦ lp.ext (funext fun k ↦ by
    change relabelL2 π (relabelL2 π.symm φ) k = φ k
    rw [relabelL2_apply, relabelL2_apply]
    exact congrArg φ (funext fun c ↦ by simp))

variable [Fintype 𝔼] [DecidableEq 𝔼] {p : 𝔼 → κ → ZMod 2} {r r' : 𝔼 → 𝔼 → Prop}
  [DecidableRel r] [DecidableRel r'] {π : Equiv.Perm 𝔼} {S : Finset 𝔼}

/-- The exponent of the sign of a set is carried along by a permutation of the sites. -/
theorem cutExponent_map (hp : ∀ e a, p (π e) a = p e a) (hr : ∀ e e', r' (π e) (π e') ↔ r e e')
    (x : 𝔼 → κ) :
    cutExponent p r' (S.map π.toEmbedding) x = cutExponent p r S (x ∘ π) := by
  have h1 : (S.map π.toEmbedding)ᶜ = Sᶜ.map π.toEmbedding := by
    ext e
    simp only [Finset.mem_compl, Finset.mem_map_equiv]
  rw [cutExponent, cutExponent, pairExponent, pairExponent, h1, Finset.sum_map]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun e' _ ↦ ?_
  simp only [Equiv.coe_toEmbedding, hr, hp, Function.comp_apply]

/-- **A permutation of the sites carries the even operators of `S` to those of `π S`**, for the
order that is carried along. -/
theorem relabelL2_conj_mem_fermionRegion (hp : ∀ e a, p (π e) a = p e a)
    (hr : ∀ e e', r' (π e) (π e') ↔ r e e') {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hO : O ∈ fermionRegion p r S) :
    relabelL2 π * O * relabelL2 π.symm ∈ fermionRegion p r' (S.map π.toEmbedding) := by
  have hel : ∀ x y : 𝔼 → κ,
      (relabelL2 π * O * relabelL2 π.symm : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (ketL2 y) x =
        O (ketL2 (y ∘ π)) (x ∘ π) := fun x y ↦ by
    change relabelL2 π (O (relabelL2 π.symm (ketL2 y))) x = _
    rw [relabelL2_apply, relabelL2_ketL2, Equiv.symm_symm]
  have hpar : ∀ x : 𝔼 → κ, parity (X := fun _ : 𝔼 ↦ κ) p (x ∘ π) =
      parity (X := fun _ : 𝔼 ↦ κ) p x := fun x ↦ by
    rw [parity, parity, ← Equiv.sum_comp π fun e ↦ p e (x e)]
    exact Finset.sum_congr rfl fun e _ ↦ (hp e _).symm
  have hmem : ∀ e, π e ∈ S.map π.toEmbedding ↔ e ∈ S := fun e ↦ by
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  obtain ⟨⟨h1, h2⟩, h3⟩ := mem_fermionRegion_iff.1 hO
  refine mem_fermionRegion_iff.2 ⟨⟨fun x y hxy ↦ ?_, fun x y x' y' hx hy hxy hxy' ↦ ?_⟩,
    fun x y hxy ↦ ?_⟩
  · obtain ⟨e, he, hne⟩ := hxy
    rw [hel]
    obtain ⟨e, rfl⟩ := π.surjective e
    exact h1 _ _ ⟨e, fun h ↦ he ((hmem e).2 h), hne⟩
  · rw [hel, hel, cutExponent_map hp hr, cutExponent_map hp hr, cutExponent_map hp hr,
      cutExponent_map hp hr]
    exact h2 _ _ _ _ (fun e he ↦ hx _ ((hmem e).2 he)) (fun e he ↦ hy _ ((hmem e).2 he))
      (fun e he ↦ hxy _ fun h ↦ he ((hmem e).1 h)) fun e he ↦ hxy' _ fun h ↦ he ((hmem e).1 h)
  · rw [hel] at hxy
    rw [← hpar x, ← hpar y]
    exact h3 _ _ hxy

end Relabel

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

/-! ### The signs of the changes of the order -/

section Signs

variable {κ m V E : Type*} [Fintype V] [DecidableEq V]

/-- The sign of the change of the order is carried along by a symmetry. -/
theorem orderValue_moved {t : V → m → ℂ} (σV : Equiv.Perm V) (σE : Equiv.Perm E)
    (ht : ∀ v, t (σV v) = t v) (r r' : V ↪ ℕ) (k : E ⊕ V → κ × m) :
    orderValue t (movedRank r σV) (movedRank r' σV) k =
      orderValue t r r' (k ∘ MatterLattice.siteEquiv σV σE) := by
  have h1 : invertedPairs (movedRank r σV) (movedRank r' σV) =
      (invertedPairs r r').image (Sym2.map σV) := by
    ext q
    induction q with
    | _ v w =>
      obtain ⟨v, rfl⟩ := σV.surjective v
      obtain ⟨w, rfl⟩ := σV.surjective w
      have h2 : s(σV v, σV w) = Sym2.map σV s(v, w) := rfl
      rw [h2, Finset.mem_image]
      have h3 : (∃ a ∈ invertedPairs r r', Sym2.map σV a = Sym2.map σV s(v, w)) ↔
          s(v, w) ∈ invertedPairs r r' :=
        ⟨fun ⟨a, ha, h⟩ ↦ (Sym2.map.injective σV.injective h) ▸ ha, fun h ↦ ⟨_, h, rfl⟩⟩
      rw [h3, ← h2, mem_invertedPairs, mem_invertedPairs]
      simp [movedRank]
  rw [orderValue, orderValue, pairSignValue, pairSignValue, h1,
    Finset.prod_image fun a _ a' _ h ↦ Sym2.map.injective σV.injective h]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  induction q with
  | _ v w =>
    change controlledValue _ s(σV v, σV w) = _
    rw [controlledValue_mk, controlledValue_mk, ht, ht]
    rfl

end Signs

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {o : κ} {u : Bool → E → κ → ℝ}
  {plaq : P → Σ x : V, Λ.Path x x} {Ji m₀ : ℝ} {s : V → Bool} (r : V ↪ ℕ)
  (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
  {σV τV : Equiv.Perm V} {σE τE : Equiv.Perm E} {σP : Equiv.Perm P}

include hU

/-- The symmetry on a function. -/
theorem fockSymmetry_apply_eq (φ : ConfigL2 (E ⊕ V) (κ × Finset n))
    (x : E ⊕ V → κ × Finset n) : fockSymmetry b Λ r σV σE φ x =
      orderValue (fockSign V n) (movedRank r σV) r x *
        φ (x ∘ MatterLattice.siteEquiv σV σE) := by
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  change reorderL2 b _ Λ _ _ (movedRank r σV) r (relabelL2 (MatterLattice.siteEquiv σV σE) φ) x = _
  rw [reorderL2_apply hF.string_apply hF.mul_self hF.isAdjoint_string, relabelL2_apply]

/-- **The symmetries of the lattice are represented without a sign.** -/
theorem fockSymmetry_mul : fockSymmetry b Λ r σV σE * fockSymmetry b Λ r τV τE =
    fockSymmetry (n := n) b Λ r (σV * τV) (σE * τE) := by
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  refine ContinuousLinearMap.ext fun φ ↦ lp.ext (funext fun x ↦ ?_)
  change fockSymmetry b Λ r σV σE (fockSymmetry b Λ r τV τE φ) x = _
  rw [fockSymmetry_apply_eq r hU, fockSymmetry_apply_eq r hU, fockSymmetry_apply_eq r hU,
    ← orderValue_moved σV σE (fun _ ↦ rfl) (movedRank r τV) r x, ← mul_assoc]
  have h1 : movedRank (movedRank r τV) σV = movedRank r (σV * τV) := by
    ext v; rfl
  have h2 : (x ∘ MatterLattice.siteEquiv σV σE) ∘ MatterLattice.siteEquiv τV τE =
      x ∘ MatterLattice.siteEquiv (σV * τV) (σE * τE) := by
    funext c
    rcases c with e | v <;> rfl
  rw [h1, h2, mul_comm (orderValue _ _ _ _),
    orderValue_mul_orderValue (string_value_mul_self hF.string_apply hF.mul_self)
      (movedRank r (σV * τV)).injective (movedRank r σV).injective r.injective]

/-- The trivial symmetry. -/
theorem fockSymmetry_one : fockSymmetry (n := n) b Λ r 1 (1 : Equiv.Perm E) = 1 := by
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  refine ContinuousLinearMap.ext fun φ ↦ lp.ext (funext fun x ↦ ?_)
  rw [fockSymmetry_apply_eq r hU]
  have h1 : movedRank r 1 = r := by ext v; rfl
  have h2 := orderValue_mul_orderValue (E := E) (κ := κ) (string_value_mul_self hF.string_apply
    hF.mul_self) r.injective r.injective r.injective x
  have h3 := orderValue_mul_self (E := E) (κ := κ) (string_value_mul_self hF.string_apply
    hF.mul_self) r r x
  have h4 : x ∘ MatterLattice.siteEquiv (1 : Equiv.Perm V) (1 : Equiv.Perm E) = x := by
    funext c
    rcases c with e | v <;> rfl
  rw [h1, h4, ← h2, h3, one_mul]
  rfl

/-- The powers of a symmetry. -/
theorem fockSymmetry_pow (k : ℕ) : fockSymmetry (n := n) b Λ r σV σE ^ k =
    fockSymmetry b Λ r (σV ^ k) (σE ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, pow_zero, fockSymmetry_one r hU]
  | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih, fockSymmetry_mul r hU]

/-- **The action on the families of operators has the order of the permutations.** -/
theorem iterate_conjFamily_fockSymmetry {m : ℕ} (hV : σV ^ m = 1) (hE : σE ^ m = 1)
    (T : OpFamily (E ⊕ V) (κ × Finset n)) :
    (conjFamily (MatterLattice.siteEquiv σV σE) (fockSymmetry b Λ r σV σE))^[m] T = T := by
  have h1 : ∀ k : ℕ, (conjFamily (MatterLattice.siteEquiv σV σE) (fockSymmetry b Λ r σV σE))^[k] T =
      conjFamily (MatterLattice.siteEquiv σV σE ^ k) (fockSymmetry b Λ r σV σE ^ k) T := fun k ↦ by
    induction k with
    | zero =>
      funext X
      change T X = _ * T (X.map (1 : Equiv.Perm (E ⊕ V)).symm.toEmbedding) * star _
      have h2 : X.map (1 : Equiv.Perm (E ⊕ V)).symm.toEmbedding = X := by ext c; simp
      rw [h2, pow_zero, one_mul, star_one, mul_one]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      funext X
      have h2 : (X.map (MatterLattice.siteEquiv σV σE).symm.toEmbedding).map
          (MatterLattice.siteEquiv σV σE ^ k).symm.toEmbedding =
            X.map (MatterLattice.siteEquiv σV σE ^ (k + 1)).symm.toEmbedding := by
        ext c
        simp only [Finset.mem_map_equiv, Equiv.symm_symm]
        rw [pow_succ']
        rfl
      change fockSymmetry b Λ r σV σE * (fockSymmetry b Λ r σV σE ^ k * T _ *
        star (fockSymmetry b Λ r σV σE ^ k)) * star (fockSymmetry b Λ r σV σE) =
          fockSymmetry b Λ r σV σE ^ (k + 1) * T _ * star (fockSymmetry b Λ r σV σE ^ (k + 1))
      have h3 : ∀ A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n),
          A ^ (k + 1) = A * A ^ k := fun A ↦ pow_succ' A k
      rw [h2, h3 (fockSymmetry b Λ r σV σE), star_mul]
      simp only [mul_assoc]
  have h2 : MatterLattice.siteEquiv σV σE ^ m = 1 := by
    have h3 : ∀ k : ℕ, MatterLattice.siteEquiv σV σE ^ k =
        MatterLattice.siteEquiv (σV ^ k) (σE ^ k) := fun k ↦ by
      induction k with
      | zero => ext c; rcases c with e | v <;> rfl
      | succ k ih =>
        rw [pow_succ, ih, pow_succ, pow_succ]
        ext c; rcases c with e | v <;> rfl
    rw [h3, hV, hE]
    ext c; rcases c with e | v <;> rfl
  have h3 := h1 0
  rw [h1, h2, fockSymmetry_pow r hU, hV, hE, fockSymmetry_one r hU]
  rw [pow_zero, pow_zero] at h3
  exact h3.symm

/-! ### The local operators -/

omit hU in
/-- An operator on `ℓ²` that multiplies the basis states by numbers. -/
theorem idleOp_apply (c : E ⊕ V) (φ : ConfigL2 (E ⊕ V) (κ × Finset n))
    (x : E ⊕ V → κ × Finset n) : idleOp b o c φ x = idleValue o ∅ c x * φ x := by
  obtain ⟨h1, h2⟩ := isAdjoint_idleSign (b := b) (bm := FermionFock.basis n) (V := V) (E := E) o ∅ c
  exact extendL2_apply_of_eigen (isL2Bounded_of_mem_isometrySubmonoid
    (h1.mem_isometrySubmonoid h2)) (idleSign_basis o ∅ c) φ x

omit hU in
/-- The permutation of the sites, with the order carried along. -/
theorem relabelL2_conj_mem_evenNet (σV : Equiv.Perm V) (σE : Equiv.Perm E)
    {X : Finset (E ⊕ V)}
    {A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hA : A ∈ (evenNet (E := E) κ (fockSign V n) ∅ r).region X) :
    relabelL2 (MatterLattice.siteEquiv σV σE) * A * relabelL2 (MatterLattice.siteEquiv σV σE).symm ∈
      (evenNet (E := E) κ (fockSign V n) ∅ (movedRank r σV)).region
        (X.map (MatterLattice.siteEquiv σV σE).toEmbedding) := by
  have h1 : ∀ c a, vertexParity (E := E) (κ := κ) (fockSign V n) ∅ (MatterLattice.siteEquiv σV σE c)
      a = vertexParity (E := E) (κ := κ) (fockSign V n) ∅ c a := fun c a ↦ by
    rcases c with e | v <;> rfl
  have h2 : ∀ c c', rankRel E (movedRank r σV) (MatterLattice.siteEquiv σV σE c)
      (MatterLattice.siteEquiv σV σE c') ↔ rankRel E r c c' := fun c c' ↦ by
    rcases c with e | v <;> rcases c' with e' | v'
    · exact Iff.rfl
    · exact Iff.rfl
    · exact Iff.rfl
    · change movedRank r σV (σV v) < movedRank r σV (σV v') ↔ r v < r v'
      simp [movedRank]
  exact relabelL2_conj_mem_fermionRegion h1 h2 hA

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))

include hl hr

/-- **A symmetry of the lattice permutes the symmetries of the local operators.** -/
theorem exists_freeSymmetries_mul (h : MatterLattice.IsLatticeSymmetry Λ plaq σV σE σP)
    {U : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hU' : U ∈ freeSymmetries b Λ o) : ∃ U' ∈ freeSymmetries b Λ o,
      U * fockSymmetry b Λ r σV σE = fockSymmetry b Λ r σV σE * U' := by
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  rcases hU' with (rfl | ⟨g, rfl⟩ | ⟨c, rfl⟩) | ⟨ζ, hζ, rfl⟩
  · exact ⟨1, .inl (.inl rfl), by rw [one_mul, mul_one]⟩
  · refine ⟨_, .inl (.inr (.inl ⟨g ∘ σV, rfl⟩)), ContinuousLinearMap.ext fun φ ↦ ?_⟩
    have h6 := isL2Bounded_reorderSign (b := b) (Λ := Λ)
      (matter := fun _ : V ↦ FermionFock.matter D) hF.mul_self hF.isAdjoint_string
      (movedRank r σV) r
    have h7 := isL2Bounded_gauge (Λ := Λ) (matter := fun _ : V ↦ FermionFock.matter D) hl hr
      hF.unitary g
    have h8 : gaugeL2 b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) g *
        reorderL2 b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D)
          (fun _ ↦ FermionFock.parity) (movedRank r σV) r =
        reorderL2 b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D)
          (fun _ ↦ FermionFock.parity) (movedRank r σV) r *
          gaugeL2 b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) g := by
      change extendL2 _ _ * extendL2 _ _ = extendL2 _ _ * extendL2 _ _
      rw [← extendL2_mul zero_le_one h7 h6, ← extendL2_mul zero_le_one h6 h7]
      exact congrArg _ ((siteSystem b (FermionFock.basis n) Λ
        fun _ : V ↦ FermionFock.matter D).commute_reorderSign_gauge hF.string _ r g).eq.symm
    have h9 := DFunLike.congr_fun h8 (relabelL2 (MatterLattice.siteEquiv σV σE) φ)
    have h10 := h.relabelL2_gaugeL2 (bm := FermionFock.basis n)
      (matter := fun _ : V ↦ FermionFock.matter D) (fun _ ↦ rfl) hl hr hF.unitary g φ
    refine Eq.trans h9 ?_
    exact congrArg (reorderL2 b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D)
      (fun _ ↦ FermionFock.parity) (movedRank r σV) r) h10.symm
  · refine ⟨_, .inl (.inr (.inr ⟨(MatterLattice.siteEquiv σV σE).symm c, rfl⟩)),
      ContinuousLinearMap.ext fun φ ↦ lp.ext (funext fun x ↦ ?_)⟩
    change idleOp b o c (fockSymmetry b Λ r σV σE φ) x =
      fockSymmetry b Λ r σV σE (idleOp b o _ φ) x
    rw [idleOp_apply, fockSymmetry_apply_eq r hU, fockSymmetry_apply_eq r hU, idleOp_apply]
    have h1 : idleValue o ∅ ((MatterLattice.siteEquiv σV σE).symm c)
        (x ∘ MatterLattice.siteEquiv σV σE) = idleValue o ∅ c x := by
      obtain ⟨c, rfl⟩ := (MatterLattice.siteEquiv σV σE).surjective c
      rw [Equiv.symm_apply_apply]
      rcases c with e | v <;> rfl
    rw [h1]
    ring
  · refine ⟨_, .inr ⟨ζ, hζ, rfl⟩, ContinuousLinearMap.ext fun φ ↦ lp.ext (funext fun x ↦ ?_)⟩
    change numberPhase b Λ ζ (fockSymmetry b Λ r σV σE φ) x =
      fockSymmetry b Λ r σV σE (numberPhase b Λ ζ φ) x
    rw [numberPhase_apply hl hζ, fockSymmetry_apply_eq r hU, fockSymmetry_apply_eq r hU,
      numberPhase_apply hl hζ]
    have h1 : fermionCount (x ∘ MatterLattice.siteEquiv σV σE) = fermionCount x :=
      Equiv.sum_comp σV fun v ↦ (x (.inr v)).2.card
    rw [h1]
    ring

omit hl hr in
/-- The symmetry on an operator: the permutation of the sites, and then the change of the order. -/
theorem fockSymmetry_conj_eq
    (A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)) :
    fockSymmetry b Λ r σV σE * A * star (fockSymmetry b Λ r σV σE) =
      reorderL2 b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D)
          (fun _ ↦ FermionFock.parity) (movedRank r σV) r *
        (relabelL2 (MatterLattice.siteEquiv σV σE) * A *
          relabelL2 (MatterLattice.siteEquiv σV σE).symm) *
        reorderL2 b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D)
          (fun _ ↦ FermionFock.parity) (movedRank r σV) r := by
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  have hW1 := (Unitary.mem_iff.1 (fockSymmetry_mem_unitary (b := b) (Λ := Λ) (σV := σV)
    (σE := σE) (n := n) r hU)).1
  have hRR : reorderL2 b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D)
        (fun _ ↦ FermionFock.parity) (movedRank r σV) r *
      reorderL2 b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D)
        (fun _ ↦ FermionFock.parity) (movedRank r σV) r = 1 := ContinuousLinearMap.ext fun φ ↦
    reorderL2_reorderL2 hF.string_apply hF.mul_self hF.isAdjoint_string _ _ φ
  have hWR : fockSymmetry b Λ r σV σE = reorderL2 b (FermionFock.basis n) Λ
      (fun _ : V ↦ FermionFock.matter D) (fun _ ↦ FermionFock.parity) (movedRank r σV) r *
        relabelL2 (MatterLattice.siteEquiv σV σE) := rfl
  generalize fockSymmetry b Λ r σV σE = W at hW1 hWR ⊢
  generalize reorderL2 b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D)
    (fun _ ↦ FermionFock.parity) (movedRank r σV) r = R at hRR hWR ⊢
  have hQQ := relabelL2_mul_symm (κ := κ × Finset n) (MatterLattice.siteEquiv σV σE)
  generalize MatterLattice.siteEquiv σV σE = π at hQQ hWR ⊢
  have hstar : star W = relabelL2 π.symm * R := by
    calc star W = star W * (W * (relabelL2 π.symm * R)) := by
          rw [hWR, mul_assoc R, ← mul_assoc (relabelL2 π), hQQ, one_mul, hRR, mul_one]
      _ = _ := by rw [← mul_assoc, hW1, one_mul]
  rw [hstar, hWR]
  simp only [mul_assoc]

omit hl hr in
/-- The symmetry carries the even operators on `X` to those on `π X`. -/
theorem fockSymmetry_conj_mem_evenNet {X : Finset (E ⊕ V)}
    {A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hA : A ∈ (evenNet (E := E) κ (fockSign V n) ∅ r).region X) :
    fockSymmetry b Λ r σV σE * A * star (fockSymmetry b Λ r σV σE) ∈
      (evenNet (E := E) κ (fockSign V n) ∅ r).region
        (X.map (MatterLattice.siteEquiv σV σE).toEmbedding) := by
  have hF := MatterLattice.isFermionMatter_fock_lattice (V := V) hU
  have h1 := relabelL2_conj_mem_evenNet r σV σE hA
  rw [fockSymmetry_conj_eq r hU]
  generalize relabelL2 (MatterLattice.siteEquiv σV σE) * A *
    relabelL2 (MatterLattice.siteEquiv σV σE).symm = A' at h1 ⊢
  exact reorderL2_conj_mem_evenNet (b := b) (Λ := Λ) hF ∅ (movedRank r σV) r h1

/-- **A symmetry of the lattice carries the local operators on `X` to those on `π X`.** -/
theorem fockSymmetry_conj_mem_freeSpace (h : MatterLattice.IsLatticeSymmetry Λ plaq σV σE σP)
    {X : Finset (E ⊕ V)}
    {A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hA : A ∈ freeSpace b Λ o u Ji m₀ s r X) :
    fockSymmetry b Λ r σV σE * A * star (fockSymmetry b Λ r σV σE) ∈
      freeSpace b Λ o u Ji m₀ s r (X.map (MatterLattice.siteEquiv σV σE).toEmbedding) := by
  obtain ⟨hA1, hA2⟩ := (mem_freeSpace r).1 hA
  refine (mem_freeSpace r).2 ⟨?_, fun U hU' ↦ ?_⟩
  · exact fockSymmetry_conj_mem_evenNet r hU hA1
  · obtain ⟨U', hU'', h1⟩ := exists_freeSymmetries_mul r hU hl hr h hU'
    have hA3 := hA2 U' hU''
    obtain ⟨hW1, hW2⟩ := Unitary.mem_iff.1 (fockSymmetry_mem_unitary (b := b) (Λ := Λ) (σV := σV)
      (σE := σE) (n := n) r hU)
    generalize fockSymmetry b Λ r σV σE = W at h1 hW1 hW2 ⊢
    have h2 : star W * U = U' * star W := by
      calc star W * U = star W * (U * W) * star W := by
            rw [mul_assoc (star W), mul_assoc U, hW2, mul_one]
        _ = _ := by rw [h1, ← mul_assoc (star W), hW1, one_mul]
    change U * (W * A * star W) = W * A * star W * U
    calc U * (W * A * star W) = U * W * A * star W := by simp only [mul_assoc]
      _ = W * (U' * A) * star W := by rw [h1]; simp only [mul_assoc]
      _ = W * (A * U') * star W := by rw [hA3.eq]
      _ = W * A * (U' * star W) := by simp only [mul_assoc]
      _ = _ := by rw [← h2]; simp only [mul_assoc]

end MatterSites

end YangMills

end LGT

end
