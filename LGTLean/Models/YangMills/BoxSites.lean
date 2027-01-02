/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.FermionTerms
import LGTLean.Realization.MirrorHalf
import LGTLean.Reduction.SiteProductSymmetry

/-!
# The terms of a lattice gauge theory below an energy cutoff

The states of a lattice gauge theory with fermions are functions on the configurations
`E ⊕ V → κ × Finset n`, where one factor of every site is idle. The configurations whose idle
factors are in the idle state and whose links have an electric energy of at most `r` are the pairs
of occupied modes at the vertices and basis states of the links
(`LGT.YangMills.MatterSites.boxSites`). The matrix of an operator between them is
`LGT.YangMills.MatterSites.siteBox`.

It is computed for the operators of one link or one vertex (`siteBox_linkAlg`, `siteBox_matterAlg`)
and for a product of two fermionic operators and a link operator (`siteBox_hop`), and it is
multiplicative as long as the second operator does not leave the cutoff at a state that the first
one brings back (`siteBox_mul`). This gives the matrices of the
hopping terms (`siteBox_fermionHopping_forward`, `siteBox_fermionHopping_backward`) and of the
Wilson lines along paths that visit no link twice (`siteBox_wilsonLine`).
-/

open ManyBody Matrix LGT.RepFunctions LGT.FermionFock LGT.LocalCutoff
open scoped Kronecker TensorProduct

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

variable {n κ V E : Type*}

/-- **The configurations below the cutoff**, with the idle factors in the idle state. -/
def boxSites (V E n : Type*) (o : κ) (ev : κ → ℝ) (r : ℝ) :
    (V → Finset n) × (E → {k // ev k ≤ r}) ↪ (E ⊕ V → κ × Finset n) where
  toFun x := Sum.elim (fun e ↦ (x.2 e, ∅)) fun v ↦ (o, x.1 v)
  inj' x y h := by
    refine Prod.ext (funext fun v ↦ ?_) (funext fun e ↦ Subtype.ext ?_)
    · exact congrArg Prod.snd (congrFun h (.inr v))
    · exact congrArg Prod.fst (congrFun h (.inl e))

/-- **The matrix of an operator below the cutoff.** -/
def siteBox (o : κ) (ev : κ → ℝ) (r : ℝ) (X : Module.End ℂ ((E ⊕ V → κ × Finset n) →₀ ℂ)) :
    Matrix ((V → Finset n) × (E → {k // ev k ≤ r})) ((V → Finset n) × (E → {k // ev k ≤ r})) ℂ :=
  Matrix.of fun x y ↦ (configBasisL2 (E ⊕ V) (κ × Finset n)).repr
    (X (configBasisL2 (E ⊕ V) (κ × Finset n) (boxSites V E n o ev r y))) (boxSites V E n o ev r x)

variable {o : κ} {ev : κ → ℝ} {r : ℝ}

@[simp]
theorem boxSites_inl (x : (V → Finset n) × (E → {k // ev k ≤ r})) (e : E) :
    boxSites V E n o ev r x (.inl e) = (↑(x.2 e), ∅) := rfl

@[simp]
theorem boxSites_inr (x : (V → Finset n) × (E → {k // ev k ≤ r})) (v : V) :
    boxSites V E n o ev r x (.inr v) = (o, x.1 v) := rfl

theorem siteBox_apply (X : Module.End ℂ ((E ⊕ V → κ × Finset n) →₀ ℂ)) (x y) :
    siteBox (V := V) (E := E) o ev r X x y = (configBasisL2 (E ⊕ V) (κ × Finset n)).repr
      (X (configBasisL2 (E ⊕ V) (κ × Finset n) (boxSites V E n o ev r y)))
        (boxSites V E n o ev r x) := rfl

theorem siteBox_add (X Y : Module.End ℂ ((E ⊕ V → κ × Finset n) →₀ ℂ)) :
    siteBox o ev r (X + Y) = siteBox o ev r X + siteBox o ev r Y := by
  ext x y
  simp [siteBox_apply]

theorem siteBox_smul (c : ℂ) (X : Module.End ℂ ((E ⊕ V → κ × Finset n) →₀ ℂ)) :
    siteBox o ev r (c • X) = c • siteBox o ev r X := by
  ext x y
  simp [siteBox_apply]

theorem siteBox_sum {ι : Type*} (s : Finset ι)
    (X : ι → Module.End ℂ ((E ⊕ V → κ × Finset n) →₀ ℂ)) :
    siteBox o ev r (∑ i ∈ s, X i) = ∑ i ∈ s, siteBox o ev r (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext x y
    simp [siteBox_apply]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, siteBox_add, ih]

variable [Fintype V] [Fintype E] [Fintype n]

/-- **The matrix of a product**, if no intermediate state leaves the cutoff. -/
theorem siteBox_mul [DecidableEq V] [DecidableEq E] [Fintype {k // ev k ≤ r}]
    {X Y : Module.End ℂ ((E ⊕ V → κ × Finset n) →₀ ℂ)}
    (h : ∀ x y z, (configBasisL2 (E ⊕ V) (κ × Finset n)).repr
        (X (configBasisL2 (E ⊕ V) (κ × Finset n) z)) (boxSites V E n o ev r x) ≠ 0 →
      (configBasisL2 (E ⊕ V) (κ × Finset n)).repr
        (Y (configBasisL2 (E ⊕ V) (κ × Finset n) (boxSites V E n o ev r y))) z ≠ 0 →
      z ∈ Set.range (boxSites V E n o ev r)) :
    siteBox o ev r (X * Y) = siteBox o ev r X * siteBox o ev r Y := by
  classical
  ext x y
  set c := configBasisL2 (E ⊕ V) (κ × Finset n) with hc
  have h1 := repr_apply_apply_eq_sum c X Y (boxSites V E n o ev r x) (boxSites V E n o ev r y)
    (s := (c.repr (Y (c (boxSites V E n o ev r y)))).support ∪
      Finset.univ.map (boxSites V E n o ev r)) fun z hz ↦
        Finset.mem_union_left _ (Finsupp.mem_support_iff.2 hz)
  rw [siteBox_apply, mul_apply_eq_comp, h1, Matrix.mul_apply,
    ← Finset.sum_subset (Finset.subset_union_right (s₁ := (c.repr (Y (c _))).support)) ?_,
    Finset.sum_map]
  · rfl
  · intro z _ hz
    by_contra h0
    obtain ⟨a, ha⟩ := h x y z (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)
    exact hz (Finset.mem_map.2 ⟨a, Finset.mem_univ a, ha⟩)

variable [LinearOrder n] {G : Type*} [Group G] {D : G →* Matrix n n ℂ} [DecidableEq κ]
  {b : Module.Basis κ ℂ (Space D)}

/-- The factors of an operator that acts on the links by `L` and on the vertices by `M`. -/
def siteFactors (L : E → Module.End ℂ (Space D)) (M : V → Module.End ℂ (Fock n)) :
    E ⊕ V → Module.End ℂ (Space D ⊗[ℂ] Fock n) :=
  Sum.elim (fun e ↦ (L e).rTensor (Fock n)) fun v ↦ (M v).lTensor (Space D)

omit [DecidableEq κ] in
/-- **The matrix of a product over the sites.** -/
theorem siteBox_of_isSiteProduct {X : Module.End ℂ ((E ⊕ V → κ × Finset n) →₀ ℂ)}
    {L : E → Module.End ℂ (Space D)} {M : V → Module.End ℂ (Fock n)}
    (h : IsSiteProduct (b.tensorProduct (basis n)) X (siteFactors L M)) :
    siteBox o ev r X = piKronecker (fun v ↦ fockMatrix (M v)) ⊗ₖ
      piKronecker fun e ↦ boxMatrix b (ev · ≤ r) (L e) := by
  ext x y
  rw [siteBox_apply, h, Fintype.prod_sum_type, kroneckerMap_apply, piKronecker_apply,
    piKronecker_apply, mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun v _ ↦ ?_
    change (b.tensorProduct (basis n)).repr ((M v).lTensor (Space D)
      (b.tensorProduct (basis n) (o, y.1 v))) (o, x.1 v) = _
    rw [Module.Basis.tensorProduct_apply, LinearMap.lTensor_tmul,
      Module.Basis.tensorProduct_repr_tmul_apply, b.repr_self, Finsupp.single_eq_same,
      fockMatrix_apply]
    simp
  · refine Finset.prod_congr rfl fun e _ ↦ ?_
    change (b.tensorProduct (basis n)).repr ((L e).rTensor (Fock n)
      (b.tensorProduct (basis n) (↑(y.2 e), ∅))) (↑(x.2 e), ∅) = _
    rw [Module.Basis.tensorProduct_apply, LinearMap.rTensor_tmul,
      Module.Basis.tensorProduct_repr_tmul_apply, (basis n).repr_self, Finsupp.single_eq_same,
      boxMatrix_apply]
    simp

/-! ### The generators -/

omit [Fintype V] [Fintype E] [DecidableEq κ] in
theorem siteFactors_mul (L L' : E → Module.End ℂ (Space D)) (M M' : V → Module.End ℂ (Fock n)) :
    siteFactors L M * siteFactors L' M' = siteFactors (L * L') (M * M') := by
  funext s
  rcases s with e | v
  · exact (LinearMap.rTensor_mul _ _ _).symm
  · exact (LinearMap.lTensor_mul _ _ _).symm

omit [DecidableEq κ] in
theorem isSiteProduct_linkAlg [DecidableEq V] [DecidableEq E] (e : E)
    (A : Module.End ℂ (Space D)) :
    IsSiteProduct (b.tensorProduct (basis n)) (linkAlg V b (basis n) e A)
      (siteFactors (Pi.mulSingle e A) 1) := by
  have h := IsSiteProduct.siteAction (B := b.tensorProduct (basis n)) (𝔼 := E ⊕ V) (.inl e)
    (A.rTensor (Fock n))
  have hf : siteFactors (Pi.mulSingle e A) 1 =
      Pi.mulSingle (.inl e : E ⊕ V) (A.rTensor (Fock n)) := by
    funext s
    rcases s with e' | v
    · by_cases he : e' = e
      · subst he
        simp [siteFactors]
      · rw [Pi.mulSingle_eq_of_ne (by simpa using he)]
        simp only [siteFactors, Sum.elim_inl, Pi.mulSingle_eq_of_ne he]
        exact LinearMap.rTensor_id _ _
    · rw [Pi.mulSingle_eq_of_ne (by simp)]
      exact LinearMap.lTensor_id _ _
  rw [hf]
  exact h

omit [DecidableEq κ] in
theorem isSiteProduct_matterAlg [DecidableEq V] [DecidableEq E] (v : V)
    (A : Module.End ℂ (Fock n)) :
    IsSiteProduct (b.tensorProduct (basis n)) (matterAlg E b (basis n) v A)
      (siteFactors 1 (Pi.mulSingle v A)) := by
  have h := IsSiteProduct.siteAction (B := b.tensorProduct (basis n)) (𝔼 := E ⊕ V) (.inr v)
    (A.lTensor (Space D))
  have hf : siteFactors 1 (Pi.mulSingle v A) =
      Pi.mulSingle (.inr v : E ⊕ V) (A.lTensor (Space D)) := by
    funext s
    rcases s with e | v'
    · rw [Pi.mulSingle_eq_of_ne (by simp)]
      exact LinearMap.rTensor_id _ _
    · by_cases he : v' = v
      · subst he
        simp [siteFactors]
      · rw [Pi.mulSingle_eq_of_ne (by simpa using he)]
        simp only [siteFactors, Sum.elim_inr, Pi.mulSingle_eq_of_ne he]
        exact LinearMap.lTensor_id _ _
  rw [hf]
  exact h

/-- **An operator of a link.** -/
theorem siteBox_linkAlg [DecidableEq V] [DecidableEq E] (e : E) (A : Module.End ℂ (Space D)) :
    siteBox o ev r (linkAlg V b (basis n) e A) =
      linkPart (V := V) (n := n) ev r e (boxMatrix b (ev · ≤ r) A) := by
  rw [siteBox_of_isSiteProduct (isSiteProduct_linkAlg e A), linkPart]
  congr 1
  · simp only [Pi.one_apply, map_one, piKronecker_one]
  · refine congrArg _ (funext fun e' ↦ ?_)
    split_ifs with he
    · rw [he, Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne he, boxMatrix_one]

/-- **An operator of a vertex.** -/
theorem siteBox_matterAlg [DecidableEq V] [DecidableEq E] (v : V) (A : Module.End ℂ (Fock n)) :
    siteBox o ev r (matterAlg E b (basis n) v A) = vertexPart ev r (siteMatrix v A) := by
  rw [siteBox_of_isSiteProduct (isSiteProduct_matterAlg v A), vertexPart, siteMatrix]
  congr 1
  · refine congrArg _ (funext fun u ↦ ?_)
    rw [Pi.mulSingle_apply]
  · simp only [Pi.one_apply, boxMatrix_one, piKronecker_one]

section Fermions

variable [DecidableEq V] [DecidableEq E] {Λ : Lattice V E} (rk : V ↪ ℕ)

local notation "𝐒" => siteSystem b (basis n) Λ (fun _ : V ↦ matter D)

omit [DecidableEq κ] in
/-- The Jordan–Wigner string of a vertex. -/
theorem isSiteProduct_jwString (v : V) :
    letI := rankOrder rk
    IsSiteProduct (b.tensorProduct (basis n)) ((𝐒).jwString (fun _ ↦ parity) v)
      (siteFactors 1 fun u ↦ if rk u < rk v then parity else 1) := by
  let := rankOrder rk
  refine IsSiteProduct.noncommProd (B := b.tensorProduct (basis n)) Sum.inr Sum.inr_injective
    (fun _ ↦ (parity : Module.End ℂ (Fock n)).lTensor (Space D))
    (fun u ↦ (𝐒).matterEmb u parity) (fun _ ↦ rfl) _
    (fun _ _ _ _ h ↦ (𝐒).matter_commute h _ _) _ (fun u hu ↦ ?_) fun s hs ↦ ?_
  · have h1 : rk u < rk v := (Finset.mem_filter.1 hu).2
    simp only [siteFactors, Sum.elim_inr, h1, ite_true]
  · rcases s with e | u
    · exact LinearMap.rTensor_id _ _
    · have h1 : ¬ rk u < rk v := fun h1 ↦
        hs u (Finset.mem_filter.2 ⟨Finset.mem_univ u, h1⟩) rfl
      simp only [siteFactors, Sum.elim_inr, h1, ite_false]
      exact LinearMap.lTensor_id _ _

/-- The factors of an operator of a vertex with its string. -/
def stringFactors (v : V) (A : Module.End ℂ (Fock n)) : V → Module.End ℂ (Fock n) :=
  fun u ↦ if u = v then A else if rk u < rk v then parity else 1

omit [DecidableEq κ] in
theorem isSiteProduct_jwString_mul (v : V) (A : Module.End ℂ (Fock n)) :
    letI := rankOrder rk
    IsSiteProduct (b.tensorProduct (basis n))
      ((𝐒).jwString (fun _ ↦ parity) v * matterAlg E b (basis n) v A)
      (siteFactors 1 (stringFactors rk v A)) := by
  let := rankOrder rk
  have h := (isSiteProduct_jwString (b := b) (Λ := Λ) rk v).mul
    (isSiteProduct_matterAlg (E := E) (b := b) v A)
  rw [siteFactors_mul, one_mul] at h
  convert h using 2
  funext u
  rw [stringFactors, Pi.mul_apply, Pi.mulSingle_apply]
  by_cases hu : u = v
  · subst hu
    simp
  · simp [hu]

/-- The matrix of a hopping term. -/
theorem siteBox_hop (v w : V) (e : E) (A B : Module.End ℂ (Fock n)) (U : Module.End ℂ (Space D)) :
    letI := rankOrder rk
    siteBox o ev r (((𝐒).jwString (fun _ ↦ parity) v * matterAlg E b (basis n) v A) *
        (linkAlg V b (basis n) e U *
          ((𝐒).jwString (fun _ ↦ parity) w * matterAlg E b (basis n) w B))) =
      (stringMatrix rk v A * stringMatrix rk w B) ⊗ₖ
        piKronecker fun e' ↦ if e' = e then boxMatrix b (ev · ≤ r) U else 1 := by
  let := rankOrder rk
  have h := (isSiteProduct_jwString_mul (b := b) (Λ := Λ) rk v A).mul
    ((isSiteProduct_linkAlg (V := V) (b := b) e U).mul
      (isSiteProduct_jwString_mul (b := b) (Λ := Λ) rk w B))
  rw [siteFactors_mul, siteFactors_mul, one_mul, mul_one, one_mul] at h
  rw [siteBox_of_isSiteProduct h, stringMatrix, stringMatrix, piKronecker_mul]
  congr 1
  · refine congrArg _ (funext fun u ↦ ?_)
    rw [← map_mul]
    rfl
  · refine congrArg _ (funext fun e' ↦ ?_)
    split_ifs with he
    · rw [he, Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne he, boxMatrix_one]

/-- **The hopping term** `ψ†_x U_e ψ_y` below the cutoff. -/
theorem siteBox_fermionHopping_forward (e : E) :
    letI := rankOrder rk
    siteBox o ev r ((𝐒).fermionHopping (fun _ ↦ parity) (.forward e (.nil _))) =
      ∑ i, ∑ j, (stringMatrix rk (Λ.src e) (cdag i) * stringMatrix rk (Λ.dst e) (c j)) ⊗ₖ
        piKronecker fun e' ↦ if e' = e then boxMatrix b (ev · ≤ r) (linkU D i j) else 1 := by
  let := rankOrder rk
  have h : (𝐒).fermionHopping (fun _ ↦ parity) (.forward e (.nil _)) =
      ∑ i, ∑ j, ((𝐒).jwString (fun _ ↦ parity) (Λ.src e) *
        matterAlg E b (basis n) (Λ.src e) (cdag i)) * (linkAlg V b (basis n) e (linkU D i j) *
          ((𝐒).jwString (fun _ ↦ parity) (Λ.dst e) *
            matterAlg E b (basis n) (Λ.dst e) (c j))) := by
    rw [GaugeSystem.fermionHopping, GaugeSystem.wilsonLine_forward, GaugeSystem.wilsonLine_nil,
      mul_one]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  rw [h, siteBox_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [siteBox_sum]
  exact Finset.sum_congr rfl fun j _ ↦ siteBox_hop rk _ _ _ _ _ _

/-- **The hopping term** `ψ†_y U_e† ψ_x` below the cutoff. -/
theorem siteBox_fermionHopping_backward (e : E) :
    letI := rankOrder rk
    siteBox o ev r ((𝐒).fermionHopping (fun _ ↦ parity) (.backward e (.nil _))) =
      ∑ i, ∑ j, (stringMatrix rk (Λ.dst e) (cdag i) * stringMatrix rk (Λ.src e) (c j)) ⊗ₖ
        piKronecker fun e' ↦ if e' = e then boxMatrix b (ev · ≤ r) (linkUrev D i j) else 1 := by
  let := rankOrder rk
  have h : (𝐒).fermionHopping (fun _ ↦ parity) (.backward e (.nil _)) =
      ∑ i, ∑ j, ((𝐒).jwString (fun _ ↦ parity) (Λ.dst e) *
        matterAlg E b (basis n) (Λ.dst e) (cdag i)) * (linkAlg V b (basis n) e (linkUrev D i j) *
          ((𝐒).jwString (fun _ ↦ parity) (Λ.src e) *
            matterAlg E b (basis n) (Λ.src e) (c j))) := by
    rw [GaugeSystem.fermionHopping, GaugeSystem.wilsonLine_backward, GaugeSystem.wilsonLine_nil,
      mul_one]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  rw [h, siteBox_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [siteBox_sum]
  exact Finset.sum_congr rfl fun j _ ↦ siteBox_hop rk _ _ _ _ _ _

/-! ### Wilson lines -/

omit [DecidableEq κ] [Fintype V] [Fintype E] in
/-- An operator of a link changes the state of this link only. -/
theorem eq_of_repr_linkAlg_ne_zero {e : E} {A : Module.End ℂ (Space D)}
    {x y : E ⊕ V → κ × Finset n} (h : (configBasisL2 (E ⊕ V) (κ × Finset n)).repr
      (linkAlg V b (basis n) e A (configBasisL2 (E ⊕ V) (κ × Finset n) y)) x ≠ 0)
    {s : E ⊕ V} (hs : s ≠ .inl e) : x s = y s := by
  classical
  have h1 := (isFactorAction_siteAction (b.tensorProduct (basis n)) (𝔼 := E ⊕ V)
    (.inl e)).repr_apply (A.rTensor (Fock n)) y x
  by_contra hne
  refine h (h1.trans (ite_eq_right fun h2 ↦ hne ?_))
  rw [h2, Function.update_of_ne hs]

omit [DecidableEq κ] [Fintype V] [Fintype E] in
/-- A Wilson line does not change the states of the other links. -/
theorem eq_of_repr_wilsonLine_ne_zero {v w : V} (p : Λ.Path v w) {e : E}
    (he : e ∉ p.steps.map Prod.fst) : ∀ {i j : n} {x y : E ⊕ V → κ × Finset n},
    (configBasisL2 (E ⊕ V) (κ × Finset n)).repr
      ((𝐒).wilsonLine p i j (configBasisL2 (E ⊕ V) (κ × Finset n) y)) x ≠ 0 →
        x (.inl e) = y (.inl e) := by
  classical
  have hstep : ∀ (e' : E) (A : n → n → Module.End ℂ (Space D))
      (W : Matrix n n (Module.End ℂ ((E ⊕ V → κ × Finset n) →₀ ℂ))), e ≠ e' →
      (∀ (i j : n) (x y : E ⊕ V → κ × Finset n), (configBasisL2 (E ⊕ V) (κ × Finset n)).repr
        (W i j (configBasisL2 (E ⊕ V) (κ × Finset n) y)) x ≠ 0 → x (.inl e) = y (.inl e)) →
      ∀ (i j : n) (x y : E ⊕ V → κ × Finset n), (configBasisL2 (E ⊕ V) (κ × Finset n)).repr
        ((∑ k, linkAlg V b (basis n) e' (A i k) * W k j)
          (configBasisL2 (E ⊕ V) (κ × Finset n) y)) x ≠ 0 → x (.inl e) = y (.inl e) := by
    intro e' A W hne hW i j x y h
    rw [LinearMap.sum_apply, map_sum, Finsupp.finsetSum_apply] at h
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [mul_apply_eq_comp, repr_apply_apply_eq_sum _ _ _ x y
      (s := ((configBasisL2 (E ⊕ V) (κ × Finset n)).repr
        (W k j (configBasisL2 (E ⊕ V) (κ × Finset n) y))).support)
      fun z hz ↦ Finsupp.mem_support_iff.2 hz] at hk
    obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    exact (eq_of_repr_linkAlg_ne_zero (left_ne_zero_of_mul hz) (by simpa using hne)).trans
      (hW _ _ _ _ (right_ne_zero_of_mul hz))
  induction p with
  | nil v =>
    intro i j x y h
    change (configBasisL2 (E ⊕ V) (κ × Finset n)).repr
      ((1 : Matrix n n (Module.End ℂ ((E ⊕ V → κ × Finset n) →₀ ℂ))) i j _) x ≠ 0 at h
    by_cases hij : i = j
    · rw [hij, Matrix.one_apply_eq, one_apply_eq_self, Module.Basis.repr_self] at h
      by_contra hne
      exact h (Finsupp.single_eq_of_ne fun h1 ↦ hne (by rw [h1]))
    · rw [Matrix.one_apply_ne hij] at h
      simp at h
  | forward e' p ih =>
    rw [Lattice.Path.steps, List.map_cons, List.mem_cons, not_or] at he
    exact fun {i j x y} h ↦ hstep e' (linkU D) ((𝐒).wilsonLine p) he.1
      (fun i j x y h ↦ ih he.2 h) i j x y h
  | backward e' p ih =>
    rw [Lattice.Path.steps, List.map_cons, List.mem_cons, not_or] at he
    exact fun {i j x y} h ↦ hstep e' (linkUrev D) ((𝐒).wilsonLine p) he.1
      (fun i j x y h ↦ ih he.2 h) i j x y h

variable [Fintype {k // ev k ≤ r}]

variable (b ev r) in
/-- **The Wilson line of the restricted link variables.** -/
def boxLine : ∀ {v w : V}, Λ.Path v w →
    Matrix n n (Matrix ((V → Finset n) × (E → {k // ev k ≤ r}))
      ((V → Finset n) × (E → {k // ev k ≤ r})) ℂ)
  | _, _, .nil _ => fun i j ↦ if i = j then 1 else 0
  | _, _, .forward e p => fun i j ↦
      ∑ k, linkPart ev r e (boxMatrix b (ev · ≤ r) (linkU D i k)) * boxLine p k j
  | _, _, .backward e p => fun i j ↦
      ∑ k, linkPart ev r e (boxMatrix b (ev · ≤ r) (linkUrev D i k)) * boxLine p k j

/-- **The Wilson line of a path that visits no link twice**, below the cutoff. -/
theorem siteBox_wilsonLine {v w : V} (p : Λ.Path v w)
    (hp : (p.steps.map Prod.fst).Nodup) (i j : n) :
    siteBox o ev r ((𝐒).wilsonLine p i j) = boxLine ev r b p i j := by
  classical
  have hstep : ∀ (e : E) (A : n → n → Module.End ℂ (Space D)) {v w : V} (p : Λ.Path v w),
      e ∉ p.steps.map Prod.fst → (∀ i j, siteBox o ev r ((𝐒).wilsonLine p i j) =
        boxLine ev r b p i j) → ∀ i j, siteBox o ev r
          (∑ k, linkAlg V b (basis n) e (A i k) * (𝐒).wilsonLine p k j) =
            ∑ k, linkPart ev r e (boxMatrix b (ev · ≤ r) (A i k)) * boxLine ev r b p k j := by
    intro e A v w p he ih i j
    rw [siteBox_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← ih, ← siteBox_linkAlg (o := o)]
    refine siteBox_mul fun x y z hz hz' ↦ ⟨(x.1, fun e' ↦ if e' = e then y.2 e' else x.2 e'), ?_⟩
    funext s
    by_cases hs : s = .inl e
    · subst hs
      rw [eq_of_repr_wilsonLine_ne_zero p he hz']
      simp
    · rw [← eq_of_repr_linkAlg_ne_zero hz hs]
      rcases s with e' | v'
      · have he' : e' ≠ e := fun h0 ↦ hs (by rw [h0])
        simp [he']
      · rfl
  induction p generalizing i j with
  | nil v =>
    change siteBox o ev r ((1 : Matrix n n (Module.End ℂ ((E ⊕ V → κ × Finset n) →₀ ℂ))) i j) =
      if i = j then 1 else 0
    by_cases hij : i = j
    · rw [hij, Matrix.one_apply_eq, ite_eq_left rfl]
      ext x y
      rw [siteBox_apply, one_apply_eq_self, Module.Basis.repr_self, Finsupp.single_apply,
        Matrix.one_apply]
      simp [eq_comm]
    · rw [Matrix.one_apply_ne hij, ite_eq_right hij]
      ext x y
      simp [siteBox_apply]
  | forward e p ih =>
    rw [Lattice.Path.steps, List.map_cons, List.nodup_cons] at hp
    exact hstep e (linkU D) p hp.1 (fun i j ↦ ih hp.2 i j) i j
  | backward e p ih =>
    rw [Lattice.Path.steps, List.map_cons, List.nodup_cons] at hp
    exact hstep e (linkUrev D) p hp.1 (fun i j ↦ ih hp.2 i j) i j

end Fermions

end MatterSites

end YangMills

end LGT

end
