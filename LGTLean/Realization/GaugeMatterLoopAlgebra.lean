/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.GaugeMatterContraction

/-!
# Loops, strings and junctions generate the gauge-invariant operators

For a compact group `G` with a continuous representation `D` of dimension `N` whose image is
`SU(N)`, in particular for `SU(N)` in the fundamental representation, a polynomial in the links,
the electric fields and the creation and annihilation multiplets of the matter is gauge invariant
if and only if it is a polynomial in

* the Wilson loops with insertions of electric fields,
* the strings `ψ† K ψ` along lines `K` with insertions of electric fields,
* the junctions of `N` creation multiplets, or of `N` annihilation multiplets, transported by
  lines with insertions to one vertex and contracted there with the determinant tensor

(`LGT.GaugeMatterFields.mem_stringAlgebra_iff`). The matter is bosonic or fermionic, the lattice
may be infinite and need not be connected, and the links are not truncated.

## Proof

By induction on the number of fields. The electric fields and the matter fields are transported to
roots, one in each component of the lattice, and the average over the gauge transformations away
from the roots turns the functions of the links into polynomials in the transporters along closed
paths at the roots (`LGT.ElectricFields.exists_isAverage_awayRoots`). Then the average is taken
over the gauge transformations at one root after the other. It contracts the closed lines and the
matter fields at the root with an intertwiner of tensor powers of `D`, and the contraction is a
polynomial in the loops, strings and junctions, up to terms with fewer fields
(`LGT.GaugeMatterFields.sum_intertwiner_smul_factor_mem`). These terms are again invariant.
-/

open Matrix MeasureTheory

noncomputable section

namespace LGT

open LinkFunction GroupElement ElectricFields

/-- The determinant tensor contracts multiplets to an invariant of `SU(N)`. -/
theorem sum_detTensor_smul_prod {N : ℕ} {𝓐 : Type*} [Ring 𝓐] [Algebra ℂ 𝓐]
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U.det = 1)
    {v w : Fin N → Fin N → 𝓐} (h : ∀ i a, v i a = ∑ b, U b a • w i b) :
    ∑ e : Fin N → Fin N, detTensor e • (List.ofFn fun i ↦ v i (e i)).prod =
      ∑ e : Fin N → Fin N, detTensor e • (List.ofFn fun i ↦ w i (e i)).prod := by
  have h1 : ∀ e : Fin N → Fin N, (List.ofFn fun i ↦ v i (e i)).prod =
      ∑ e' : Fin N → Fin N, (∏ i, U (e' i) (e i)) • (List.ofFn fun i ↦ w i (e' i)).prod := by
    intro e
    simp only [h]
    refine ((MultilinearMap.mkPiAlgebraFin ℂ N 𝓐).map_sum fun i b ↦ U b (e i) • w i b).trans ?_
    exact Finset.sum_congr rfl fun e' _ ↦ (MultilinearMap.mkPiAlgebraFin ℂ N 𝓐).map_smul_univ _ _
  simp only [h1, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e' _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [mul_comm (detTensor _)]
  rw [sum_prod_mul_detTensor, hU, one_mul]

/-- A multilinear map on sums with coefficients. -/
theorem multilinear_sum_smul {ι m 𝓐 𝓑 : Type*} [Fintype ι] [DecidableEq ι] [Fintype m]
    [AddCommGroup 𝓐] [Module ℂ 𝓐] [AddCommGroup 𝓑] [Module ℂ 𝓑]
    (W : MultilinearMap (RingHom.id ℂ) (fun _ : ι ↦ 𝓐) 𝓑) (p : ι → m → ℂ) (u : ι → m → 𝓐) :
    W (fun i ↦ ∑ x, p i x • u i x) =
      ∑ x : ι → m, (∏ i, p i (x i)) • W fun i ↦ u i (x i) := by
  rw [W.map_sum]
  exact Finset.sum_congr rfl fun x _ ↦ W.map_smul_univ _ _

/-- A list as the list of its entries, enumerated by an equivalence. -/
theorem map_map_finRange {α β ι : Type*} (L : List α) (ε : Fin L.length ≃ ι) (f : ι → β)
    (g : α → β) (h : ∀ j, f j = g (L.get (ε.symm j))) :
    ((List.finRange L.length).map ε).map f = L.map g := by
  conv_rhs => rw [← List.ofFn_get L, List.ofFn_eq_map, List.map_map]
  rw [List.map_map]
  exact List.map_congr_left fun i _ ↦ by simp [h]

namespace GaugeMatterFields

variable {G : Type*} [Group G] {N : ℕ} {D : G →* Matrix (Fin N) (Fin N) ℂ}
  {V E : Type*} {Λ : Lattice V E} {F M 𝓐 : Type*} [Ring 𝓐] [Algebra ℂ 𝓐]
  (S : GaugeMatterFields D Λ F M 𝓐)

/-! ### Gauge transformations of the transported fields -/

theorem sum_smul_eq_map_mul (P Q : Matrix (Fin N) (Fin N) ℂ) (A : Matrix (Fin N) (Fin N) 𝓐)
    (a b : Fin N) : ∑ c, ∑ d, (P a c * Q d b) • A c d =
      (P.map (algebraMap ℂ 𝓐) * A * Q.map (algebraMap ℂ 𝓐)) a b := by
  simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.map_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [mul_assoc, ← Algebra.commutes (Q d b), ← mul_assoc, ← map_mul, Algebra.smul_def]

theorem act_annihilation (k : V → G) {r : V} (f : M) (K : S.Line r (S.mloc f)) (a : Fin N) :
    S.act k (S.annihilation f K a) = ∑ x, D (k r)⁻¹ a x • S.annihilation f K x := by
  have hv : ∀ (P : Matrix (Fin N) (Fin N) ℂ) (w : Fin N → 𝓐) (a : Fin N),
      ∑ x, P a x • w x = (P.map (algebraMap ℂ 𝓐) *ᵥ w) a := fun P w a ↦ by
    simp [Matrix.mulVec, dotProduct, Algebra.smul_def]
  have h : (D (k (S.mloc f))).map (algebraMap ℂ 𝓐) *
      (D (k (S.mloc f))⁻¹).map (algebraMap ℂ 𝓐) = 1 := by
    rw [← Matrix.map_mul, ← map_mul, mul_inv_cancel, map_one,
      Matrix.map_one _ (map_zero _) (map_one _)]
  rw [hv, show S.annihilation f K = K.toMatrix *ᵥ S.ψ f from rfl, Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, K.act_toMatrix k, S.act_ψ]
  simp only [hv, sum_smul_eq_map_mul]
  change ((_ * K.toMatrix * _) *ᵥ (_ *ᵥ S.ψ f)) a = _
  rw [Matrix.mulVec_mulVec, mul_assoc _ _ (Matrix.map _ _), h, mul_one]
  rfl

theorem creation_eq {r : V} (f : M) (K : S.Line (S.mloc f) r) :
    S.creation f K = S.ψdag f ᵥ* K.toMatrix :=
  funext fun b ↦ Finset.sum_congr rfl fun a _ ↦
    (S.commute_of_mem_filt (K.entry_mem_filt a b) (S.ψdag_mem_components f a)).eq

theorem act_creation (k : V → G) {r : V} (f : M) (K : S.Line (S.mloc f) r) (b : Fin N) :
    S.act k (S.creation f K b) = ∑ y, D (k r) y b • S.creation f K y := by
  have hv : ∀ (P : Matrix (Fin N) (Fin N) ℂ) (w : Fin N → 𝓐) (a : Fin N),
      ∑ x, P x a • w x = (w ᵥ* P.map (algebraMap ℂ 𝓐)) a := fun P w a ↦ by
    simp [Matrix.vecMul, dotProduct, Algebra.smul_def, Algebra.commutes]
  have h : (D (k (S.mloc f))).map (algebraMap ℂ 𝓐) *
      (D (k (S.mloc f))⁻¹).map (algebraMap ℂ 𝓐) = 1 := by
    rw [← Matrix.map_mul, ← map_mul, mul_inv_cancel, map_one,
      Matrix.map_one _ (map_zero _) (map_one _)]
  rw [hv, creation_eq, Matrix.vecMul_vecMul]
  simp only [Matrix.vecMul, dotProduct, map_sum, map_mul, K.act_toMatrix k, S.act_ψdag]
  simp only [hv, sum_smul_eq_map_mul]
  change ((S.ψdag f ᵥ* _) ᵥ* (_ * K.toMatrix * _)) b = _
  rw [Matrix.vecMul_vecMul, ← mul_assoc, ← mul_assoc, h, one_mul]
  rfl

/-! ### The loops, strings and junctions are gauge invariant polynomials -/

theorem string_eq {f f' : M} (K : S.Line (S.mloc f) (S.mloc f')) :
    S.string K = ∑ a, S.ψdag f a * S.annihilation f' K a := by
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [annihilation, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← mul_assoc, (S.commute_of_mem_filt (K.entry_mem_filt a b) (S.ψdag_mem_components f a)).eq,
    mul_assoc]

/-- **The loops, strings and junctions are gauge invariant.** -/
theorem act_of_mem_stringAlgebra (hdet : ∀ g, (D g).det = 1) (k : V → G) {X : 𝓐}
    (hX : X ∈ S.stringAlgebra) : S.act k X = X := by
  induction hX using Algebra.adjoin_induction with
  | mem X hX =>
    rcases hX with ((⟨x, K, rfl⟩ | ⟨f, f', K, rfl⟩) | ⟨r, f, K, rfl⟩) | ⟨r, f, K, rfl⟩
    · exact S.act_of_mem_insertionAlgebra k (S.trace_mem_insertionAlgebra K)
    · have h : ∀ c d, ∑ a, D (k (S.mloc f)) c a * D (k (S.mloc f))⁻¹ a d =
          if c = d then 1 else 0 := fun c d ↦ by
        rw [← Matrix.mul_apply, ← map_mul, mul_inv_cancel, map_one, Matrix.one_apply]
      simp only [string_eq, map_sum, map_mul, act_annihilation, S.act_ψdag, Finset.sum_mul_sum,
        smul_mul_smul_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, h, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    · simp only [junction, map_sum, map_smul, map_list_prod, List.map_ofFn, Function.comp_def]
      exact sum_detTensor_smul_prod (hdet (k r)) fun i a ↦ S.act_creation k (f i) (K i) a
    · simp only [junction, map_sum, map_smul, map_list_prod, List.map_ofFn, Function.comp_def]
      exact sum_detTensor_smul_prod (U := (D (k r)⁻¹)ᵀ) (by rw [det_transpose, hdet])
        fun i a ↦ S.act_annihilation k (f i) (K i) a
  | algebraMap c => exact (S.act k).commutes c
  | add X Y _ _ h h' => rw [map_add, h, h']
  | mul X Y _ _ h h' => rw [map_mul, h, h']

theorem filt_le_operatorAlgebra (k : ℕ) :
    S.filt k ≤ Subalgebra.toSubmodule S.operatorAlgebra := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨p, l, -, rfl⟩
  refine S.operatorAlgebra.mul_mem (Algebra.subset_adjoin (.inl ⟨p, rfl⟩))
    (list_prod_mem fun x hx ↦ ?_)
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hx
  exact Algebra.subset_adjoin (.inr ⟨t, rfl⟩)

/-- The loops, strings and junctions are polynomials in the links and the fields. -/
theorem stringAlgebra_le_fieldAlgebra : S.stringAlgebra ≤ S.fieldAlgebra := by
  have h1 : ∀ {x y : V} (K : S.Line x y) (a b : Fin N), K.toMatrix a b ∈ S.fieldAlgebra :=
    fun K a b ↦ (le_sup_left : S.operatorAlgebra ≤ _)
      (S.filt_le_operatorAlgebra _ (K.entry_mem_filt a b))
  have h2 : ∀ {u : 𝓐}, u ∈ S.components → u ∈ S.fieldAlgebra := fun hu ↦
    (le_sup_right : Algebra.adjoin ℂ S.components ≤ _) (Algebra.subset_adjoin hu)
  have h3 : ∀ u : Fin N → Fin N → 𝓐, (∀ i a, u i a ∈ S.fieldAlgebra) →
      junction u ∈ S.fieldAlgebra := fun u hu ↦
    sum_mem fun e _ ↦ Subalgebra.smul_mem _ (list_prod_mem fun x hx ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact hu _ _) _
  refine Algebra.adjoin_le ?_
  rintro _ (((⟨x, K, rfl⟩ | ⟨f, f', K, rfl⟩) | ⟨r, f, K, rfl⟩) | ⟨r, f, K, rfl⟩)
  · exact sum_mem fun a _ ↦ h1 K a a
  · exact sum_mem fun a _ ↦ sum_mem fun b _ ↦ mul_mem (h1 K a b)
      (mul_mem (h2 (S.ψdag_mem_components f a)) (h2 (S.ψ_mem_components f' b)))
  · exact h3 _ fun i b ↦ sum_mem fun a _ ↦ mul_mem (h1 _ a b) (h2 (S.ψdag_mem_components _ a))
  · exact h3 _ fun i a ↦ sum_mem fun b _ ↦ mul_mem (h1 _ a b) (h2 (S.ψ_mem_components _ b))

/-! ### Entries of closed lines and transported matter fields -/

/-- The entries of the closed lines at `r` and the components of the matter fields transported to
`r`, with `d` fields. -/
def IsEntryAt (r : V) (d : ℕ) (X : 𝓐) : Prop :=
  (∃ K, S.IsLineAt r d K ∧ ∃ a b, X = K a b) ∨ (∃ u, S.IsAnnihilationAt r d u ∧ ∃ a, X = u a) ∨
    ∃ u, S.IsCreationAt r d u ∧ ∃ b, X = u b

variable {S}

theorem IsEntryAt.exists_mem_part {r : V} {d : ℕ} {X : 𝓐} (h : S.IsEntryAt r d X) :
    ∃ p, X ∈ S.part p d := by
  rcases h with ⟨K, hK, a, b, rfl⟩ | ⟨u, hu, a, rfl⟩ | ⟨u, hu, a, rfl⟩
  · exact ⟨false, hK.mem_part a b⟩
  · exact ⟨true, hu.mem_part a⟩
  · exact ⟨true, hu.mem_part a⟩

/-- A gauge transformation that is trivial at `r` does not change the entries at `r`. -/
theorem IsEntryAt.act_eq {r : V} {d : ℕ} {X : 𝓐} (h : S.IsEntryAt r d X) {k : V → G}
    (hk : k r = 1) : S.act k X = X := by
  rcases h with ⟨_, ⟨K, -, rfl⟩, a, b, rfl⟩ | ⟨_, ⟨f, K, -, rfl⟩, a, rfl⟩ |
    ⟨_, ⟨f, K, -, rfl⟩, b, rfl⟩
  · simp [ElectricFields.Line.act_toMatrix, hk, Matrix.one_apply]
  · simp [act_annihilation, hk, Matrix.one_apply]
  · simp [act_creation, hk, Matrix.one_apply]

/-- The order of a product of entries matters by a scalar factor and terms with fewer fields. -/
theorem exists_perm_prod_sub_mem_of_isEntryAt {L₁ L₂ : List (V × ℕ × 𝓐)}
    (hL : ∀ t ∈ L₁, S.IsEntryAt t.1 t.2.1 t.2.2) (h : L₁.Perm L₂) :
    ∃ z : ℂ, (L₁.map fun t ↦ t.2.2).prod - z • (L₂.map fun t ↦ t.2.2).prod ∈
      S.fewer (L₁.map fun t ↦ t.2.1).sum := by
  classical
  let p : V × ℕ × 𝓐 → Bool := fun t ↦
    if h : ∃ p, t.2.2 ∈ S.part p t.2.1 then h.choose else true
  let v : V × ℕ × 𝓐 → 𝓐 := fun t ↦ if ∃ p, t.2.2 ∈ S.part p t.2.1 then t.2.2 else 0
  obtain ⟨z, hz⟩ := S.exists_perm_prod_sub_mem p (fun t ↦ t.2.1) h
  have hv : ∀ L : List (V × ℕ × 𝓐), (∀ t ∈ L, S.IsEntryAt t.1 t.2.1 t.2.2) →
      L.map v = L.map fun t ↦ t.2.2 := fun L hL ↦
    List.map_congr_left fun t ht ↦ ite_eq_left (hL t ht).exists_mem_part
  refine ⟨z, ?_⟩
  rw [← hv L₁ hL, ← hv L₂ fun t ht ↦ hL t (h.mem_iff.mpr ht)]
  refine hz v fun t ↦ ?_
  by_cases ht : ∃ p, t.2.2 ∈ S.part p t.2.1
  · simp only [v, p, ite_eq_left ht, dite_eq_left ht]
    exact ht.choose_spec
  · simp only [v, ite_eq_right ht]
    exact zero_mem _

theorem prod_mem_fewer_of_isEntryAt {L : List (V × ℕ × 𝓐)}
    (hL : ∀ t ∈ L, S.IsEntryAt t.1 t.2.1 t.2.2) :
    (L.map fun t ↦ t.2.2).prod ∈ S.fewer ((L.map fun t ↦ t.2.1).sum + 1) := by
  induction L with
  | nil => simpa using S.filt_le_fewer 1 S.one_mem_filt
  | cons t L ih =>
    obtain ⟨p, hp⟩ := (hL t List.mem_cons_self).exists_mem_part
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact S.mul_mem_fewer (by omega) (S.part_le_fewer _ _ hp)
      (ih fun s hs ↦ hL s (List.mem_cons_of_mem _ hs))

/-! ### The average over the gauge transformations at a vertex -/

/-- The gauge transformation of a product of entries of closed lines and components of matter
fields at `r` acts on the indices by tensor powers of `D`. -/
theorem act_prod_factor {r : V} {L A C : Type} [Fintype L] [Fintype A] [Fintype C]
    [DecidableEq L] [DecidableEq A] [DecidableEq C] {dL : L → ℕ}
    {K : L → Matrix (Fin N) (Fin N) 𝓐} (hK : ∀ i, S.IsLineAt r (dL i) (K i)) {dA : A → ℕ}
    {uA : A → Fin N → 𝓐} (hA : ∀ α, S.IsAnnihilationAt r (dA α) (uA α)) {dC : C → ℕ}
    {uC : C → Fin N → 𝓐} (hC : ∀ β, S.IsCreationAt r (dC β) (uC β)) {m : ℕ}
    (ε : Fin m ≃ L ⊕ (A ⊕ C)) (a : L ⊕ A → Fin N) (b : L ⊕ C → Fin N) (k : V → G) :
    S.act k (((List.finRange m).map ε).map
        (factor K (fun α ↦ uA α (a (.inr α))) uC (a ∘ .inl) b)).prod = ∑ x, ∑ y,
      (piKronecker (fun _ : L ⊕ C ↦ D (k r)) y b * piKronecker (fun _ : L ⊕ A ↦ D (k r)⁻¹) a x) •
        (((List.finRange m).map ε).map
          (factor K (fun α ↦ uA α (x (.inr α))) uC (x ∘ .inl) y)).prod := by
  let W : MultilinearMap (RingHom.id ℂ) (fun _ : L ⊕ (A ⊕ C) ↦ 𝓐) 𝓐 :=
    (MultilinearMap.mkPiAlgebraFin ℂ m 𝓐).domDomCongr ε
  have hW : ∀ v : L ⊕ (A ⊕ C) → 𝓐, (((List.finRange m).map ε).map v).prod = W v := fun v ↦ by
    rw [List.map_map, ← List.ofFn_eq_map]
    rfl
  have hWs : ∀ (f : L → 𝓐) (g : A → 𝓐) (h : C → 𝓐),
      W (Sum.elim f (Sum.elim g h)) = (W.currySum f).currySum g h := fun f g h ↦ rfl
  have hL : ∀ i, S.act k (K i (a (.inl i)) (b (.inl i))) = ∑ z : Fin N × Fin N,
      (D (k r)⁻¹ (a (.inl i)) z.1 * D (k r) z.2 (b (.inl i))) • K i z.1 z.2 := fun i ↦ by
    obtain ⟨K', -, h⟩ := hK i
    rw [h, K'.act_toMatrix, Fintype.sum_prod_type]
  have hA' : ∀ α, S.act k (uA α (a (.inr α))) = ∑ x, D (k r)⁻¹ (a (.inr α)) x • uA α x :=
    fun α ↦ by
      obtain ⟨f, K', -, h⟩ := hA α
      rw [h, act_annihilation]
  have hC' : ∀ β, S.act k (uC β (b (.inr β))) = ∑ y, D (k r) y (b (.inr β)) • uC β y :=
    fun β ↦ by
      obtain ⟨f, K', -, h⟩ := hC β
      rw [h, act_creation]
  have hact : S.act k (((List.finRange m).map ε).map
        (factor K (fun α ↦ uA α (a (.inr α))) uC (a ∘ .inl) b)).prod =
      W (Sum.elim (fun i ↦ ∑ z : Fin N × Fin N,
        (D (k r)⁻¹ (a (.inl i)) z.1 * D (k r) z.2 (b (.inl i))) • K i z.1 z.2)
        (Sum.elim (fun α ↦ ∑ x, D (k r)⁻¹ (a (.inr α)) x • uA α x)
          fun β ↦ ∑ y, D (k r) y (b (.inr β)) • uC β y)) := by
    rw [map_list_prod, List.map_map, hW]
    congr 1
    funext i
    rcases i with i | i | i
    · exact hL i
    · exact hA' i
    · exact hC' i
  rw [hact, hWs, multilinear_sum_smul (W.currySum) (fun i (z : Fin N × Fin N) ↦
    D (k r)⁻¹ (a (.inl i)) z.1 * D (k r) z.2 (b (.inl i))) fun i z ↦ K i z.1 z.2]
  have hsum : ∀ {T : Type} [Fintype T] [DecidableEq T] (f : (L ⊕ T → Fin N) → 𝓐),
      ∑ x, f x = ∑ x : L → Fin N, ∑ x' : T → Fin N, f (Sum.elim x x') := fun {T} _ _ f ↦ by
    rw [← (Equiv.sumArrowEquivProdArrow L T (Fin N)).symm.sum_comp, Fintype.sum_prod_type]
    rfl
  have h2 : ∀ (f : L → 𝓐), (W.currySum f).currySum
      (fun α ↦ ∑ x, D (k r)⁻¹ (a (.inr α)) x • uA α x)
      (fun β ↦ ∑ y, D (k r) y (b (.inr β)) • uC β y) = ∑ x : A → Fin N, ∑ y : C → Fin N,
        ((∏ α, D (k r)⁻¹ (a (.inr α)) (x α)) * ∏ β, D (k r) (y β) (b (.inr β))) •
          W (Sum.elim f (Sum.elim (fun α ↦ uA α (x α)) fun β ↦ uC β (y β))) := fun f ↦ by
    rw [multilinear_sum_smul (W.currySum f).currySum (fun α x ↦ D (k r)⁻¹ (a (.inr α)) x),
      _root_.sum_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [_root_.smul_apply, multilinear_sum_smul _ fun β y ↦ D (k r) y (b (.inr β)),
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [smul_smul]; rfl
  have h3 : ∀ (s : Finset (L → Fin N × Fin N)) (c : (L → Fin N × Fin N) → ℂ)
      (g : (L → Fin N × Fin N) → MultilinearMap (RingHom.id ℂ) (fun _ : A ⊕ C ↦ 𝓐) 𝓐)
      (p : A → 𝓐) (q : C → 𝓐),
      (∑ z ∈ s, c z • g z).currySum p q = ∑ z ∈ s, c z • (g z).currySum p q := fun s c g p q ↦ by
    simp only [MultilinearMap.currySum_apply, _root_.sum_apply, _root_.smul_apply]
  rw [h3]
  simp only [h2]
  rw [← (Equiv.arrowProdEquivProdArrow L (fun _ ↦ Fin N) fun _ ↦ Fin N).symm.sum_comp,
    Fintype.sum_prod_type, hsum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  rw [hsum]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun y' _ ↦ ?_
  rw [hW, smul_smul]
  simp only [piKronecker_apply, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.prod_mul_distrib]
  congr 1
  change (∏ i, D (k r)⁻¹ (a (.inl i)) (x i)) * (∏ i, D (k r) (y i) (b (.inl i))) * _ = _
  ring

section Average

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace (V → G)]
  [BorelSpace (V → G)]

/-- The average over the gauge transformations at `r` of a product of entries of closed lines at
`r` and components of matter fields transported to `r`. -/
theorem exists_isAverage_prod_factor (hD : Continuous D)
    (hSU : ∀ U ∈ specialUnitaryGroup (Fin N) ℂ, ∃ g, D g = U) (μ : Measure (V → G))
    [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] {r : V} [DecidableEq V] {L A C : Type} [Finite L]
    [Finite A] [Finite C] {dL : L → ℕ}
    {K : L → Matrix (Fin N) (Fin N) 𝓐} (hK : ∀ i, S.IsLineAt r (dL i) (K i)) {dA : A → ℕ}
    {uA : A → Fin N → 𝓐} (hA : ∀ α, S.IsAnnihilationAt r (dA α) (uA α)) {dC : C → ℕ}
    {uC : C → Fin N → 𝓐} (hC : ∀ β, S.IsCreationAt r (dC β) (uC β)) {m : ℕ}
    (ε : Fin m ≃ L ⊕ (A ⊕ C)) (a : L ⊕ A → Fin N) (b : L ⊕ C → Fin N) :
    ∃ Y ∈ S.closed (((List.finRange m).map ε).map (Sum.elim dL (Sum.elim dA dC))).sum,
      IsAverage μ (fun h ↦ S.act (Pi.mulSingle r (h r)) (((List.finRange m).map ε).map
        (factor K (fun α ↦ uA α (a (.inr α))) uC (a ∘ .inl) b)).prod) Y := by
  classical
  have := Fintype.ofFinite L
  have := Fintype.ofFinite A
  have := Fintype.ofFinite C
  let Q : (T : Type) → [Fintype T] → (V → G) → Matrix (T → Fin N) (T → Fin N) ℂ :=
    fun T _ h ↦ piKronecker fun _ : T ↦ D (h r)
  have hQ : ∀ (T : Type) [Fintype T], Continuous (Q T) := fun T _ ↦
    continuous_matrix fun x y ↦ by
      simp only [Q, piKronecker_apply]
      exact continuous_finsetProd _ fun i _ ↦
        (hD.comp (continuous_apply r)).matrix_elem (x i) (y i)
  have hQm : ∀ (T : Type) [Fintype T] [DecidableEq T] (h k), Q T (h * k) = Q T h * Q T k :=
    fun T _ _ h k ↦ by
      simp only [Q, Pi.mul_apply, map_mul]
      exact (piKronecker_mul _ _).symm
  let T : Matrix (L ⊕ C → Fin N) (L ⊕ A → Fin N) ℂ :=
    Matrix.of fun y x ↦ ∫ k, Q (L ⊕ C) k y b * Q (L ⊕ A) k⁻¹ a x ∂μ
  have hT : ∀ U ∈ specialUnitaryGroup (Fin N) ℂ, piKronecker (fun _ : L ⊕ C ↦ U) * T =
      T * piKronecker fun _ : L ⊕ A ↦ U := fun U hU ↦ by
    obtain ⟨g, rfl⟩ := hSU U hU
    exact average_intertwines (hQ (L ⊕ C)) (hQ (L ⊕ A)) (hQm _) (hQm _) b a fun _ ↦ g
  refine ⟨_, sum_intertwiner_smul_factor_mem hK hA hC hT
    ((List.nodup_finRange _).map ε.injective)
    fun i ↦ List.mem_map.mpr ⟨ε.symm i, List.mem_finRange _, by simp⟩, ?_⟩
  simp only [act_prod_factor hK hA hC, Pi.mulSingle_eq_same]
  exact .sum _ fun x ↦ .sum _ fun y ↦ isAverage_smul
    (((hQ (L ⊕ C)).matrix_elem y b).mul (((hQ (L ⊕ A)).matrix_elem a x).comp continuous_inv)) _

/-- **The average of a product of entries at `r` over the gauge transformations at `r`** is a
polynomial in the loops, strings and junctions, up to terms with fewer fields. -/
theorem exists_isAverage_prod (hD : Continuous D)
    (hSU : ∀ U ∈ specialUnitaryGroup (Fin N) ℂ, ∃ g, D g = U) (μ : Measure (V → G))
    [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [DecidableEq V] {r : V} {L : List (V × ℕ × 𝓐)}
    (hL : ∀ t ∈ L, S.IsEntryAt r t.2.1 t.2.2) :
    ∃ Y ∈ S.closed (L.map fun t ↦ t.2.1).sum, IsAverage μ
      (fun h ↦ S.act (Pi.mulSingle r (h r)) (L.map fun t ↦ t.2.2).prod) Y := by
  classical
  let v : Fin L.length → V × ℕ × 𝓐 := L.get
  have hv : ∀ i, S.IsEntryAt r (v i).2.1 (v i).2.2 := fun i ↦ hL _ (L.get_mem i)
  -- the lines, the annihilation multiplets and the creation multiplets
  let p : Fin L.length → Prop := fun i ↦
    ∃ K, S.IsLineAt r (v i).2.1 K ∧ ∃ a b, (v i).2.2 = K a b
  let q : {i // ¬ p i} → Prop := fun i ↦
    ∃ u, S.IsAnnihilationAt r (v i).2.1 u ∧ ∃ a, (v i).2.2 = u a
  have hq : ∀ i : {i // ¬ q i}, ∃ u, S.IsCreationAt r (v i).2.1 u ∧ ∃ b, (v i).2.2 = u b :=
    fun i ↦ ((hv i).resolve_left i.val.property).resolve_left i.property
  choose K hK aL bL hKv using fun i : {i // p i} ↦ i.property
  choose uA hA aA hAv using fun i : {i // q i} ↦ i.property
  choose uC hC bC hCv using hq
  let ε : Fin L.length ≃ {i // p i} ⊕ ({i // q i} ⊕ {i // ¬ q i}) :=
    (Equiv.sumCompl p).symm.trans (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCompl q).symm)
  have h := exists_isAverage_prod_factor hD hSU μ hK hA hC ε (Sum.elim aL aA) (Sum.elim bL bC)
  rw [map_map_finRange L ε _ (fun t ↦ t.2.1) (by rintro (i | i | i) <;> rfl),
    map_map_finRange L ε _ (fun t ↦ t.2.2) (by
    rintro (i | i | i)
    · exact (hKv i).symm
    · exact (hAv i).symm
    · exact (hCv i).symm)] at h
  exact h

end Average

/-! ### Fields transported to the roots -/

/-- A component of a matter field in terms of the components transported to the root. -/
theorem exists_component_eq_sum (q : ∀ x, Λ.Path (root Λ x) x) {u : 𝓐} (hu : u ∈ S.components) :
    ∃ (x : V) (p : Fin N → polynomialAlgebra D E) (X : Fin N → 𝓐),
      (∀ a, S.IsEntryAt (root Λ x) 1 (X a)) ∧ (∀ a p', Commute (S.link p') (X a)) ∧
        u = ∑ a, S.link (p a) * X a := by
  have hol_comm : ∀ (p' : polynomialAlgebra D E) {x y : V} (p : Λ.Path x y) (a b : Fin N),
      Commute (S.link p') (S.hol p a b) := fun p' _ _ p a b ↦ by
    rw [Commute, SemiconjBy, ElectricFields.hol, ← map_mul, ← map_mul, mul_comm]
  rcases hu with ⟨⟨f, b⟩, rfl⟩ | ⟨⟨f, b⟩, rfl⟩
  · refine ⟨S.mloc f, fun a ↦ ⟨_, holonomy_mem_polynomialAlgebra (q (S.mloc f)).reverse b a⟩,
      S.annihilation f (.path (q (S.mloc f))), fun a ↦ .inr (.inl ⟨_, ⟨f, _, rfl, rfl⟩, a, rfl⟩),
      fun a p' ↦ Commute.sum_right _ _ _ fun c _ ↦
        (hol_comm p' _ a c).mul_right (S.commute_link p' _ (S.ψ_mem_components f c)), ?_⟩
    have h := S.hol_reverse_mul_hol (q (S.mloc f))
    change S.ψ f b = (Matrix.of (S.hol (q (S.mloc f)).reverse) *ᵥ
      (Matrix.of (S.hol (q (S.mloc f))) *ᵥ S.ψ f)) b
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  · refine ⟨S.mloc f, fun a ↦ ⟨_, holonomy_mem_polynomialAlgebra (q (S.mloc f)) a b⟩,
      S.creation f (.path (q (S.mloc f)).reverse),
      fun a ↦ .inr (.inr ⟨_, ⟨f, _, rfl, rfl⟩, a, rfl⟩),
      fun a p' ↦ Commute.sum_right _ _ _ fun c _ ↦
        (hol_comm p' _ c a).mul_right (S.commute_link p' _ (S.ψdag_mem_components f c)), ?_⟩
    have h := S.hol_reverse_mul_hol (q (S.mloc f))
    have h' : S.ψdag f = (S.ψdag f ᵥ* Matrix.of (S.hol (q (S.mloc f)).reverse)) ᵥ*
        Matrix.of (S.hol (q (S.mloc f))) := by
      rw [Matrix.vecMul_vecMul, h, Matrix.vecMul_one]
    refine (congrFun h' b).trans ?_
    change ∑ a, (S.ψdag f ᵥ* Matrix.of (S.hol (q (S.mloc f)).reverse)) a *
      S.hol (q (S.mloc f)) a b = _
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [creation_eq]
    refine (Commute.eq ?_).symm
    change Commute _ (∑ c, S.ψdag f c * S.hol _ c a)
    exact Commute.sum_right _ _ _ fun c _ ↦
      (S.commute_link _ _ (S.ψdag_mem_components f c)).mul_right (hol_comm _ _ c a)

variable (S) in
/-- The products of a polynomial in the links and electric fields at the roots with components of
matter fields transported to the roots, with at most `k` fields. -/
def transportSpan (q : ∀ x, Λ.Path (root Λ x) x) (k : ℕ) : Submodule ℂ 𝓐 :=
  Submodule.span ℂ {X | ∃ (i : ℕ) (Y : 𝓐) (L : List (V × ℕ × 𝓐)), Y ∈ S.rootSpan q i ∧
    (∀ t ∈ L, root Λ t.1 = t.1 ∧ S.IsEntryAt t.1 t.2.1 t.2.2) ∧
    i + (L.map fun t ↦ t.2.1).sum ≤ k ∧ X = Y * (L.map fun t ↦ t.2.2).prod}

theorem prod_components_mem (q : ∀ x, Λ.Path (root Λ x) x) {l : List 𝓐}
    (hl : ∀ u ∈ l, u ∈ S.components) :
    l.prod ∈ Submodule.span ℂ {X | ∃ (p : polynomialAlgebra D E) (L : List (V × ℕ × 𝓐)),
      (∀ t ∈ L, root Λ t.1 = t.1 ∧ S.IsEntryAt t.1 t.2.1 t.2.2) ∧
      (L.map fun t ↦ t.2.1).sum = l.length ∧ X = S.link p * (L.map fun t ↦ t.2.2).prod} := by
  induction l with
  | nil => exact Submodule.subset_span ⟨1, [], by simp, rfl, by simp⟩
  | cons u l ih =>
    obtain ⟨x, p, X, hX, hc, hu⟩ := exists_component_eq_sum q (hl u List.mem_cons_self)
    have ih := ih fun v hv ↦ hl v (List.mem_cons_of_mem _ hv)
    rw [List.prod_cons, hu, Finset.sum_mul]
    refine sum_mem fun a _ ↦ ?_
    generalize l.prod = Y at ih
    induction ih using Submodule.span_induction with
    | zero => rw [mul_zero]; exact zero_mem _
    | add _ _ _ _ h h' => rw [mul_add]; exact add_mem h h'
    | smul c _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
    | mem Y hY =>
      obtain ⟨p', L, hL, hd, rfl⟩ := hY
      refine Submodule.subset_span ⟨p a * p', (root Λ x, 1, X a) :: L, fun t ht ↦ ?_, ?_, ?_⟩
      · rcases List.mem_cons.mp ht with rfl | ht
        · exact ⟨root_root Λ x, hX a⟩
        · exact hL t ht
      · simp only [List.map_cons, List.sum_cons, hd, List.length_cons]
        omega
      · rw [List.map_cons, List.prod_cons, map_mul, mul_assoc, ← mul_assoc (X a), ← (hc a p').eq]
        simp only [mul_assoc]

/-- The fields can be transported to the roots, up to terms with fewer fields. -/
theorem fewer_le_transportSpan (q : ∀ x, Λ.Path (root Λ x) x) (k : ℕ) :
    S.fewer (k + 1) ≤ S.transportSpan q k ⊔ S.fewer k := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, Y, l, hY, hl, hlt, rfl⟩
  cases i with
  | zero =>
    rw [S.filt_zero, Submodule.mem_bot] at hY
    rw [hY, zero_mul]
    exact zero_mem _
  | succ i =>
    obtain ⟨Y₁, hY₁, Y₂, hY₂, rfl⟩ := Submodule.mem_sup.mp (S.filt_le_rootSpan q i hY)
    rw [add_mul]
    refine add_mem ?_ (Submodule.mem_sup_right (S.mul_prod_mem_fewer hY₂ hl (by omega)))
    have hp := prod_components_mem q hl
    generalize l.prod = Z at hp
    induction hp using Submodule.span_induction with
    | zero => rw [mul_zero]; exact zero_mem _
    | add _ _ _ _ h h' => rw [mul_add]; exact add_mem h h'
    | smul c _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
    | mem Z hZ =>
      obtain ⟨p, L, hL, hd, rfl⟩ := hZ
      have hfilt : Y₁ ∈ S.filt (i + 1) := by
        refine Submodule.span_le.mpr ?_ hY₁
        rintro _ ⟨p, l, hl, rfl⟩
        exact S.link_mul_mem_filt p (S.filt_mono (by omega) (S.rootWord_mem_filt q l))
      have h1 := S.link_mul_mem_rootSpan q p hY₁
      have h2 : Y₁ * (S.link p * (L.map fun t ↦ t.2.2).prod) =
          S.link p * Y₁ * (L.map fun t ↦ t.2.2).prod +
            (Y₁ * S.link p - S.link p * Y₁) * (L.map fun t ↦ t.2.2).prod := by noncomm_ring
      rw [h2]
      refine Submodule.add_mem_sup (Submodule.subset_span ⟨i, _, L, h1, hL, by omega, rfl⟩) ?_
      exact S.mul_mem_fewer (by omega) (S.filt_le_fewer _
        (S.commutator_mem_filt (j := 0) hfilt (S.link_mem_filt p)))
        (prod_mem_fewer_of_isEntryAt fun t ht ↦ (hL t ht).2)

variable (S) in
/-- The products of a polynomial in the loops, strings and junctions with entries at the vertices
of `R`, with at most `k` fields. -/
def entrySpan (R : Finset V) (k : ℕ) : Submodule ℂ 𝓐 :=
  Submodule.span ℂ {X | ∃ (i : ℕ) (t : 𝓐) (L : List (V × ℕ × 𝓐)), t ∈ S.stringAlgebra ∧
    t ∈ S.fewer (i + 1) ∧ (∀ s ∈ L, s.1 ∈ R ∧ S.IsEntryAt s.1 s.2.1 s.2.2) ∧
    i + (L.map fun s ↦ s.2.1).sum ≤ k ∧ X = t * (L.map fun s ↦ s.2.2).prod}

theorem entrySpan_mono {R R' : Finset V} (h : R ⊆ R') (k : ℕ) :
    S.entrySpan R k ≤ S.entrySpan R' k :=
  Submodule.span_mono fun _ ⟨i, t, L, ht, ht', hL, hd, hX⟩ ↦
    ⟨i, t, L, ht, ht', fun s hs ↦ ⟨h (hL s hs).1, (hL s hs).2⟩, hd, hX⟩

theorem entrySpan_empty_le (k : ℕ) :
    S.entrySpan ∅ k ≤ Subalgebra.toSubmodule S.stringAlgebra := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, t, L, ht, -, hL, -, rfl⟩
  obtain rfl : L = [] := List.eq_nil_iff_forall_not_mem.mpr fun s hs ↦ by simpa using (hL s hs).1
  simpa using ht

theorem closedSpan_mul_mem {i k : ℕ} {Y : 𝓐} (hY : Y ∈ S.closedSpan i) {L : List (V × ℕ × 𝓐)}
    (hL : ∀ t ∈ L, S.IsEntryAt t.1 t.2.1 t.2.2) (hk : i + (L.map fun t ↦ t.2.1).sum ≤ k) :
    ∃ R, Y * (L.map fun t ↦ t.2.2).prod ∈ S.entrySpan R k := by
  classical
  induction hY using Submodule.span_induction with
  | zero => exact ⟨∅, by rw [zero_mul]; exact zero_mem _⟩
  | add X Y _ _ h h' =>
    obtain ⟨R, h⟩ := h
    obtain ⟨R', h'⟩ := h'
    exact ⟨R ∪ R', by
      rw [add_mul]
      exact add_mem (entrySpan_mono Finset.subset_union_left k h)
        (entrySpan_mono Finset.subset_union_right k h')⟩
  | smul c X _ h =>
    obtain ⟨R, h⟩ := h
    exact ⟨R, by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h⟩
  | mem X hX =>
    obtain ⟨L₀, hd, rfl⟩ := hX
    let L₁ : List (V × ℕ × 𝓐) :=
      L₀.map (fun t ↦ (root Λ t.1, t.2.1.degree, t.2.1.toMatrix t.2.2.1 t.2.2.2)) ++ L
    refine ⟨(L₁.map Prod.fst).toFinset, Submodule.subset_span ⟨0, 1, L₁, one_mem _,
      S.filt_le_fewer 1 S.one_mem_filt, fun s hs ↦ ⟨?_, ?_⟩, ?_, ?_⟩⟩
    · exact List.mem_toFinset.mpr (List.mem_map_of_mem hs)
    · rcases List.mem_append.mp hs with hs | hs
      · obtain ⟨t, -, rfl⟩ := List.mem_map.mp hs
        exact .inl ⟨_, ⟨t.2.1, rfl, rfl⟩, _, _, rfl⟩
      · exact hL s hs
    · simp only [L₁, List.map_append, List.sum_append, List.map_map, Function.comp_def]
      omega
    · simp only [L₁, List.map_append, List.prod_append, List.map_map, Function.comp_def, one_mul]

section Generation

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- The gauge transformations of a polynomial are a finite combination, with continuous
coefficients, of polynomials with no more fields. -/
theorem act_mem_expansions_fewer (hD : Continuous D) {k : ℕ} {X : 𝓐} (hX : X ∈ S.fewer k) :
    (fun h ↦ S.act h X) ∈ expansions (V → G) (S.fewer k) := by
  induction hX using Submodule.span_induction with
  | zero =>
    simp only [map_zero]
    exact zero_mem _
  | add X Y _ _ h h' =>
    simp only [map_add]
    exact add_mem h h'
  | smul c X _ h =>
    simp only [map_smul]
    exact Submodule.smul_mem _ c h
  | mem X hX =>
    obtain ⟨i, Y, l, hY, hl, hlt, rfl⟩ := hX
    have h1 : ∀ u ∈ S.components, (fun h ↦ S.act h u) ∈ expansions (V → G) (S.fewer 2) := by
      have hsum : ∀ (c : Fin N → (V → G) → ℂ) (w : Fin N → 𝓐), (∀ b, Continuous (c b)) →
          (∀ b, w b ∈ S.components) →
            (fun h ↦ ∑ b, c b h • w b) ∈ expansions (V → G) (S.fewer 2) := fun c w hc hw ↦ by
        have : (fun h ↦ ∑ b, c b h • w b) = ∑ b, fun h ↦ c b h • w b := by
          funext h
          simp
        rw [this]
        exact sum_mem fun b _ ↦ smul_mem_expansions (S.component_mem_fewer (hw b)) (hc b)
      rintro _ (⟨⟨f, a⟩, rfl⟩ | ⟨⟨f, a⟩, rfl⟩)
      · simp only [Function.uncurry, S.act_ψ]
        exact hsum (fun b h ↦ D (h (S.mloc f))⁻¹ a b) _
          (fun b ↦ (hD.comp (continuous_apply _).inv).matrix_elem _ _) (S.ψ_mem_components f)
      · simp only [Function.uncurry, S.act_ψdag]
        exact hsum (fun b h ↦ D (h (S.mloc f)) b a) _
          (fun b ↦ (hD.comp (continuous_apply _)).matrix_elem _ _) (S.ψdag_mem_components f)
    have h2 : (fun h ↦ S.act h l.prod) ∈ expansions (V → G) (S.fewer (l.length + 1)) := by
      clear hlt
      induction l with
      | nil =>
        simp only [List.prod_nil, map_one]
        exact const_mem_expansions (S.filt_le_fewer 1 S.one_mem_filt)
      | cons u l ih =>
        simp only [List.prod_cons, map_mul]
        exact mul_mem_expansions (fun w hw w' hw' ↦ S.mul_mem_fewer
          (by simp only [List.length_cons]; omega) hw hw') (h1 u (hl u List.mem_cons_self))
          (ih fun v hv ↦ hl v (List.mem_cons_of_mem _ hv))
    simp only [map_mul]
    exact mul_mem_expansions (fun w hw w' hw' ↦ S.mul_mem_fewer (by omega)
      (S.filt_le_fewer _ hw) hw') (S.act_mem_expansions hD hY) h2

variable [CompactSpace G] [MeasurableSpace (V → G)] [BorelSpace (V → G)]

/-- The average over the gauge transformations away from the roots. -/
theorem exists_isAverage_transportSpan (hD : Continuous D) {q : ∀ x, Λ.Path (root Λ x) x}
    (hq : ∀ (x : V) (g : E → G), root Λ x = x → (q x).holonomy g = 1)
    (μ : Measure (V → G)) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] {k : ℕ} {X : 𝓐}
    (hX : X ∈ S.transportSpan q k) :
    ∃ R, ∃ Y ∈ S.entrySpan R k, IsAverage μ (fun h ↦ S.act (awayRoots Λ h) X) Y := by
  classical
  induction hX using Submodule.span_induction with
  | zero => exact ⟨∅, 0, zero_mem _, by simpa only [map_zero] using IsAverage.zero⟩
  | add X X' _ _ h h' =>
    obtain ⟨R, Y, hY, h⟩ := h
    obtain ⟨R', Y', hY', h'⟩ := h'
    exact ⟨R ∪ R', _, add_mem (entrySpan_mono Finset.subset_union_left k hY)
      (entrySpan_mono Finset.subset_union_right k hY'), by simpa only [map_add] using h.add h'⟩
  | smul c X _ h =>
    obtain ⟨R, Y, hY, h⟩ := h
    exact ⟨R, _, Submodule.smul_mem _ c hY, by simpa only [map_smul] using h.smul c⟩
  | mem X hX =>
    obtain ⟨i, Y, L, hY, hL, hd, rfl⟩ := hX
    obtain ⟨Y₁, hY₁, h⟩ := S.exists_isAverage_awayRoots hD hq μ hY
    obtain ⟨R, hR⟩ := closedSpan_mul_mem hY₁ (fun t ht ↦ (hL t ht).2) hd
    refine ⟨R, _, hR, ?_⟩
    have hact : ∀ h, S.act (awayRoots Λ h) (L.map fun t ↦ t.2.2).prod =
        (L.map fun t ↦ t.2.2).prod := fun h ↦ by
      rw [map_list_prod, List.map_map]
      refine congrArg _ (List.map_congr_left fun t ht ↦ (hL t ht).2.act_eq ?_)
      rw [← (hL t ht).1]
      exact awayRoots_root h t.1
    simp only [map_mul, hact]
    exact h.map (LinearMap.mulRight ℂ _)

/-- The average over the gauge transformations at the vertex `r` removes the entries at `r`, up to
terms with fewer fields. -/
theorem exists_isAverage_entrySpan (hD : Continuous D) (hdet : ∀ g, (D g).det = 1)
    (hSU : ∀ U ∈ specialUnitaryGroup (Fin N) ℂ, ∃ g, D g = U) (μ : Measure (V → G))
    [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [DecidableEq V] {r : V} {R : Finset V} {k : ℕ}
    {X : 𝓐} (hX : X ∈ S.entrySpan (insert r R) k) :
    ∃ Y ∈ S.entrySpan R k ⊔ S.fewer k,
      IsAverage μ (fun h ↦ S.act (Pi.mulSingle r (h r)) X) Y := by
  have hcont : Continuous fun h : V → G ↦ (Pi.mulSingle r (h r) : V → G) :=
    (continuous_mulSingle r).comp (continuous_apply r)
  induction hX using Submodule.span_induction with
  | zero => exact ⟨0, zero_mem _, by simpa only [map_zero] using IsAverage.zero⟩
  | add X X' _ _ h h' =>
    obtain ⟨Y, hY, h⟩ := h
    obtain ⟨Y', hY', h'⟩ := h'
    exact ⟨_, add_mem hY hY', by simpa only [map_add] using h.add h'⟩
  | smul c X _ h =>
    obtain ⟨Y, hY, h⟩ := h
    exact ⟨_, Submodule.smul_mem _ c hY, by simpa only [map_smul] using h.smul c⟩
  | mem X hX =>
    obtain ⟨i, t, L, ht, ht', hL, hd, rfl⟩ := hX
    -- the entries at `r` are moved to the left
    let L₁ := L.filter fun s ↦ s.1 = r
    let L₂ := L.filter fun s ↦ ¬ s.1 = r
    have hperm : L.Perm (L₁ ++ L₂) := by
      simpa [L₁, L₂] using (List.filter_append_perm (fun s : V × ℕ × 𝓐 ↦ s.1 = r) L).symm
    have hL₁ : ∀ s ∈ L₁, S.IsEntryAt r s.2.1 s.2.2 := fun s hs ↦ by
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hs
      have h2 : s.1 = r := by simpa using h2
      exact h2 ▸ (hL s h1).2
    have hL₂ : ∀ s ∈ L₂, s.1 ≠ r ∧ s.1 ∈ R ∧ S.IsEntryAt s.1 s.2.1 s.2.2 := fun s hs ↦ by
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hs
      have h2 : s.1 ≠ r := by simpa using h2
      exact ⟨h2, (Finset.mem_insert.mp (hL s h1).1).resolve_left h2, (hL s h1).2⟩
    obtain ⟨z, hz⟩ := exists_perm_prod_sub_mem_of_isEntryAt (fun s hs ↦ (hL s hs).2) hperm
    have hsum : (L.map fun s ↦ s.2.1).sum =
        (L₁.map fun s ↦ s.2.1).sum + (L₂.map fun s ↦ s.2.1).sum := by
      rw [(hperm.map _).sum_eq, List.map_append, List.sum_append]
    obtain ⟨Y, hY, hav⟩ := exists_isAverage_prod hD hSU μ hL₁
    set P := (L.map fun s ↦ s.2.2).prod
    set P₁ := (L₁.map fun s ↦ s.2.2).prod
    set P₂ := (L₂.map fun s ↦ s.2.2).prod
    rw [List.map_append, List.prod_append] at hz
    have hlow : t * (P - z • (P₁ * P₂)) ∈ S.fewer k :=
      S.mul_mem_fewer (by omega) ht' hz
    obtain ⟨Z, hZ, hZ'⟩ := exists_isAverage (μ := μ)
      (expansions_comp (act_mem_expansions_fewer hD hlow) hcont)
    have hact : ∀ h : V → G, S.act (Pi.mulSingle r (h r)) P₂ = P₂ := fun h ↦ by
      rw [map_list_prod, List.map_map]
      exact congrArg _ (List.map_congr_left fun s hs ↦ (hL₂ s hs).2.2.act_eq
        (Pi.mulSingle_eq_of_ne (hL₂ s hs).1 _))
    refine ⟨z • (t * Y * P₂) + Z, add_mem (Submodule.smul_mem _ z ?_)
      (Submodule.mem_sup_right hZ), ?_⟩
    · obtain ⟨A, hA, B, hB, rfl⟩ := Submodule.mem_sup.mp hY
      rw [mul_add, add_mul]
      refine Submodule.add_mem_sup (Submodule.subset_span ⟨i + (L₁.map fun s ↦ s.2.1).sum, t * A,
        L₂, mul_mem ht hA.1, S.mul_mem_fewer (by omega) ht' hA.2, fun s hs ↦ (hL₂ s hs).2,
        by omega, rfl⟩) ?_
      exact S.mul_mem_fewer (i := i + (L₁.map fun s ↦ s.2.1).sum) (by omega)
        (S.mul_mem_fewer (by omega) ht' hB) (prod_mem_fewer_of_isEntryAt fun s hs ↦ (hL₂ s hs).2.2)
    · have h1 := (hav.map ((LinearMap.mulRight ℂ P₂).comp (LinearMap.mulLeft ℂ t))).smul z
      refine (congrArg (IsAverage μ · _) (funext fun h ↦ ?_)).mpr (h1.add hZ')
      have h2 : t * P = z • (t * P₁ * P₂) + t * (P - z • (P₁ * P₂)) := by
        rw [mul_sub, mul_smul_comm, mul_assoc]
        abel
      rw [h2, map_add, map_smul, map_mul, map_mul, hact, S.act_of_mem_stringAlgebra hdet _ ht]
      rfl

omit [MeasurableSpace (V → G)] [BorelSpace (V → G)] in
theorem mem_stringAlgebra_of_mem_fewer (hD : Continuous D) (hdet : ∀ g, (D g).det = 1)
    (hSU : ∀ U ∈ specialUnitaryGroup (Fin N) ℂ, ∃ g, D g = U) (k : ℕ) : ∀ {X : 𝓐},
      X ∈ S.fewer k → (∀ h, S.act h X = X) → X ∈ S.stringAlgebra := by
  classical
  let : MeasurableSpace (V → G) := borel _
  have : BorelSpace (V → G) := ⟨rfl⟩
  let μ : Measure (V → G) := Measure.haarMeasure ⊤
  have hμ : IsProbabilityMeasure μ := ⟨by
    have h := Measure.haarMeasure_self (G := V → G) (K₀ := ⊤)
    rwa [TopologicalSpace.PositiveCompacts.coe_top] at h⟩
  obtain ⟨q, hq⟩ := exists_rootPath Λ G
  -- an invariant equals the sum of the averages of its terms
  have havg : ∀ {k : ℕ} {X Y Z Y₁ : 𝓐} {κ : (V → G) → V → G}, (∀ h, S.act h X = X) →
      Continuous κ → Y + Z = X → Z ∈ S.fewer k →
        IsAverage μ (fun h ↦ S.act (κ h) Y) Y₁ → X - Y₁ ∈ S.fewer k := by
    intro k X Y Z Y₁ κ hinv hκ hYZ hZ hav
    obtain ⟨Z₁, hZ₁, hZ₁'⟩ := exists_isAverage (μ := μ)
      (expansions_comp (act_mem_expansions_fewer hD hZ) hκ)
    have h : X = Y₁ + Z₁ := by
      refine (isAverage_const (μ := μ) X).unique ?_
      convert hav.add hZ₁' using 1
      funext h
      rw [Function.comp_apply, ← map_add, hYZ, hinv]
    rwa [h, add_sub_cancel_left]
  induction k with
  | zero =>
    intro X hX _
    rw [S.fewer_zero, Submodule.mem_bot] at hX
    exact hX ▸ zero_mem _
  | succ k ih =>
    intro X hX hinv
    -- the entries at the vertices of a finite set are removed one vertex after the other
    have hR : ∀ R : Finset V, X ∈ S.entrySpan R k ⊔ S.fewer k →
        X ∈ S.entrySpan ∅ k ⊔ S.fewer k := by
      intro R
      induction R using Finset.induction_on with
      | empty => exact id
      | insert r R _ ihR =>
        intro h
        obtain ⟨Y, hY, Z, hZ, hYZ⟩ := Submodule.mem_sup.mp h
        obtain ⟨Y₁, hY₁, hav⟩ := exists_isAverage_entrySpan hD hdet hSU μ hY
        refine ihR ?_
        have := havg hinv ((continuous_mulSingle r).comp (continuous_apply r)) hYZ hZ hav
        simpa using add_mem hY₁ (Submodule.mem_sup_right this)
    obtain ⟨Y, hY, Z, hZ, hYZ⟩ := Submodule.mem_sup.mp (fewer_le_transportSpan q k hX)
    obtain ⟨R, Y₁, hY₁, hav⟩ := exists_isAverage_transportSpan hD hq μ hY
    have h1 := havg hinv continuous_awayRoots hYZ hZ hav
    obtain ⟨A, hA, B, hB, hAB⟩ := Submodule.mem_sup.mp (hR R (by
      simpa using Submodule.add_mem_sup hY₁ h1))
    have hA := entrySpan_empty_le k hA
    rw [← hAB]
    refine add_mem hA (ih hB fun h ↦ ?_)
    rw [eq_sub_of_add_eq' hAB, map_sub, hinv, S.act_of_mem_stringAlgebra hdet h hA]

omit [MeasurableSpace (V → G)] [BorelSpace (V → G)] in
variable (S) in
/-- **The Wilson loops, the strings and the junctions, with insertions of electric fields,
generate the gauge-invariant operators.** For a compact group with a continuous representation `D`
onto `SU(N)`, on any lattice, finite or infinite, with bosonic or fermionic matter: a polynomial
in the matrix elements of the links, the electric fields and the creation and annihilation
multiplets is gauge invariant if and only if it is a polynomial in the traces of closed lines, the
strings `ψ† K ψ` and the junctions of `N` creation or of `N` annihilation multiplets. -/
theorem mem_stringAlgebra_iff (hD : Continuous D) (hdet : ∀ g, (D g).det = 1)
    (hSU : ∀ U ∈ specialUnitaryGroup (Fin N) ℂ, ∃ g, D g = U) (X : 𝓐) :
    X ∈ S.stringAlgebra ↔ X ∈ S.fieldAlgebra ∧ ∀ k, S.act k X = X := by
  refine ⟨fun h ↦ ⟨S.stringAlgebra_le_fieldAlgebra h,
    fun k ↦ S.act_of_mem_stringAlgebra hdet k h⟩, fun ⟨h, hinv⟩ ↦ ?_⟩
  obtain ⟨k, hk⟩ := S.exists_mem_fewer h
  exact mem_stringAlgebra_of_mem_fewer hD hdet hSU k hk hinv

end Generation

end GaugeMatterFields

end LGT
