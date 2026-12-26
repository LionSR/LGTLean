/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupThermalNetwork
import LGTLean.Examples.PlacedBonds
import LGTLean.Examples.PlacedFermionAreaLaw
import LGTLean.Models.YangMills.FreeParity
import LGTLean.Reduction.FamilyProjection
import LGTLean.Reduction.PositionParityThermal

/-!
# Tensor networks for the thermal states of a compact lattice gauge theory with fermions

Let `H = Σ_e a_e E_e² + Σ_v M_v + Σ_p (β_p tr U_p + h.c.) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)` be the
Hamiltonian of a compact group of `N × N` matrices with canonical fermions at the vertices of a
finite lattice, **without a cutoff of the electric field**, and let `ρ` be its Gibbs state on the
gauge-invariant states at the inverse temperature `β₀`. The lattice is placed in a region of the
plane (`LGT.YangMills.MatterLattice.IsPlacedLattice`), for example an open square or a folded torus.

In the Jordan–Wigner transformation the hopping terms have strings and are not local. So the state
is **encoded** in a system with one more qubit at every edge of the region of the plane, by an
operator `𝒥` (`LGT.YangMills.fermionEncoding`):

* `𝒥` is an isometry on the space of all states (`LGT.YangMills.inner_fermionEncoding`), and it
  keeps the states of the links and the vertices
  (`LGT.YangMills.fermionEncoding_apply_of_eigen`);
* every plaquette and every hopping term, with its strings, acts on the encoded states as a
  self-adjoint operator on the links, vertices and edges near the term
  (`LGT.YangMills.exists_local_term_fermionEncoding`).

**The theorem** (`LGT.YangMills.IsLinkBasis.exists_fermion_thermal_network`). For every `β₀ > 0`
and `0 < ε ≤ 1` there is a density matrix `σ` on finitely many states of every link, vertex and
edge with `|tr (𝒥 ρ 𝒥† O) - tr (σ O)| ≤ ε ‖O‖` for all bounded operators `O` of the encoded system.
It is a tensor network with a tensor at every link, vertex and edge and bonds between those at a
common position, of dimension at most `exp (C (1 + β₀) log² (K (1 + β₀ + 1/β₀)/ε))`, `K` the number
of the vertices, links, plaquettes and edges. It is invariant, exactly, under the gauge
transformations and the other local conditions on the encoded states
(`LGT.YangMills.encodedSymmetries`). `C` does not depend on the size of the lattice, on `β₀` or on
`ε`. The Gibbs state exists (`LGT.YangMills.IsLinkBasis.exists_isFermionGibbsState`), and it
contains the states of both parities of the number of the fermions.

**What is not proved.** The tensor network is one for the encoded state. `𝒥` contains a sign of
pairs of distant edges, and it is not claimed that `ρ` itself, in the basis of the Jordan–Wigner
transformation, or as a network of fermionic tensors, has small bond dimensions. The lattice has two
space dimensions: in more dimensions it is not proved here that plaquettes fill the closed paths.
The bound grows with `β₀`; nothing is said about ground states. No purification of `σ` and no
efficient contraction is claimed.

*Proof.* The encoded Gibbs state is the Gibbs state of a local Hamiltonian on the functions fixed by
commuting local projections (`LGT.PositionParity.isThermalFamily_encode`), and
`LGT.exists_network_thermal_bound` applies. The Gauss law of the auxiliary field is not imposed at
the last position `x₀`, so that both parities of the number of the fermions occur
(`LGTLean/Models/YangMills/FreeParity.lean`). See `docs/conjectures/thermal_states.md`, section 3.
-/

open Finset ManyBody Matrix MeasureTheory LGT.RepFunctions LGT.LocalCutoff LGT.PositionParity
  LGT.FluxTail
open scoped InnerProductSpace lp TensorProduct ComplexOrder

noncomputable section

namespace LGT

namespace YangMills

open MatterSites MatterLattice GaugeSystem

universe uκ um uV uE

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ : Type uκ} {m : Type um} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]

/-- **The Gibbs state on the gauge-invariant states with fermions**, of the Hamiltonian
`H = Σ_e a_e E_e² + Σ_v M_v + Σ_p (β_p tr U_p + h.c.) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)` with the
Jordan–Wigner strings of the order `r` of the vertices, at the inverse temperature `β₀`: an
orthonormal basis `ψ_k` of the gauge-invariant states, `H ψ_k = λ_k ψ_k`, and the weights `p_k`. -/
structure IsFermionGibbsState {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [Fintype P] (b : Module.Basis κ ℂ (Space D)) (bm : Module.Basis m ℂ Mm)
    (ev : κ → ℝ) (o : κ) (μ₀ : m) (Λ : Lattice V E) (matter : V → Matter D (Module.End ℂ Mm))
    (τ : V → Module.End ℂ Mm) (r : V ↪ ℕ) (pl : P → Σ x : V, Λ.Path x x) (a : E → ℝ)
    (M : V → m → ℝ) (β : P → ℂ) (t : E → ℂ) (β₀ : ℝ) {η : Type*}
    (ψ : η → ConfigL2 (E ⊕ V) (κ × m)) (lam p : η → ℝ) (z : ℝ) : Prop where
  /-- The vectors are gauge invariant. -/
  physical : ∀ k, ψ k ∈ physicalSubspace b bm Λ matter o μ₀
  /-- They are orthonormal. -/
  orthonormal : Orthonormal ℂ ψ
  /-- They are a basis of the gauge-invariant states. -/
  complete : ∀ x ∈ physicalSubspace b bm Λ matter o μ₀,
    HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2)
  /-- They are eigenvectors, `H ψ_k = λ_k ψ_k`. -/
  eigen : ∀ k x, latticeEnergy ev a M x * ψ k x +
    (∑ q, fermionCoupling b bm Λ matter τ r pl β t q) (ψ k) x = lam k * ψ k x
  /-- The weights are the Gibbs weights. -/
  weight_eq : ∀ k, p k = Real.exp (-(β₀ * lam k)) / z
  /-- Their sum is one. -/
  hasSum : HasSum p 1

section Defs

variable {V E Pq P F Q : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype Pq] [LinearOrder P] [Fintype P] [Fintype F] [DecidableEq F]

/-- **The encoding of the fermions** into the system with a qubit at every edge of the graph `Γ` of
the positions: the operator `W J` for the parities at the positions, without a condition at `x₀`. -/
def fermionEncoding (κ : Type*) (Γ : Lattice P F) (pos : E ⊕ V → P) (q : V → m → ℂ) (x₀ : P)
    (o : κ) (μ₀ : m) :
    ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 ((E ⊕ V) ⊕ F) ((κ × m) × Bool) :=
  encode Γ (freeParity x₀ (positionParity κ (fun _ ↦ 1) pos q)) (o, μ₀)

/-- **The local conditions on the encoded states**: the gauge transformations at the vertices, the
idle factors, the Gauss laws of the auxiliary field at the positions, except at `x₀`, and its fluxes
through the plaquettes of `Γ`. -/
def encodedSymmetries (b : Module.Basis κ ℂ (Space D)) (bm : Module.Basis m ℂ Mm) (Λ : Lattice V E)
    (matter : V → Matter D (Module.End ℂ Mm)) (Γ : Lattice P F) (plaq : Q → Σ x : P, Γ.Path x x)
    (pos : E ⊕ V → P) (q : V → m → ℂ) (x₀ : P) (o : κ) (μ₀ : m) :
    Set (ConfigL2 ((E ⊕ V) ⊕ F) ((κ × m) × Bool) →L[ℂ]
      ConfigL2 ((E ⊕ V) ⊕ F) ((κ × m) × Bool)) :=
  ⋃ v, familyOperators (enlargedFamily (b.tensorProduct bm) Γ
    (freeParity x₀ (positionParity κ (fun _ ↦ 1) pos q)) (o, μ₀) pos plaq
      (symmetryFamily b bm Λ matter o μ₀)) v

end Defs

section Lemmas

variable {V E Pq P F Q : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype Pq] [LinearOrder P] [Fintype P] [Fintype F] [DecidableEq F] [Fintype Q]
  {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {ev : κ → ℝ} {o : κ} {μ₀ : m}
  {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm}
  {q : V → m → ℂ} {r : V ↪ ℕ} {pl : Pq → Σ x : V, Λ.Path x x} {a : E → ℝ} {M : V → m → ℝ}
  {β : Pq → ℂ} {t : E → ℂ} {β₀ a₀ a₁ B M₁ : ℝ} {η : Type*} {ψ : η → ConfigL2 (E ⊕ V) (κ × m)}
  {lam p : η → ℝ} {z : ℝ} {f : κ → ℕ}

variable (b bm Λ matter τ r pl β t M M₁) in
/-- All bounded terms: the plaquettes, the hopping terms with their strings, and the masses. -/
def fermionFullTerm (k : (Pq ⊕ E) ⊕ V) :
    ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m) :=
  letI := rankOrder r
  hermitianTerm (Sum.elim (Sum.elim β t) (fun _ ↦ ((M₁ / 2 : ℝ) : ℂ)) k)
    (fullTerm b bm Λ pl matter τ M M₁ k) (fullTermAdjoint b bm Λ pl matter τ M M₁ k)

/-- **The terms commute with the symmetries**, the masses included. -/
theorem commute_fermionFullTerm (hF : IsFermionMatter bm matter τ q)
    (h : IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁)
    (hf : IsUnitaryLink b f (linkU D) (linkUrev D))
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) (r : V ↪ ℕ) (o : κ) (μ₀ : m)
    (k : (Pq ⊕ E) ⊕ V) : ∀ U ∈ physicalSymmetries b bm Λ matter o μ₀,
      Commute (fermionFullTerm b bm Λ matter τ r pl M β t M₁ k) U := by
  rcases k with k | v
  · rintro _ (⟨v, g, rfl⟩ | ⟨s, rfl⟩)
    · exact (hF.commute_gaugeL2 hf r hl hr _ k).symm
    · exact (hF.commute_idleSign hf r o μ₀ s k).symm
  · have h1 := isSiteTerm_massUnitary (b := b) (bm := bm) (E := E) f M₁ M v
    rintro _ (⟨w, g, rfl⟩ | ⟨s, rfl⟩)
    · obtain ⟨h2, h3⟩ := h.conj_gauge_massUnitary (b := b) (Λ := Λ) (Pi.mulSingle w g) v
      exact (commute_gaugeL2_hermitianTerm hl hr hF.unitary h1 _ _ h2 h3).symm
    · obtain ⟨-, h2⟩ := MatterSites.commute_idleSign (V := V) (E := E) (b := b) (bm := bm) o μ₀ s
      exact (commute_extendL2 (isL2Bounded_idleSign o μ₀ s) (h1.isL2Bounded_smul_add _)
        (((h2 v _).smul_right _).add_right ((h2 v _).smul_right _))).symm

theorem isSelfAdjoint_fermionFullTerm (hF : IsFermionMatter bm matter τ q)
    (hf : IsUnitaryLink b f (linkU D) (linkUrev D)) (r : V ↪ ℕ) (k : (Pq ⊕ E) ⊕ V) :
    IsSelfAdjoint (fermionFullTerm b bm Λ matter τ r pl M β t M₁ k) := by
  rcases k with k | v
  · exact hF.isSelfAdjoint hf r k
  · exact (isSiteTerm_massUnitary (b := b) (bm := bm) (E := E) f M₁ M v).isSelfAdjoint _

/-- The masses as bounded terms. -/
theorem sum_fermionFullTerm_apply (hM : ∀ v μ, |M v μ| ≤ M₁) (y : ConfigL2 (E ⊕ V) (κ × m))
    (x : E ⊕ V → κ × m) : (∑ k, fermionFullTerm b bm Λ matter τ r pl M β t M₁ k) y x =
      (∑ q, fermionCoupling b bm Λ matter τ r pl β t q) y x +
        (∑ v, M v (x (.inr v)).2 : ℝ) * y x := by
  rw [Fintype.sum_sum_type, _root_.add_apply, lp.coeFn_add, Pi.add_apply]
  congr 1
  rw [_root_.sum_apply, lp.coeFn_sum, Finset.sum_apply, Complex.ofReal_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun v _ ↦ hermitianTerm_massUnitary_apply hM v y x

/-- The electric energy of a gauge-invariant state, with that of the idle factors. -/
theorem sum_electricWeight_mul (hev0 : ev o = 0) {y : ConfigL2 (E ⊕ V) (κ × m)}
    (hy : y ∈ physicalSubspace b bm Λ matter o μ₀) (x : E ⊕ V → κ × m) :
    ((∑ s, (electricWeight a a₀ s * ev (x s).1 + 0) : ℝ) : ℂ) * y x =
      ((∑ e, a e * ev (x (.inl e)).1 : ℝ) : ℂ) * y x := by
  by_cases h0 : y x = 0
  · rw [h0, mul_zero, mul_zero]
  · rw [Fintype.sum_sum_type]
    have h3 : ∑ v, (electricWeight a a₀ (.inr v) * ev (x (.inr v)).1 + 0) = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by
        rw [fst_eq_of_mem_physicalSubspace hy h0 v, hev0, mul_zero, add_zero]
    rw [h3]
    simp [electricWeight]

/-- **The Gibbs state as a thermal family** with the masses among the bounded terms, and with the
electric energy of the idle factors. -/
theorem IsFermionGibbsState.isThermalFamily
    (h : IsFermionGibbsState b bm ev o μ₀ Λ matter τ r pl a M β t β₀ ψ lam p z)
    (hM : ∀ v μ, |M v μ| ≤ M₁) (hev0 : ev o = 0) :
    IsThermalFamily (fun k ↦ ∑ s, (electricWeight a a₀ s * ev (k s).1 + 0))
      (∑ k, fermionFullTerm b bm Λ matter τ r pl M β t M₁ k) β₀ ψ lam p z where
  orthonormal := h.orthonormal
  eigen k x := by
    have h1 := sum_fermionFullTerm_apply (b := b) (bm := bm) (Λ := Λ) (matter := matter) (τ := τ)
      (r := r) (pl := pl) (β := β) (t := t) hM (ψ k) x
    have h2 := sum_electricWeight_mul (a := a) (a₀ := a₀) hev0 (h.physical k) x
    have h4 := h.eigen k x
    rw [latticeEnergy, Complex.ofReal_add] at h4
    rw [h1, h2]
    linear_combination h4
  pos := by
    by_contra hz
    have h1 := h.hasSum.nonpos fun k ↦ by
      rw [h.weight_eq]
      exact div_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (not_lt.1 hz)
    linarith
  weight_eq := h.weight_eq
  hasSum := h.hasSum

variable {Λ' : Finset (ℤ × ℤ)} {φ : P ≃ ↥Λ'} {pos : E ⊕ V → P} {Γ : Lattice P F}
  {plaq : Q → Σ x : P, Γ.Path x x} {ctr : Q → ↥Λ'} {b₀ d d' : ℕ} {x₀ : P}

/-- **Every term is dressed**, without a condition on the auxiliary field at the last position. -/
theorem exists_dressedTerm_freeParity (hF : IsFermionMatter bm matter τ q)
    (hΛ : IsPlacedLattice Λ pl (φ ∘ pos) b₀ d) (hΓ : IsPlaneGraph φ Γ plaq ctr d')
    (h : IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁)
    (hf : IsUnitaryLink b f (linkU D) (linkUrev D)) (hx₀ : ∀ x, x ≤ x₀) (o : κ) (μ₀ : m)
    (k : (Pq ⊕ E) ⊕ V) :
    letI := rankOrder r
    ∃ Y Y', IsDressed Γ (freeParity x₀ (positionParity κ (fun _ ↦ 1) pos q)) (termFlips Γ Λ pos k)
        ((termFlips Γ Λ pos k).biUnion Γ.dressing) (fullTerm b bm Λ pl matter τ M M₁ k)
        (fullTermAdjoint b bm Λ pl matter τ M M₁ k) Y Y' ∧
      IsSiteTerm (fun x : κ × m ↦ f x.1) (dressedVertexSites Λ pl pos k) Y Y'
        ((max (Fintype.card n) 1 : ℕ) : ℝ) (max (loopProducts (Fintype.card n)) 1) ∧
      ∀ i, ∀ a ∈ symmetryFamily b bm Λ matter o μ₀ i, Commute a.1 Y ∧ Commute a.1 Y' := by
  letI := rankOrder r
  obtain ⟨Y, Y', h1, h2, h3⟩ := exists_dressedTerm_of_agree (b := b) hF hΛ hΓ h
    (σ₀ := fun _ ↦ 1) (fun _ ↦ one_mul 1) hf o μ₀ k
  refine ⟨Y, Y', ?_, h2, h3⟩
  have hq2 : ∀ v ν, q v ν * q v ν = 1 :=
    string_value_mul_self hF.string_apply fun v ↦ (hF.string v).mul_self
  have hqs : ∀ s x, siteSign E κ q s x * siteSign E κ q s x = 1 := by
    rintro (e | v) x
    exacts [one_mul 1, hq2 v _]
  refine IsDressed.freeParity (w₁ := positionParity κ (fun x ↦ if x = x₀ then -1 else 1) pos q)
    (siteParity_mul_self (fun _ ↦ one_mul 1) hqs pos) (fun x hx k ↦ ?_) (fun k ↦ ?_)
    (h1 _ (fun _ ↦ one_mul 1) fun _ _ _ ↦ rfl) (h1 _ (fun x ↦ ?_) fun x y hxy ↦ ?_)
  · rw [positionParity, positionParity, PositionParity.siteParity, PositionParity.siteParity,
      ite_eq_right hx]
  · rw [positionParity, positionParity, PositionParity.siteParity, PositionParity.siteParity,
      ite_eq_left rfl, one_mul, neg_one_mul]
  · split_ifs <;> norm_num
  · exact ite_eq_right (hxy.trans_le (hx₀ y)).ne

/-- The sites of a dressed term are close to its centre, if the order of the vertices is one by the
positions. -/
theorem edist_dressedSites_rank_le (hΛ : IsPlacedLattice Λ pl (φ ∘ pos) b₀ d)
    (hΓ : IsPlaneGraph φ Γ plaq ctr d') (hpos : ∀ v w, pos (.inr v) < pos (.inr w) → r v < r w)
    (k : (Pq ⊕ E) ⊕ V) :
    letI := rankOrder r
    ∀ y ∈ dressedSites Γ Λ pl pos k,
      (planeDomainGraph Λ').edist (termCentre φ pl pos k) (fieldPos φ pos Γ y) ≤ (2 : ℕ) := by
  letI := rankOrder r
  exact edist_dressedSites_le hΛ hΓ hpos k

/-- The symmetries do not change the parities, for matter operators with the strings of an order. -/
theorem shiftsParity_symmetryFamily_rank (r : V ↪ ℕ) (hF : IsFermionMatter bm matter τ q)
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) (o : κ) (μ₀ : m) (i : V ⊕ (E ⊕ V)) :
    ∀ a ∈ symmetryFamily b bm Λ matter o μ₀ i,
      IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m)) a.1 1 ∧
      ShiftsParity Γ (positionParity κ (fun _ ↦ 1) pos q) (fun _ ↦ false)
        (extendL2 (configBasisL2 (E ⊕ V) (κ × m)) a.1) := by
  letI := rankOrder r
  exact shiftsParity_symmetryFamily hF (fun _ ↦ one_mul 1) hl hr o μ₀ i

/-- **The local conditions as a family of products of unitary operators** that commutes with the
dressed terms. -/
theorem exists_isUnitaryProductFamily_encoded (r : V ↪ ℕ) (hF : IsFermionMatter bm matter τ q)
    (hΛ : IsPlacedLattice Λ pl (φ ∘ pos) b₀ d) (hΓ : IsPlaneGraph φ Γ plaq ctr d')
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hev : ∀ g g' k l, b.repr ((leftHom D g * rightHom D g') (b l)) k ≠ 0 → ev k = ev l)
    {C₁ : ℝ} (hC₁ : 0 < C₁) (ha₀ : 0 < a₀)
    {Y Y' : (Pq ⊕ E) ⊕ V → Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)}
    {X X' : (Pq ⊕ E) ⊕ V → Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)} {C : ℝ} {N : ℕ}
    {S : (Pq ⊕ E) ⊕ V → Finset (E ⊕ V)}
    (hY : ∀ k, IsDressed Γ (freeParity x₀ (positionParity κ (fun _ ↦ 1) pos q))
      (termFlips Γ Λ pos k) ((termFlips Γ Λ pos k).biUnion Γ.dressing) (X k) (X' k) (Y k) (Y' k))
    (hYs : ∀ k, IsSiteTerm (fun x : κ × m ↦ casimirHeight C₁ (ev x.1)) (S k) (Y k) (Y' k) C N)
    (hYc : ∀ k i, ∀ a ∈ symmetryFamily b bm Λ matter o μ₀ i,
      Commute a.1 (Y k) ∧ Commute a.1 (Y' k)) (c : (Pq ⊕ E) ⊕ V → ℂ) :
    ∃ 𝔅 : PlanarBounds, IsUnitaryProductFamily (qubitBasis (b.tensorProduct bm)) 𝔅
      (fieldPos φ pos Γ)
      (fun k ↦ hermitianTerm (c k)
        (liftEnd F (Y k) * edgeEnd (E ⊕ V) (κ × m) (termFlips Γ Λ pos k)
          ((termFlips Γ Λ pos k).biUnion Γ.dressing))
        (liftEnd F (Y' k) * edgeEndAdjoint (E ⊕ V) (κ × m) (termFlips Γ Λ pos k)
          ((termFlips Γ Λ pos k).biUnion Γ.dressing)))
      (fun l : (κ × m) × Bool ↦ casimirHeight C₁ (ev l.1.1)) (fieldEnergy a a₀ ev)
      (enlargedFamily (b.tensorProduct bm) Γ
        (freeParity x₀ (positionParity κ (fun _ ↦ 1) pos q)) (o, μ₀) pos plaq
          (symmetryFamily b bm Λ matter o μ₀)) (conditionSites Γ plaq Λ pos) := by
  letI := rankOrder r
  set 𝔅 := matterBounds b₀ 1 1 (32 * (3 * b₀ + 2 * d' + 1)) 6 hC₁ ha₀ le_rfl zero_le_one
    (le_refl (0 : ℝ)) 0 with h𝔅
  refine ⟨𝔅, ?_⟩
  have hsym := shiftsParity_symmetryFamily (b := b) (Λ := Λ) (Γ := Γ) (pos := pos) hF
    (σ := fun _ ↦ 1) (fun _ ↦ one_mul 1) hl hr o μ₀
  have h₀ := MatterSites.isUnitaryProductFamily_of_translate (Λ := Λ) (matter := matter) hl hr
    hF.unitary hev (𝔅 := 𝔅) (pos := φ ∘ pos) (Tm := (Empty.elim : Empty →
      ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)))
    (f := fun x : κ × m ↦ casimirHeight C₁ (ev x.1))
    (u := fun s x ↦ electricWeight a a₀ s * ev x.1 + 0) (fun x y hxy ↦ by simp only [hxy])
    (fun s x y hxy ↦ by simp only [hxy]) o μ₀ (fun g p ↦ p.elim) (fun s p ↦ p.elim)
    (fun w s hs s' hs' ↦ (hΛ.toIsPlacement.edist_symmetrySites_le w s hs s' hs').trans
      (by simp only [h𝔅, matterBounds]; norm_num))
    fun s ↦ (card_symmetrySites_le s).trans (by simp only [h𝔅, matterBounds]; omega)
  have hflip : ∀ p : (Pq ⊕ E) ⊕ V, ∃ I, IsEdgeString Γ I (termFlips Γ Λ pos p)
      ((termFlips Γ Λ pos p).biUnion Γ.dressing) := by
    rintro ((p | e) | v)
    · exact ⟨∅, isEdgeString_empty⟩
    · rcases isEdgeOf_linkEdge hΛ.toIsPlacement hΓ e with ⟨h3, -⟩ | ⟨f, h3, -⟩
      · have h4 : termFlips Γ Λ pos (.inl (.inr e) : (Pq ⊕ E) ⊕ V) = ∅ := h3
        rw [h4]; exact ⟨∅, isEdgeString_empty⟩
      · have h4 : termFlips Γ Λ pos (.inl (.inr e) : (Pq ⊕ E) ⊕ V) = {f} := h3
        rw [h4, Finset.singleton_biUnion]; exact ⟨_, isEdgeString_singleton f⟩
    · exact ⟨∅, isEdgeString_empty⟩
  exact isUnitaryProductFamily_enlarged (Γ := Γ)
    (w := freeParity x₀ (positionParity κ (fun _ ↦ 1) pos q))
    (o := (o, μ₀)) (pos := pos) (plaq := plaq) (D := 𝔅) (ps' := fieldPos φ pos Γ)
    (R := termFlips Γ Λ pos) (z := c) (uF := fun _ x ↦ a₀ * ev x.1 + 0) h₀ hYs
    (fun p ↦ ⟨(hY p).shifts_term, (hY p).shifts_term_adjoint⟩) hflip
    (fun i a' ha' p ↦ hYc p i a' ha') (fun i a' ha' ↦ (hsym i a' ha').2.freeParity) hΓ.exists_bit
    hΓ.exists_edge_at
    (fun i ↦ edist_le_of_centre (r := 3) (by simp only [h𝔅, matterBounds]; norm_num)
      (edist_conditionSites_le hΛ hΓ i))
    fun y ↦ (card_filter_conditionSites_le hΛ hΓ y).trans (by
      simp only [h𝔅, matterBounds]; exact le_rfl)

/-- **The encoding is an isometry.** -/
theorem inner_fermionEncoding (hF : IsFermionMatter bm matter τ q)
    (hconn : (planeDomainGraph Λ').Preconnected) (hΓ : IsPlaneGraph φ Γ plaq ctr d') (o : κ)
    (μ₀ : m) (y y' : ConfigL2 (E ⊕ V) (κ × m)) :
    ⟪fermionEncoding κ Γ pos q x₀ o μ₀ y, fermionEncoding κ Γ pos q x₀ o μ₀ y'⟫_ℂ = ⟪y, y'⟫_ℂ := by
  have hq2 : ∀ v ν, q v ν * q v ν = 1 :=
    string_value_mul_self hF.string_apply fun v ↦ (hF.string v).mul_self
  refine inner_encode (sector_freeParity (hΓ.nonempty_path hconn)
    (siteParity_mul_self (fun _ ↦ one_mul 1) ?_ pos) y) y'
  rintro (e | v) x
  exacts [one_mul 1, hq2 v _]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- **The encoding keeps the states of the links and vertices**: a function of the state of one site
is a function of the state of the same site. -/
theorem fermionEncoding_apply_of_eigen [Fintype V] [Fintype E] (s : E ⊕ V) (g : κ × m → ℝ)
    {y y' : ConfigL2 (E ⊕ V) (κ × m)} (h : ∀ k, y' k = g (k s) * y k)
    (K : (E ⊕ V) ⊕ F → (κ × m) × Bool) :
    fermionEncoding κ Γ pos q x₀ o μ₀ y' K =
      g (K (.inl s)).1 * fermionEncoding κ Γ pos q x₀ o μ₀ y K :=
  encode_diag (d := fun k ↦ g (k s)) (d' := fun K ↦ g (K (.inl s)).1) (fun _ _ ↦ rfl) h K

/-- **The encoding makes the Hamiltonian local.** Every plaquette and every hopping term, with its
strings, acts on the encoded states as a self-adjoint operator on the links, vertices and edges
near the term. -/
theorem exists_local_term_fermionEncoding (hF : IsFermionMatter bm matter τ q)
    (hΛ : IsPlacedLattice Λ pl (φ ∘ pos) b₀ d) (hΓ : IsPlaneGraph φ Γ plaq ctr d')
    (h : IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁)
    (hf : IsUnitaryLink b f (linkU D) (linkUrev D))
    (hpos : ∀ v w, pos (.inr v) < pos (.inr w) → r v < r w) (hx₀ : ∀ x, x ≤ x₀) (o : κ) (μ₀ : m)
    (k : Pq ⊕ E) :
    ∃ T' ∈ (configNet ((E ⊕ V) ⊕ F) ((κ × m) × Bool)).region
        (ballRegion φ pos Γ (termCentre φ pl pos (.inl k)) 2),
      IsSelfAdjoint T' ∧ ∀ y, T' (fermionEncoding κ Γ pos q x₀ o μ₀ y) =
        fermionEncoding κ Γ pos q x₀ o μ₀ (fermionCoupling b bm Λ matter τ r pl β t k y) := by
  classical
  obtain ⟨Y, Y', hY, hYs, -⟩ :=
    exists_dressedTerm_freeParity (b := b) (r := r) hF hΛ hΓ h hf hx₀ o μ₀ (.inl k)
  have hSd := isSiteTerm_dressedEnd (F := F) (R := termFlips Γ Λ pos (.inl k : (Pq ⊕ E) ⊕ V))
    (Z := (termFlips Γ Λ pos (.inl k : (Pq ⊕ E) ⊕ V)).biUnion Γ.dressing) hYs
  letI := rankOrder r
  have hXb := isL2Bounded_fullTerm (Λ := Λ) (pl := pl) hF hf M M₁ (.inl k)
  exact ⟨_, (configNet _ _).mono
      (subset_ballRegion (edist_dressedSites_rank_le (Λ := Λ) (pl := pl) hΛ hΓ hpos (.inl k)))
      ((hSd.hasSiteProducts (Sum.elim β t k)).mem_region), hSd.isSelfAdjoint _,
    fun y ↦ hY.hermitianTerm_dress_lift hYs hXb.1 hXb.2 _ y⟩

end Lemmas

section Main

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ} {bm : Module.Basis m ℂ Mm}

/-- **The partition functions of the sites and edges of the encoded system** are bounded by a power
of the temperature. -/
theorem IsLinkBasis.exists_partition_fieldEnergy_le [Finite m] (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) (hc : 0 < c) (μ₀ : m) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∃ z₀ : ℝ, 1 ≤ z₀ ∧ ∀ {V E F : Type*} {a : E → ℝ}, (∀ e, a₀ ≤ a e) →
      ∀ (y : (E ⊕ V) ⊕ F) (β : ℝ), 0 < β →
        (Summable fun l : (κ × m) × Bool ↦ Real.exp (-(β * fieldEnergy a a₀ ev y l))) ∧
          ∑' l : (κ × m) × Bool, Real.exp (-(β * fieldEnergy a a₀ ev y l)) ≤
            z₀ * (1 + 1 / β) ^ (2 * Fintype.card n ^ 2) := by
  obtain ⟨z₀, hz₀, hZ⟩ := hb.exists_partition_site_le_pow (m := m) hT hc μ₀ ha₀
  refine ⟨2 * z₀, by linarith, fun {V E F a} ha y β hβ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hZ (V := Unit) (E := Unit) (a := fun _ ↦ a₀) (M := fun _ _ ↦ 0)
    (fun _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (.inr ()) β hβ
  set g : κ × m → ℝ := fun x ↦ Real.exp (-(β * siteWeight ev (fun _ : Unit ↦ a₀) a₀ 0 μ₀
    (fun _ : Unit ↦ fun _ ↦ 0) (.inr ()) x)) with hg
  have hle : ∀ l : (κ × m) × Bool, Real.exp (-(β * fieldEnergy a a₀ ev y l)) ≤ g l.1 := fun l ↦ by
    refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hβ.le))
    have h3 : a₀ ≤ Sum.elim (electricWeight a a₀) (fun _ ↦ a₀) y := by
      rcases y with (e | v) | f
      exacts [ha e, le_rfl, le_rfl]
    rw [fieldEnergy_eq]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h3 (hb.ev_nonneg hc l.1.1))
    simp [siteWeight, electricWeight, matterWeight]
  have hs : Summable fun l : (κ × m) × Bool ↦ g l.1 := by
    have h3 := h1.mul_of_nonneg (g := fun _ : Bool ↦ (1 : ℝ)) (Summable.of_finite)
      (fun _ ↦ (Real.exp_pos _).le) fun _ ↦ zero_le_one
    simpa using h3
  have hs' := Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hle hs
  refine ⟨hs', (hs'.tsum_le_tsum hle hs).trans ?_⟩
  rw [hs.tsum_prod]
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul,
    Nat.cast_ofNat]
  rw [tsum_mul_left, mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 zero_le_two

/-- **A gauge-invariant state without flux and electric energy**: no configuration in it has an
electric energy. -/
theorem IsLinkBasis.exists_vacuum_state (hb : IsLinkBasis μ hD hU T b ev o c) (hc : 0 < c)
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
    {matter : V → Matter D (Module.End ℂ Mm)} {μ₀ : m} {a : E → ℝ} {a₀ : ℝ} (ha₀ : 0 < a₀)
    (ha : ∀ e, a₀ ≤ a e) (hM : ∀ v, IsUnitaryMatter bm (matter v)) {χ : V → Mm}
    (hχ0 : ∀ v, χ v ≠ 0) (hχ : ∀ v g, ((matter v).charge g).val (χ v) = χ v) :
    ∃ y ∈ physicalSubspace b bm Λ matter o μ₀, ‖y‖ = 1 ∧
      ∀ k, (∑ s, (electricWeight a a₀ s * ev (k s).1 + 0)) * ‖y k‖ ^ 2 = 0 := by
  classical
  have h : IsBoundedLatticeMatter (Pq := Empty) bm matter a Empty.elim (fun _ ↦ 0)
      (fun _ _ ↦ 0) a₀ (∑ e, a e) 0 0 :=
    { le_electric := ha
      electric_le := fun e ↦ Finset.single_le_sum (fun e _ ↦ ha₀.le.trans (ha e)) (mem_univ e)
      plaquette_le := fun p ↦ p.elim
      hopping_le := fun _ ↦ by simp
      mass_le := fun _ _ ↦ by simp
      unitary := hM
      mass_invariant := fun x g ↦ by
        have h1 : diagonalEnd bm (fun _ ↦ ((0 : ℝ) : ℂ)) = 0 := bm.ext fun k ↦ by
          rw [diagonalEnd_basis]; simp
        rw [h1]
        exact Commute.zero_right _ }
  obtain ⟨y, hy, hy1, e₀, he₀, hs⟩ := hb.exists_trialState (Λ := Λ) (μ₀ := μ₀) h hχ0 hχ
  rw [zero_mul] at he₀
  have h0 : ∀ k : E ⊕ V → κ × m,
      0 ≤ (∑ s, siteWeight ev a a₀ 0 μ₀ (fun _ _ ↦ 0) s (k s)) * ‖y k‖ ^ 2 := fun k ↦ by
    refine mul_nonneg (Finset.sum_nonneg fun s _ ↦ ?_) (sq_nonneg _)
    rcases s with e | v
    · simpa [siteWeight, electricWeight, matterWeight] using
        mul_nonneg (ha₀.le.trans (ha e)) (hb.ev_nonneg hc (k (.inl e)).1)
    · simpa [siteWeight, electricWeight, matterWeight] using
        mul_nonneg ha₀.le (hb.ev_nonneg hc (k (.inr v)).1)
  have h2 : e₀ = 0 := le_antisymm he₀ (hs.nonneg h0)
  rw [h2] at hs
  refine ⟨y, hy, hy1, fun k ↦ ?_⟩
  have h3 := congrFun ((hasSum_zero_iff_of_nonneg h0).1 hs) k
  have h4 : ∑ s, (electricWeight a a₀ s * ev (k s).1 + 0) =
      ∑ s, siteWeight ev a a₀ 0 μ₀ (fun _ _ ↦ 0) s (k s) := Finset.sum_congr rfl fun s _ ↦ by
    rcases s with e | v <;> simp [siteWeight, matterWeight]
  rw [h4]
  exact h3

/-- **Tensor networks for the thermal states of a compact lattice gauge theory with fermions**, at
every coupling and temperature and without a cutoff of the electric field. Let the lattice be placed
in a connected region of the plane, with at most `b₀` links and vertices at a position and at most
`d` plaquettes at a link and links at a vertex, and let `Γ` be the graph of the region, whose
plaquettes fill every closed set of edges. Let the matter be canonical fermions with a
gauge-invariant vector `χ_v ≠ 0` at every vertex, for example the empty state, and masses of any
sign, and let the positions be sorted in the order `r` of the vertices in the Jordan–Wigner
transformation. Let `x₀` be the last position. Given bounds `a₀ > 0` of the electric couplings from
below, `B` of the magnetic couplings and the hopping amplitudes and `M₁` of the masses, there is `C`
such that for every inverse temperature `β₀ > 0`, every Gibbs state on the gauge-invariant states
and every `0 < ε ≤ 1` there is a density matrix within `ε` of the encoded Gibbs state in trace norm,
invariant under the local conditions on the encoded states, that is a tensor network with bond
dimensions at most

`exp (C (1 + β₀) log² (K (1 + β₀ + 1/β₀)/ε))`,

`K` the number of the vertices, links, plaquettes and edges. -/
theorem IsLinkBasis.exists_fermion_thermal_network [Finite m] (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) (hc : 0 < c) (bm : Module.Basis m ℂ Mm) (μ₀ : m) (b₀ d d' : ℕ)
    {a₀ B M₁ : ℝ} (ha₀ : 0 < a₀) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V E Pq P F Q : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
      [Fintype E] [DecidableEq E] [Fintype Pq] [LinearOrder P] [Fintype P] [Fintype F]
      [DecidableEq F] [Fintype Q] {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x}
      {Λ' : Finset (ℤ × ℤ)} {φ : P ≃ ↥Λ'} {pos : E ⊕ V → P} {Γ : Lattice P F}
      {plaq : Q → Σ x : P, Γ.Path x x} {ctr : Q → ↥Λ'} {matter : V → Matter D (Module.End ℂ Mm)}
      {a : E → ℝ} {β : Pq → ℂ} {t : E → ℂ} {M : V → m → ℝ} {τ : V → Module.End ℂ Mm}
      {q : V → m → ℂ} {a₁ : ℝ} {χ : V → Mm} {r : V ↪ ℕ} {x₀ : P},
      (planeDomainGraph Λ').Preconnected → IsPlacedLattice Λ pl (φ ∘ pos) b₀ d →
      IsPlaneGraph φ Γ plaq ctr d' → IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁ →
      IsFermionMatter bm matter τ q → (∀ v, χ v ≠ 0) →
      (∀ v g, ((matter v).charge g).val (χ v) = χ v) →
      (∀ v w, pos (.inr v) < pos (.inr w) → r v < r w) → (∀ x, x ≤ x₀) →
      ∀ {β₀ : ℝ}, 0 < β₀ → ∀ {η : Type*} {ψ : η → ConfigL2 (E ⊕ V) (κ × m)} {lam p : η → ℝ}
        {z : ℝ}, IsFermionGibbsState b bm ev o μ₀ Λ matter τ r pl a M β t β₀ ψ lam p z →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        HasNetworkApproximation (fieldIncidence φ pos Γ)
          (encodedSymmetries b bm Λ matter Γ plaq pos q x₀ o μ₀)
          (fun k ↦ fermionEncoding κ Γ pos q x₀ o μ₀ (ψ k)) p ε
          (Real.exp (C * (1 + β₀) * Real.log ((Fintype.card V + Fintype.card E + Fintype.card Pq +
            Fintype.card F) * (1 + β₀ + 1 / β₀) / ε) ^ 2)) := by
  classical
  obtain ⟨z₀, hz₀, hZ⟩ := hb.exists_partition_fieldEnergy_le (m := m) hT hc μ₀ ha₀
  obtain ⟨C₁, hC₁, hCD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  have hf := isUnitaryLink_linkU hD hU μ hT hb.haarInner_eq hC₁ hb.casimir_eq hCD
  set N₁ : ℕ := max (Fintype.card n) 1 with hN₁
  obtain ⟨C, hC, key⟩ := exists_network_thermal_bound
    (50 * (b₀ + d') * (32 * (b₀ * d + 2 * b₀))) (50 * (b₀ + d')) (50 * (3 * b₀ + 2 * d' + 1))
    (2 * Fintype.card n ^ 2) (J := 2 * N₁ * max B M₁) (e₀ := 0)
    (by positivity) hz₀ le_rfl
  refine ⟨C, hC, ?_⟩
  intro V E Pq P F Q _ _ _ _ _ _ _ _ _ _ _ Λ pl Λ' φ pos Γ plaq ctr matter a β t M τ q a₁ χ r x₀
    hconn hΛ hΓ h hF hχ0 hχ hpos hx₀ β₀ hβ₀ η ψ lam p z hψ ε hε hε1
  have _ : Nonempty m := ⟨μ₀⟩
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hevt := eq_of_translate_ne_zero hT hb.casimir_eq
  have hq2 : ∀ v ν, q v ν * q v ν = 1 :=
    string_value_mul_self hF.string_apply fun v ↦ (hF.string v).mul_self
  have hqs : ∀ s x, siteSign E κ q s x * siteSign E κ q s x = 1 := by
    rintro (e | v) x
    exacts [one_mul 1, hq2 v _]
  set w := freeParity x₀ (positionParity κ (fun _ ↦ (1 : ℂ)) pos q) with hw
  have hw2 := siteParity_mul_self (S := E ⊕ V) (α := κ × m) (σ := fun _ : P ↦ (1 : ℂ))
    (fun _ ↦ one_mul 1) hqs pos
  have hsec : ∀ y : ConfigL2 (E ⊕ V) (κ × m), y ∈ PositionParity.sector Γ w :=
    sector_freeParity (hΓ.nonempty_path hconn) hw2
  -- the dressed terms
  have hterm := fun k ↦ exists_dressedTerm_freeParity (b := b) (r := r) hF hΛ hΓ h hf hx₀ o μ₀ k
  choose Y Y' hY hYs hYc using hterm
  set co : (Pq ⊕ E) ⊕ V → ℂ := Sum.elim (Sum.elim β t) fun _ ↦ ((M₁ / 2 : ℝ) : ℂ) with hco
  set T' : (Pq ⊕ E) ⊕ V → ConfigL2 ((E ⊕ V) ⊕ F) ((κ × m) × Bool) →L[ℂ]
      ConfigL2 ((E ⊕ V) ⊕ F) ((κ × m) × Bool) := fun k ↦ hermitianTerm (co k)
    (liftEnd F (Y k) * edgeEnd (E ⊕ V) (κ × m) (termFlips Γ Λ pos k)
      ((termFlips Γ Λ pos k).biUnion Γ.dressing))
    (liftEnd F (Y' k) * edgeEndAdjoint (E ⊕ V) (κ × m) (termFlips Γ Λ pos k)
      ((termFlips Γ Λ pos k).biUnion Γ.dressing)) with hT'
  have hSd := fun k ↦ isSiteTerm_dressedEnd (F := F) (R := termFlips Γ Λ pos k)
    (Z := (termFlips Γ Λ pos k).biUnion Γ.dressing) (hYs k)
  obtain ⟨𝔅, hfam⟩ := exists_isUnitaryProductFamily_encoded (a := a) (plaq := plaq) r hF hΛ hΓ hl hr
    hevt hC₁ ha₀ hY hYs hYc co
  set fam := enlargedFamily (b.tensorProduct bm) Γ w (o, μ₀) pos plaq
    (symmetryFamily b bm Λ matter o μ₀) with hfamdef
  -- the Gibbs state of the encoded system
  have hsym := shiftsParity_symmetryFamily_rank (b := b) (Λ := Λ) (Γ := Γ) (pos := pos) r hF
    hl hr o μ₀
  have hTenc : ∀ y, (∑ k, T' k) (encode Γ w (o, μ₀) y) = encode Γ w (o, μ₀)
      ((∑ k, fermionFullTerm b bm Λ matter τ r pl M β t M₁ k) y) := fun y ↦ by
    letI := rankOrder r
    have hXb := isL2Bounded_fullTerm (Λ := Λ) (pl := pl) hF hf M M₁
    rw [_root_.sum_apply, _root_.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦
      (hY k).hermitianTerm_dress_lift (hYs k) (hXb k).1 (hXb k).2 (co k) y
  have hphys : ∀ y : ConfigL2 (E ⊕ V) (κ × m), y ∈ physicalSubspace b bm Λ matter o μ₀ ↔
      ∀ i : Σ i, ↥(symmetryFamily b bm Λ matter o μ₀ i),
        extendL2 (configBasisL2 (E ⊕ V) (κ × m)) i.2.val.1 y = y := fun y ↦ by
    rw [mem_physicalSubspace_iff hl hr h.unitary o μ₀]
    exact ⟨fun h i ↦ h i.1 _ i.2.property, fun h i a ha ↦ h ⟨i, a, ha⟩⟩
  have hu0 : ∀ ε' (k : E ⊕ V → κ × m), ∑ y : (E ⊕ V) ⊕ F,
      fieldEnergy a a₀ ev y (addEdges (o, μ₀) ε' k y) =
        ∑ s, (electricWeight a a₀ s * ev (k s).1 + 0) := fun ε' k ↦ by
    rw [Fintype.sum_sum_type]
    have h1 : ∑ f : F, fieldEnergy (V := V) a a₀ ev (.inr f)
        (addEdges (S := E ⊕ V) (o, μ₀) ε' k (.inr f)) = 0 := Finset.sum_eq_zero fun f _ ↦ by
      rw [fieldEnergy_eq, addEdges_inr, hb.ev_vacuum, mul_zero]
    rw [h1, add_zero]
    rfl
  obtain ⟨hG, hGmem, hGcomp⟩ := isThermalFamily_encode (Γ := Γ) (w := w) (o := (o, μ₀))
    (plaq := plaq) (U := fun i : Σ i, ↥(symmetryFamily b bm Λ matter o μ₀ i) ↦
      extendL2 (configBasisL2 (E ⊕ V) (κ × m)) i.2.val.1)
    (U' := fun i : Σ i, ↥(symmetryFamily b bm Λ matter o μ₀ i) ↦
      extendL2 (configBasisL2 ((E ⊕ V) ⊕ F) ((κ × m) × Bool)) (liftEnd F i.2.val.1))
    (u' := fun K ↦ ∑ y, fieldEnergy a a₀ ev y (K y)) (T' := ∑ k, T' k) hΓ.filled
    (fun i y ↦ by
      refine lift_comm (hsym i.1 _ i.2.property).2.freeParity (fun ε ψ ↦ ?_) y
      rw [addBits_zero, addEdges_eq_frameEmb]
      exact extendL2_liftEnd_embedL2 zero_le_one (hsym i.1 _ i.2.property).1 _ ψ)
    (fun i ↦ (hsym i.1 _ i.2.property).2.freeParity) hu0 hTenc
    (hψ.isThermalFamily (a₀ := a₀) h.mass_le hb.ev_vacuum) (fun k ↦ hsec _)
    (fun k ↦ (hphys _).1 (hψ.physical k)) fun y hy ↦ hψ.complete y ((hphys y).2 hy)
  -- the local projections
  have hfix : ∀ y, y ∈ dressedSubspace Γ w (o, μ₀) plaq
      (fun i : Σ i, ↥(symmetryFamily b bm Λ matter o μ₀ i) ↦
        extendL2 (configBasisL2 ((E ⊕ V) ⊕ F) ((κ × m) × Bool)) (liftEnd F i.2.val.1)) ↔
      ∀ v, familyProjection fam v y = y := fun y ↦
    (mem_dressedSubspace_freeParity_iff (B := b.tensorProduct bm) (fun _ ↦ one_mul 1) hqs
      (fun i a' ha' ↦ (hsym i a' ha').1) hΓ.exists_bit hΓ.exists_edge_at).trans
        (forall_congr' fun v ↦ familyProjection_apply_eq_self_iff.symm)
  -- a state with a small energy
  obtain ⟨y, hyP, hy1, hy0⟩ := hb.exists_vacuum_state (Λ := Λ) (μ₀ := μ₀) hc ha₀ h.le_electric
    h.unitary hχ0 hχ
  have hyF : encode Γ w (o, μ₀) y ∈ dressedSubspace Γ w (o, μ₀) plaq
      (fun i : Σ i, ↥(symmetryFamily b bm Λ matter o μ₀ i) ↦
        extendL2 (configBasisL2 ((E ⊕ V) ⊕ F) ((κ × m) × Bool)) (liftEnd F i.2.val.1)) := by
    change dress Γ (dress Γ (lift Γ w (o, μ₀) y)) ∈ liftedSubspace Γ w (o, μ₀) plaq _
    rw [dress_dress]
    refine lift_mem_liftedSubspace (fun i ψ ↦ ?_) ((hphys y).1 hyP)
    refine lift_comm (hsym i.1 _ i.2.property).2.freeParity (fun ε ψ ↦ ?_) ψ
    rw [addBits_zero, addEdges_eq_frameEmb]
    exact extendL2_liftEnd_embedL2 zero_le_one (hsym i.1 _ i.2.property).1 _ ψ
  have hyE : HasSum (fun K : (E ⊕ V) ⊕ F → (κ × m) × Bool ↦
      (∑ y, fieldEnergy a a₀ ev y (K y)) * ‖encode Γ w (o, μ₀) y K‖ ^ 2) 0 := by
    refine hasSum_zero.congr_fun fun K ↦ ?_
    have h1 := encode_diag (Γ := Γ) (w := w) (o := (o, μ₀))
      (d' := fun K ↦ ∑ y, fieldEnergy a a₀ ev y (K y)) hu0 (ψ := y) (η := 0) (fun k ↦ by
        rcases mul_eq_zero.1 (hy0 k) with h2 | h2
        · rw [h2, Complex.ofReal_zero, zero_mul]; rfl
        · rw [norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2), mul_zero]; rfl) K
    rw [map_zero] at h1
    have h3 := mul_eq_zero.1 h1.symm
    rcases h3 with h3 | h3
    · rw [Complex.ofReal_eq_zero.1 h3, zero_mul]
    · rw [h3, norm_zero]; ring
  -- the geometry
  have hdist := edist_dressedSites_rank_le (Λ := Λ) (pl := pl) hΛ hΓ hpos
  have hcdist := edist_conditionSites_le (Λ := Λ) (pl := pl) hΛ hΓ
  have hdeg := SimpleGraph.degree_overlapGraph_le_mul (S := fun k : (Pq ⊕ E) ⊕ V ↦
      ballRegion φ pos Γ (termCentre φ pl pos k) 2) (q := 50 * (b₀ + d'))
    (d := 32 * (b₀ * d + 2 * b₀))
    (fun k ↦ (card_ballRegion_le hΓ hΛ.toIsPlacement _ 2).trans (by norm_num; omega))
    fun y ↦ by
      convert card_filter_ballRegion_le hΓ (r := 2) (card_termCentre_le hΛ) y
  have hw' : ∀ y : (E ⊕ V) ⊕ F, 0 ≤ Sum.elim (electricWeight a a₀) (fun _ ↦ a₀) y := by
    rintro ((e | v) | f)
    exacts [ha₀.le.trans (h.le_electric e), ha₀.le, ha₀.le]
  have hNr : (0 : ℝ) ≤ Fintype.card V ∧ (0 : ℝ) ≤ Fintype.card E ∧ (0 : ℝ) ≤ Fintype.card Pq ∧
      (0 : ℝ) ≤ Fintype.card F := ⟨by positivity, by positivity, by positivity, by positivity⟩
  obtain ⟨s, σ, D', hlevel, hσ, hσ1, hPσ, hnet, hbond, hO⟩ := key (inc := fieldIncidence φ pos Γ)
    (u := fieldEnergy a a₀ ev) (T := T')
    (S := fun k : (Pq ⊕ E) ⊕ V ↦ ballRegion φ pos Γ (termCentre φ pl pos k) 2)
    (P := familyProjection fam)
    (R := fun v ↦ ballRegion φ pos Γ (conditionCentre φ pos Γ ctr v) 3)
    (χ := encode Γ w (o, μ₀) y) (N := Fintype.card V + Fintype.card E + Fintype.card Pq +
      Fintype.card F) exists_fieldIncidence
    (fun y l ↦ by rw [fieldEnergy_eq]; exact mul_nonneg (hw' y) (hb.ev_nonneg hc _))
    (fun k ↦ (configNet _ _).mono (subset_ballRegion (hdist k))
      ((hSd k).hasSiteProducts _).mem_region)
    (fun k ↦ (hSd k).isSelfAdjoint _)
    (fun k ↦ ((hSd k).norm_le _).trans (mul_le_mul_of_nonneg_left (h.norm_coupling_le k)
      (by positivity)))
    (fun k ↦ ballRegion_nonempty hΓ _ _) (fun k ↦ isBondConnected_ballRegion hΓ _ _)
    (fun k ↦ (card_ballRegion_le hΓ hΛ.toIsPlacement _ 2).trans (by norm_num; omega)) hdeg
    (fun v ↦ (configNet _ _).mono (subset_ballRegion (hcdist v)) (hfam.familyProjection_mem v))
    (isStarProjection_familyProjection fam) (fun v ↦ ballRegion_nonempty hΓ _ _)
    (fun v ↦ isBondConnected_ballRegion hΓ _ _)
    (fun v ↦ (card_ballRegion_le hΓ hΛ.toIsPlacement _ 3).trans (by norm_num))
    (fun y ↦ by
      convert card_filter_ballRegion_le hΓ (r := 3) (card_conditionCentre_le hΛ hΓ) y)
    hfam.commute_familyProjection_familyProjection hfam.commute_familyProjection_term
    (fun v x y hxy s ↦ hfam.familyProjection_conserve v hxy s)
    (hZ h.le_electric)
    (by
      rw [Fintype.card_sum, Fintype.card_sum]
      push_cast
      linarith)
    (by
      rw [Fintype.card_sum, Fintype.card_sum]
      push_cast
      linarith)
    ((norm_encode (hsec y)).trans hy1) ((hfix _).1 hyF) hyE (by rw [zero_mul]) hβ₀ hG
    (fun k ↦ (hfix _).1 (hGmem k)) (fun x hx ↦ hGcomp x ((hfix x).2 hx)) hε hε1
  refine ⟨s, σ, D', hσ, hσ1, fun U hU' ↦ ?_, hnet, hbond, hO⟩
  obtain ⟨v, hv⟩ := Set.mem_iUnion.1 hU'
  exact compressMatrix_fixedProjection_mul hlevel
    (fun x y e hxy ↦ hfam.familyOperators_conserve hv e x y hxy) hv (hPσ v)

/-- **The Gibbs state with fermions exists** at every temperature. The masses can have both
signs. -/
theorem IsLinkBasis.exists_isFermionGibbsState [Finite m] (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) (hc : 0 < c) {f : κ → ℕ} (hf : IsUnitaryLink b f (linkU D) (linkUrev D))
    {V : Type uV} {E : Type uE} {Pq : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [Fintype Pq] {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x}
    {matter : V → Matter D (Module.End ℂ Mm)} {μ₀ : m} {a : E → ℝ} {β : Pq → ℂ} {t : E → ℂ}
    {M : V → m → ℝ} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ} {a₀ a₁ B M₁ : ℝ} {χ : V → Mm}
    (ha₀ : 0 < a₀) (h : IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁)
    (hF : IsFermionMatter bm matter τ q) (hχ0 : ∀ v, χ v ≠ 0)
    (hχ : ∀ v g, ((matter v).charge g).val (χ v) = χ v) (r : V ↪ ℕ) {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    ∃ (η : Type (max uκ um uV uE)) (ψ : η → ConfigL2 (E ⊕ V) (κ × m)) (lam p : η → ℝ) (z : ℝ),
      IsFermionGibbsState b bm ev o μ₀ Λ matter τ r pl a M β t β₀ ψ lam p z := by
  classical
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  set u : E ⊕ V → κ × m → ℝ := fun s x ↦ electricWeight a a₀ s * ev x.1 + 0 with hu
  have hus : ∀ s x, siteWeight ev a a₀ 0 μ₀ (fun _ _ ↦ 0) s x = u s x := fun s x ↦ by
    rcases s with e | v <;> simp [hu, siteWeight, matterWeight]
  have hu0 : ∀ k : E ⊕ V → κ × m, 0 ≤ ∑ s, u s (k s) := fun k ↦ sum_nonneg fun s _ ↦ by
    refine add_nonneg (mul_nonneg ?_ (hb.ev_nonneg hc _)) le_rfl
    rcases s with e | v
    exacts [ha₀.le.trans (h.le_electric e), ha₀.le]
  set H := ∑ k, fermionFullTerm b bm Λ matter τ r pl M β t M₁ k with hH
  have hHs : IsSelfAdjoint H :=
    isSelfAdjoint_sum _ fun k _ ↦ isSelfAdjoint_fermionFullTerm hF hf r k
  have hs : Summable fun k : E ⊕ V → κ × m ↦ Real.exp (-(β₀ * ∑ s, u s (k s))) := by
    refine summable_exp_neg_sum fun s ↦ ?_
    simpa only [hus] using hb.summable_exp_siteWeight (M := fun _ _ ↦ 0) (μ₀ := μ₀) (Δ₀ := 0) hT
      (fun e ↦ ha₀.trans_le (h.le_electric e)) ha₀ hβ₀ s
  have hinv := siteWeight_eq_of_gaugeMatrices (Λ := Λ) (matter := matter) (a := a) (a₀ := a₀)
    (μ₀ := μ₀) (bm := bm) (M := fun _ _ ↦ 0) hT hb.casimir_eq fun x g ↦ by
      have h1 : diagonalEnd bm (fun _ ↦ ((0 : ℝ) : ℂ)) = 0 := bm.ext fun k ↦ by
        rw [diagonalEnd_basis]; simp
      rw [h1]
      exact Commute.zero_right _
  simp only [hus] at hinv
  have hcons := physicalSymmetries_conserve hl hr hF.unitary o μ₀ hinv
  have h𝓥 : ∀ x, x ∈ physicalSubspace b bm Λ matter o μ₀ ↔
      ∀ U ∈ physicalSymmetries b bm Λ matter o μ₀, U x = x := fun x ↦
    mem_physicalSubspace_iff_symmetries hl hr hF.unitary o μ₀
  have hclosed : IsClosed (physicalSubspace b bm Λ matter o μ₀ :
      Set (ConfigL2 (E ⊕ V) (κ × m))) := by
    have h1 : (physicalSubspace b bm Λ matter o μ₀ : Set (ConfigL2 (E ⊕ V) (κ × m))) =
        fixedSpace (physicalSymmetries b bm Λ matter o μ₀) := Set.ext h𝓥
    rw [h1]
    exact isClosed_fixedSpace _
  obtain ⟨y, hyP, hy1, -⟩ := hb.exists_trialState (Λ := Λ) (μ₀ := μ₀) h hχ0 hχ
  have hne : physicalSubspace b bm Λ matter o μ₀ ≠ ⊥ := fun h0 ↦ by
    rw [h0, Submodule.mem_bot] at hyP
    rw [hyP, norm_zero] at hy1
    exact zero_ne_one hy1
  have hHP : ∀ x ∈ physicalSubspace b bm Λ matter o μ₀,
      H x ∈ physicalSubspace b bm Λ matter o μ₀ := fun x hx ↦ by
    refine (h𝓥 _).2 fun U hU ↦ ?_
    have h1 : Commute U H := Commute.sum_right _ _ _ fun k _ ↦
      (commute_fermionFullTerm hF h hf hl hr r o μ₀ k U hU).symm
    rw [← mul_apply_eq_comp, h1.eq, mul_apply_eq_comp, (h𝓥 x).1 hx U hU]
  obtain ⟨η, ψ, lam, p, z, h1, h2, h3, -⟩ := exists_isThermalFamily hu0 hβ₀ hs hHs
    (physicalSubspace b bm Λ matter o μ₀) hclosed hne hHP fun g C hC x hx ↦ by
      refine (h𝓥 _).2 fun U hU ↦ ?_
      rw [commute_mulOp_of_conserve (hcons U hU) g C hC, (h𝓥 x).1 hx U hU]
  refine ⟨η, ψ, lam, p, z,
    { physical := h2
      orthonormal := h1.orthonormal
      complete := h3
      eigen := fun k x ↦ ?_
      weight_eq := h1.weight_eq
      hasSum := h1.hasSum }⟩
  have h4 := h1.eigen k x
  rw [hH, sum_fermionFullTerm_apply h.mass_le, sum_electricWeight_mul hb.ev_vacuum (h2 k)] at h4
  rw [latticeEnergy, Complex.ofReal_add]
  linear_combination h4

end Main

end YangMills

end LGT

end
