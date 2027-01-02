# Gauge-invariant tensor network states

This page covers matrix product states and projected entangled pair states (PEPS) with a local
symmetry: the structure of their tensors, constructions of gauge-invariant states with and without
fermions, transfer operators, and explicit values of Wilson loops. Module paths are relative to
`LGTLean/`.

**Notation.**

- A lattice is a finite directed graph with vertices `V` and links `E`; `G` is the gauge group. A
  gauge transformation `k : V → G` acts on a gauge field `𝒢 : E → G` by
  `(k·𝒢)(e) = k(src e) 𝒢(e) k(dst e)⁻¹`. The *physical subspace* consists of the vectors fixed by
  all gauge transformations. "Any lattice" means any finite directed graph.
- A matrix product tensor `A` is a family of matrices `A^i`, and its state has the coefficients
  `tr(A^{i₁} ⋯ A^{i_N})`. For a matrix `Θ` on the physical index, `Θ·A` is the tensor with matrices
  `Σ_j Θ_{ij} A^j`. A tensor is *normal* if the products of some fixed number of its matrices span
  all matrices. `A` denotes matter and `B` the gauge field on the links; `𝓡(g)`, `𝓛(g)` are the
  right and left transformations of a link and `𝓒(g)` is the transformation of the matter.
- *Untruncated* means that all integer fluxes (`U(1)`), or all spins (`SU(2)`), occur on the links
  and on the virtual legs.
- For a compact gauge group integrals over `𝒢` are taken with the normalized Haar measure on every
  link, and states with gauge field are vectors of `L²(G^E)` with values in the Fock space of the
  fermions.
- `ψ(𝒢)` is the state of the fermions in the background field `𝒢`, and `p(𝒢)` is its squared norm
  divided by the sum (or Haar integral) of the squared norms over all fields.
- `W(C) = tr D(hol_C)` is the Wilson loop of a closed path `C` in a representation `D`, and `⟨·⟩` is
  the expectation value in the state under discussion.

## Matrix product states with a local symmetry

### A local symmetry of matter alone fixes the tensor

Let the products of `N` matrices of `A` span all matrices. If an operator `Θ` on one site fixes the
state of `A` on `N + 1` sites, then `Θ·A = A`.

Lean: `LGT.MPS.twisted_eq_of_site_invariant` (`States/LocalSymmetry.lean`).
Source: arXiv:1708.00362, Theorem 1.

### A local symmetry of a normal gauge-field state acts on the virtual legs

Let `B` be normal and let `𝓡(g) ⊗ 𝓛(g)` on two neighbouring sites fix the state of `B`.

- For a single pair of operators `𝓡`, `𝓛` there is an invertible `X` with `𝓡·B = B X` and
  `𝓛·B = X⁻¹ B`; unitarity is not used.
- If `𝓡` is a unitary projective representation and `Σ_i (B^i)† B^i = c·1` with `c ≠ 0`, then `X(g)`
  is a unitary projective representation with the multiplier of `𝓡`, and `𝓡(g)·B = B X(g)`,
  `𝓛(g)·B = X(g)⁻¹ B`.

Lean: `LGT.MPS.exists_gl_of_pair_invariant`,
`LGT.MPS.exists_unitary_projectiveRepresentation_of_gauge_invariant`
(`States/PureGaugeSymmetry.lean`).
Source: arXiv:1708.00362, Theorem 2 (`thm:OnlyFieldGaugeGroup`), `thm:InvFieldTensor`; normal
tensors only.

### A local symmetry of a state of matter and gauge field

Let the tensors `AB` and `BA` be normal and let `𝓡 ⊗ 𝓒 ⊗ 𝓛` at one matter site fix the state of
`AB`. For single operators there are invertible `X`, `Y` with `𝓡·B = B X`, `𝓛·B = Y⁻¹ B` and
`𝓒·A = X⁻¹ A Y`. If in addition the transfer maps of `AB` and `BA` are trace preserving up to
nonzero constants, `𝓒(g)` is unitary, and `𝓡`, `𝓛` are projective representations, `𝓡` unitary, then
`X(g)` and `Y(g)` are unitary projective representations, with the multiplier of `𝓡` and the inverse
of the multiplier of `𝓛`.

Lean: `LGT.MPS.exists_virtual_of_local_invariant`,
`LGT.MPS.exists_unitary_projectiveRepresentation_of_matter_gauge_invariant`
(`States/MatterGaugeSymmetry.lean`).
Source: arXiv:1708.00362, Theorem 3 (`thm:VirtualGroupTrans`).

### Elementary blocks of the gauge-field tensor

Let `𝓡(g) = 1 ⊗ D^r(g)` and `𝓛(g) = D^l(g) ⊗ 1` act by `𝓡(g)·B = B X(g)`, `𝓛(g)·B = Y(g)⁻¹ B`, with
`D^l`, `D^r`, `X`, `Y` irreducible. Then `B = 0` unless `X ≅ D^r` and `(Y⁻¹)ᵀ ≅ D^l`. If `Y` is
unitary, `X = D^r` and the complex conjugate of `Y` is `D^l`, then `B^{m,n} = c |m⟩⟨n|` for a
constant `c`.

Lean: `LGT.MPS.eq_zero_or_equiv_of_elementaryBlock`,
`LGT.MPS.exists_eq_smul_single_of_elementaryBlock_of_unitary` (`States/GaugeTensorBlocks.lean`).
Source: arXiv:1708.00362, `prop:ElemBBlock`.

### Sectors of a normal gauge-field tensor

Let `B` be normal and let `𝓡 = ⊕_k (1 ⊗ D^{r_k})`, `𝓛 = ⊕_k (D^{l_k} ⊗ 1)` act on it through
`X = ⊕_a X^a`, all summands irreducible. Every virtual block `X^a` of positive dimension is
equivalent to some `D^{r_k}`, and its contragredient `((X^a)⁻¹)ᵀ` is equivalent to some `D^{l_k}`.

Lean: `LGT.MPS.exists_sector_equiv`, `LGT.MPS.exists_sector_contragredient_equiv`
(`States/GaugeTensorBlockStructure.lean`).
Source: arXiv:1708.00362, `prop:BstructGeneral`.

### Gauge-field states in canonical form

Let `B = ⊕_j ⊕_q μ_{j,q} B_j` be in left-canonical form with a basis of normal tensors `B_j`, let
`𝓡` be a unitary projective representation, and let `𝓡(g) ⊗ 𝓛(g)` on two neighbouring sites fix the
states of `B` of all lengths. Then every `B_j` transforms by its own unitary projective
representation `X_j`, and `X = ⊕_j ⊕_q X_j` satisfies `𝓡(g)·B = B X(g)`, `𝓛(g)·B = X(g)⁻¹ B`. The
symmetry does not permute the blocks. If the actions decompose into irreducible ones as in the
previous entry, each `B_j` vanishes on a sector `k` or has virtual blocks that match `D^{r_k}` and
`D^{l_k}`, and every virtual block of `B_j` is matched by some sector.

Lean: `LGT.MPS.toTensor_exists_unitary_projectiveRepresentation_of_gauge_invariant`
(`States/PureGaugeSymmetryCF.lean`), `LGT.MPS.IsBNTExpansion.basis_exists_sector_equiv`
(`States/GaugeTensorBlockStructure.lean`).
Source: arXiv:1708.00362, Theorem 2 (`thm:OnlyFieldGaugeGroup`), `thm:InvFieldTensor`,
`prop:BstructGeneral`; left-canonical BNT presentation.

### The virtual Gauss law implies the lattice Gauss law

Consider three neighbouring tensors `X`, `Y`, `Z` (link, matter, link). If `𝓡·X = X V`,
`𝓒·Y = V⁻¹ Y W` and `𝓛·Z = W⁻¹ Z`, then `𝓡 ⊗ 𝓒 ⊗ 𝓛` fixes every coefficient `tr(P X^p Y^q Z^r Q)`.
Infinitesimally, if `R·X = X τ`, `Q·Y = -τ Y + Y τ'` and `L·Z = -τ' Z` for generators `R`, `Q`, `L`,
then `R + Q + L` annihilates the state.

Lean: `LGT.MPS.trace_triple_invariant`, `LGT.MPS.trace_triple_gaussLaw` (`States/GaussLaw.lean`).
Source: arXiv:1708.00362, Definition 4, `eq:GaussLaw2`.

### Example: a local symmetry without a global one

For the dihedral group of order ten and two of its two-dimensional representations `ρ₁`, `ρ₂` there
is a matter tensor `A` with `ρ₁(g)·A = ρ₁(g)⁻¹ A ρ₂(g)`. With the gauge-field tensor
`B^{mn} = |m⟩⟨n|` the state of `AB` has the local symmetry. However, `ρ₁` is not a symmetry of the
state of `A`, not even up to a scalar, and `ρ̄₂ ⊗ ρ₁` is not a symmetry of the state of `B`.

Lean: `LGT.D10.physical_A`, `LGT.D10.local_symmetry`, `LGT.D10.not_global_A`,
`LGT.D10.not_symmetric_B` (`Examples/MPS/D10.lean`).
Source: arXiv:1708.00362, lines 2339–2693.

### Example: the Clebsch–Gordan tensor and the `SU(2)` Gauss law

Let `C` be an invertible matrix and `A^α = Σ_{m,n} C_{α,(m,n)} |m⟩⟨n|`; for the Clebsch–Gordan
matrix this is the tensor of the source.

- The representation `C (D^j(g⁻¹)ᵀ ⊗ D^l(g)) C⁻¹` on the physical index acts as
  `D^j(g)⁻¹ A^α D^l(g)`.
- The matrices `A^α` span all matrices, and they are orthonormal for the trace inner product if `C`
  is unitary.
- The state of matter and gauge field built from it satisfies the lattice Gauss law
  `(R + Q + L) ψ = 0` at every matter site.

Lean: `LGT.ClebschGordan.physical`, `LGT.ClebschGordan.span_eq_top`,
`LGT.ClebschGordan.trace_conjTranspose_mul` (`Examples/MPS/ClebschGordan.lean`),
`LGT.SU2Gauss.gaussLaw` (`Examples/MPS/SU2Gauss.lean`).
Source: arXiv:1708.00362, lines 2339–2693.

## Projected entangled pair states

### Local conditions for gauge invariance, for finite or infinite index sets

If the link tensors carry the left and right transformations of the link to the two virtual legs,
and every vertex tensor carries the transformation of the matter to its virtual legs with the
inverse matrices, then the state is gauge invariant. Physical and virtual index sets may be
infinite, provided that the link tensors have finitely many nonzero entries for each state of the
link, and that the transformation matrices are row finite (the virtual ones at the targets of the
links column finite).

Lean: `LGT.PEPS.rowGaugeOp_gpeps` (`States/PEPS/GaugeInvariance.lean`).
Source: arXiv:1511.08426, lines 336–345, 403–444.

### Every gauge-invariant PEPS has symmetric tensors

Let `G` be compact, acting by commuting continuous unitary representations on the `|K_e|` states of
each link `e`, and by continuous representations on the matter. If the state of arbitrary tensors on
the vertices and links of a finite lattice is gauge invariant, then it is also the state of tensors
that satisfy the local conditions of Zohar and Burrello, with continuous unitary representations on
the virtual legs. The bond dimension of `e` is multiplied by `|K_e|²`. Injectivity is not assumed.

Lean: `LGT.PEPS.exists_isSymmetric_of_gaugeOp_eq` (`States/PEPS/SymmetricTensors.lean`).
Source: the conditions: arXiv:1511.08426; the projection onto the gauge-invariant space as a tensor
network: arXiv:1405.4811.

### Gapped ground states of lattice gauge theory are near PEPS with symmetric tensors

Consider the pure gauge theory of a compact matrix group on the `L × L` square lattice, `L ≥ 2`,
with electric couplings in a fixed interval `[a₀, a₁]`, `a₀ > 0`, and bounded plaquette couplings.
Let `Ω` be a normalized gauge-invariant ground vector with a gap at least `Δ > 0` on the
gauge-invariant states. Then a unit vector within `3/(2L)` of `Ω` is a multiple of the vector of a
network of symmetric tensors with bond dimension at most `A L^w`, on the states of the links with
`E² ≤ C ⌈log(L + h₀)⌉²`. The constants `A`, `w`, `C`, `h₀` do not depend on `L`. The gap is a
hypothesis.

For `SU(N)`, `N ≥ 2`, with `H = (g²/2) Σ_e E_e² - (1/(2g²)) Σ_p (tr U_p + tr U_p†)` and
`20 N ≤ g⁴ C_F`, `C_F = (N² - 1)/(2N)`, the same holds for a ground vector without a hypothesis on
the gap; the constants depend on `N` and `g`.

Lean: `LGT.YangMills.IsLinkBasis.exists_hasSymmetricPEPS_of_physical_gap`,
`LGT.YangMills.exists_hasSymmetricPEPS_specialUnitary` (`Examples/CompactGroupSymmetricPEPS.lean`).
Note: [`peps_without_cutoff.md`](../conjectures/peps_without_cutoff.md).

### Gauge-invariant PEPS in the representation basis

On any lattice, and for finitely many labels of representations, let the link tensors be those of
`eqBten2` with any weights. Every family of vertex tensors that satisfies the virtual Gauss law
`eqsym1` then gives a gauge-invariant state. In particular this holds for the Clebsch–Gordan vertex
tensor `CGtensor` built from any intertwiners and any weights.

Lean: `LGT.PEPS.RepBasis.gpeps_invariant` (`Examples/PEPS/RepresentationBasis.lean`),
`LGT.PEPS.RepBasis.gpeps_cg_invariant` (`Examples/PEPS/ClebschGordanVertex.lean`).
Source: arXiv:1511.08426, `eqsym1`, `eqBten2`, `CGtensor`, Appendix A.

### Untruncated `U(1)` gauge-invariant PEPS

On any lattice, with all integer fluxes on the links and virtual legs and all integer charges at the
vertices, the state is invariant under all gauge transformations for arbitrary weights `α_v` of the
vertices and `β_e` of the links. If each `β_e` has finite support, the state is a vector of the
physical subspace; it is nonzero if the weights of the configuration without flux and charge do not
vanish.

Lean: `LGT.PEPS.U1.integerState_invariant`, `LGT.PEPS.U1.integerVector_mem_physical`,
`LGT.PEPS.U1.integerVector_ne_zero` (`Examples/PEPS/U1Untruncated.lean`).
Source: arXiv:1511.08426, lines 336–345, 403–444.

### Untruncated `SU(2)` gauge-invariant PEPS

Let every vertex of the lattice have two incoming and two outgoing links, and let the links and
virtual legs carry all spins. The Clebsch–Gordan vertex tensor satisfies the virtual Gauss law, and
the state is invariant under all gauge transformations, for arbitrary weights. If the link weights
have finite support:

- the state with two-colour fermions at the vertices is a vector of the physical subspace of the
  untruncated Kogut–Susskind theory;
- the state is nonzero if, for one spin `j`, the link weights at `j` do not vanish, nor the vertex
  weights with `j` on the four legs, intermediate spins `2j`, and spin zero of the matter.

Lean: `LGT.PEPS.SU2CG.cgTensor_rowSym`, `LGT.PEPS.SU2CG.gpeps_cgTensor_rowInvariant`
(`Examples/PEPS/SU2ClebschGordanVertex.lean`), `LGT.PEPS.SU2CG.fermionVector_mem_physical`,
`LGT.PEPS.SU2CG.spinVector_ne_zero` (`Examples/PEPS/SU2Untruncated.lean`).
Source: arXiv:1511.08426, `CGtensor`, `eqsym1`, `eqBten2`, Appendix A.

### Normalizable PEPS with infinitely many fluxes

For the untruncated `U(1)` and `SU(2)` states with arbitrary weights, the coefficients are square
summable if and only if an explicit sum over the weights converges, and then the sum is the squared
norm.

- `U(1)`: the sum runs over the flux configurations `τ`, with the terms
  `Π_e |β_e(τ_e)|² Π_v |α_v|²`, where the charges are given by the divergence of `τ`.
- `SU(2)`: the sum runs over the spins of the links and of the matter, with the terms
  `Π_e |β_e^{J_e}|² Π_v Σ_{J₁ J₂} (J₂ + 1) |α_v^{j_p J₁ J₂}|²`, where the `J` are doubled spins.

Examples on any lattice with at least one link (for `SU(2)`: of the type of the previous entry, and
with finitely many representations of the matter, one of them trivial): for `α = 1`, `0 < q < 1` and
`β_e(n) = q^{n²}`, respectively `β_e^J = q^J`, the state is a nonzero vector of the Hilbert space
with infinitely many nonzero coefficients, fixed by every gauge transformation.

Lean: `LGT.PEPS.U1.memℓp_integerState_iff`, `LGT.PEPS.U1.norm_sq_integerL2`,
`LGT.PEPS.U1.exists_normalizable` (`Examples/PEPS/U1Normalizable.lean`),
`LGT.PEPS.SU2CG.memℓp_spinState_iff`, `LGT.PEPS.SU2CG.norm_sq_spinL2`,
`LGT.PEPS.SU2CG.exists_normalizable` (`Examples/PEPS/SU2Normalizable.lean`).
Source: arXiv:1511.08426, lines 325–345, 434–444 (the summability condition is not stated there).

### `G`-injectivity of a gauged PEPS at corners

Let `G` be finite. Let `Γ` be a region that is connected through its own links, and let `A_Γ`, the
blocked matter tensor of `Γ`, be injective with boundary space `W`, and carry the global symmetry to
a representation of `G` on `W`. Let `∂Γ` be the set of boundary legs, `ΔΓ` the set of vertices with
a boundary leg, and `B_Γ` the map from boundary vectors to bulk states of the gauged PEPS.

- If `G` and `W` are nontrivial, `B_Γ` is `G`-injective if and only if no vertex has two boundary
  legs.
- If there is a boundary leg, the rank of `B_Γ` is `|G|^{|ΔΓ|-1} dim W`, while the invariant
  boundary vectors have dimension `|G|^{|∂Γ|-1} dim W`. For the gauged `ℤ₂` product state the two
  numbers are `1` and `8` for one vertex with four legs, and `8` and `128` for a plaquette.
- `B_Γ` becomes `G`-injective, corners allowed, if one group label per boundary vertex is copied to
  the legs of the vertex, or if the region contains its boundary links.
- A bulk state is in the range of `B_Γ` if and only if it has no flux in `Γ`, satisfies the Gauss
  law at the vertices without boundary legs, and has its values in the gauged range of `A_Γ`.

Not covered: compact groups, virtual symmetries that do not factorize over the legs (the matrix
product operator symmetries of arXiv:1412.5604), and `A_Γ` injective only on a subspace.

Lean: `LGT.PEPS.isGInjective_gaugedRegionMap_iff`, `LGT.PEPS.finrank_range_gaugedRegionMap`,
`LGT.PEPS.finrank_invariants_boundaryRep`, `LGT.PEPS.isGInjective_withBoundaryLinks`,
`LGT.PEPS.mem_range_gaugedRegionMap_iff` (`States/PEPS/GaugedRegionMap.lean`),
`LGT.PEPS.isGInjective_blockedMap_gauged_comp_mergeLabels` (`States/PEPS/GaugedRegion.lean`),
`LGT.GaugedCorner.vertex`, `LGT.GaugedCorner.plaquette` (`Examples/PEPS/GaugedCorner.lean`).
Source: arXiv:1407.1025 and arXiv:1412.5604, which do not treat corners.
Note: [`gauged_peps_corners.md`](../conjectures/gauged_peps_corners.md).

## Fermionic Gaussian states

Here `Γ_v` is the Majorana covariance matrix of a nonzero vector `v` of the Fock space of finitely
many modes. A *pairing state* is a vector `exp(Σ T_{ij} a†_i b†_j) |Ω⟩`. *Contraction* of a vector
`Ψ` with a vector `ω` of some of the modes is the partial scalar product `⟨ω|Ψ⟩`.

### Gaussian vectors and their covariance matrices

- A nonzero vector is Gaussian if and only if `Γ² = -1`, and a Gaussian vector is determined by its
  covariance matrix up to a scalar.
- For Gaussian vectors `|⟨v, w⟩|² / (‖v‖² ‖w‖²) = det((1 - Γ_v Γ_w)/2)^{1/2}`. For pairing states
  `⟨ψ_S, ψ_T⟩ = det(1 + S† T)`.
- Let `Ψ` be Gaussian with covariance matrix `[[M_A, M_B], [-M_Bᵀ, M_D]]`, and contract the modes of
  the second block with a Gaussian `ω` with covariance matrix `Γ_in`. Then
  `‖⟨ω|Ψ⟩‖² / (‖Ψ‖² ‖ω‖²) = det((1 - Γ_in M_D)/2)^{1/2}`, and if the contraction is not zero, its
  covariance matrix is `M_A + M_B (M_D + Γ_in)⁻¹ M_Bᵀ`.

Lean: `LGT.FermionFock.isGaussian_iff_covMajorana`, `LGT.FermionFock.IsGaussian.exists_eq_smul`,
`LGT.FermionFock.IsGaussian.overlap`, `LGT.FermionFock.fockInner_pairingState`,
`LGT.FermionFock.IsGaussian.contract_norm`, `LGT.FermionFock.IsGaussian.covMajorana_contract`
(`Realization/FermionGaussian/`).
Source: arXiv:1710.11013, appendix `appd` (sign corrected); arXiv:1507.08837, `app:covariance`.
Correction: [`zc17_gaussian_map_sign.tex`](../paper-gaps/zc17_gaussian_map_sign.tex).

### Gaussian states of definite charge

Let `F` be a Gaussian vector of negative and positive modes that is an eigenvector of the charge.
After a unitary rotation of the modes of each charge, `F` is a multiple of a product of pairs
`u_s + v_s ã†_s b̃†_s` (`u_s, v_s ≥ 0`, `u_s² + v_s² = 1`) and of filled unpaired modes, which all
have the same sign of the charge. For a pairing state this is the singular value decomposition of
its matrix `T`, with `v_s / u_s` the singular values.

Lean: `LGT.FermionFock.IsGaussian.exists_bcsForm`, `LGT.FermionFock.exists_pairingState_bcsForm`
(`Realization/FermionGaussian/ChargeBCS.lean`).
Source: arXiv:1507.08837, `lemma:A4` (line 2086).

### Translation-invariant Gaussian PEPS are of BCS type

Let the translations be a finite abelian group and contract translation-invariant Gaussian states.
The covariance matrix of a nonzero result is computed separately at every momentum `χ`:
`G_out(χ) = A(χ) - B(χ) (D(χ) + G_in(χ))⁻¹ C(χ)`. For pairing states with one physical mode at every
site, a nonzero result is a multiple of `Π_χ (α(χ) + β(χ) ψ†_χ ψ†_{-χ}) |Ω⟩`, with one factor for
each pair `{χ, -χ}`, `χ ≠ -χ`, and `(α(χ), β(χ)) ≠ 0`.

Lean: `LGT.FermionFock.IsGaussian.covMomentum_contract`
(`Realization/FermionGaussian/Momentum.lean`), `LGT.FermionFock.exists_contract_eq_smul_bcsState`
(`Realization/FermionGaussian/MomentumBCS.lean`).
Source: arXiv:1507.08837, `BCSnormd`, `BCSnnormd` (lines 946–968).

### The parent Hamiltonian of a state of BCS type

Let `H = Σ_k A†_k A_k` with `A_k = α(k) ψ_k - β(k) ψ†_{-k}`, `α` even and `β` odd in `k`. Its
eigenvalues are the numbers `Σ_{k ∈ F} (|α(k)|² + |β(k)|²)` for sets `F` of momenta. If `α` and `β`
are trigonometric polynomials with coefficients `a_y`, `b_y`, then `H` is a sum over the sites `x`
of nonnegative terms that act on the sites `x - y` with `a_y` or `b_y` nonzero.

Lean: `LGT.FermionFock.hasEigenvalue_bcsHamiltonian_iff`,
`LGT.FermionFock.bcsHamiltonian_eq_sum_site` (`Realization/FermionGaussian/ParentHamiltonian.lean`).
Source: arXiv:1507.08837, `th:dispersion` and lines 1039–1073.

### The determinant of the Gaussian map and the dispersion relation

For translation-invariant pairing states with one physical mode and `q` virtual modes at every site,
at every momentum `k`,

`det(D(k) + G_in(k)) det(1 + t t†) det(1 + σ σ†) = 4^q (|α(k)|² + |β(-k)|²)`,

where `t` and `σ` are the symbols of the two pairings at `k`. For the staggered `U(1)` PEPS with
matrix `T` (defined below) this gives `det(D - G_in(k)) = (|α(k)|² + |β(k)|²) / (256 γ)` with
`γ = (det(1 + T†T) / 2⁸)²`.

Lean: `LGT.FermionFock.det_covMomentum_add`
(`Realization/FermionGaussian/GaussianMapDeterminant.lean`),
`LGT.FermionicPEPS.StaggeredU1.det_fiducialBlock_sub` (`Examples/PEPS/GaussianU1Determinant.lean`).
Source: arXiv:1507.08837, lines 2406–2449, where the constant is not computed.

### Entries of the second quantization of a representation

Every linear functional of the second quantization of a matrix representation `D(g)` is a linear
combination of minors of `D(g)`. For `2 × 2` matrices of determinant one, such as `SU(2)`, it is a
combination of `1` and the entries `D_{ab}(g)`, so the gauging of a virtual mode uses only the
representations `j = 0` and `j = ½`.

Lean: `LGT.FermionFock.secondQ_mem_span_minors`, `LGT.FermionFock.secondQ_mem_span_coeff`
(`Realization/FermionFockMinors.lean`).
Source: arXiv:1607.08115.

## Gauged fermionic PEPS

### When a state of gauge field and matter is gauge invariant

On any lattice, for any group and any matter, a finitely supported state `Σ_𝒢 |𝒢⟩ ⊗ ψ(𝒢)` is fixed
by the gauge transformation `k` if and only if `ψ(k·𝒢) = θ_k ψ(𝒢)` for all `𝒢`, with `θ_k` the
action of `k` on the matter. For a finite group, the state is physical if and only if this holds for
all `k`.

Lean: `LGT.GroupElement.gauge_eq_self_iff_matterComponent` (`Realization/GroupElementMatter.lean`),
`LGT.GroupElement.configState_mem_physical_iff` (`Realization/BackgroundExpansion.lean`).
Source: arXiv:1710.11013, appendix `appc`, where the condition is shown to suffice.
Further examples, corrections and counterexamples to arXiv:1607.08115, arXiv:1507.08837,
arXiv:1710.11013 and arXiv:2008.00882 are in `LGTLean/Examples/PEPS/`.

### Gauged states for a finite group

On any lattice the state of a fermionic PEPS in a background field is covariant,
`θ_k ψ(𝒢) = ψ(k·𝒢)`, and for a finite group the gauged state `Σ_𝒢 |𝒢⟩ ⊗ ψ(𝒢)` is gauge invariant.
Expectation values in the gauged state are averages over `p(𝒢)`:

- a Wilson loop gives `Σ_𝒢 tr D(hol_C 𝒢) p(𝒢)`;
- a meson operator, which joins two fermions by a Wilson line, gives the average of the matrix
  elements of the holonomy times the normalized two-point function in `ψ(𝒢)`;
- an electric operator `Σ_h c(h) Θᴸ_h` on a link gives the average of
  `Σ_h c(h) ⟨ψ(𝒢[e ↦ h𝒢(e)])|ψ(𝒢)⟩ / ⟨ψ(𝒢)|ψ(𝒢)⟩`.

Lean: `LGT.FermionicPEPS.matterAct_backgroundState` (`States/PEPS/Fermionic/Defs.lean`),
`LGT.FermionicPEPS.gaugedState_mem_physical`, `LGT.FermionicPEPS.stateExpect_wilsonLoop`,
`LGT.FermionicPEPS.stateExpect_meson`, `LGT.FermionicPEPS.stateExpect_electric`
(`States/PEPS/Fermionic/Gauged.lean`).
Source: arXiv:1710.11013, `gaugedstate`, `psiG`, lines 95–209, appendices `appb`, `appc`, `appe`.

### Gauged states for a compact group

On any lattice and for any compact group with continuous representations, the state `∫ D𝒢 |𝒢⟩ ψ(𝒢)`
in `L²(G^E)` is gauge invariant, and `⟨W(C)⟩ = ∫ D𝒢 tr D(hol_C 𝒢) p(𝒢)`. This covers `U(1)` and
`SU(2)`. If the representations at the sources of the links are unitary, the state is in the domain
of the unbounded electric energy `Σ_e Σ_J f_e(J) Π_J(e)` for all real functions `f_e`, and the
expectation value of this energy is an average over the same density `p`.

Lean: `LGT.FermionicPEPS.gaugedStateL2_mem_physical` (`States/PEPS/Fermionic/GaugedCompact.lean`),
`LGT.CompactGroup.expect_wilsonLoop` (`Realization/CompactBackground.lean`),
`LGT.FermionicPEPS.gaugedStateL2_mem_graph_electricEnergy`,
`LGT.FermionicPEPS.expect_electricEnergy` (`States/PEPS/Fermionic/ElectricExpectation.lean`).
Source: arXiv:1710.11013, lines 63–70, 159–206, 552–587, `appc`.

### The probability of a gauge field in a Gaussian PEPS

For a Gaussian PEPS with unitary representations,
`p(𝒢) = w(𝒢) / Σ_𝒢' w(𝒢')` with `w(𝒢) = √det((1 - Γ_in(𝒢) M_D)/2)`. Here `M_D` is the block of the
virtual modes in the covariance matrix of the vertex tensors, and `Γ_in(𝒢)` is the covariance matrix
of the link states in the field `𝒢`. For a compact group the sum is replaced by the Haar integral.

Lean: `LGT.FermionicPEPS.configProb_gaussian` (finite groups,
`States/PEPS/Fermionic/GaussianProbability.lean`), `LGT.FermionicPEPS.density_gaussian` (compact
groups, `States/PEPS/Fermionic/GaugedCompact.lean`).
Source: arXiv:1710.11013, `appd`.

### Vertex states of the `U(1)` and `SU(2)` PEPS

- `U(1)`, five physical and virtual modes of one charge and four of the other: a pairing state is an
  eigenvector of the virtual Gauss operator if and only if the eigenvalue is zero and the pairing
  couples opposite charges. The state then depends on a unique `5 × 4` matrix `T`, that is, on 20
  complex parameters. It is invariant under the rotation of the legs if and only if `T` belongs to
  an explicit family `T_η(t, x, y, z, w)`, with `t = 0` unless `η_p⁴ = -1`, `η_p` the phase of the
  matter mode; the phases of the legs satisfy `η_u η_d = 1` and `η_r η_l = -1`.
- `SU(2)`: a pairing state is multiplied by a function `χ` of the group under the virtual Gauss
  transformations if and only if `χ = 1` and its matrix has the form `T = [[λ^R, ρ], [-ρᵀ, λ^L]]`
  with `λ^R`, `λ^L` symmetric.
- If the virtual Gauss transformation fixes the vertex state, the gauged vertex operator commutes
  with the physical Gauss transformation at the vertex. This is shown at even and at odd vertices,
  when the matrix elements of the link variables commute and no link returns to its vertex.

Lean: `LGT.FermionicPEPS.U1.gauss_fiducial_iff` (`Examples/PEPS/FermionicU1Vertex.lean`),
`LGT.FermionicPEPS.U1.rotation_fiducial_iff` (`Examples/PEPS/FermionicU1Rotation.lean`),
`LGT.FermionicPEPS.SU2.evenGauss_gaussianState_iff` (`Examples/PEPS/FermionicSU2Vertex.lean`),
`LGT.FermionicPEPS.commute_gaugedOp_even`, `LGT.FermionicPEPS.commute_gaugedOp_odd`
(`Examples/PEPS/FermionicGaugedVertex.lean`).
Source: arXiv:1507.08837, `th:gauss`, `lemma:local`, `lemma:rot`; arXiv:1607.08115, Statement 1 and
`TSU2`.

## Transfer operators and long Wilson loops

### Wilson loops as quotients of products of transfer operators

Let `G` be compact and the lattice any finite one. For every increasing sequence
`S₀ ⊆ S₁ ⊆ … ⊆ S_N = V` of sets of vertices, the integral `∫ D𝒢 w(𝒢) ⟨ψ(𝒢)| Π_x O_x |ψ(𝒢)⟩`, for
even observables `O_x` and a weight `w` in matrix product form, is a contraction of `N` transfer
operators. The expectation value of a Wilson loop is the quotient of two such contractions, with and
without the loop.

Lean: `LGT.FermionicPEPS.integral_eval_mul_fockInner_eq_sweep`,
`LGT.FermionicPEPS.expect_wilsonLoop_eq_sweep` (`States/PEPS/Fermionic/Transfer.lean`).
Source: arXiv:1607.08115, `transfer`, `transfer3`.

### Gauge covariance of the link operators

For unitary representations, the operator of a link integrated over the gauge field commutes with
the gauge transformations at the source and, separately, with those at the target. With the matrix
element `D_{ab}` of a Wilson line along the link it transforms in the representation `D`: at the
source, `V_h† X(D_{ab}) V_h = Σ_c D(h)_{ac} X(D_{cb})`.

Lean: `LGT.FermionicPEPS.commute_sourceAct_averagedLink`,
`LGT.FermionicPEPS.commute_targetAct_averagedLink`,
`LGT.FermionicPEPS.star_sourceAct_mul_averagedLink_matrixCoeff_mul`
(`States/PEPS/Fermionic/TransferGauge.lean`).
Source: arXiv:1607.08115, `treeven`, `trfeven`.

### Row operators on a torus

Let `G` be compact and consider a gauged PEPS on a ring of `N` layers, each a finite lattice, such
as a torus of any width. Let `Φ̄` be the operator of a layer integrated over the gauge field, `Π`
the parity, and `𝕋` the same operator with two vertical Wilson lines along links `e₁`, `e₂` of the
cut.

- For equal layers `⟨ψ|ψ⟩ = dim^N · Tr(Π Φ̄^N)`, with `dim` the dimension of the Fock space of a
  layer.
- The expectation value of a rectangular Wilson loop is the quotient of a trace that contains a
  power of `𝕋`, a power of `Φ̄` and two operators for the horizontal sides, by `Tr(Π Φ̄^N)`. The
  layers may also differ.
- For unitary representations of the virtual modes the values of `Φ̄` are invariant under the gauge
  transformations at each link of the cut. Those of `𝕋` are invariant under these transformations
  combined with the action on the two lines: they lie in the sector with static charges at `e₁` and
  `e₂`.

Lean: `LGT.FermionicPEPS.expect_rectangle`, `LGT.FermionicPEPS.integral_fockInner_unroll`
(`States/PEPS/Fermionic/RowTransfer.lean`), `LGT.FermionicPEPS.cutGauge_mul_averagedRow`,
`LGT.FermionicPEPS.lineGauge_mul_lineRow` (`States/PEPS/Fermionic/RowTransferGauge.lean`).
Source: arXiv:1607.08115, lines 1227–1271, 1389–1439.

### Decay of long rectangular Wilson loops at fixed width

In the setting of the previous entry, with equal layers, suppose that `Φ̄` has a simple dominant
eigenvalue `λ₀ ≠ 0`. The expectation value of a rectangle of height `t + 1` has a limit `w(t)` for
an infinite number of layers.

- If `r > 0` exceeds the moduli of all eigenvalues of `𝕋`, then `|w(t)| ≤ C (r/|λ₀|)^t`.
- If `𝕋` has a semisimple dominant eigenvalue `λ_R` and its overlap with the two horizontal sides
  does not vanish, then `-log |w(t)| / t → -log(|λ_R|/|λ₀|)`.

Not proved: the spectral hypotheses for a given state, and any statement on how `λ_R/λ₀` depends on
the width of the loop, hence neither an area law nor a perimeter law.

Lean: `LGT.FermionicPEPS.tendsto_expect_rectangle`,
`LGT.FermionicPEPS.exists_norm_rectangleLimit_le`,
`LGT.FermionicPEPS.tendsto_neg_log_rectangleLimit` (`States/PEPS/Fermionic/RowTransferLimit.lean`).
Source: arXiv:1607.08115, lines 1227–1271, 1389–1439.

## The staggered `U(1)` state

The state has one fermionic mode at every vertex of the `L × L` torus, `L` even, and the same
`5 × 4` matrix `T` at every vertex, with opposite charges on the two sublattices. `T_η(t,x,y,z,w)`
is the five-parameter family of rotation-invariant matrices, and `T(t,y,z)` the three-parameter
family of the source.

### Rotations and translations of the gauged state

The gauged state is invariant under the rotation by `π/2` for the matrices `T_η(t,x,y,z,w)` with
`η_p⁴ = -1`. For every matrix `T` it is invariant under all translations, combined, for translations
that exchange the sublattices, with the inversion `z ↦ z⁻¹` of the group elements of all links, that
is, of the electric field.

Lean: `LGT.FermionicPEPS.StaggeredU1.rotation_gaugedState`,
`LGT.FermionicPEPS.StaggeredU1.translation_gaugedState` (`Examples/PEPS/GaussianU1Torus.lean`).
Source: arXiv:1507.08837, Statements of lines 1473 and 1497–1499, with the rule `bosrot` corrected.

### The three-parameter family is not the most general one

On every even torus of length at least four there is a matrix of the family `T_η(t,x,y,z,w)` whose
state without gauge field is nonzero, invariant under the rotation and all translations, and not a
multiple of the state of any `T(t,y,z)`, for complex `t, y, z`.

Lean: `LGT.FermionicPEPS.StaggeredU1.exists_rotForm_ne_smul_translationForm`
(`Examples/PEPS/GaussianU1RotationFamily.lean`).
Source: corrects arXiv:1507.08837, `th:Tmatrix` (lines 660–662).
Correction: [`zbwc15_translation_condition.tex`](../paper-gaps/zbwc15_translation_condition.tex).

### A gap of the parent Hamiltonian uniform in the size of the torus

Without gauge field the state is of BCS type. For `T(t,y,z)` with `y`, `z` real and `t` complex,
every nonzero eigenvalue of its parent Hamiltonian is at least `min(α₀, α_π)²`, with

`α₀ = (1 - (y+z)²)² (1 - (y-z)²)²`, `α_π = (1 - y² + z²)⁴`,

on every torus. The bound is trivial where `α₀` or `α_π` vanishes.

Lean: `LGT.FermionicPEPS.StaggeredU1.gap_parentHamiltonian`
(`Examples/PEPS/GaussianU1ParentHamiltonian.lean`).
Source: arXiv:1507.08837, `th:dispersion` and lines 1039–1073.

## The `SU(2)` state of arXiv:1607.08115

The vertices carry two-colour fermions. In the source the lattice is a square torus and all vertices
have the matrix `T(t, x, z)` with a fixed phase `η`. For `x = z = 0` the virtual modes couple only
to the matter. At `t = x = 0` the matter decouples and the state is one of the pure gauge theory.

### The Gauss law on bipartite graphs

On every finite bipartite graph, with any matrices `[[λ^R, ρ], [-ρᵀ, λ^L]]` (`λ^R`, `λ^L` symmetric)
at the vertices, the gauged state is invariant under the gauge transformations at every vertex, with
the matter in the doublet at the even vertices and in the contragredient doublet at the odd ones.

Lean: `LGT.FermionicPEPS.SU2.staggeredState_gaugedStateL2_mem_physical`
(`Examples/PEPS/StaggeredSU2.lean`).
Source: arXiv:1607.08115.

### Symmetries on the torus

With gauge field, the state on a bipartite torus is invariant under translations, combined with
complex conjugation of the group elements for translations that exchange the sublattices. On square
tori, with `η⁴ = -1`, it is invariant under the rotation by `π/2`. The corresponding statements
without gauge field also hold.

Lean: `LGT.FermionicPEPS.SU2.torus_translation_gauged`,
`LGT.FermionicPEPS.SU2.torus_rotation_gauged`, `LGT.FermionicPEPS.SU2.torus_translation_one`,
`LGT.FermionicPEPS.SU2.torus_rotation_one` (`Examples/PEPS/SourceTorusSU2.lean`).
Source: arXiv:1607.08115; corrections in
[`zwbc16_translation_conjugation.tex`](../paper-gaps/zwbc16_translation_conjugation.tex) and
[`zwbc16_redundant_phases.tex`](../paper-gaps/zwbc16_redundant_phases.tex).

### The static potential at fixed circumference

Consider the state on a torus of even width as a ring of blocks of `k` rows, `k` even. Suppose that
the operator of `k` rows has a simple dominant eigenvalue `λ₀`, that the operator with two vertical
lines at distance `w` has a semisimple dominant eigenvalue `κ`, and that the overlap with the
horizontal sides of the rectangle does not vanish. Then the rectangles of width `w` and height
`h = k(t+1)` have limits `W(t)` for an infinite number of rows, and
`-log |W(t)|/h → -log(|κ|/|λ₀|)/k ≥ 0`.

Not proved: the spectral hypotheses, and the dependence of the potential on `w`.

Lean: `LGT.FermionicPEPS.SU2.exists_potential` (`Examples/PEPS/SourceRingSU2.lean`).
Source: arXiv:1607.08115.

### The state at `x = z = 0`

- In every background field the state is a product over the links and colours of factors
  `1 - τ_e U_{mn}(𝒢_e) ψ†_m(x) ψ†_n(x')` applied to the vacuum, that is, a condensate of mesons on
  single links. This holds on every finite bipartite graph whose links have one of two directions.
- Without gauge field, on a torus of even side, the state is up to a scalar the unique ground state
  of a Hamiltonian whose terms act on a site and its neighbours. For `η² = i` the energies of its
  quasi-particles are `E(k) = 1 + 4|t|⁴ (sin² k₁ + sin² k₂)`.

Lean: `LGT.FermionicPEPS.SU2.legState_projectedState_eq_prod` (`Examples/PEPS/SourceMesonSU2.lean`),
`LGT.FermionicPEPS.SU2.matterHamiltonian_sourceState`,
`LGT.FermionicPEPS.SU2.bcsEnergy_sourceMatrix` (`Examples/PEPS/SourceMatterSU2.lean`).
Source: arXiv:1607.08115; correction in
[`zwbc16_bcs_sign.tex`](../paper-gaps/zwbc16_bcs_sign.tex).

### Wilson loops of a general state at small coupling

Let `G` be compact, `D` an irreducible nontrivial continuous unitary representation with character
`χ`, and `p_j` finitely many closed paths on any lattice. Assume that each `p_j` uses some link
exactly once, and that for any two of them one uses a link exactly once that the other avoids. If,
with `‖Ω‖ = 1`, `k ≥ 1` and uniformly in the gauge field,
`ψ_z = (1 + c z^k Σ_j (χ + χ̄)(hol p_j)) Ω + O(z^{k+1})`, then

`⟨χ(hol p_i)⟩ = 2 Re(c z^k) (1 + ∫ χ²) + O(z^{k+1})`.

Lean: `LGT.CompactGroup.isBigO_integral_trace_holonomy_density`
(`Realization/SmallCouplingLoops.lean`).
Source: arXiv:1607.08115, lines 1572–1582.

### The plaquette at small `z`

Let `t = x = 0` on the `L × L` torus, `L ≥ 3`, with alternating sublattices (so `L` is even). The
state in the field `𝒢` is a polynomial in `z` times the vacuum, equal to
`1 + (z⁴/4) Σ_P tr 𝒢(P) + O(z⁵)`, and `⟨W_P⟩ = Re(z⁴)/2 + O(|z|⁵)` for every plaquette `P`, in the
doublet representation.

Lean: `LGT.PlaquetteExpansion.coeff_amplitude_four` (`Examples/PEPS/PlaquetteCoefficient.lean`),
`LGT.PlaquetteExpansion.expect_wilsonLoop_isBigO` (`Examples/PEPS/PlaquetteExpectation.lean`).
Source: arXiv:1607.08115, lines 1572–1582; correction in
[`zwbc16_plaquette_expansion.tex`](../paper-gaps/zwbc16_plaquette_expansion.tex).

### Larger Wilson loops at small `z`

In the same state, for real `z → 0` and fixed `L`, with loops in the doublet representation:

- width one, `1 ≤ l < L`: `⟨W(l × 1)⟩ = (4/3) (3z⁴/8)^l + O(z^{4l+2})`;
- `L ≥ 4`: `⟨W(2 × 2)⟩ = 39 z¹⁶/512 + O(z¹⁸)`;
- `L ≥ 5`: `⟨W(3 × 3)⟩ = 81 z²⁸/131072 + O(z³⁰)`;
- `2 ≤ l, w < L - 1`: `⟨W(l × w)⟩ = O(z^{3P-8})`, `P = 2(l + w)` the perimeter.

The first two cases have the order `z^{4A}`, `A` the area; the third, with `A = 9`, does not.

Not proved: a lower bound that decays with the perimeter, and uniformity of the error terms in `L`
or in the size of the loop.

Lean: `LGT.RectangleExpansion.expect_wilsonLoop_rectangle_isBigO`
(`Examples/PEPS/RectangleExpectation.lean`), `LGT.SquareLoop.expect_wilsonLoop_square_isBigO`
(`Examples/PEPS/SquareLoop.lean`), `LGT.SquareLoopThree.expect_wilsonLoop_square_isBigO`
(`Examples/PEPS/SquareLoopThree.lean`), `LGT.LoopOrder.expect_wilsonLoop_boxPath_isBigO`
(`Examples/PEPS/LoopOrder.lean`).
Source: arXiv:1607.08115, lines 1584–1586, where the value for width one is found numerically, and
line 1592.

## Other Gaussian states of gauge fields

### The `ℤ_N` and `U(1)` wave function of arXiv:2008.00882

The wave function `Ψ(𝒢)` of the pure gauge theory is the vacuum amplitude of two virtual fermions at
each end of every link, gauged by phases `χ(𝒢(e))^{±1}`, with `χ` a unitary character of `G`.

- On any lattice with signs `s` of the vertices that alternate along the links, and for vertex
  matrices that couple opposite charges, `Ψ` is gauge invariant if the mode of charge `σ` at the
  vertex `x` has the phase of sign `s(x) σ`.
- On the `L × L` torus, `L ≥ 3`, with the matrices `T(y, z)` of the source, let `χ(a)² ≠ 1` for some
  `a`. A rule for the signs gives a gauge-invariant `Ψ` for all real `y, z ≠ 0` if and only if it is
  the rule above for some alternating `s`, which is unique up to a global sign. For odd `L` there is
  none.

Lean: `LGT.GaussianZN.waveFunction_gaugeAct` (`Examples/PEPS/GaussianZN.lean`),
`LGT.GaussianZN.forall_torusWaveFunction_gaugeAct_iff` (`Examples/PEPS/GaussianZNSigns.lean`).
Source: arXiv:2008.00882; correction in
[`ebcz20_virtual_gauss_signs.tex`](../paper-gaps/ebcz20_virtual_gauss_signs.tex).

### Periodic Gaussian states of compact QED

On the `L × L` torus let `γ_k` be real, even in `k` and positive for `k ≠ 0`, and let `ε` be a real
function on the plaquettes. Averages `⟨·⟩` over the integer vectors `N` with `Σ_p N_p = 0` and
weight `exp(2πi Σ_p ε_p N_p - π Σ_k γ_k |N_k|²)` are transformed by Poisson summation into averages
`⟨·⟩'` over the integer vectors `M` modulo constants with weight `exp(-π Σ_k |M_k - ε_k|²/γ_k)`:

- second moments: `⟨|N_k|²⟩ = 1/(2πγ_k) - γ_k⁻² ⟨|M_k - ε_k|²⟩'` for `k ≠ 0`;
- Wilson loops: for a set `C` of plaquettes and even real `r_k`, the average of
  `Π_{p ∈ C} (-1)^{N_p} cosh(π Σ_k Re(N_k b_k))`, `b` determined by `r` and `C`, is the average of a
  cosine with a shifted weight;
- the transversal electric field between the plaquettes `p` and `q` is
  `ε_p - ε_q + ⟨M_q - M_p⟩'`.

The Gram matrix of the tangent vectors of the time-dependent variational principle, for complex
parameters `γ_k` with positive real part, is expressed by the second and fourth moments of the
`N_k`.

Lean: `LGT.CompactQED.electricMean_norm_mode_sq`, `LGT.CompactQED.electricMean_field`
(`Examples/CompactQEDGaussian.lean`), `LGT.CompactQED.electricMean_signCosh`
(`Examples/CompactQEDMagnetic.lean`), `LGT.CompactQED.gram_eq` (`Examples/CompactQEDGram.lean`).
Source: arXiv:2006.10038; corrections of printed formulas in `docs/paper-gaps/bezc20_*.tex`, among
them [`bezc20_poisson_summation_electric.tex`](../paper-gaps/bezc20_poisson_summation_electric.tex),
[`bezc20_half_shift_phase.tex`](../paper-gaps/bezc20_half_shift_phase.tex) and
[`bezc20_gram_matrix_sign.tex`](../paper-gaps/bezc20_gram_matrix_sign.tex).
