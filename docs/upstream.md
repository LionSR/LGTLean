# Declarations that belong in QICLean, TNLean or Mathlib

Everything in `LGTLean/Net/` mentions no gauge theory and is meant to move to QICLean; the order of the
moves is the table in section 4.1 of [`plan.md`](plan.md). This page lists the files of the other layers
that contain such material, with a remark where only a part of the file is meant or a place is known.
That a file is to move is recorded here and not in its docstring. Delete the line when it has moved.

## To QICLean or Mathlib

### `Examples/OneLink/`

* `ClosedForm.lean`: Nothing here mentions a gauge theory: `LGT.OneLink.mapCoeffDer` and
  `LGT.OneLink.exists_fixedPoint` belong in QICLean once a second use fixes their interface.
* `DiscreteDecay.lean`
* `GenusShift.lean`
* `GenusTaylor.lean`
* `HankelToda.lean`: Nothing in this file mentions a gauge theory; it is stated here for the
  one-link integral of `LGTLean.Examples.OneLink` and belongs in QICLean once a second use fixes its
  interface.
* `IntegerExpansion.lean`
* `Scaling.lean`
* `SemicircleMoment.lean`
* `ToeplitzBessel.lean`
* `ToeplitzPainleve.lean`
* `UnitaryCharacter.lean`: Nothing here mentions a gauge theory; it belongs in QICLean, next to
  `QICLean/Representation/Twirl/FiniteGroupUnitaryAverage.lean`, and moves there once a second use
  fixes its interface.
* `WienerSeq.lean`

### `Examples/StaggeredOnsager/`

* `Majorana.lean`

### `Examples/WegnerDual/`

* `ConstrainedGap.lean`: Nothing here refers to gauge theory: the file belongs in QICLean and moves
  there with the next change of the pin.

### `Examples/`

* `AlternatingRing.lean`
* `AnisotropicIsing.lean`
* `BoundaryDecay.lean`
* `BoxDecay.lean`
* `BoxDualDecay.lean`
* `ClusteringGap.lean`
* `ConstrainedTheta.lean`: The statement does not mention a gauge theory; it is kept here until its
  form is settled, and then belongs in QICLean.
* `GaugeInvariantEigenbasis.lean`
* `GaussLawCSS.lean`: The CSS codes here mention no gauge theory; they belong in QICLean and are
  stated here until QICLean has stabilizer codes, with the step that moves them being the
  introduction of CSS codes there.
* `IsingEvenGap.lean`
* `IsingFieldTrace.lean`
* `IsingFluxTension.lean`
* `IsingInfrared.lean`
* `IsingLongTime.lean`
* `IsingLowSpectrum.lean`
* `IsingMixing.lean`
* `IsingOddLevel.lean`
* `IsingSpinMoments.lean`: This argument for Section 1 of `docs/conjectures/z2_phase_diagram.md`
  belongs with `IsingOddLevel` when the quantum Ising model moves to QICLean.
* `IsingSusceptibility.lean`
* `IsingTorusOrder.lean`
* `IsingTraceBounds.lean`
* `OpenChainCondensate.lean`
* `OpenStaggeredChain.lean`
* `PenaltyPlaquetteRotor.lean`
* `SeamBox.lean`
* `SignedIsingBox.lean`
* `SignedIsingGap.lean`
* `SignedIsingGauge.lean`
* `SignedIsingLocality.lean`
* `SignedIsingTorus.lean`
* `SiteProducts.lean`: The statements hold for any product of operators on sites; only the imports are
  about gauge theory.
* `SpaceTimeExcess.lean`
* `TorusReflectionPositivity.lean`: The section on the distribution of a function of the
  configurations mentions no gauge theory and belongs in QICLean.
* `TorusSeam.lean`
* `TwistedIsingTrace.lean`
* `ZNLimitSpectrum.lean`: The section `LGT.Compression` (the embedding along a map of basis sets,
  min–max values on finitely supported wave functions, Courant–Fischer on a finite basis, and the
  convergence of infima) states no gauge theory; it moves with `LGTLean.Realization.Compression` to
  QICLean, once its interface is settled.

### `Gauge/Lattices/`

* `HypercubicDistanceSum.lean`
* `OpenRectanglePlaquettes.lean`: The statements mention no gauge theory; they belong with
  `LGT.Lattice.FundamentalGroup` in QICLean or Mathlib once the interface of lattices with
  plaquettes is settled there.

### `Gauge/`

* `CycleDecomposition.lean`: This file mentions only graphs and abelian groups; it belongs in
  QICLean or Mathlib with `LGT.Lattice` once the interface of lattices is settled there.
* `Forest.lean`: This file mentions only graphs; it belongs in QICLean or Mathlib with `LGT.Lattice`
  once the interface of lattices is settled there.
* `FundamentalGroup.lean`: This file mentions only groups and graphs with faces; it belongs in
  QICLean or Mathlib once the interface of lattices with plaquettes is settled there.
* `LinkDressing.lean`
* `LinkSubdivision.lean`: This file mentions only groups and graphs with faces; it belongs in
  QICLean or Mathlib, with `LGT.Lattice.FundamentalGroup`, once the interface of lattices with
  plaquettes is settled there.
* `LinkSupport.lean`: This file mentions only graphs; it belongs in QICLean or Mathlib with
  `LGT.Lattice` once the interface of lattices is settled there.
* `PrescribedDivergence.lean`: This file mentions only graphs and abelian groups; it belongs in
  QICLean or Mathlib with `LGT.Lattice` once the interface of lattices is settled there.
* `SpanningTree.lean`: This file mentions only groups and graphs with faces; it belongs in QICLean
  or Mathlib, with `LGT.Lattice.FundamentalGroup`, once the interface of lattices with plaquettes is
  settled there.

### `Models/DualWeights/`

* `Blocks.lean`

### `Models/HeavyDense/`

* `FermionInvariants.lean`

### `Models/MirrorFermion/`

* `Pfaffian.lean`
* `QuaternionicDet.lean`

### `Models/PlaquetteCircuit/`

* `UniformControl.lean`: It belongs in the circuit layer of QICLean and is stated here until the
  circuits for the plaquette terms are.

### `Models/PureGauge/`

* `AbelianDuality.lean`
* `MagneticGroundSpace.lean`: The statements of this section mention no gauge theory; they move to
  QICLean (`QICLean/Algebra/Unitary/`).
* `QuantumDoubleGeneral.lean`: The classification of flat configurations up to gauge mentions only
  groups and graphs with faces; it belongs in QICLean or Mathlib, together with
  `LGT.Lattice.FundamentalGroup`, once the interface of lattices with plaquettes is settled there.

### `Models/QubitEmbedding/`

* `RankTwo.lean`
* `SkewAdjoint.lean`

### `Models/ReducedStaggered/`

* `QuaternionicPfaffian.lean`

### `Models/StrongCouplingQCD/`

* `Fermions.lean`

### `Models/TimeEvolutionFermion/`

* `Boost.lean`

### `Models/TransferMatrix/`

* `TranslateMean.lean`

### `Models/YangMills/`

* `CasimirEquality.lean`
* `CenterVisibleCharge.lean`
* `GaugeAlgebraEntropy.lean`
* `GaugeThermal.lean`
* `PureGenerator.lean`: The first part, for a diagonal operator and a bounded one, mentions no gauge
  theory and belongs in QICLean (`ManyBody.IsDiagonalAddTerms.mem_generator_graph_iff`).
* `QuasiLocalBasisChange.lean`
* `TwoLegs.lean`

### `Realization/FermionGaussian/`

* `BCS.lean`: It belongs in QICLean, next to the fermionic Gaussian states, and is here until its
  interface is settled.
* `BlockCirculant.lean`: It belongs in QICLean, next to the discrete Fourier transform, and is here
  until its interface is settled.
* `BondContraction.lean`
* `DirectSum.lean`
* `EmbedModes.lean`: This file mentions no gauge theory; it belongs in QICLean, with
  `LGTLean.Realization.FermionPairing` and `LGTLean.Realization.FermionEmbedding`.
* `GaussianMapDeterminant.lean`: It belongs in QICLean, next to the fermionic Gaussian states, and
  is here until its interface is settled.
* `MatterPairing.lean`: It belongs in QICLean, next to the fermionic Gaussian states, and is here
  until its interface is settled.
* `Momentum.lean`: It belongs in QICLean, next to the covariance matrices of fermionic Gaussian
  states, and is here until its interface is settled.
* `MomentumBCS.lean`: It belongs in QICLean, next to the fermionic Gaussian states, and is here
  until its interface is settled.
* `MomentumContraction.lean`: It belongs in QICLean, next to the fermionic Gaussian states, and is
  here until its interface is settled.
* `MomentumCovariance.lean`: It belongs in QICLean, next to the fermionic Gaussian states, and is
  here until its interface is settled.
* `MomentumSpecies.lean`: It belongs in QICLean, next to the fermionic Gaussian states, and is here
  until its interface is settled.
* `PairingAdjoint.lean`
* `PairingContraction.lean`: It belongs in QICLean, next to the fermionic Gaussian states, and is
  here until its interface is settled.
* `PairingExpectation.lean`: It belongs in QICLean, next to the fermionic Gaussian states, and is
  here until its interface is settled.
* `PairingProjection.lean`: It belongs in QICLean, next to the fermionic Gaussian states, and is
  here until its interface is settled.
* `PairingTransport.lean`
* `ParentHamiltonian.lean`: It belongs in QICLean, next to the fermionic Gaussian states, and is
  here until its interface is settled.
* `ParticleHole.lean`
* `TrigonometricPolynomial.lean`: It belongs in QICLean, next to the block-circulant matrices, and
  is here until its interface is settled.
* `TwoBlockProjection.lean`: It belongs in QICLean, next to the compact singular value
  decomposition, and is here until its interface is settled.

### `Realization/`

* `Bogoliubov.lean`
* `CompactConvolution.lean`
* `CompactFourier.lean`: Except for the statements about `LGT.RepBasis.Space` this file mentions no
  gauge theory; the Hilbert basis and the transform belong in QICLean and move there with the
  Peter–Weyl theorem.
* `CompactIsotypic.lean`
* `CompactLatticeL2.lean`: The statements on fixed vectors of unitary representations mention no
  gauge theory and move to QICLean with the Peter–Weyl theorem.
* `CompactPeterWeyl.lean`: This file mentions no gauge theory; it belongs in QICLean, with the
  orthogonality relations, and moves there with them.
* `CompactRegularRep.lean`: This file mentions no gauge theory; it belongs in QICLean or Mathlib and
  moves to QICLean with the Peter–Weyl theorem of `LGTLean/Realization/CompactPeterWeyl.lean`.
* `CompactSchur.lean`: This file mentions no gauge theory; it belongs in QICLean, next to the
  orthogonality relations of a finite group, and moves there with them.
* `DiagonalRep.lean`
* `FermionBilinear.lean`: The matrix statement `LGT.FermionFock.exp_mul_eq_of_mul_eq` (if `X C_a =
  C_a X + Σ_b q_{ba} C_b` then `e^X C_a = Σ_b (e^q)_{ba} C_b e^X`) mentions no fermions; it belongs
  beside `Matrix.exp_kronecker_sum` in QICLean and is stated here until it moves there.
* `FermionChiralCurrent.lean`
* `FermionCut.lean`
* `FermionEmbedding.lean`
* `FermionExpectation.lean`
* `FermionFock.lean`
* `FermionFockHilbert.lean`
* `FermionInvariantProduct.lean`
* `FermionPairing.lean`: The lemmas on exponentials of nilpotent elements mention no fermions and
  belong in QICLean or Mathlib.
* `FermionRing.lean`
* `FibreOperator.lean`
* `FiniteFourier.lean`: The great orthogonality theorem, Burnside's theorem for a family, and the
  unitarization mention no gauge theory and belong in QICLean next to `IrrepLabel`; they are stated
  here until the Fourier transform of a finite group moves there together with the Peter–Weyl
  theorem.
* `FreeFermion.lean`
* `FundamentalUniqueness.lean`
* `InvariantTensor.lean`
* `IrrepBasis.lean`: Except for the notation the file mentions no gauge theory; it belongs in
  QICLean, with the Peter–Weyl theorem.
* `IrrepOrbit.lean`
* `LayerAverage.lean`
* `MultilinearIntegral.lean`
* `ProductL2.lean`: This file mentions no gauge theory; it belongs in Mathlib or QICLean and moves
  there with the Peter–Weyl theorem of `LGTLean/Realization/CompactPeterWeyl.lean`.
* `RepresentationCount.lean`
* `SU2Generators.lean`: Like the rest of `LGT.SU2Irreps`, the infinitesimal representation mentions
  no gauge theory and moves to QICLean with it.
* `SU2Haar.lean`: The orthogonality relations mention no gauge theory and move to QICLean with
  `LGT.SU2Irreps` (`docs/paper-gaps/su2_monomial_coupling.tex`).
* `SU2Normalization.lean`: The lemmas on maps between spaces of homogeneous polynomials mention no
  gauge theory and belong in QICLean; they move there together with `LGT.SU2Irreps`.
* `SU2PeterWeyl.lean`: The constructions mention gauge theory only through the link space; the
  statements on matrix coefficients belong with `LGT.SU2Irreps` in QICLean.
* `SU2PeterWeylDense.lean`: The statements on matrix coefficients mention no gauge theory and belong
  with `LGT.SU2Irreps` in QICLean, where they move with the rest of `LGT.SU2Irreps`.
* `SU2RegularRep.lean`: The family `LGT.SU2Irreps.wignerFamily` mentions no gauge theory and moves
  to QICLean with `LGT.SU2Irreps`.
* `SU2Schur.lean`: Like the rest of `LGT.SU2Irreps` this file mentions no gauge theory and moves to
  QICLean with it (`docs/paper-gaps/su2_monomial_coupling.tex`).
* `SpecialLinearCasimir.lean`: The file mentions no gauge theory and belongs in QICLean, with the
  representation theory of `QICLean/Representation/`.
* `SpecialUnitaryGroup.lean`: They mention no gauge theory and belong in Mathlib or QICLean, next to
  the corresponding instances for the unitary group.
* `VectorIntegral.lean`

### `Reduction/Digital/`

* `Stator.lean`: Nothing here mentions a gauge theory, and this module moves to QICLean, next to the
  circuit layer and `QICLean.Analysis.Exponential.KroneckerExponential`, once its interface has
  settled.
* `StatorHilbert.lean`

### `Reduction/FermionElimination/`

* `HardCoreIntertwiner.lean`: The hard-core families and the intertwiner mention no gauge theory;
  they are stated here while their interface is unsettled, and move to QICLean, next to the
  fermionic modes, together with the local fermion families of
  `LGTLean.Reduction.FermionElimination.LocalFermion`.
* `LocalFermion.lean`: The local fermion families mention no gauge theory; they are stated here
  while their interface is unsettled, and move to QICLean, next to the fermionic modes, once it is.

### `Reduction/ProductVacuum/`

* `Analytic.lean`
* `BlockNorm.lean`
* `ConfigAlgebra.lean`
* `CreationAlgebra.lean`
* `CutAreaLaw.lean`
* `CutExcitationNorm.lean`
* `CutNorm.lean`
* `DressedOverlap.lean`
* `EnergySplitting.lean`
* `ExchangeDressing.lean`
* `ExcitationNorm.lean`
* `FermionNet.lean`
* `FermionNetDynamics.lean`
* `FermionOperatorEntropy.lean`
* `FermionicCut.lean`
* `FillingBound.lean`
* `FillingGap.lean`
* `Gap.lean`
* `GasCorrelation.lean`
* `HardCoreGas.lean`
* `InfiniteFermionNet.lean`
* `L1Operator.lean`
* `Locality.lean`
* `OperatorNorm.lean`
* `ParityParts.lean`
* `PerimeterLaw.lean`
* `PolymerExpansion.lean`
* `PolymerGas.lean`
* `PolymerSources.lean`
* `ProductIsometry.lean`
* `ProductIsometryCommutator.lean`
* `SectorEnergy.lean`
* `SelectionRule.lean`
* `ShiftBound.lean`
* `ShiftGap.lean`
* `SiteBasisChange.lean`
* `SiteExpectation.lean`
* `SiteHamiltonian.lean`
* `SiteOperator.lean`
* `StringNetPart.lean`
* `Symmetry.lean`
* `ThermalDecay.lean`: The module contains no gauge theory and belongs in QICLean; it is stated here
  while its interface is unsettled.
* `TruncationSymmetry.lean`

### `Reduction/Thermal/`

* `FluxEntropy.lean`: The file mentions no gauge theory and moves to QICLean with the other files on
  the entropy of sectors.
* `GibbsState.lean`
* `MutualInformation.lean`
* `OnsiteEnergy.lean`
* `SectorEntropy.lean`

### `Reduction/UniformTrotter/`

* `CommutingUnitaries.lean`
* `DiagonalConjugation.lean`
* `DiagonalPhase.lean`
* `EnergyBound.lean`
* `FluxHopping.lean`
* `FluxShift.lean`
* `StrangStep.lean`
* `TrialState.lean`
* `TruncatedGates.lean`

### `Reduction/`

* `AddedTerms.lean`
* `AdiabaticGroundState.lean`
* `AdiabaticRamp.lean`: The statements mention no gauge theory and are not taken from a source; the
  files move to QICLean with `LGT.FluxTail`.
* `AffineBloch.lean`
* `AnalyticBand.lean`
* `AnalyticLattice.lean`
* `ArcWeight.lean`
* `AsymptoticBand.lean`
* `AsymptoticVectors.lean`
* `BandCovariance.lean`
* `BandEdge.lean`
* `BandGraph.lean`
* `BandLimit.lean`
* `BandLocality.lean`
* `BandResolvent.lean`
* `BandSectorGap.lean`
* `BandSpan.lean`
* `BandTransfer.lean`
* `BlochFrame.lean`
* `BlochKernel.lean`
* `BlochMinimum.lean`
* `BlochRepresentative.lean`
* `BlockEnergy.lean`
* `BlockOperators.lean`
* `BoxCompression.lean`
* `BoxEntropy.lean`
* `BoxEntropyBasis.lean`
* `CellKernels.lean`
* `ChargeEnds.lean`
* `ChargeIndex.lean`
* `ChargedPathKernels.lean`
* `ClusterAlgebra.lean`
* `ClusterEquation.lean`
* `ClusterGap.lean`: The statements mention no gauge theory; the file moves to QICLean with
  `LGTLean/Reduction/ClusterEquation.lean`.
* `ClusterGroundState.lean`
* `ClusterInvariance.lean`: The statements mention no gauge theory; the file moves to QICLean with
  `LGTLean/Reduction/ClusterEquation.lean`.
* `ClusterMatrixGap.lean`
* `ClusterMatter.lean`: The statements mention no gauge theory; the file moves to QICLean with
  `LGTLean/Reduction/ClusterEquation.lean`.
* `ClusterMatterSector.lean`: The statements are the library's own and mention no gauge theory; the
  file moves to QICLean with `LGTLean/Reduction/ClusterMatter.lean`.
* `ClusterRemoval.lean`
* `ClusterSector.lean`: The statements mention no gauge theory; the file moves to QICLean with
  `LGTLean/Reduction/ClusterEquation.lean`.
* `ClusterSystemGap.lean`
* `CoarseHeight.lean`
* `ColourChain.lean`
* `ColourChainBasis.lean`
* `ColumnBound.lean`
* `ColumnReach.lean`
* `ColumnRelabel.lean`
* `CommonEigenvector.lean`: Nothing here mentions gauge theory: the file moves to QICLean once the
  interface is settled, next to the joint eigenspaces of commuting operators.
* `CommutingSymmetry.lean`
* `CompactStates.lean`
* `ConfigLimitState.lean`
* `ConjugationBound.lean`
* `ConstrainedGap.lean`
* `CouplingPhase.lean`
* `CovariantFrame.lean`
* `CreatedStates.lean`
* `CubeGradient.lean`
* `CutProducts.lean`
* `DecayOfCorrelations.lean`
* `DegenerateGroundSpace.lean`
* `DiagonalLowStates.lean`
* `DirectRotationFeshbach.lean`
* `DominatedSemigroup.lean`
* `DominatedSlices.lean`
* `DressedEnergy.lean`
* `EffectivePair.lean`
* `EffectiveReach.lean`
* `EffectiveSecondOrder.lean`
* `EffectiveSeries.lean`: The statements mention no gauge theory; they belong in QICLean, beside the
  bounds of `LGTLean/Net/Feshbach/`, and move there with them.
* `EffectiveStages.lean`
* `EffectiveStar.lean`
* `EffectiveTwo.lean`
* `EffectiveVacua.lean`
* `EffectiveWords.lean`
* `EigenstateCut.lean`
* `EigenvalueMatching.lean`
* `EnergyColumn.lean`
* `EnergyCreator.lean`
* `EnergyDensity.lean`
* `EnergyDensityProduct.lean`
* `EnergyDensityShift.lean`
* `EnergyDerivative.lean`
* `EnergyEquation.lean`
* `EnergyFamily.lean`
* `EnergyLevels.lean`
* `EnergyObservable.lean`
* `EnergyParts.lean`
* `EnergyStage.lean`
* `EnergyStep.lean`
* `ExponentialMoment.lean`
* `FalseVacuumTerms.lean`
* `FamilyAverage.lean`
* `FermionAverage.lean`
* `FermionFockCAR.lean`: It belongs with the many-body layers of QICLean, beside the fermionic modes
  of `LGT.CARFamily`, and is stated here while that interface is settled.
* `FermionOneParticle.lean`: It is stated here, beside its one application, the loop method with
  fermionic ancillas of `LGT.LoopMethodFermion`, while its interface is settled; it belongs with the
  many-body layers of QICLean.
* `FilledFermionBilinear.lean`: The statements mention no gauge theory and belong in QICLean, with
  `LGT.EffectiveSeries`; they move there with it.
* `FilteredHeights.lean`
* `FilteredOrderParameter.lean`
* `FiniteGaugeMeans.lean`
* `FiniteSectors.lean`
* `FiniteStatesLimit.lean`
* `FiniteTerm.lean`
* `FlowBandLimit.lean`
* `FluxConversion.lean`
* `FluxPotential.lean`
* `FluxSecondOrder.lean`
* `FluxSpread.lean`
* `FluxStageForm.lean`
* `FluxStep.lean`
* `FluxStepFourth.lean`
* `FluxSteps.lean`
* `FluxTailRotation.lean`
* `FluxTailShift.lean`
* `FluxTruncation.lean`
* `FluxTwoSteps.lean`
* `FluxWalls.lean`
* `FrameCompletion.lean`
* `GapDynamics.lean`
* `GappedReferenceDynamics.lean`
* `GappedReferenceState.lean`
* `GappedVacuum.lean`
* `GaussianShift.lean`
* `GradedFamily.lean`
* `GroundStateBox.lean`
* `GroundStateExistence.lean`
* `GroundStateGap.lean`
* `GroundStateInvariance.lean`
* `GroundStateIsometry.lean`
* `GroundStateLimit.lean`
* `GroundStateLinkTail.lean`
* `GroundStatePairs.lean`
* `GroundStateSector.lean`
* `GroundStateSectorOn.lean`
* `GroundStateSymmetry.lean`
* `GroundStateTransform.lean`
* `HeightConcentration.lean`
* `HeightGrowth.lean`
* `HeisenbergPicture.lean`
* `InfiniteVolume.lean`
* `InfiniteVolumeGap.lean`
* `InfiniteVolumeGroundState.lean`
* `InfiniteVolumeLimit.lean`
* `InvariantEntropy.lean`
* `InvariantSectors.lean`
* `InvariantTrace.lean`
* `JointMode.lean`
* `KernelTraces.lean`
* `LimitState.lean`: The statements mention no gauge theory beyond the fluxes; the file moves to
  QICLean with `LGT.FluxTail.fluxNet`.
* `LineGraphBand.lean`
* `LinkRelabelling.lean`
* `LocalCircuit.lean`
* `LocalComparison.lean`
* `LocalCutoff.lean`
* `LocalDynamics.lean`
* `LocalExcitation.lean`
* `LocalHamiltonian.lean`
* `LocalLimits.lean`
* `LocalObservable.lean`
* `LocalPatterns.lean`
* `LocalPerturbation.lean`
* `LocalRelativeEvolution.lean`
* `LocalShiftSystem.lean`
* `LocalStability.lean`
* `LocalTail.lean`
* `LocalTruncation.lean`
* `LocalVacuumLimit.lean`
* `LowEigenvectors.lean`
* `LowSpaceClustering.lean`
* `LowStateHeights.lean`
* `LowStatesCut.lean`
* `LowStatesSubspace.lean`
* `MatchingSum.lean`
* `MetastableDynamics.lean`
* `NearVacuumEntropy.lean`
* `NetExtension.lean`
* `NormLocal.lean`
* `OperatorEntropy.lean`
* `OrderParameterValues.lean`
* `OrthonormalNear.lean`
* `PairChainOscillation.lean`
* `PairPencil.lean`
* `PathKernels.lean`
* `PathPolymers.lean`
* `PatternBalance.lean`
* `PatternBasis.lean`
* `PatternClass.lean`
* `PatternGap.lean`
* `PatternLevels.lean`
* `PatternTransport.lean`
* `PatternVacua.lean`
* `PenalizedGap.lean`
* `PenaltyHeightGrowth.lean`
* `PlanarSymmetry.lean`
* `PositiveEnergy.lean`
* `PositiveFamily.lean`
* `PositiveGroundState.lean`
* `PositiveResolvent.lean`
* `PositiveTrace.lean`
* `ProductState.lean`: The statements mention no gauge theory; the file moves to QICLean with
  `LGTLean.Reduction.SiteProductSymmetry`.
* `ProductSymmetry.lean`
* `Propagator.lean`
* `QubitDuality.lean`
* `ReferenceColours.lean`
* `ReferenceRecursion.lean`
* `ReferenceSector.lean`
* `ReferenceState.lean`
* `RegisterBox.lean`
* `RegisterGap.lean`
* `RelativeBloch.lean`
* `RelativeMatching.lean`
* `RingFilling.lean`
* `RingVacua.lean`
* `SchriefferWolffGround.lean`
* `SchriefferWolffIteration.lean`
* `SchriefferWolffSpectrum.lean`
* `SecondFormAffine.lean`
* `SecondOrderBand.lean`
* `SecondOrderTransform.lean`
* `SectorBounds.lean`
* `SectorBox.lean`
* `SectorLevels.lean`
* `SectorPenalty.lean`
* `SelectedHeights.lean`
* `SilentBand.lean`
* `SinglePattern.lean`
* `SiteEnergyEntropy.lean`
* `SiteNet.lean`
* `SiteTerms.lean`
* `SiteVacuumEnergy.lean`: The statements mention no gauge theory; the file moves to QICLean with
  `LGTLean/Net/SiteGeneration.lean`.
* `SpectralMatching.lean`
* `SpinHalfChain.lean`
* `SpinHalfChainBasis.lean`
* `SpinHalfChainCharge.lean`
* `SpinHalfChainFock.lean`
* `SpinHalfChainGroundState.lean`
* `SpinHalfChainNorm.lean`
* `SpinHalfChainPairs.lean`
* `SpinHalfChainPaths.lean`
* `SpinHalfChainVacuum.lean`
* `SpinHalfString.lean`
* `SpinHalfStringBreaking.lean`
* `StringBreaking.lean`
* `StringOscillation.lean`
* `StripConnected.lean`
* `StripGroundState.lean`
* `StripHops.lean`
* `StripPaths.lean`
* `StripRepresentation.lean`
* `StripString.lean`
* `StripStringAmplitude.lean`
* `StripStringBreaking.lean`
* `StripStringOscillation.lean`
* `StripTop.lean`
* `StrongCoupling.lean`
* `StrongCouplingGap.lean`
* `StrongProductFormula.lean`
* `SubspaceGroundEnergy.lean`
* `SymmetricLevels.lean`
* `SymmetricStage.lean`
* `SymmetricThermalAreaLaw.lean`
* `ThermalAreaLaw.lean`
* `ThermalCommutator.lean`
* `ThermalExchange.lean`
* `ThermalFieldJump.lean`
* `ThermalMeanEnergy.lean`
* `ThermalRelativeBound.lean`
* `ThermalState.lean`
* `TiltedState.lean`
* `TrialGroundState.lean`: It is used for the truncation of a Hamiltonian with infinitely many
  levels on each link, where `φ` is the normalized restriction of the exact ground state to the box
  of small fluxes, and moves to QICLean once its interface is settled.
* `TruncatedSeries.lean`
* `TwistedGroundState.lean`
* `TwistedPartition.lean`
* `TwistedPartitionShift.lean`
* `TwoLevelOscillation.lean`
* `TwoLevelResonance.lean`
* `TwoLevelSupersolution.lean`
* `TwoLevelSurvival.lean`
* `TwoPatterns.lean`
* `TwoScaleGroundState.lean`
* `TwoVacua.lean`
* `UnboundedSplitting.lean`
* `VacuumCombination.lean`
* `VacuumCreator.lean`
* `VacuumDensity.lean`
* `VacuumEquation.lean`
* `VacuumExchange.lean`
* `VacuumExchangeSpace.lean`
* `VacuumGrading.lean`
* `VacuumPair.lean`
* `VacuumPairGap.lean`
* `VacuumPairGenerator.lean`
* `VacuumPairStates.lean`
* `VacuumPairStep.lean`
* `VacuumParts.lean`
* `VacuumPenaltyGap.lean`
* `VacuumStage.lean`
* `VacuumTransport.lean`
* `VariationalGap.lean`
* `VolumeEnergy.lean`
* `WavePacketFrame.lean`
* `WeakCouplingGroundState.lean`
* `WeakCouplingTwist.lean`
* `WeakPerturbation.lean`
* `WeightedFamily.lean`
* `WeylPerturbation.lean`: This file states no gauge theory, and belongs in QICLean
  (`QICLean/Spectral/Perturbation/`, next to the Weyl bound
  `Matrix.IsHermitian.abs_eigenvalues₀_sub_le` for matrices). It is stated here while its interface
  is settled against its one application, the quantum-rotor limit of the Gauss-law penalty in
  `LGTLean.Examples.PenaltyPlaquetteRotorWindow`, and moves with the next QICLean pin, together with
  `LGT.Feshbach`.

### `Rep/`

* `EntrywiseIntegral.lean`
* `GroupAverage.lean`: This file mentions no gauge theory and belongs in QICLean; it is stated here
  while its interface is unsettled.
* `LoopPolynomial.lean`
* `MatrixRepresentation.lean`: It lives in this layer only until it moves to QICLean
  (`QICLean/Representation/`), together with the orthogonality and unitarization of the finite
  Fourier transform (`docs/plan.md`, section 5.3).
* `OddDeterminant.lean`
* `PairedSign.lean`: These permutation lemmas will move with `Matrix.OddDeterminant.Positions` and
  `Matrix.detTensor` to QICLean.
* `SignDegree.lean`: The sign bound belongs with `LGT.HasLoopVector` when the determinant tensor
  interface moves to QICLean.
* `SpecialUnitaryInvariants.lean`

### `States/GroundStateMPS/`

* `SchwingerBox.lean`

### `States/PEPS/Fermionic/`

* `RowTransferInvariant.lean`

### `States/PEPS/SiteDimensions/`

* `SchmidtBellPrevector.lean`

### `States/PEPS/`

* `CutoffTranslations.lean`: The matrices of a representation on an invariant set of basis vectors
  (`LGT.YangMills.exists_cutoffRep`) mention no gauge theory; they belong in QICLean.
* `FinsumMatrix.lean`
* `RowFiniteUnitary.lean`: The file belongs in QICLean, together with
  `LGTLean/States/PEPS/FinsumMatrix.lean`, and stays here until the interface of that file is used
  by a second consumer.
* `SquareClosedLinks.lean`

### `States/`

* `CompactReducibility.lean`: next to `ProjectiveRepresentation`, with `UnitaryReducibility` and
  `CompleteReducibility`
* `UnitaryReducibility.lean`
* `InvariantDecomposition.lean`: next to `Matrix.IsIrreducibleAction`, with the reducibility files
* `GaugeTensorBlocks.lean`: the first section, Schur's lemma for irreducible families, next to
  `Matrix.IsIrreducibleAction`
* `MatterTensorBlocks.lean`: the first section, next to `Matrix.IsIrreducibleAction`
* `LocalSinglets.lean`: `QuantumCircuit.productSubmodule` and its membership lemma, next to
  `QuantumCircuit.productVector`
* `PureGaugeSymmetry.lean`: the lemmas on block-injective families and on unitary mixing, to the
  `Kraus` layer
* `BNTExpansionUnitary.lean`: `eq_smul_one_of_sum_conjTranspose_mul_mul_eq` mentions no gauge
  theory; it belongs in QICLean, next to `SchwarzMap.fixed_eq_scalar_of_irreducible_unital`.
* `CompleteReducibility.lean`: The sections on complete reducibility and on
  `ProjectiveRepresentation.contragredientKronecker` mention no gauge theory; they belong in QICLean
  next to `Matrix.IsIrreducibleAction` and `ProjectiveRepresentation`, and move there with
  `LGTLean.States.InvariantDecomposition` and the Schur section of
  `LGTLean.States.GaugeTensorBlocks`.
* `GaugeTensorBlockStructure.lean`: The sections on block-diagonal matrices and on similarity
  mention no gauge theory; they belong in QICLean.
* `RectangularDomain.lean`
* `ReductionToNormal.lean`: The sections on block upper triangular families and on
  `LGT.MPS.exists_compression` mention no gauge theory; they belong in QICLean next to
  `Kraus.evalWord_compress_of_left_absorb`, and move with the next pin.
* `ReductionToNormalBlocking.lean`: The sections on the spectra of `fg` and `gf`, on spectral
  aperiodicity and on the Kraus maps of compressions, and
  `LGT.MPS.isNormal_of_isSpectrallyAperiodic`, mention no gauge theory; they belong in QICLean and
  TNLean and move with the next pins.
* `TensorProductIrreducibles.lean`: This file mentions no gauge theory; it belongs in QICLean next
  to `ProjectiveRepresentation`, and moves there with `LGTLean.States.InvariantDecomposition`.
* `WordProducts.lean`

## To TNLean

* `Examples/MPS/NonUnitaryGauge.lean`: the lemma `pair_invariant_of_transform`
* `States/GaugingGlobalSymmetry.lean`: `mpv_comp_add` and `sum_mul_mpv_update_update`, next to
  `MPSTensor.mpv`
* `States/GroundStateMPS/BondDimension.lean`
* `States/GroundStateMPS/ConstrainedChain.lean`
* `States/GroundStateMPS/InvariantProjection.lean`
* `States/GroundStateMPS/OnsiteBond.lean`: where the private lemmas on families of interactions that
  it uses are proved
* `States/GroundStateMPS/UnconstrainedChain.lean`
* `States/GroundStatePEPS/GridConstraint.lean`
* `States/GroundStatePEPS/LocalConstraint.lean`
* `States/PEPS/InvariantProjection.lean`
* `States/PEPS/LocalOperator.lean`
* `States/PEPS/SiteDimensions/AugmentedCoordinates.lean`: replaces the file of TNLean for one
  dimension at all sites
* `States/PEPS/SiteDimensions/MarginalTails.lean`: replaces the file of TNLean for one dimension at
  all sites
* `States/PEPS/SiteDimensions/NearTerms.lean`
* `States/PEPS/SiteDimensions/RoughLowerPrevector.lean`: replaces the file of TNLean for one
  dimension at all sites
* `States/PEPS/SiteDimensions/ScanRounds.lean`: replaces the file of TNLean for one dimension at all
  sites
* `States/PEPS/SiteDimensions/SharpComparison.lean`: replaces the file of TNLean for one dimension
  at all sites
* `States/PEPS/SiteDimensions/SharpLowerPrevector.lean`: replaces the file of TNLean for one
  dimension at all sites
* `States/PEPS/SiteDimensions/SharpUpper.lean`
* `States/PowerScales.lean`
* `States/ScanTail.lean`
