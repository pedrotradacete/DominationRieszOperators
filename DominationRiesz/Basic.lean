import BanLat.ComplexBanachLattice.Complexification.Basic
import BanLat.Dual
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Topology.MetricSpace.Cover

/-! # Operators, order and coverings used in §§1–4 -/

noncomputable section

open Set
open scoped NNReal ENNReal ComplexStarModule

namespace DominationRiesz

/-- §2. The closed unit ball. -/
abbrev unitBall (X : Type*) [SeminormedAddCommGroup X] : Set X :=
  Metric.closedBall 0 1

/-- §3. Hausdorff measure of noncompactness, used on bounded sets.
The finite set of centres may lie anywhere in the ambient space. -/
def noncompactness {X : Type*} [PseudoMetricSpace X] (M : Set X) : ℝ :=
  (sInf {r : ℝ≥0 | ∃ N : Set X, N.Finite ∧ Metric.IsCover r M N} : ℝ≥0)

theorem noncompactness_le_cover {X : Type*} [PseudoMetricSpace X] {M N : Set X} {r : ℝ}
    (hr : 0 ≤ r) (hN : N.Finite) (h : ∀ x ∈ M, ∃ y ∈ N, dist x y ≤ r) :
    noncompactness M ≤ r := by
  let R : ℝ≥0 := ⟨r, hr⟩
  have hc : Metric.IsCover R M N := Metric.isCover_iff_subset_iUnion_closedBall.mpr (by
    intro x hx
    obtain ⟨y, hy, hd⟩ := h x hx
    exact mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hy, hd⟩⟩)
  exact_mod_cast (csInf_le (OrderBot.bddBelow _) (a := R)
    (show R ∈ {s : ℝ≥0 | ∃ Z : Set X, Z.Finite ∧ Metric.IsCover s M Z} from ⟨N, hN, hc⟩))

/-- Pass a bound valid for every finite cover of a bounded set to its infimum. -/
theorem le_mul_noncompactness {X : Type*} [NormedAddCommGroup X] {M : Set X}
    (hM : Bornology.IsBounded M) {a c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (r : ℝ≥0) (N : Set X), N.Finite → Metric.IsCover r M N → a ≤ c * r) :
    a ≤ c * noncompactness M := by
  let R := {r : ℝ≥0 | ∃ N : Set X, N.Finite ∧ Metric.IsCover r M N}
  obtain ⟨b,hb⟩ := (Metric.isBounded_iff_subset_closedBall (0:X)).mp hM
  have hn : R.Nonempty := by
    refine ⟨b.toNNReal, {0}, finite_singleton _, Metric.IsCover.of_subset_iUnion_closedBall ?_⟩
    exact fun x hx => mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨rfl, (hb hx).trans (Real.le_coe_toNNReal _)⟩⟩
  rcases hc.eq_or_lt with rfl | hc'
  · obtain ⟨r,N,hN,hcov⟩ := hn
    simpa using h r N hN hcov
  · have hh : a / c ≤ noncompactness M := by
      change _ ≤ ((sInf R : ℝ≥0) : ℝ)
      rw [NNReal.coe_sInf]
      refine le_csInf (hn.image _) ?_
      rintro _ ⟨r,⟨N,hN,hcov⟩,rfl⟩
      exact (div_le_iff₀ hc').mpr (by simpa only [mul_comm] using h r N hN hcov)
    simpa only [mul_comm] using (div_le_iff₀ hc').mp hh

theorem compact_closure_of_small_covers {X : Type*} [MetricSpace X] [CompleteSpace X] {M : Set X}
    (h : ∀ r : ℝ≥0, 0 < r → ∃ N : Set X, N.Finite ∧ Metric.IsCover r M N) :
    IsCompact (closure M) := by
  have ht : TotallyBounded M := Metric.totallyBounded_iff.mpr (by
    intro ε hε
    let r : ℝ≥0 := ⟨ε/2,(half_pos hε).le⟩
    obtain ⟨N,hN,hc⟩ := h r (half_pos hε)
    exact ⟨N,hN,hc.subset_iUnion_closedBall.trans (iUnion₂_mono fun x _ =>
      Metric.closedBall_subset_ball (half_lt_self hε))⟩)
  exact isCompact_iff_totallyBounded_isComplete.mpr ⟨ht.closure,isClosed_closure.isComplete⟩

/-- §§2–4. Finite dimensionality of the actual range of a bounded linear map. -/
abbrev FiniteRank {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (T : X →L[𝕜] Y) : Prop :=
  FiniteDimensional 𝕜 (LinearMap.range T.toLinearMap)

section Rank

variable {𝕜 X Y Z : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

theorem FiniteRank.precomp {T : Y →L[𝕜] Z} (hT : FiniteRank T) (A : X →L[𝕜] Y) :
    FiniteRank (T.comp A) := Submodule.finiteDimensional_of_le
      (LinearMap.range_comp_le_range A.toLinearMap T.toLinearMap)

theorem FiniteRank.postcomp {A : X →L[𝕜] Y} (hA : FiniteRank A) (T : Y →L[𝕜] Z) :
    FiniteRank (T.comp A) := by
  change Module.Finite 𝕜 ↥(LinearMap.range (T.toLinearMap.comp A.toLinearMap))
  rw [LinearMap.range_comp]
  exact Module.Finite.map _ _

end Rank

section Calkin

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- §1. The ideal of compact endomorphisms, with multiplication given by composition. -/
def compactIdeal : Ideal (E →L[ℂ] E) where
  carrier := (compactOperator (RingHom.id ℂ) E E : Set (E →L[ℂ] E))
  zero_mem' := isCompactOperator_zero
  add_mem' := fun hf hg => IsCompactOperator.add hf hg
  smul_mem' := fun A _ h => IsCompactOperator.clm_comp h A

instance : (compactIdeal E).IsTwoSided where
  mul_mem_of_left B h := IsCompactOperator.comp_clm h B

/-- §1. The Calkin algebra, including the zero algebra in finite dimension. -/
abbrev Calkin := (E →L[ℂ] E) ⧸ compactIdeal E

/-- §1. The canonical complex algebra homomorphism to the Calkin algebra. -/
def calkinMap : (E →L[ℂ] E) →ₐ[ℂ] Calkin E :=
  Ideal.Quotient.mkₐ ℂ (compactIdeal E)

instance [CompleteSpace E] : IsClosed (compactIdeal E : Set (E →L[ℂ] E)) :=
  isClosed_setOfPred_isCompactOperator

/-- The submultiplicative norm on a quotient by a closed two-sided ideal.
The quotient norm is the infimum of the norms of the representatives. -/
@[instance_reducible] noncomputable def normedRingQuotient {R : Type*} [NormedRing R] (I : Ideal R)
    [I.IsTwoSided] [IsClosed (I : Set R)] : NormedRing (R ⧸ I) where
  __ := Ideal.Quotient.ring I
  __ := Submodule.Quotient.normedAddCommGroup I
  norm_mul_le x y := by
    have hbound (ε : ℝ) (hε : 0 < ε) : ‖x * y‖ ≤ (‖x‖ + ε) * (‖y‖ + ε) := by
      obtain ⟨a, rfl, ha⟩ := Submodule.Quotient.norm_mk_lt x hε
      obtain ⟨b, rfl, hb⟩ := Submodule.Quotient.norm_mk_lt y hε
      exact (Submodule.Quotient.norm_mk_le I (a * b)).trans
        ((norm_mul_le a b).trans (mul_le_mul ha.le hb.le (norm_nonneg _) ((norm_nonneg _).trans ha.le)))
    have hlim : Filter.Tendsto (fun ε : ℝ => (‖x‖ + ε) * (‖y‖ + ε))
        (nhdsWithin 0 (Ioi 0)) (nhds (‖x‖ * ‖y‖)) := by
      have hc : Continuous (fun ε : ℝ => (‖x‖ + ε) * (‖y‖ + ε)) := by fun_prop
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    exact ge_of_tendsto hlim (Filter.mem_of_superset self_mem_nhdsWithin hbound)

/-- §1. The operator quotient carries the quotient norm by the closed compact ideal. -/
instance calkinNormedRing [CompleteSpace E] : NormedRing (Calkin E) :=
  normedRingQuotient (compactIdeal E)

instance [CompleteSpace E] : NormedAlgebra ℂ (Calkin E) :=
  { Submodule.Quotient.normedSpace (compactIdeal E) ℂ, Ideal.Quotient.algebra ℂ with }

variable {E}

/-- §1. Spectral radius of the coset of a bounded complex operator. -/
def essentialSpectralRadius (T : E →L[ℂ] E) : ℝ≥0∞ :=
  spectralRadius ℂ (calkinMap E T)

/-- §1. A Riesz operator has essential spectral radius zero. -/
def IsRiesz (T : E →L[ℂ] E) : Prop := essentialSpectralRadius T = 0

end Calkin

section Real

variable {X : Type*} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
  [BanachLattice X]

/-- §1. Both the smaller operator and the difference are positive. -/
def Dominated (S T : X →L[ℝ] X) : Prop :=
  Positive S.toLinearMap ∧ Positive (T - S).toLinearMap

private theorem complexify_bound (T : X →L[ℝ] X) (z : Complexification X) :
    ‖(⟨T z.re,T z.im⟩ : Complexification X)‖ ≤ (2*‖T‖)*‖z‖ := by
  let := isUniformlyCompleteVectorLattice_of_banachLattice X
  have hr : ‖z.re‖ ≤ ‖z‖ := VectorLattice.norm_le_norm_complexModulus_left z.re z.im
  have hi : ‖z.im‖ ≤ ‖z‖ := VectorLattice.norm_le_norm_complexModulus_right z.re z.im
  calc
    ‖(⟨T z.re, T z.im⟩ : Complexification X)‖ ≤ ‖T z.re‖ + ‖T z.im‖ := VectorLattice.norm_complexModulus_le_add_norm _ _
    _ ≤ ‖T‖ * ‖z.re‖ + ‖T‖ * ‖z.im‖ := add_le_add (T.le_opNorm _) (T.le_opNorm _)
    _ ≤ 2 * ‖T‖ * ‖z‖ := by nlinarith [mul_le_mul_of_nonneg_left hr (norm_nonneg T),
      mul_le_mul_of_nonneg_left hi (norm_nonneg T)]

/-- §1. Extend a real bounded operator by applying it to both coordinates. -/
def complexify (T : X →L[ℝ] X) : Complexification X →L[ℂ] Complexification X :=
  let f : Complexification X →ₗ[ℂ] Complexification X :=
    { toFun := fun z => ⟨T z.re, T z.im⟩
      map_add' := fun x y => by ext <;> simp
      map_smul' := fun c z => by ext <;> simp }
  f.mkContinuous (2 * ‖T‖) (complexify_bound T)

theorem norm_complexify_le (T : X →L[ℝ] X) : ‖complexify T‖ ≤ 2*‖T‖ :=
  (complexify T).opNorm_le_bound (by positivity) (complexify_bound T)

/-- §1. The real convention uses the Calkin radius of the complexification. -/
def realEssentialSpectralRadius (T : X →L[ℝ] X) : ℝ≥0∞ :=
  essentialSpectralRadius (complexify T)

/-- §1. A real operator is Riesz precisely when its complexification is Riesz. -/
def IsRealRiesz (T : X →L[ℝ] X) : Prop := IsRiesz (complexify T)

end Real

section Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [StarAddMonoid E] [StarModule ℂ E] [Lattice (selfAdjoint E)]
  [IsOrderedAddMonoid (selfAdjoint E)] [ComplexBanachLattice E]

/-- §1. A positive complex operator maps the positive cone of its real part into itself. -/
def ComplexPositive (T : E →L[ℂ] E) : Prop :=
  ∀ x : selfAdjoint E, 0 ≤ x → ∃ y : selfAdjoint E, 0 ≤ y ∧ T x = (y : E)

/-- §1. Positive domination on a complex Banach lattice. -/
def ComplexDominated (S T : E →L[ℂ] E) : Prop :=
  ComplexPositive S ∧ ComplexPositive (T - S)

/-- §4. For a real-preserving map this is its restriction to the real part. -/
def realPartOperator (T : E →L[ℂ] E) : selfAdjoint E →L[ℝ] selfAdjoint E :=
  let e := (ComplexBanachLattice.realImagEquiv (Z := E)).toContinuousLinearMap
  let embed := (ComplexBanachLattice.realImagEquiv (Z := E)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (selfAdjoint E) (selfAdjoint E))
  ((ContinuousLinearMap.fst ℝ (selfAdjoint E) (selfAdjoint E)).comp e).comp
    ((T.restrictScalars ℝ).comp embed)

end Complex

end DominationRiesz
