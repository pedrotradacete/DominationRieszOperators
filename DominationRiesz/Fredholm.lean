import DominationRiesz.Basic
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.RieszLemma
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Finite coverings and invertibility modulo compact operators -/

noncomputable section
open Set Function
open scoped NNReal ENNReal Topology

namespace DominationRiesz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem FiniteRank.isCompact {T : E →L[ℂ] E} (hT : FiniteRank T) : IsCompactOperator T := by
  have : ProperSpace T.toLinearMap.range := FiniteDimensional.proper ℂ T.toLinearMap.range
  exact (isCompactOperator_of_locallyCompactSpace_dom T.rangeRestrict).clm_comp T.toLinearMap.range.subtypeL

omit [CompleteSpace E] in
/-- A Fredholm quasi-inverse gives a unit in every algebra quotient which kills finite rank. -/
theorem isUnit_quotient_of_fredholm (I : Ideal (E →L[ℂ] E)) [I.IsTwoSided]
    (hI : ∀ F, FiniteRank F → F ∈ I) {A : E →L[ℂ] E} (h : A.IsFredholm) :
    IsUnit (Ideal.Quotient.mk I A) := by
  obtain ⟨B,hB⟩ := h.exists_isQuasiInverse
  have inv {U V : E →L[ℂ] E} (hg : U.toLinearMap.IsLeftQuasiInverse V.toLinearMap) :
      Ideal.Quotient.mk I U * Ideal.Quotient.mk I V = 1 := by
    have hf : FiniteRank (U*V-1) := Module.Finite.of_fg
      (LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.mp hg).fg_range
    have hz := Ideal.Quotient.eq_zero_iff_mem.mpr (hI _ hf)
    exact sub_eq_zero.mp (by simpa only [map_sub, map_mul, map_one] using hz)
  exact ⟨⟨_, Ideal.Quotient.mk I B, inv hB.2, inv hB.1⟩, rfl⟩

omit [CompleteSpace E] in
/-- In the Calkin algebra a continuous Fredholm quasi-inverse is a genuine inverse. -/
theorem isUnit_calkinMap_of_fredholm {A : E →L[ℂ] E} (h : A.IsFredholm) :
    IsUnit (calkinMap E A) :=
  isUnit_quotient_of_fredholm (compactIdeal E) (fun _ hf => hf.isCompact) h

omit [CompleteSpace E] in
/-- Pull back a norming functional at each centre. On their common kernel each image of
a unit vector has norm at most twice the covering radius. -/
private theorem small_on_finiteCodim {T : E →L[ℂ] E} {r : ℝ≥0} {N : Set E} (hN : N.Finite)
    (hc : Metric.IsCover r (T '' unitBall E) N) :
    ∃ M : Submodule ℂ E, IsClosed (M : Set E) ∧ M.CoFG ∧ ‖T.domRestrict M‖ ≤ 2 * r := by
  classical
  let : Fintype N := hN.fintype
  choose f hf he using fun z : N => exists_dual_vector'' ℂ (z : E)
  let p : E →L[ℂ] (N → ℂ) := ContinuousLinearMap.pi fun z => (f z).comp T
  refine ⟨p.ker, p.isClosed_ker, LinearMap.HasFiniteRange.cofg_ker
    (LinearMap.HasFiniteRange.of_isNoetherian_rng (f := p.toLinearMap)), ?_⟩
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro x hx
  obtain ⟨z, hz⟩ := mem_iUnion.mp (hc.subset_iUnion_closedBall
    (mem_image_of_mem T (mem_closedBall_zero_iff.mpr hx.le)))
  obtain ⟨hzN, hd⟩ := mem_iUnion.mp hz
  let i : N := ⟨z,hzN⟩
  have hx0 : f i (T x) = 0 := congrFun (LinearMap.mem_ker.mp x.2) i
  have hn : ‖z‖ ≤ r := by
    have h := (f i).le_opNorm (z - T x)
    rw [map_sub, hx0, sub_zero, show f i z = (‖z‖ : ℂ) from he i, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _)] at h
    exact h.trans ((mul_le_of_le_one_left (norm_nonneg _) (hf i)).trans
      (by simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hd))
  have hd' : ‖T x - z‖ ≤ r := by rw [← dist_eq_norm]; exact hd
  change ‖T x‖ ≤ _
  have htriangle : ‖T x‖ ≤ ‖T x-z‖ + ‖z‖ := by simpa using norm_add_le (T x-z) z
  linarith

omit [CompleteSpace E] in
/-- In the quotient by the closed range of `1-T`, the identity and `T` agree.
The images of the covering centres consequently span the quotient. -/
private theorem finite_cokernel_of_cover {T : E →L[ℂ] E} {r : ℝ≥0} (hr : (r:ℝ) < 1 / 4)
    {N : Set E} (hN : N.Finite) (hc : Metric.IsCover r (T '' unitBall E) N)
    (hclosed : IsClosed ((1-T : E →L[ℂ] E).range : Set E)) : (1-T : E →L[ℂ] E).range.CoFG := by
  let V := (1-T : E →L[ℂ] E).range
  let π := V.mkQL
  let W := Submodule.span ℂ (π '' N)
  have hfg : W.FG := Submodule.fg_span (hN.image _)
  have : FiniteDimensional ℂ W := Module.Finite.of_fg hfg
  have htop : W = ⊤ := by
    by_contra hW
    have hproper : ∃ y : E ⧸ V, y ∉ W := by
      by_contra! h
      exact hW (Submodule.eq_top_iff'.mpr h)
    obtain ⟨y, _, hy, hsep⟩ := riesz_lemma_of_lt_one W.closed_of_finiteDimensional hproper
      (by norm_num : (3/4:ℝ) < 1)
    obtain ⟨x, hxy, hx⟩ := Submodule.Quotient.norm_mk_lt y (by norm_num : (0:ℝ) < 1)
    let b := ((2:ℂ)⁻¹) • x
    have hb : b ∈ unitBall E := mem_closedBall_zero_iff.mpr (by
      rw [hy] at hx; simp [b, norm_smul]; linarith)
    obtain ⟨z,hz⟩ := mem_iUnion.mp (hc.subset_iUnion_closedBall (mem_image_of_mem T hb))
    obtain ⟨hzN,hd⟩ := mem_iUnion.mp hz
    have hπ (x : E) : π (T x) = π x := by
      apply eq_of_sub_eq_zero
      rw [← map_sub, ← neg_sub]
      exact (Submodule.Quotient.mk_eq_zero V).mpr (V.neg_mem (show x - T x ∈ V from ⟨x,rfl⟩))
    have he : π (T b) = ((2:ℂ)⁻¹) • y := by
      rw [hπ]; dsimp only [b]; rw [map_smul]; exact congrArg _ hxy
    have hdist : ‖π (T b) - π z‖ ≤ r := by
      rw [← map_sub]
      exact (Submodule.Quotient.norm_mk_le V _).trans (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hd)
    have hh := hsep ((2:ℂ) • π z) (W.smul_mem _ (Submodule.subset_span (mem_image_of_mem π hzN)))
    have H : y - (2:ℂ) • π z = (2:ℂ) • (π (T b) - π z) := by rw [he, smul_sub, smul_inv_smul₀ (by norm_num)]
    rw [H, norm_smul] at hh
    norm_num at hh
    linarith
  exact Module.Finite.of_fg_top (htop ▸ hfg)

/-- A small finite ball covering of `T(B)` makes `1-T` Fredholm. The constant
is absolute, which is all that is needed when taking roots of powers. -/
theorem fredholm_one_sub_of_cover {T : E →L[ℂ] E} {r : ℝ≥0} (hr : (r:ℝ) < 1 / 4)
    {N : Set E} (hN : N.Finite) (hc : Metric.IsCover r (T '' unitBall E) N) :
    (1-T : E →L[ℂ] E).IsFredholm := by
  let A := (1-T : E →L[ℂ] E)
  obtain ⟨M, hclosed, hcofg, hsmall⟩ := small_on_finiteCodim hN hc
  have : CompleteSpace M := hclosed.completeSpace_coe
  have ha : AntilipschitzWith 2 (A.domRestrict M) := by
    apply AddMonoidHomClass.antilipschitz_of_bound
    intro x
    have ht : ‖T x‖ ≤ (2*(r:ℝ)) * ‖x‖ := ((T.domRestrict M).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))
    have hh : ‖(x:E)‖ ≤ ‖x.val - T x‖ + ‖T x‖ := by simpa using norm_add_le (x.val - T x) (T x)
    change ‖(x:E)‖ ≤ 2 * ‖x.val - T x‖
    change ‖T x‖ ≤ _ * ‖(x:E)‖ at ht
    nlinarith [mul_nonneg (show 0 ≤ 1/2 - 2*(r:ℝ) by linarith) (norm_nonneg (x:E))]
  have he := (ha.isUniformEmbedding (A.domRestrict M).uniformContinuous).isClosedEmbedding
  have hsc := (A.isStrictMap_isClosed_range_iff_restrict M hclosed).mpr
    ⟨he.isStrictMap, he.isClosed_range⟩
  have hdis : Disjoint A.ker M := Submodule.disjoint_def.mpr fun x hx hM => by
    have hh : A.domRestrict M ⟨x,hM⟩ = A.domRestrict M 0 := (LinearMap.mem_ker.mp hx).trans (map_zero _).symm
    exact congrArg Subtype.val (ha.injective hh)
  have hk : FiniteDimensional ℂ A.ker := .of_fg (hcofg.fg_of_disjoint hdis)
  exact ⟨hsc.1, hsc.2, hk, finite_cokernel_of_cover hr hN hc hsc.2,
    Submodule.ClosedComplemented.of_finiteDimensional _⟩

/-- A spectral point in the quotient forces every finite covering radius to be large. -/
private theorem norm_le_four_cover {T : E →L[ℂ] E} {z : ℂ} (hz : z ∈ spectrum ℂ (calkinMap E T))
    {r : ℝ≥0} {N : Set E} (hN : N.Finite) (hc : Metric.IsCover r (T '' unitBall E) N) :
    ‖z‖ ≤ 4 * (r:ℝ) := by
  by_contra! h
  have hzpos : 0 < ‖z‖ := lt_of_le_of_lt (by positivity) h
  have hz0 := norm_pos_iff.mp hzpos
  let R : ℝ≥0 := ⟨‖z‖⁻¹ * r, by positivity⟩
  let U := z⁻¹ • T
  have hR : (R:ℝ) < 1 / 4 := by
    change ‖z‖⁻¹ * _ < _
    rw [inv_mul_eq_div, div_lt_iff₀ hzpos]
    linarith
  have hcover : Metric.IsCover R (U '' unitBall E) ((z⁻¹ • ·) '' N) := by
    apply Metric.IsCover.of_subset_iUnion_closedBall
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w, hw⟩ := mem_iUnion.mp (hc.subset_iUnion_closedBall (mem_image_of_mem T hx))
    obtain ⟨hwN, hd⟩ := mem_iUnion.mp hw
    refine mem_iUnion.mpr ⟨z⁻¹ • w, mem_iUnion.mpr ⟨mem_image_of_mem _ hwN, ?_⟩⟩
    change dist (z⁻¹ • T x) (z⁻¹ • w) ≤ ‖z‖⁻¹ * _
    rw [dist_smul₀, norm_inv]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  have hunit := isUnit_calkinMap_of_fredholm (fredholm_one_sub_of_cover hR (hN.image _) hcover)
  have he : algebraMap ℂ (Calkin E) z - calkinMap E T =
      algebraMap ℂ (Calkin E) z * calkinMap E (1-U) := by
    rw [← Algebra.smul_def]; simp [U, smul_sub, smul_smul, hz0, Algebra.algebraMap_eq_smul_one]
  exact hz (show IsUnit (algebraMap ℂ (Calkin E) z - calkinMap E T) from
    he ▸ (((isUnit_iff_ne_zero.mpr hz0).map _).mul hunit))

theorem essentialSpectralRadius_le_four_noncompactness (T : E →L[ℂ] E) :
    essentialSpectralRadius T ≤ ENNReal.ofReal (4 * noncompactness (T '' unitBall E)) := by
  rw [essentialSpectralRadius, spectralRadius_eq_of_unital]
  refine iSup₂_le fun z hz => ?_
  let radii := {r : ℝ≥0 | ∃ N : Set E, N.Finite ∧ Metric.IsCover r (T '' unitBall E) N}
  have hn : radii.Nonempty := by
    refine ⟨‖T‖₊, {0}, finite_singleton _, Metric.IsCover.of_subset_iUnion_closedBall ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨rfl, mem_closedBall_zero_iff.mpr
      ((T.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg T) (mem_closedBall_zero_iff.mp hx)))⟩⟩
  have hl : ‖z‖ / 4 ≤ noncompactness (T '' unitBall E) := by
    change _ ≤ ((sInf radii : ℝ≥0) : ℝ)
    rw [NNReal.coe_sInf]
    apply le_csInf (hn.image _)
    rintro _ ⟨r, ⟨N,hN,hc⟩, rfl⟩
    linarith [norm_le_four_cover hz hN hc]
  have hz' : ‖z‖ ≤ 4 * noncompactness (T '' unitBall E) := by linarith
  have he : ENNReal.ofReal ‖z‖ = (‖z‖₊ : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal (norm_nonneg z)
  rw [← he]
  exact ENNReal.ofReal_le_ofReal hz'

/-- A compact perturbation can be covered to arbitrary precision on the unit ball. -/
theorem noncompactness_le_calkin_norm (T : E →L[ℂ] E) :
    noncompactness (T '' unitBall E) ≤ ‖calkinMap E T‖ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨A, hA, hn⟩ := Submodule.Quotient.norm_mk_lt (calkinMap E T) (half_pos hε)
  have hK : IsCompactOperator (T-A) := Ideal.Quotient.eq.mp hA.symm
  let δ : ℝ≥0 := ⟨ε/2,(half_pos hε).le⟩
  obtain ⟨N,_,hN,hcov⟩ := Metric.exists_finite_isCover_of_isCompact_closure (ε := δ)
    (show δ ≠ 0 from ne_of_gt (show 0 < δ from half_pos hε))
    (hK.isCompact_closure_image_closedBall (f := (T-A).toLinearMap) 1)
  apply noncompactness_le_cover (by positivity) hN
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨w,hw⟩ := mem_iUnion.mp (hcov.subset_iUnion_closedBall (mem_image_of_mem _ hx))
  obtain ⟨hwN,hd⟩ := mem_iUnion.mp hw
  refine ⟨w,hwN,?_⟩
  have hd' : ‖(T-A) x - w‖ ≤ ε/2 := by rw [← dist_eq_norm]; exact hd
  have hAx := (A.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg A) (mem_closedBall_zero_iff.mp hx))
  rw [dist_eq_norm]
  calc
    ‖T x - w‖ = ‖((T-A) x - w) + A x‖ := by congr 1; simp only [sub_apply]; abel
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := by linarith

end DominationRiesz
