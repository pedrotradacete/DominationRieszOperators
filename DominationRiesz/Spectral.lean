import DominationRiesz.DiscreteSpectrum
import DominationRiesz.Contours
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-! # Spectral projections and the two radius formulas used in §4 -/

noncomputable section

open Set Filter
open scoped BigOperators ENNReal Topology

namespace DominationRiesz

/-- §4. The measure of noncompactness of the image of the unit ball under a power. -/
def powerNoncompactness {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (U : X →L[𝕜] X) (n : ℕ) : ℝ :=
  noncompactness ((U ^ n : X →L[𝕜] X) '' unitBall X)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- §4. The spectral points strictly outside the circle of radius `q`. -/
def outerSpectrum (T : E →L[ℂ] E) (q : ℝ) : Set ℂ := {z ∈ spectrum ℂ T | q < ‖z‖}



/-- §4. The sum of the isolated projections outside the cutoff, including the empty sum. -/
def IsCutoffProjection (T : E →L[ℂ] E) (q : ℝ) (P : E →L[ℂ] E) : Prop :=
  ∃ (s : Finset ℂ) (r : ℂ → ℝ), (s : Set ℂ) = outerSpectrum T q ∧
    (∀ z ∈ s, IsIsolatingRadius T z (r z)) ∧ P = ∑ z ∈ s, contourProjection T z (r z)

/-- §4. The finite-rank part `Fₙ = TⁿP`. -/
def powerApproximation (T P : E →L[ℂ] E) (n : ℕ) : E →L[ℂ] E := T ^ n * P

/-- §4. Error norm `dₙ` on the complex space. -/
def tailNorm (T P : E →L[ℂ] E) (n : ℕ) : ℝ := ‖T ^ n * (1 - P)‖

section Complete

variable [completeE : CompleteSpace E]
include completeE

/-- §4, Dowson. A nonzero Riesz spectral value is isolated with a finite-rank spectral projection. -/
theorem riesz_isolated_projection {T : E →L[ℂ] E} (hT : IsRiesz T) {z : ℂ}
    (hz : z ∈ spectrum ℂ T) (hz₀ : z ≠ 0) :
    (∃ r, IsIsolatingRadius T z r) ∧ ∀ r, IsIsolatingRadius T z r →
      let P := contourProjection T z r
      P ≠ 0 ∧ P * P = P ∧ Commute T P ∧ FiniteRank P ∧
        ∀ s, IsIsolatingRadius T z s → contourProjection T z s = P := by
  have hfinite := finite_riesz_outer_spectrum hT (half_pos (norm_pos_iff.mpr hz₀))
  let s := {w ∈ spectrum ℂ T | ‖z‖/2 < ‖w‖}
  have hs : s.Finite := hfinite
  let V := {w : ℂ | ‖z‖/2 < ‖w‖} \ (s \ {z})
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).sdiff hs.sdiff.isClosed
  have hzV : z ∈ V := ⟨half_lt_self (norm_pos_iff.mpr hz₀), fun h => h.2 rfl⟩
  obtain ⟨R,hR,hb⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hzV)
  let r := R/2
  have hr : 0 < r := half_pos hR
  have hball : Metric.closedBall z r ⊆ V := (Metric.closedBall_subset_ball (half_lt_self hR)).trans hb
  refine ⟨⟨r,hr,Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hz,Metric.mem_closedBall_self hr.le⟩)⟩,
    fun r hr => ⟨contour_ne_zero hr, contour_idempotent hr, contour_commute hr,
      finiteRank_of_compact_idempotent (contour_compact_of_riesz hT hz₀ hr) (contour_idempotent hr),
      fun s hs => contour_radius_independent hs hr⟩⟩
  intro w hw
  have h := hball hw.2
  exact Classical.byContradiction fun he => h.2 ⟨⟨hw.1,h.1⟩,he⟩

/-- §4, Dowson. Nonzero spectral points can accumulate only at zero. -/
theorem outerSpectrum_finite {T : E →L[ℂ] E} (hT : IsRiesz T) {q : ℝ} (hq : 0 < q) :
    (outerSpectrum T q).Finite := by
  exact finite_riesz_outer_spectrum hT hq

/-- §4. Existence and independence of the finite sum of Riesz projections. -/
theorem existsUnique_cutoffProjection {T : E →L[ℂ] E} (hT : IsRiesz T) {q : ℝ} (hq : 0 < q) :
    ∃! P, IsCutoffProjection T q P := by
  classical
  let s := (outerSpectrum_finite hT hq).toFinset
  have hs : (s : Set ℂ) = outerSpectrum T q := Set.Finite.coe_toFinset _
  have hist (z) (hz : z ∈ s) := riesz_isolated_projection hT
    ((hs ▸ (show z ∈ (s:Set ℂ) from hz)).1)
    (norm_pos_iff.mp (hq.trans ((hs ▸ (show z ∈ (s:Set ℂ) from hz)).2)))
  choose! r hr using fun z hz => (hist z hz).1
  refine ⟨_, ⟨s,r,hs,hr,rfl⟩, ?_⟩
  rintro P ⟨s',r',hs',hr',rfl⟩
  have he : s' = s := Finset.coe_injective (hs'.trans hs.symm)
  subst s'
  exact Finset.sum_congr rfl fun z hz => (hist z hz).2 (r z) (hr z hz) |>.2.2.2.2 (r' z) (hr' z hz)

/-- §4. The single projection used for all powers at a given cutoff. -/
def cutoffProjection {T : E →L[ℂ] E} (hT : IsRiesz T) {q : ℝ} (hq : 0 < q) : E →L[ℂ] E :=
  (existsUnique_cutoffProjection hT hq).exists.choose

private theorem sum_absorbs_contour {T : E →L[ℂ] E} (s : Finset ℂ) (r : ℂ → ℝ)
    (hr : ∀ z ∈ s, IsIsolatingRadius T z (r z)) {c : ℂ} (hc : c ∈ s) :
    let P := ∑ z ∈ s, contourProjection T z (r z)
    P * contourProjection T c (r c) = contourProjection T c (r c) ∧
      contourProjection T c (r c) * P = contourProjection T c (r c) := by
  dsimp only
  rw [Finset.sum_mul, Finset.mul_sum]
  constructor
  · rw [Finset.sum_eq_single_of_mem c hc (fun z hz hne => contour_orthogonal (hr z hz) (hr c hc) hne)]
    exact contour_idempotent (hr c hc)
  · rw [Finset.sum_eq_single_of_mem c hc (fun z hz hne => contour_orthogonal (hr c hc) (hr z hz) hne.symm)]
    exact contour_idempotent (hr c hc)

/-- §4. Projection properties, both orders of the product, and the empty-spectrum case. -/
theorem cutoffProjection_spec {T : E →L[ℂ] E} (hT : IsRiesz T) {q : ℝ} (hq : 0 < q) :
    let P := cutoffProjection hT hq
    IsCutoffProjection T q P ∧ P * P = P ∧ Commute T P ∧ FiniteRank P ∧
      (outerSpectrum T q = ∅ → P = 0) ∧
      ∀ n, powerApproximation T P n = P * T ^ n ∧ FiniteRank (powerApproximation T P n) := by
  classical
  let P := cutoffProjection hT hq
  have hP : IsCutoffProjection T q P := (existsUnique_cutoffProjection hT hq).exists.choose_spec
  obtain ⟨s,r,hs,hr,hsum⟩ := hP
  have hid : P*P = P := by
    rw [hsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z hz => (sum_absorbs_contour s r hr hz).1
  have hcomm : Commute T P := by
    change T*P=P*T
    rw [hsum,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun z hz => (contour_commute (hr z hz)).eq
  have hfin : FiniteRank P := by
    apply finiteRank_of_compact_idempotent _ hid
    change P ∈ compactIdeal E
    rw [hsum]
    exact Submodule.sum_mem _ fun z hz => contour_compact_of_riesz hT
      (norm_pos_iff.mp (hq.trans ((hs ▸ (show z ∈ (s:Set ℂ) from hz)).2))) (hr z hz)
  refine ⟨⟨s,r,hs,hr,hsum⟩,hid,hcomm,hfin,fun he => ?_,fun n => ⟨(hcomm.pow_left n).eq,hfin.postcomp (T^n)⟩⟩
  have : s = ∅ := Finset.coe_eq_empty.mp (hs.trans he)
  simp [P] at hsum ⊢
  simpa [this] using hsum

omit completeE in
/-- Invert a shift on a complementary block. The correction at a spectral point
is killed by the complementary projection on both sides. -/
private theorem unit_complement {T P L Q : E →L[ℂ] E} {z : ℂ} (hz : z ≠ 0)
    (hid : P*P=P) (ht : Commute T P) (hl : P*L=L) (hr : L*P=L)
    (h₁ : (algebraMap ℂ (E →L[ℂ] E) z - T)*Q = 1-L)
    (h₂ : Q*(algebraMap ℂ (E →L[ℂ] E) z - T) = 1-L) :
    IsUnit (algebraMap ℂ (E →L[ℂ] E) z - T*(1-P)) := by
  let W := 1-P
  let D := algebraMap ℂ (E →L[ℂ] E) z - T
  let A := algebraMap ℂ (E →L[ℂ] E) z - T*W
  have hw : W*W=W := IsIdempotentElem.one_sub hid
  have hpw : P*W=0 := by simp [W,mul_sub,hid]
  have hwp : W*P=0 := by simp [W,sub_mul,hid]
  have hwl : W*(1-L)=W := by rw [mul_sub,mul_one,show W*L=0 by simp [W,sub_mul,hl],sub_zero]
  have hlw : (1-L)*W=W := by rw [sub_mul,one_mul,show L*W=0 by simp [W,mul_sub,hr],sub_zero]
  have htw : Commute T W := (Commute.one_right T).sub_right ht
  have hdw : Commute D W := (show Commute (algebraMap ℂ _ z) W from Algebra.commutes z W).sub_left htw
  have haw : Commute A W := (show Commute (algebraMap ℂ _ z) W from Algebra.commutes z W).sub_left
    (htw.mul_left (Commute.refl W))
  have hap : Commute A P := (show Commute (algebraMap ℂ _ z) P from Algebra.commutes z P).sub_left
    (ht.mul_left (show Commute W P from hwp.trans hpw.symm))
  have ap : A*P = z • P := by simp [A,sub_mul,mul_assoc,hwp,← Algebra.smul_def]
  have aw : A*W = D*W := by simp [A,D,sub_mul,mul_assoc,hw]
  have left : A*(W*Q*W)=W := calc
    _ = W*(D*Q)*W := by rw [← mul_assoc, ← mul_assoc, aw, hdw.eq, mul_assoc W D]
    _ = W := by rw [show D*Q = 1-L from h₁, hwl, hw]
  have right : (W*Q*W)*A=W := calc
    _ = W*(Q*D)*W := by rw [mul_assoc (W*Q), ← haw.eq, aw, ← mul_assoc, mul_assoc W Q]
    _ = W := by rw [show Q*D = 1-L from h₂, mul_assoc, hlw, hw]
  refine isUnit_iff_exists.mpr ⟨z⁻¹ • P + W*Q*W, ?_, ?_⟩
  · change A*_ = 1
    rw [mul_add,mul_smul_comm,ap,inv_smul_smul₀ hz,left]; simp [W]
  · change _*A=1
    rw [add_mul,smul_mul_assoc,← hap.eq,ap,inv_smul_smul₀ hz,right]; simp [W]

omit completeE in
private theorem radius_le_of_spectrum {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (T : Y →L[ℂ] Y) {q : ℝ} (h : ∀ z ∈ spectrum ℂ T, ‖z‖ ≤ q) :
    spectralRadius ℂ T ≤ ENNReal.ofReal q := by
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun z hz => ?_
  have he : ENNReal.ofReal ‖z‖ = (‖z‖₊ : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal (norm_nonneg z)
  rw [← he]; exact ENNReal.ofReal_le_ofReal (h z hz)

/-- §4. Spectrum of the restriction to the invariant complementary subspace. -/
theorem cutoff_spectralRadius_le {T : E →L[ℂ] E} (hT : IsRiesz T) {q : ℝ} (hq : 0 < q) :
    let P := cutoffProjection hT hq
    let V := LinearMap.range (1 - P).toLinearMap
    (∃ h : ∀ x ∈ V, T x ∈ V, spectralRadius ℂ (T.restrict h) ≤ ENNReal.ofReal q) ∧
      spectralRadius ℂ (T * (1 - P)) ≤ ENNReal.ofReal q := by
  classical
  let P := cutoffProjection hT hq
  let W := 1-P
  let V := W.toLinearMap.range
  obtain ⟨⟨s,r,hs,hr,hP⟩,hid,ht,_⟩ := cutoffProjection_spec hT hq
  have hw : W*W=W := IsIdempotentElem.one_sub hid
  have htw : Commute T W := (Commute.one_right T).sub_right ht
  have hV : ∀ x ∈ V, T x ∈ V := by
    rintro _ ⟨y,rfl⟩
    exact ⟨T y,(DFunLike.congr_fun htw.eq y).symm⟩
  have fixed (x : V) : W x = (x:E) := by
    obtain ⟨_,y,rfl⟩ := x
    exact DFunLike.congr_fun hw y
  have hu (z : ℂ) (hz : q < ‖z‖) : IsUnit (algebraMap ℂ (E →L[ℂ] E) z - T*W) := by
    have hz0 := norm_pos_iff.mp (hq.trans hz)
    by_cases hmem : z ∈ spectrum ℂ T
    · have hzs : z ∈ s := (show z ∈ (s:Set ℂ) by rw [hs]; exact ⟨hmem,hz⟩)
      obtain ⟨Q,h₁,h₂⟩ := exists_reducedInverse (hr z hzs)
      obtain ⟨hleft,hright⟩ := sum_absorbs_contour s r hr hzs
      rw [← hP] at hleft hright
      exact unit_complement hz0 hid ht hleft hright h₁ h₂
    · have hunit := spectrum.notMem_iff.mp hmem
      apply unit_complement (L := 0) (Q := resolvent T z) hz0 hid ht (mul_zero _) (zero_mul _)
      · rw [sub_zero]; exact Ring.mul_inverse_cancel _ hunit
      · rw [sub_zero]; exact Ring.inverse_mul_cancel _ hunit
  refine ⟨⟨hV, radius_le_of_spectrum _ (fun z hz => le_of_not_gt fun hqz => hz ?_)⟩,
    radius_le_of_spectrum _ (fun z hz => le_of_not_gt fun hqz => hz (hu z hqz))⟩
  let A := algebraMap ℂ (E →L[ℂ] E) z - T*W
  let D := algebraMap ℂ (V →L[ℂ] V) z - T.restrict hV
  let u := (hu z hqz).unit
  have haw : Commute W (u : E →L[ℂ] E) :=
    ((show Commute W (algebraMap ℂ _ z) from (Algebra.commutes z W).symm).sub_right
      (htw.symm.mul_right (Commute.refl W)))
  have he (x : V) : ((D x : V) : E) = A x := by
    change z • (x:E) - T x = z • (x:E) - T (W x)
    rw [fixed]
  have ha := ContinuousLinearMap.isUnit_iff_bijective.mp (hu z hqz)
  have : CompleteSpace V := (ContinuousLinearMap.IsIdempotentElem.isClosed_range
    (show IsIdempotentElem W from hw)).completeSpace_coe
  change IsUnit D
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  constructor
  · intro x y h
    exact Subtype.ext (ha.1 ((he x).symm.trans ((congrArg Subtype.val h).trans (he y))))
  · intro y
    have hcomm := DFunLike.congr_fun haw.units_inv_right.eq (y:E)
    change W ((↑u⁻¹ : E →L[ℂ] E) y) = (↑u⁻¹ : E →L[ℂ] E) (W y) at hcomm
    rw [fixed] at hcomm
    let x : V := ⟨(↑u⁻¹ : E →L[ℂ] E) y, ⟨_,hcomm⟩⟩
    refine ⟨x,Subtype.ext ((he x).trans ?_)⟩
    exact DFunLike.congr_fun u.mul_inv (y:E)

/-- Gelfand's formula on the complementary block gives an actual limit for the tail roots. -/
theorem tailNorm_root_tendsto {T : E →L[ℂ] E} (hT : IsRiesz T) {q : ℝ} (hq : 0 < q) :
    let P := cutoffProjection hT hq
    Tendsto (fun n : ℕ => tailNorm T P n ^ (1 / n : ℝ)) atTop
      (𝓝 (spectralRadius ℂ (T * (1-P))).toReal) := by
  let P := cutoffProjection hT hq
  obtain ⟨_, hIdem, hcomm, _⟩ := cutoffProjection_spec hT hq
  have hI : IsIdempotentElem (1-P) := IsIdempotentElem.one_sub hIdem
  have hC : Commute T (1-P) := (Commute.one_right T).sub_right hcomm
  have hs := (cutoff_spectralRadius_le hT hq).2
  have hfin : spectralRadius ℂ (T*(1-P)) ≠ ∞ := (hs.trans_lt ENNReal.ofReal_lt_top).ne
  apply ((ENNReal.tendsto_toReal hfin).comp
    (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius (T*(1-P)))).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [Function.comp_apply, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _),
    hC.mul_pow, hI.pow_succ_eq, tailNorm, P]

/-- §4, (4.1). The upper exponential rate of the tail on the complex space. -/
theorem tailNorm_limsup_le {T : E →L[ℂ] E} (hT : IsRiesz T) {q : ℝ} (hq : 0 < q) :
    let P := cutoffProjection hT hq
    limsup (fun n : ℕ => tailNorm T P n ^ (1 / n : ℝ)) atTop ≤ q := by
  dsimp only
  rw [(tailNorm_root_tendsto hT hq).limsup_eq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (cutoff_spectralRadius_le hT hq).2).trans_eq
    (ENNReal.toReal_ofReal hq.le)

/-- §4, Nussbaum. All complex bounded operators satisfy the noncompactness radius formula. -/
theorem nussbaum_formula (U : E →L[ℂ] E) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (powerNoncompactness U n ^ (1 / n : ℝ)))
      atTop (𝓝 (essentialSpectralRadius U)) := by
  let a := essentialSpectralRadius U
  have ha : a ≠ ∞ := ((essentialSpectralRadius_le_four_noncompactness U).trans_lt ENNReal.ofReal_lt_top).ne
  have hχ (n : ℕ) : 0 ≤ powerNoncompactness U n := NNReal.coe_nonneg _
  have hfour : Tendsto (fun n : ℕ => (4:ℝ) ^ (1 / n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (4:ℝ))).rpow
      (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)) (Or.inl (by norm_num))
  have hl : Tendsto (fun n : ℕ => ENNReal.ofReal (a.toReal / (4:ℝ) ^ (1/n:ℝ))) atTop (𝓝 a) := by
    simpa [Function.comp_def, ENNReal.ofReal_toReal ha] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := a.toReal)).div hfour one_ne_zero)
  apply hl.squeeze' (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius (calkinMap E U))
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have H : a^n ≤ essentialSpectralRadius (U^n) := by
      change spectralRadius ℂ (calkinMap E U) ^ n ≤ spectralRadius ℂ (calkinMap E (U^n))
      rw [map_pow]; exact spectrum.spectralRadius_pow_le _ _ hn.ne'
    have hb : a.toReal^n ≤ (4:ℝ) * powerNoncompactness U n := by
      have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (H.trans (essentialSpectralRadius_le_four_noncompactness (U^n)))
      change (a^n).toReal ≤ (ENNReal.ofReal (4 * powerNoncompactness U n)).toReal at hh
      simpa only [ENNReal.toReal_pow, ENNReal.toReal_ofReal (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (hχ n))] using hh
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ (by positivity)).mpr
    calc a.toReal = (a.toReal^n) ^ (1 / n : ℝ) := by
           rw [← Real.rpow_natCast_mul ENNReal.toReal_nonneg, mul_one_div_cancel (by exact_mod_cast hn.ne'), Real.rpow_one]
         _ ≤ ((4:ℝ) * powerNoncompactness U n) ^ (1/n : ℝ) :=
           Real.rpow_le_rpow (by positivity) hb (by positivity)
         _ = _ := by rw [Real.mul_rpow (by norm_num) (hχ n), mul_comm]
  · exact Eventually.of_forall fun n => ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hχ n)
      (by rw [← map_pow]; exact noncompactness_le_calkin_norm (U^n)) (by positivity))

end Complete

section Conjugation

variable [StarAddMonoid E] [StarModule ℂ E] [Lattice (selfAdjoint E)]
  [IsOrderedAddMonoid (selfAdjoint E)] [ComplexBanachLattice E]

/-- §4. Commuting with conjugation is equivalent to preserving the real part. -/
def PreservesReal (T : E →L[ℂ] E) : Prop := ∀ z, T (star z) = star (T z)

private def conjugateEnd : (E →L[ℂ] E) ≃+* (E →L[ℂ] E) where
  toEquiv := (starL ℂ : E ≃L⋆[ℂ] E).arrowCongrEquiv (starL ℂ)
  map_mul' A B := by ext x; change star (A (B (star x))) = star (A (star (star (B (star x))))); simp
  map_add' A B := by ext x; exact star_add ..

private theorem conjugateEnd_apply (T : E →L[ℂ] E) (x : E) :
    conjugateEnd T x = star (T (star x)) := rfl

private theorem conjugateEnd_smul (c : ℂ) (T : E →L[ℂ] E) :
    conjugateEnd (c • T) = star c • conjugateEnd T := by
  ext x; exact star_smul c (T (star x))

private theorem conjugateEnd_eq {T : E →L[ℂ] E} (hT : PreservesReal T) : conjugateEnd T = T := by
  ext x; change star (T (star x)) = T x; rw [hT, star_star]

private theorem conjugateEnd_shift {T : E →L[ℂ] E} (hT : PreservesReal T) (z : ℂ) :
    conjugateEnd (algebraMap ℂ (E →L[ℂ] E) z - T) = algebraMap ℂ (E →L[ℂ] E) (star z) - T := by
  simp only [map_sub, Algebra.algebraMap_eq_smul_one, conjugateEnd_smul, map_one, conjugateEnd_eq hT]

private theorem conjugate_spectrum {T : E →L[ℂ] E} (hT : PreservesReal T) (z : ℂ) :
    star z ∈ spectrum ℂ T ↔ z ∈ spectrum ℂ T := by
  simp only [spectrum.mem_iff, ← conjugateEnd_shift hT z, isUnit_map_iff]

private theorem conjugate_resolvent {T : E →L[ℂ] E} (hT : PreservesReal T) (z : ℂ) :
    conjugateEnd (resolvent T z) = resolvent T (star z) := by
  simp only [resolvent, map_ringInverse, conjugateEnd_shift hT z]

private theorem norm_conjugateEnd_le (T : E →L[ℂ] E) : ‖conjugateEnd T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
  intro x
  simpa only [conjugateEnd_apply, norm_star] using T.le_opNorm (star x)

private def conjugateEndIsometry : (E →L[ℂ] E) →ₗᵢ[ℝ] (E →L[ℂ] E) where
  toFun := conjugateEnd
  map_add' := map_add _
  map_smul' c T := by
    change conjugateEnd (c • T) = c • conjugateEnd T
    rw [← Complex.coe_smul c T, conjugateEnd_smul]; simp
  norm_map' T := le_antisymm (norm_conjugateEnd_le T) (by
    have h : conjugateEnd (conjugateEnd T) = T := by ext x; simp [conjugateEnd_apply]
    exact (congrArg norm h.symm).le.trans (norm_conjugateEnd_le (conjugateEnd T)))

private theorem conjugate_circleIntegral (T : E →L[ℂ] E) (hT : PreservesReal T) (z : ℂ) (r : ℝ) :
    conjugateEnd (circleIntegral (resolvent T) z r) = -circleIntegral (resolvent T) (star z) r := by
  let f := fun θ : ℝ => deriv (circleMap (star z) r) θ • resolvent T (circleMap (star z) r θ)
  have hcircle (c : ℂ) (θ : ℝ) : star (circleMap c r θ) = circleMap (star c) r (2*Real.pi - θ) := by
    change (starRingEnd ℂ) (circleMap c r θ) = _
    rw [conj_circleMap]
    simpa [sub_eq_add_neg, add_comm] using ((periodic_circleMap (star c) r) (-θ)).symm
  have hderiv (θ : ℝ) :
      star (deriv (circleMap z r) θ) = -deriv (circleMap (star z) r) (2*Real.pi - θ) := by
    simp [deriv_circleMap, star_mul, hcircle, mul_comm]
  change conjugateEndIsometry (∫ θ in 0..2*Real.pi, deriv (circleMap z r) θ • resolvent T (circleMap z r θ)) =
    -(∫ θ in 0..2*Real.pi, f θ)
  rw [← LinearIsometry.intervalIntegral_comp_comm]
  calc
    _ = ∫ θ in 0..2*Real.pi, -(f (2*Real.pi-θ)) := by
      apply intervalIntegral.integral_congr
      intro θ _
      change conjugateEnd (_ • _) = _
      rw [conjugateEnd_smul, conjugate_resolvent hT, hcircle, hderiv, neg_smul]
    _ = _ := by rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left]; simp

private theorem conjugateEnd_contour {T : E →L[ℂ] E} (hT : PreservesReal T) (z : ℂ) (r : ℝ) :
    conjugateEnd (contourProjection T z r) = contourProjection T (star z) r := by
  simp only [contourProjection, conjugateEnd_smul, conjugate_circleIntegral T hT]
  simp [star_mul, smul_neg, mul_comm, mul_left_comm]

/-- §4. For a real-preserving map, conjugation interchanges the individual spectral projections. -/
theorem conjugate_contourProjection {T : E →L[ℂ] E} (hT : PreservesReal T)
    {z : ℂ} {r : ℝ} (hr : IsIsolatingRadius T z r) :
    IsIsolatingRadius T (star z) r ∧ ∀ x,
      contourProjection T (star z) r (star x) = star (contourProjection T z r x) := by
  have hz : z ∈ spectrum ℂ T := (show z ∈ spectrum ℂ T ∩ Metric.closedBall z r by rw [hr.2]; rfl).1
  refine ⟨⟨hr.1, Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨(conjugate_spectrum hT z).2 hz,
    Metric.mem_closedBall_self hr.1.le⟩)⟩, ?_⟩
  · intro w hw
    have hd : star w ∈ Metric.closedBall z r := by
      have h := hw.2
      change dist (star w) z ≤ r
      exact (show dist (star w) z = dist w (star z) by simpa only [star_star] using dist_star_star w (star z)).le.trans h
    have he : star w ∈ ({z} : Set ℂ) := hr.2 ▸ (show star w ∈ spectrum ℂ T ∩ Metric.closedBall z r from
      ⟨(conjugate_spectrum hT w).2 hw.1, hd⟩)
    simpa using congrArg star (show star w = z from he)
  · intro x
    have h := DFunLike.congr_fun (conjugateEnd_contour hT z r).symm (star x)
    simpa only [conjugateEnd_apply, star_star] using h

/-- §4. The entire peripheral sum preserves the real space even for nonreal spectral values. -/
theorem cutoffProjection_preservesReal {T : E →L[ℂ] E} (hT : IsRiesz T)
    (hreal : PreservesReal T) {q : ℝ} (hq : 0 < q) : PreservesReal (cutoffProjection hT hq) := by
  classical
  let P := cutoffProjection hT hq
  obtain ⟨s,r,hs,hr,hP⟩ := (cutoffProjection_spec hT hq).1
  let e : ℂ ↪ ℂ := (starAddEquiv : ℂ ≃+ ℂ).toEquiv.toEmbedding
  have hc : IsCutoffProjection T q (conjugateEnd P) := by
    refine ⟨s.map e, fun w => r (star w), ?_, ?_, ?_⟩
    · ext w
      constructor
      · intro hw
        obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hw
        obtain ⟨h₁,h₂⟩ := hs ▸ (show z ∈ (s:Set ℂ) from hz)
        exact ⟨(conjugate_spectrum hreal z).2 h₁, by simpa [e] using h₂⟩
      · intro hw
        apply Finset.mem_map.mpr
        exact ⟨star w, (show star w ∈ (s:Set ℂ) by rw [hs]; exact ⟨(conjugate_spectrum hreal w).2 hw.1,
          by simpa using hw.2⟩), star_star _⟩
    · intro w hw
      obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hw
      change IsIsolatingRadius T (star z) (r (star (star z)))
      rw [star_star]; exact (conjugate_contourProjection hreal (hr z hz)).1
    · change conjugateEnd (cutoffProjection hT hq) = _
      rw [hP, map_sum, Finset.sum_map]
      exact Finset.sum_congr rfl fun z _ => by
        change conjugateEnd (contourProjection T z (r z)) = contourProjection T (star z) (r (star (star z)))
        rw [star_star, conjugateEnd_contour hreal]
  have h := (existsUnique_cutoffProjection hT hq).unique hc (cutoffProjection_spec hT hq).1
  intro z
  have he := DFunLike.congr_fun h (star z)
  simpa only [P, conjugateEnd_apply, star_star] using he.symm

end Conjugation

end DominationRiesz
