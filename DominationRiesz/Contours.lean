import DominationRiesz.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.MeasureTheory.Integral.Prod

/-! # The Riesz projection of an isolated spectral point -/

noncomputable section
open Set Filter Metric MeasureTheory Complex
open scoped Topology

namespace DominationRiesz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- §4. A positive contour radius which isolates the spectral value at its centre. -/
def IsIsolatingRadius (T : E →L[ℂ] E) (z : ℂ) (r : ℝ) : Prop :=
  0 < r ∧ spectrum ℂ T ∩ Metric.closedBall z r = {z}

/-- §4. The Riesz projection integral on the positively oriented isolating circle. -/
def contourProjection (T : E →L[ℂ] E) (z : ℂ) (r : ℝ) : E →L[ℂ] E :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • circleIntegral (resolvent T) z r

private abbrev factor : ℂ := (2 * (Real.pi : ℂ) * I)⁻¹

private def mean {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (c : ℂ) (r : ℝ) (f : ℂ → V) : V := factor • circleIntegral f c r

private theorem mean_congr {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {c : ℂ} {r : ℝ} (hr : 0 ≤ r) {f g : ℂ → V} (h : EqOn f g (sphere c r)) :
    mean c r f = mean c r g := congrArg (factor • ·) (circleIntegral.integral_congr hr h)

private theorem map_mean {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W] (L : V →L[ℂ] W)
    {c : ℂ} {r : ℝ} {f : ℂ → V} (hf : CircleIntegrable f c r) :
    L (mean c r f) = mean c r (fun z => L (f z)) := by
  simp only [mean, circleIntegral, map_smul, ← L.intervalIntegral_comp_comm hf.out]

private theorem mean_sub {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {c : ℂ} {r : ℝ}
    {f g : ℂ → V} (hf : CircleIntegrable f c r) (hg : CircleIntegrable g c r) :
    mean c r (fun z => f z - g z) = mean c r f - mean c r g := by
  simp only [mean, circleIntegral.integral_sub hf hg, smul_sub]

private theorem mean_smul_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (c : ℂ) (r : ℝ) (f : ℂ → ℂ) (v : V) :
    mean c r (fun z => f z • v) = mean c r f • v := by
  simp only [mean, circleIntegral.integral_smul_const, smul_smul, smul_eq_mul]

private theorem mean_swap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {c d : ℂ} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (f : ℂ → ℂ → V)
    (hf : ContinuousOn f.uncurry (sphere c r ×ˢ sphere d s)) :
    mean c r (fun z => mean d s (f z)) = mean d s (fun w => mean c r (fun z => f z w)) := by
  let F := fun (x y : ℝ) => deriv (circleMap c r) x • deriv (circleMap d s) y • f (circleMap c r x) (circleMap d s y)
  have hcomp : Continuous (fun p : ℝ × ℝ => f (circleMap c r p.1) (circleMap d s p.2)) :=
    hf.comp_continuous (show Continuous (fun p : ℝ × ℝ => (circleMap c r p.1, circleMap d s p.2)) by fun_prop)
      (fun p => ⟨circleMap_mem_sphere _ hr _, circleMap_mem_sphere _ hs _⟩)
  have hcont : Continuous F.uncurry := by
    change Continuous (fun p : ℝ × ℝ => deriv (circleMap c r) p.1 • deriv (circleMap d s) p.2 • _)
    simp only [deriv_circleMap]
    exact Continuous.smul (by fun_prop) (Continuous.smul (by fun_prop) hcomp)
  have hint : IntegrableOn F.uncurry (uIoc 0 (2*Real.pi) ×ˢ uIoc 0 (2*Real.pi)) :=
    (hcont.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hswap := intervalIntegral_intervalIntegral_swap hint
  simp only [mean, circleIntegral.integral_smul]
  apply congrArg (factor • ·); apply congrArg (factor • ·)
  simp only [circleIntegral]
  simp_rw [← intervalIntegral.integral_smul]
  exact hswap.trans (intervalIntegral.integral_congr fun y _ =>
    intervalIntegral.integral_congr fun x _ => smul_comm ..)

section Resolvent

variable [CompleteSpace E] {T : E →L[ℂ] E} {c : ℂ} {r : ℝ}

omit [CompleteSpace E] in
theorem IsIsolatingRadius.mono (h : IsIsolatingRadius T c r) {s : ℝ} (hs : 0 < s) (hsr : s ≤ r) :
    IsIsolatingRadius T c s := by
  refine ⟨hs, Subset.antisymm ((inter_subset_inter_right _ (closedBall_subset_closedBall hsr)).trans h.2.le) ?_⟩
  have hc : c ∈ spectrum ℂ T ∩ closedBall c r := h.2.symm ▸ mem_singleton c
  exact singleton_subset_iff.mpr ⟨hc.1,mem_closedBall_self hs.le⟩

omit [CompleteSpace E] in
private theorem resolvent_on_sphere (h : IsIsolatingRadius T c r) :
    sphere c r ⊆ resolventSet ℂ T := by
  intro z hz
  by_contra! hbad
  have hmem : z ∈ ({c} : Set ℂ) := h.2 ▸
    (show z ∈ spectrum ℂ T ∩ closedBall c r from ⟨hbad, sphere_subset_closedBall hz⟩)
  exact h.1.ne' (by simpa only [mem_sphere, mem_singleton_iff.mp hmem, dist_self] using hz.symm)

private theorem resolvent_continuous_circle (h : IsIsolatingRadius T c r) : ContinuousOn (resolvent T) (sphere c r) :=
  fun _ hz => (spectrum.hasDerivAt_resolvent_const_left (resolvent_on_sphere h hz)).continuousAt.continuousWithinAt

theorem contour_radius_independent (hr : IsIsolatingRadius T c r) {s : ℝ} (hs : IsIsolatingRadius T c s) :
    contourProjection T c r = contourProjection T c s := by
  wlog hle : s ≤ r generalizing r s
  · exact (this hs hr (le_of_not_ge hle)).symm
  apply congrArg (factor • ·)
  apply Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hs.1 hle countable_empty
  · intro z hz
    refine (spectrum.hasDerivAt_resolvent_const_left ?_).continuousAt.continuousWithinAt
    by_contra! hbad
    have he : z ∈ ({c}:Set ℂ) := hr.2 ▸ (show z ∈ spectrum ℂ T ∩ closedBall c r from ⟨hbad,hz.1⟩)
    exact hz.2 (mem_singleton_iff.mp he ▸ mem_ball_self hs.1)
  · intro z hz
    refine (spectrum.hasDerivAt_resolvent_const_left ?_).differentiableAt
    by_contra! hbad
    have he : z ∈ ({c}:Set ℂ) := hr.2 ▸
      (show z ∈ spectrum ℂ T ∩ closedBall c r from ⟨hbad,ball_subset_closedBall hz.1.1⟩)
    exact hz.1.2 (mem_singleton_iff.mp he ▸ mem_closedBall_self hs.1.le)

private theorem mean_kernel_inside {w : ℂ} (hw : w ∈ ball c r) :
    mean c r (fun z => (z-w)⁻¹) = 1 := by
  rw [mean, circleIntegral.integral_sub_inv_of_mem_ball hw, smul_eq_mul]
  exact inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)

private theorem mean_kernel_outside {w : ℂ} (hr : 0 ≤ r) (hw : w ∉ closedBall c r) :
    mean c r (fun z => (z-w)⁻¹) = 0 := by
  have hd (z) (hz : z ∈ closedBall c r) : DifferentiableAt ℂ (fun z : ℂ => (z-w)⁻¹) z :=
    (differentiableAt_id.sub_const _).inv (sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hw))
  rw [mean, Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr countable_empty
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt) (fun z hz => hd z (ball_subset_closedBall hz.1)),
    smul_zero]

omit [CompleteSpace E] in
private theorem resolvent_product {z w : ℂ} (hz : z ∈ resolventSet ℂ T)
    (hw : w ∈ resolventSet ℂ T) (hne : z ≠ w) :
    resolvent T z * resolvent T w = (z-w)⁻¹ • (resolvent T w - resolvent T z) := by
  let Z := algebraMap ℂ (E →L[ℂ] E) z - T
  let W := algebraMap ℂ (E →L[ℂ] E) w - T
  have hdiff : Z-W = (z-w) • (1 : E →L[ℂ] E) := by
    simp [Z,W,sub_smul,Algebra.algebraMap_eq_smul_one]
  have hZ : resolvent T z * Z = 1 := Ring.inverse_mul_cancel _ hz
  have hW : W * resolvent T w = 1 := Ring.mul_inverse_cancel _ hw
  have h : (z-w) • (resolvent T z * resolvent T w) = resolvent T w - resolvent T z := by
    calc _ = resolvent T z * (Z-W) * resolvent T w := by rw [hdiff, mul_smul_comm, mul_one, smul_mul_assoc]
         _ = _ := by rw [mul_sub, sub_mul, hZ, one_mul, mul_assoc, hW, mul_one]
  rw [← h, inv_smul_smul₀ (sub_ne_zero.mpr hne)]

private theorem mean_mul_right (V : E →L[ℂ] E) (h : IsIsolatingRadius T c r) :
    contourProjection T c r * V = mean c r (fun z => resolvent T z * V) :=
  map_mean ((ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip V)
    ((resolvent_continuous_circle h).circleIntegrable h.1.le)

private theorem mul_mean_left (V : E →L[ℂ] E) (h : IsIsolatingRadius T c r) :
    V * contourProjection T c r = mean c r (fun z => V * resolvent T z) :=
  map_mean (ContinuousLinearMap.mul ℂ (E →L[ℂ] E) V)
    ((resolvent_continuous_circle h).circleIntegrable h.1.le)

private theorem contour_product {d : ℂ} {s : ℝ} (hc : IsIsolatingRadius T c r)
    (hd : IsIsolatingRadius T d s) (hsep : ∀ z ∈ sphere c r, z ∉ closedBall d s) {k : ℂ}
    (hwind : ∀ w ∈ sphere d s, mean c r (fun z => (z-w)⁻¹) = k) :
    contourProjection T c r * contourProjection T d s = k • contourProjection T d s := by
  let f := fun (z w : ℂ) => (z-w)⁻¹ • resolvent T w
  have hne (z) (hz : z ∈ sphere c r) (w) (hw : w ∈ sphere d s) : z ≠ w :=
    fun he => hsep z hz (he.symm ▸ sphere_subset_closedBall hw)
  have hcF : ContinuousOn f.uncurry (sphere c r ×ˢ sphere d s) :=
    ((continuous_fst.sub continuous_snd).continuousOn.inv₀
      (fun p hp => sub_ne_zero.mpr (hne _ hp.1 _ hp.2))).smul
      ((resolvent_continuous_circle hd).comp continuous_snd.continuousOn (fun _ hp => hp.2))
  rw [mean_mul_right _ hc]
  calc
    _ = mean c r (fun z => mean d s (f z)) := by
      apply mean_congr hc.1.le
      intro z hz
      have hkout : mean d s (fun w => (z-w)⁻¹) = 0 := by
        have hfun : (fun w : ℂ => (z-w)⁻¹) = fun w => (-1:ℂ) • (w-z)⁻¹ := by
          funext w; rw [← neg_sub w z, inv_neg]; simp
        simp only [hfun, mean, circleIntegral.integral_smul]
        have hh := mean_kernel_outside hd.1.le (hsep z hz)
        change factor • _ = 0 at hh
        rw [smul_comm factor, hh, smul_zero]
      have hker : ContinuousOn (fun w : ℂ => (z-w)⁻¹) (sphere d s) :=
        (continuous_const.sub continuous_id).continuousOn.inv₀ (fun w hw => sub_ne_zero.mpr (hne z hz w hw))
      change resolvent T z * contourProjection T d s = mean d s (f z)
      rw [mul_mean_left _ hd]
      calc _ = mean d s (fun w => f z w - (z-w)⁻¹ • resolvent T z) := by
             apply mean_congr hd.1.le
             intro w hw
             simpa only [smul_sub, f] using resolvent_product (resolvent_on_sphere hc hz)
               (resolvent_on_sphere hd hw) (hne z hz w hw)
           _ = _ := by
             rw [mean_sub (f := f z) (g := fun w => (z-w)⁻¹ • resolvent T z)
               ((hker.smul (resolvent_continuous_circle hd)).circleIntegrable hd.1.le)
               ((hker.smul continuousOn_const).circleIntegrable hd.1.le), mean_smul_const, hkout, zero_smul, sub_zero]
    _ = mean d s (fun w => mean c r (fun z => f z w)) := mean_swap hc.1.le hd.1.le f hcF
    _ = mean d s (fun w => k • resolvent T w) := mean_congr hd.1.le fun w hw => by
      simp only [f, mean_smul_const, hwind w hw]
    _ = _ := by simp only [mean, contourProjection, circleIntegral.integral_smul, smul_comm factor k]

theorem contour_idempotent (hr : IsIsolatingRadius T c r) :
    IsIdempotentElem (contourProjection T c r) := by
  let s := r/2
  have hs : IsIsolatingRadius T c s := hr.mono (half_pos hr.1) (half_le_self hr.1.le)
  have he := contour_product hr hs
    (fun z hz hout => (half_lt_self hr.1).not_ge ((mem_sphere.mp hz).ge.trans (show dist z c ≤ r/2 from hout)))
    (fun w hw => mean_kernel_inside (show w ∈ ball c r from (mem_sphere.mp hw).trans_lt (half_lt_self hr.1)))
  change contourProjection T c r * contourProjection T c r = contourProjection T c r
  simpa only [one_smul, ← contour_radius_independent hr hs] using he

theorem contour_orthogonal {d : ℂ} {s : ℝ} (hc : IsIsolatingRadius T c r)
    (hd : IsIsolatingRadius T d s) (hcd : c ≠ d) :
    contourProjection T c r * contourProjection T d s = 0 := by
  let ε := dist c d / 3
  have hε : 0 < ε := div_pos (dist_pos.mpr hcd) (by norm_num)
  let r' := min r ε
  let s' := min s ε
  have hc' := hc.mono (lt_min hc.1 hε) (min_le_left r ε)
  have hd' := hd.mono (lt_min hd.1 hε) (min_le_left s ε)
  have hsep : Disjoint (closedBall c r') (closedBall d s') := Set.disjoint_left.mpr fun w hwc hwd => by
    have hc'' : dist w c ≤ ε := (show dist w c ≤ r' from hwc).trans (min_le_right ..)
    have hd'' : dist w d ≤ ε := (show dist w d ≤ s' from hwd).trans (min_le_right ..)
    have ht := dist_triangle c w d
    rw [dist_comm c w] at ht
    dsimp [ε] at hε hc'' hd''; linarith
  rw [contour_radius_independent hc hc', contour_radius_independent hd hd']
  simpa only [zero_smul] using contour_product hc' hd'
    (fun _ hz => Set.disjoint_left.mp hsep (sphere_subset_closedBall hz))
    (fun _ hw => mean_kernel_outside hc'.1.le (Set.disjoint_right.mp hsep (sphere_subset_closedBall hw)))

omit [CompleteSpace E] in
private theorem commute_resolvent (z : ℂ) (hz : z ∈ resolventSet ℂ T) : Commute T (resolvent T z) := by
  rw [spectrum.resolvent_eq hz]
  apply Commute.units_inv_right
  exact (show Commute T (algebraMap ℂ _ z) from (Algebra.commutes z T).symm).sub_right (Commute.refl T)

theorem contour_commute (hr : IsIsolatingRadius T c r) : Commute T (contourProjection T c r) := by
  change T * _ = _ * T
  rw [mul_mean_left _ hr, mean_mul_right _ hr]
  exact mean_congr hr.1.le fun z hz => (commute_resolvent z (resolvent_on_sphere hr hz)).eq

/-- At the centre of the isolating circle the reduced resolvent inverts the shift
on the complement of the contour projection. -/
theorem exists_reducedInverse (hr : IsIsolatingRadius T c r) :
    ∃ Q : E →L[ℂ] E, (algebraMap ℂ (E →L[ℂ] E) c - T) * Q = 1 - contourProjection T c r ∧
      Q * (algebraMap ℂ (E →L[ℂ] E) c - T) = 1 - contourProjection T c r := by
  let D := algebraMap ℂ (E →L[ℂ] E) c - T
  let f := fun z : ℂ => (z-c)⁻¹ • resolvent T z
  have hn {z : ℂ} (hz : z ∈ sphere c r) : z-c ≠ 0 := sub_ne_zero.mpr (by
    rintro rfl; exact hr.1.ne (by simpa only [mem_sphere, dist_self] using hz))
  have hc : ContinuousOn (fun z : ℂ => (z-c)⁻¹) (sphere c r) :=
    (continuous_id.sub continuous_const).continuousOn.inv₀ (fun _ hz => hn hz)
  have hf : CircleIntegrable f c r := (hc.smul (resolvent_continuous_circle hr)).circleIntegrable hr.1.le
  have hD (z : ℂ) (hz : z ∈ sphere c r) : D * f z = (z-c)⁻¹ • 1 - resolvent T z := by
    have he : D = (algebraMap ℂ (E →L[ℂ] E) z - T) - (z-c) • 1 := by
      simp [D, Algebra.algebraMap_eq_smul_one, sub_smul]
    have hunit := Ring.mul_inverse_cancel _ (resolvent_on_sphere hr hz)
    change (algebraMap ℂ (E →L[ℂ] E) z - T) * resolvent T z = 1 at hunit
    simp only [f, he, mul_smul_comm, sub_mul, hunit, smul_mul_assoc, one_mul, smul_sub, inv_smul_smul₀ (hn hz)]
  have hleft : D * mean c r f = 1 - contourProjection T c r := by
    calc
      _ = mean c r (fun z => D * f z) := map_mean (ContinuousLinearMap.mul ℂ _ D) hf
      _ = mean c r (fun z => (z-c)⁻¹ • (1 : E →L[ℂ] E) - resolvent T z) := mean_congr hr.1.le hD
      _ = _ := by
        rw [mean_sub (f := fun z => (z-c)⁻¹ • (1 : E →L[ℂ] E)) (g := resolvent T)
          ((hc.smul continuousOn_const).circleIntegrable hr.1.le)
          ((resolvent_continuous_circle hr).circleIntegrable hr.1.le), mean_smul_const,
          mean_kernel_inside (mem_ball_self hr.1), one_smul]
        rfl
  refine ⟨_,hleft,?_⟩
  calc mean c r f * D = mean c r (fun z => f z * D) := map_mean ((ContinuousLinearMap.mul ℂ _).flip D) hf
       _ = mean c r (fun z => D * f z) := mean_congr hr.1.le fun z hz => by
         have h : Commute D (resolvent T z) := (show Commute (algebraMap ℂ _ c) (resolvent T z) from
           Algebra.commutes c _).sub_left (commute_resolvent z (resolvent_on_sphere hr hz))
         change ((z-c)⁻¹ • resolvent T z) * D = D * ((z-c)⁻¹ • resolvent T z)
         rw [smul_mul_assoc, mul_smul_comm, h.eq]
       _ = _ := (map_mean (ContinuousLinearMap.mul ℂ _ D) hf).symm.trans hleft

theorem contour_ne_zero (hr : IsIsolatingRadius T c r) : contourProjection T c r ≠ 0 := by
  intro hzero
  obtain ⟨Q,h1,h2⟩ := exists_reducedInverse hr
  have hspec : c ∈ spectrum ℂ T := (show c ∈ spectrum ℂ T ∩ closedBall c r by rw [hr.2]; rfl).1
  exact hspec (isUnit_iff_exists.mpr ⟨Q, by simpa [hzero] using h1, by simpa [hzero] using h2⟩)

theorem contour_compact_of_riesz (hT : IsRiesz T) (hc₀ : c ≠ 0) (hr : IsIsolatingRadius T c r) :
    IsCompactOperator (contourProjection T c r) := by
  let s := min r (‖c‖ / 2)
  have hs : IsIsolatingRadius T c s := hr.mono (lt_min hr.1 (half_pos (norm_pos_iff.mpr hc₀))) (min_le_left ..)
  rw [contour_radius_independent hr hs]
  apply (Ideal.Quotient.eq_zero_iff_mem (I := compactIdeal E)).mp
  let π := (calkinMap E).toLinearMap.mkContinuous 1 (fun x => by
    rw [one_mul]; exact Submodule.Quotient.norm_mk_le (compactIdeal E) x)
  change π (mean c s (resolvent T)) = 0
  rw [map_mean π ((resolvent_continuous_circle hs).circleIntegrable hs.1.le)]
  have hz (w : ℂ) (hw : w ∈ closedBall c s) : w ≠ 0 := by
    rintro rfl
    have h : ‖c‖ ≤ ‖c‖/2 := (by simpa [mem_closedBall] using hw : ‖c‖ ≤ s).trans (min_le_right ..)
    linarith [norm_pos_iff.mpr hc₀]
  have hd w (hw : w ∈ closedBall c s) : DifferentiableAt ℂ (resolvent (calkinMap E T)) w :=
    (spectrum.hasDerivAt_resolvent_const_left (spectrum.mem_resolventSet_of_spectralRadius_lt (by
      change essentialSpectralRadius T < _
      rw [hT]; exact_mod_cast nnnorm_pos.mpr (hz w hw)))).differentiableAt
  calc
    _ = mean c s (resolvent (calkinMap E T)) := mean_congr hs.1.le fun w hw => by
      have hh := (resolvent_on_sphere hs hw).map_ringInverse (calkinMap E)
      change calkinMap E (resolvent T w) = _
      simpa only [resolvent, map_sub, AlgHom.commutes] using hh
    _ = _ := by
      rw [mean, Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hs.1.le countable_empty
        (fun w hw => (hd w hw).continuousAt.continuousWithinAt) (fun w hw => hd w (ball_subset_closedBall hw.1)),
        smul_zero]

omit [CompleteSpace E] in
theorem finiteRank_of_compact_idempotent {P : E →L[ℂ] E} (hc : IsCompactOperator P) (hP : IsIdempotentElem P) :
    FiniteRank P := by
  let V := P.toLinearMap.range
  have hr : IsClosed (V : Set E) := ContinuousLinearMap.IsIdempotentElem.isClosed_range hP
  have hi := hc.restrict (f := P.toLinearMap) (V := V) (fun x _ => ⟨x,rfl⟩) hr
  have he : P.toLinearMap.restrict (p := V) (q := V) (fun x _ => ⟨x,rfl⟩) = LinearMap.id := by
    ext ⟨_,y,rfl⟩
    exact DFunLike.congr_fun hP y
  rw [he] at hi
  have : LocallyCompactSpace V := LocallyCompactSpace.of_isCompactOperator_id hi
  exact FiniteDimensional.of_locallyCompactSpace ℂ

end Resolvent
end DominationRiesz
