import DominationRiesz.Bilinear
import BanLat.AMSpace.Kakutani
import BanLat.Tactic.LLexpr

/-! # The three applications of a dominated operator (§3) -/

noncomputable section

open Set
open scoped Pointwise NNReal

namespace DominationRiesz

/-- §3. The Banach-space adjoint acts by precomposition on the norm dual. -/
def dualOperator {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) :
    StrongDual ℝ Y →L[ℝ] StrongDual ℝ X :=
  (ContinuousLinearMap.compL ℝ X Y ℝ).flip T

/-- Schauder's compactness theorem for the real norm adjoint. Sample norm-one
functionals at finitely many centres of a cover of the primal image. -/
theorem compact_dualOperator {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {T : Y →L[ℝ] Z} (hT : IsCompactOperator T) :
    IsCompactOperator (dualOperator T) := by
  classical
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall (dualOperator T).toLinearMap zero_lt_one).mpr
  apply compact_closure_of_small_covers
  intro ε hε
  let r := ε/4
  have hr : r ≠ 0 := (div_pos hε (by norm_num : (0:ℝ≥0) < 4)).ne'
  obtain ⟨N,_,hN,hn⟩ := Metric.exists_finite_isCover_of_isCompact_closure hr
    (hT.isCompact_closure_image_closedBall (f := T.toLinearMap) 1)
  let : Fintype N := hN.fintype
  let eval : StrongDual ℝ Z →L[ℝ] (N → ℝ) :=
    ContinuousLinearMap.pi (fun i => ContinuousLinearMap.apply ℝ ℝ (i:Z))
  have hb := eval.lipschitzWith.isBounded_image (s := unitBall (StrongDual ℝ Z)) Metric.isBounded_closedBall
  obtain ⟨P,hP,hPf,hp⟩ := Metric.exists_finite_isCover_of_isCompact_closure hr
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure)
  choose g hgn hge using fun p : P => hP p.2
  have : Finite P := hPf.to_subtype
  refine ⟨Set.range (fun p : P => dualOperator T (g p)), Set.finite_range _, Metric.IsCover.of_subset_iUnion_closedBall ?_⟩
  rintro _ ⟨f,hf,rfl⟩
  obtain ⟨v,hv⟩ := mem_iUnion.mp (hp.subset_iUnion_closedBall (mem_image_of_mem eval hf))
  obtain ⟨hvP,hd⟩ := mem_iUnion.mp hv
  let p : P := ⟨v,hvP⟩
  have hd' : ‖eval f - eval (g p)‖ ≤ (r:ℝ) := by rw [hge p,← dist_eq_norm]; exact hd
  refine mem_iUnion.mpr ⟨dualOperator T (g p),mem_iUnion.mpr ⟨mem_range_self p,?_⟩⟩
  rw [Metric.mem_closedBall,dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm ε.2
  intro x hx
  obtain ⟨z,hz⟩ := mem_iUnion.mp (hn.subset_iUnion_closedBall (mem_image_of_mem T (mem_closedBall_zero_iff.mpr hx.le)))
  obtain ⟨hzN,hxz⟩ := mem_iUnion.mp hz
  have hcen : |(f-g p) z| ≤ (r:ℝ) := (norm_le_pi_norm (eval f-eval (g p)) ⟨z,hzN⟩).trans hd'
  have hdiff : ‖f-g p‖ ≤ 2 := (norm_sub_le ..).trans
    (by linarith [mem_closedBall_zero_iff.mp hf, mem_closedBall_zero_iff.mp (hgn p)])
  have hnear : ‖T x-z‖ ≤ (r:ℝ) := by rw [← dist_eq_norm]; exact hxz
  change |(f-g p) (T x)| ≤ ε
  calc _ = |(f-g p) (T x-z) + (f-g p) z| := by rw [← map_add, sub_add_cancel]
       _ ≤ _ := abs_add_le ..
       _ ≤ 2*(r:ℝ) + r := add_le_add (((f-g p).le_opNorm _).trans (mul_le_mul hdiff hnear (norm_nonneg _) (by norm_num))) hcen
       _ ≤ _ := by dsimp [r]; linarith [ε.2]

/-- §3. The symmetric order interval about zero. -/
abbrev orderInterval {X : Type*} [Neg X] [Preorder X] (u : X) : Set X := Icc (-u) u

variable {X : Type*} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
  [BanachLattice X]

omit [BanachLattice X] in
private theorem mem_interval_iff_abs_le {u x : X} : x ∈ orderInterval u ↔ |x| ≤ u := by
  rw [abs_le']
  exact ⟨fun h => ⟨h.2, neg_le.mp h.1⟩, fun h => ⟨neg_le.mpr h.2, h.1⟩⟩

private theorem norm_le_of_mem_interval {u x : X} (hx : x ∈ orderInterval u) : ‖x‖ ≤ ‖u‖ :=
  norm_le_norm_of_abs_le_abs ((mem_interval_iff_abs_le.mp hx).trans (le_abs_self u))

private theorem interval_eval_bdd (φ : StrongDual ℝ X) (x : X) :
    BddAbove ((fun g : StrongDual ℝ X => |g x|) '' orderInterval φ) := by
  refine ⟨‖φ‖ * ‖x‖, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  exact (g.le_opNorm _).trans (mul_le_mul_of_nonneg_right (norm_le_of_mem_interval hg) (norm_nonneg _))

private theorem interval_eval_le {φ g : StrongDual ℝ X} (hg : g ∈ orderInterval φ) (x : X) :
    |g x| ≤ sSup ((fun l : StrongDual ℝ X => |l x|) '' orderInterval φ) :=
  le_csSup (interval_eval_bdd φ x) ⟨g, hg, rfl⟩

/-- §3. The supremum over the dual interval, as a real seminorm. -/
def dualIntervalSeminorm (φ : StrongDual ℝ X) (hφ : 0 ≤ φ) : Seminorm ℝ X :=
  Seminorm.ofSMulLE (fun y => sSup ((fun g : StrongDual ℝ X => |g y|) '' orderInterval φ))
    (by simp [(nonempty_Icc.mpr ((neg_nonpos.mpr hφ).trans hφ)).image_const])
    (fun x y => csSup_le ((nonempty_Icc.mpr ((neg_nonpos.mpr hφ).trans hφ)).image _) (by
      rintro _ ⟨g, hg, rfl⟩
      simp only [map_add]
      exact (abs_add_le ..).trans (add_le_add (interval_eval_le hg x) (interval_eval_le hg y))))
    (fun r x => csSup_le ((nonempty_Icc.mpr ((neg_nonpos.mpr hφ).trans hφ)).image _) (by
      rintro _ ⟨g, hg, rfl⟩
      simpa only [map_smul, smul_eq_mul, abs_mul, Real.norm_eq_abs] using
        mul_le_mul_of_nonneg_left (interval_eval_le hg x) (abs_nonneg r)))

/-- Proposition 3.1. The hypotheses on the images of both closed unit balls. -/
def BoundsUnitBalls (F : X →L[ℝ] X) (u : X) (φ : StrongDual ℝ X) : Prop :=
  F '' unitBall X ⊆ orderInterval u ∧
    dualOperator F '' unitBall (StrongDual ℝ X) ⊆ orderInterval φ

/-- Proposition 3.1, proof. Truncation at the endpoints of the interval. -/
def clip (u y : X) : X := (y ⊓ u) ⊔ (-u)

/-- Proposition 3.1, proof. Domination passes to the adjoints and compares the operator norms. -/
theorem dominated_dual_norm {A B : X →L[ℝ] X} (hAB : Dominated A B) :
    Dominated (dualOperator A) (dualOperator B) ∧ ‖A‖ ≤ ‖B‖ := by
  have hle (x : X) (hx : 0 ≤ x) : A x ≤ B x := sub_nonneg.mp (hAB.2 x hx)
  constructor
  · refine ⟨fun g hg => StrongDual.nonneg_iff.mpr fun x hx =>
      StrongDual.apply_nonneg_of_nonneg hg (hAB.1 x hx), ?_⟩
    intro g hg
    apply StrongDual.nonneg_iff.mpr
    intro x hx
    exact sub_nonneg.mpr (StrongDual.apply_le_apply_of_nonneg hg (hle x hx))
  · apply A.opNorm_le_bound (norm_nonneg _)
    intro x
    calc ‖A x‖ ≤ ‖B |x|‖ := norm_le_norm_of_abs_le_abs
           (((Positive.abs_le_map_abs hAB.1 x).trans (hle |x| (abs_nonneg x))).trans (le_abs_self _))
         _ ≤ ‖B‖ * ‖x‖ := by simpa [norm_abs_eq_norm] using B.le_opNorm |x|

/-- Proposition 3.1, proof. Clipping the first image leaves an error of norm at most δ. -/
theorem clip_estimate {A B F : X →L[ℝ] X} (hAB : Dominated A B) {u : X} (hu : 0 ≤ u)
    (hFu : F '' unitBall X ⊆ orderInterval u) {x : X} (hx : x ∈ unitBall X) :
    |A x| ≤ B |x| ∧ B |x| ≤ u + abs ((B - F) |x|) ∧ clip u (A x) ∈ orderInterval u ∧
      abs (A x - clip u (A x)) = (|A x| - u)⁺ ∧ ‖A x - clip u (A x)‖ ≤ ‖B - F‖ := by
  have h1 : |A x| ≤ B |x| :=
    (Positive.abs_le_map_abs hAB.1 x).trans (sub_nonneg.mp (hAB.2 |x| (abs_nonneg _)))
  have hx' : |x| ∈ unitBall X := mem_closedBall_zero_iff.mpr (by simpa [norm_abs_eq_norm] using mem_closedBall_zero_iff.mp hx)
  have h2 : B |x| ≤ u + abs ((B-F) |x|) := by
    calc B |x| = F |x| + (B-F) |x| := by simp [sub_apply]
         _ ≤ _ := add_le_add (hFu ⟨_, hx', rfl⟩).2 (le_abs_self _)
  have hid : abs (A x - clip u (A x)) = (|A x| - u)⁺ := by unfold clip; llarith
  refine ⟨h1, h2, ⟨le_sup_right, sup_le inf_le_right ((neg_nonpos.mpr hu).trans hu)⟩, hid, ?_⟩
  calc ‖A x - clip u (A x)‖ ≤ ‖(B-F) |x|‖ := norm_le_norm_of_abs_le_abs (by
         rw [hid, posPart]
         exact sup_le (sub_le_iff_le_add.mpr (by simpa [add_comm] using h1.trans h2)) (abs_nonneg _))
       _ ≤ ‖B-F‖ := ((B-F).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _)
         (mem_closedBall_zero_iff.mp hx'))

private theorem norm_dual_sub_le (B F : X →L[ℝ] X) : ‖dualOperator B - dualOperator F‖ ≤ ‖B-F‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro g
  have he : (dualOperator B - dualOperator F) g = g.comp (B - F) := by
    ext x; exact (map_sub g (B x) (F x)).symm
  rw [he, mul_comm]
  exact g.opNorm_comp_le _

private theorem image_subset_of_clip {A B F : X →L[ℝ] X} (hAB : Dominated A B)
    {u : X} (hu : 0 ≤ u) (hF : F '' unitBall X ⊆ orderInterval u) {δ : ℝ} (hδ : ‖B-F‖ ≤ δ) :
    A '' unitBall X ⊆ orderInterval u + Metric.closedBall 0 δ := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨_, _, hz, _, hnorm⟩ := clip_estimate hAB hu hF hx
  exact Set.mem_add.mpr ⟨_, hz, A x - clip u (A x), mem_closedBall_zero_iff.mpr (hnorm.trans hδ),
    add_sub_cancel ..⟩

/-- A finite norm cover of the majorant yields an order interval for the minorant,
with the same error radius. -/
theorem interval_of_dominated_cover {A B : X →L[ℝ] X} (hAB : Dominated A B) {N : Set X}
    (hN : N.Finite) {r : ℝ≥0} (hc : Metric.IsCover r (B '' unitBall X) N) :
    ∃ u : X, 0 ≤ u ∧ A '' unitBall X ⊆ orderInterval u + Metric.closedBall 0 (r:ℝ) := by
  classical
  let u := ∑ y ∈ hN.toFinset, |y|
  have hu : 0 ≤ u := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨u,hu,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have hx' : |x| ∈ unitBall X := mem_closedBall_zero_iff.mpr (by simpa [norm_abs_eq_norm] using mem_closedBall_zero_iff.mp hx)
  obtain ⟨y,hy⟩ := mem_iUnion.mp (hc.subset_iUnion_closedBall (mem_image_of_mem B hx'))
  obtain ⟨hyN,hd⟩ := mem_iUnion.mp hy
  have hxy : |A x| ≤ B |x| := (Positive.abs_le_map_abs hAB.1 x).trans (sub_nonneg.mp (hAB.2 _ (abs_nonneg x)))
  have hyu : y ≤ u := (le_abs_self y).trans
    (Finset.single_le_sum (fun z _ => abs_nonneg z) (hN.mem_toFinset.mpr hyN))
  have hr : |A x| - u ≤ abs (B |x| - y) :=
    (sub_le_sub hxy hyu).trans (le_abs_self _)
  have he : |A x - clip u (A x)| = (|A x| - u)⁺ := by unfold clip; llarith
  have hn : ‖A x - clip u (A x)‖ ≤ ‖B |x| - y‖ :=
    norm_le_norm_of_abs_le_abs (he ▸ sup_le hr (abs_nonneg _))
  exact Set.mem_add.mpr ⟨clip u (A x), ⟨le_sup_right, sup_le inf_le_right ((neg_nonpos.mpr hu).trans hu)⟩,
    A x - clip u (A x), mem_closedBall_zero_iff.mpr (hn.trans (by rw [← dist_eq_norm]; exact hd)), add_sub_cancel ..⟩

/-- Proposition 3.1, (3.2). Primal and dual interval inclusions. -/
theorem image_subset_interval_add_ball {A B F : X →L[ℝ] X} (hAB : Dominated A B)
    {u : X} {φ : StrongDual ℝ X} (hu : 0 ≤ u) (hφ : 0 ≤ φ) (hF : BoundsUnitBalls F u φ) :
    A '' unitBall X ⊆ orderInterval u + Metric.closedBall 0 ‖B - F‖ ∧
      dualOperator A '' unitBall (StrongDual ℝ X) ⊆
        orderInterval φ + Metric.closedBall 0 ‖B - F‖ := by
  exact ⟨image_subset_of_clip hAB hu hF.1 le_rfl,
    image_subset_of_clip (dominated_dual_norm hAB).1 hφ hF.2 (norm_dual_sub_le B F)⟩

/-- Proposition 3.1, (3.3). The dual inclusion converts the seminorm into a norm bound. -/
theorem norm_le_dualIntervalSeminorm {A : X →L[ℝ] X} {φ : StrongDual ℝ X} (hφ : 0 ≤ φ)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : dualOperator A '' unitBall (StrongDual ℝ X) ⊆
      orderInterval φ + Metric.closedBall 0 δ) (y : X) :
    ‖A y‖ ≤ dualIntervalSeminorm φ hφ y + δ * ‖y‖ := by
  obtain ⟨g, hg, hy⟩ := exists_dual_vector'' ℝ (A y)
  obtain ⟨l, hl, e, he, hsum⟩ := Set.mem_add.mp (h ⟨g, mem_closedBall_zero_iff.mpr hg, rfl⟩)
  have heq : l y + e y = g (A y) := DFunLike.congr_fun hsum y
  calc ‖A y‖ = l y + e y := heq.trans hy |>.symm
       _ ≤ _ := add_le_add ((le_abs_self _).trans (interval_eval_le hl y))
         ((le_abs_self _).trans ((e.le_opNorm y).trans
           (mul_le_mul (mem_closedBall_zero_iff.mp he) le_rfl (norm_nonneg y) hδ)))

/-- Proposition 3.1, proof. Either degenerate interval forces the approximant to vanish. -/
theorem cube_bound_zero_endpoint {A B F : X →L[ℝ] X} (hAB : Dominated A B) (hB : ‖B‖ ≤ 1)
    {u : X} {φ : StrongDual ℝ X} (hF : BoundsUnitBalls F u φ) (hz : u = 0 ∨ φ = 0) :
    F = 0 ∧ ‖A ^ 3‖ ≤ ‖B‖ ^ 3 ∧ ‖B‖ ^ 3 ≤ ‖B - F‖ := by
  have hzero : F = 0 := by
    rcases hz with rfl | rfl
    · apply norm_eq_zero.mp
      apply le_antisymm _ (norm_nonneg _)
      apply ContinuousLinearMap.opNorm_le_of_unit_norm le_rfl
      intro x hx
      have := hF.1 (mem_image_of_mem F (mem_closedBall_zero_iff.mpr hx.le))
      simpa [orderInterval] using congrArg norm (show F x = 0 by simpa [orderInterval] using this)
    · ext x
      obtain ⟨g, hg, he⟩ := exists_dual_vector'' ℝ (F x)
      have hz : dualOperator F g = 0 := by
        simpa [orderInterval] using hF.2 (mem_image_of_mem (dualOperator F) (mem_closedBall_zero_iff.mpr hg))
      have : g (F x) = 0 := DFunLike.congr_fun hz x
      exact norm_eq_zero.mp (he.symm.trans this)
  refine ⟨hzero, (norm_pow_le' A (by decide : 0 < 3)).trans
    (pow_le_pow_left₀ (norm_nonneg _) (dominated_dual_norm hAB).2 _), ?_⟩
  simpa [hzero] using (pow_le_of_le_one (norm_nonneg B) hB (by decide : 3 ≠ 0))

/-- §3. BanLat's principal ideal considered with its order-unit norm. -/
def GaugeIdeal (u : X) := ↥(OrderIdeal.principalSubmodule u)

instance (u : X) : NormedAddCommGroup (GaugeIdeal u) := OrderIdeal.principalNormedAddCommGroup u

instance (u : X) : Lattice (GaugeIdeal u) := OrderIdeal.instLatticePrincipal u

instance (u : X) : IsOrderedAddMonoid (GaugeIdeal u) := OrderIdeal.instIsOrderedAddMonoidPrincipal u

instance (u : X) : NormedVectorLattice (GaugeIdeal u) := OrderIdeal.principalNormedVectorLattice u

/-- §3. The generator considered as an element of its ideal. -/
def gaugeUnit (u : X) : GaugeIdeal u := ⟨u, OrderIdeal.self_mem_principal u⟩

/-- §3. Bounded inclusion of the gauge-normed ideal into the ambient lattice. -/
def principalInclusion (u : X) : GaugeIdeal u →L[ℝ] X :=
  (show GaugeIdeal u →ₗ[ℝ] X from (OrderIdeal.principalSubmodule u).subtype).mkContinuous
    ‖u‖ (fun x => by
      change ‖x.val‖ ≤ ‖u‖ * OrderIdeal.gaugeNorm u x.val
      have h := OrderIdeal.abs_le_gaugeNorm_smul_abs u x.2
      have hg := OrderIdeal.gaugeNorm_nonneg u x.val
      calc ‖x.val‖ ≤ ‖OrderIdeal.gaugeNorm u x.val • |u|‖ := norm_le_norm_of_abs_le_abs
             (h.trans (le_abs_self _))
           _ = _ := by rw [norm_smul, Real.norm_of_nonneg hg, norm_abs_eq_norm, mul_comm])

/-- Proposition 3.1, proof. The gauge unit ball is exactly the order interval in the ambient space. -/
theorem principal_unitBall {u : X} (hu : 0 ≤ u) :
    principalInclusion u '' unitBall (GaugeIdeal u) = orderInterval u := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hg : OrderIdeal.gaugeNorm u z.val ≤ 1 := mem_closedBall_zero_iff.mp hz
    apply mem_interval_iff_abs_le.mpr
    change |z.val| ≤ u
    simpa [abs_of_nonneg hu] using (OrderIdeal.gaugeNorm_le_one_iff u z.2).mp hg
  · intro hx
    have ha : |x| ≤ |u| := (mem_interval_iff_abs_le.mp hx).trans (le_abs_self _)
    have hz : x ∈ OrderIdeal.principal u := OrderIdeal.mem_principal.mpr ⟨1, zero_le_one, by simpa using ha⟩
    exact ⟨⟨x, hz⟩, mem_closedBall_zero_iff.mpr ((OrderIdeal.gaugeNorm_le_one_iff u hz).mpr ha), rfl⟩

/-- Proposition 3.1, proof. The principal-ideal lattice isometry sends its generator to one. -/
theorem principalKakutani_unit {u : X} (hu : 0 < u) :
    letI := isUniformlyCompleteVectorLattice_of_banachLattice X
    OrderIdeal.principalKakutaniEquiv hu ⟨u, OrderIdeal.self_mem_principal u⟩ = 1 := by
  let := isUniformlyCompleteVectorLattice_of_banachLattice X
  let := OrderIdeal.principalNormedAddCommGroup u
  let := OrderIdeal.instLatticePrincipal u
  let := OrderIdeal.instIsOrderedAddMonoidPrincipal u
  let := OrderIdeal.principalAMSpaceWithUnit hu.le
    (IsUniformlyCompleteVectorLattice.complete_principal u hu)
  ext φ
  exact φ.map_unit

/-- §3. On the two gauge-normed ideals this form sends `(z,g)` to `g(Az)`. -/
def evaluationForm (A : X →L[ℝ] X) (u : X) (φ : StrongDual ℝ X) :
    RealBilinearForm (GaugeIdeal u) (GaugeIdeal φ) :=
  ((dualOperator (principalInclusion φ)).comp (ContinuousLinearMap.apply ℝ ℝ)).comp
    (A.comp (principalInclusion u))

/-- Proposition 3.1, proof. Restriction preserves positivity, domination and finite rank. -/
theorem evaluationForm_order_rank {A B F : X →L[ℝ] X} (hAB : Dominated A B) (hF : FiniteRank F)
    (u : X) (φ : StrongDual ℝ X) :
    (∀ z g, 0 ≤ principalInclusion u z → 0 ≤ principalInclusion φ g →
      0 ≤ evaluationForm A u φ z g ∧ evaluationForm A u φ z g ≤ evaluationForm B u φ z g) ∧
      FiniteRank (evaluationForm F u φ) := by
  refine ⟨?_, (hF.precomp (principalInclusion u)).postcomp _⟩
  intro z g hz hg
  exact ⟨StrongDual.apply_nonneg_of_nonneg hg (hAB.1 _ hz),
    StrongDual.apply_le_apply_of_nonneg hg (sub_nonneg.mp (hAB.2 _ hz))⟩

private theorem principalInclusion_norm_le (u : X) : ‖principalInclusion u‖ ≤ ‖u‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg u) _

/-- Proposition 3.1, proof. Order-unit norm bounds on the restricted forms. -/
theorem evaluationForm_bounds (B F : X →L[ℝ] X) (hB : ‖B‖ ≤ 1) (u : X) (φ : StrongDual ℝ X) :
    evaluationForm B u φ (gaugeUnit u) (gaugeUnit φ) = φ (B u) ∧
      φ (B u) ≤ ‖u‖ * ‖φ‖ ∧
      ‖evaluationForm B u φ - evaluationForm F u φ‖ ≤ ‖u‖ * ‖φ‖ * ‖B - F‖ := by
  have hu (z : GaugeIdeal u) : ‖principalInclusion u z‖ ≤ ‖u‖ * ‖z‖ :=
    ((principalInclusion u).le_opNorm z).trans (mul_le_mul_of_nonneg_right (principalInclusion_norm_le u) (norm_nonneg _))
  have hφ (g : GaugeIdeal φ) : ‖principalInclusion φ g‖ ≤ ‖φ‖ * ‖g‖ :=
    ((principalInclusion φ).le_opNorm g).trans (mul_le_mul_of_nonneg_right (principalInclusion_norm_le φ) (norm_nonneg _))
  refine ⟨rfl, ?_, ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun z g => ?_⟩
  · calc φ (B u) ≤ ‖φ‖ * ‖B u‖ := (le_abs_self _).trans (φ.le_opNorm _)
         _ ≤ ‖φ‖ * (1 * ‖u‖) := mul_le_mul_of_nonneg_left ((B.le_opNorm _).trans
           (mul_le_mul_of_nonneg_right hB (norm_nonneg _))) (norm_nonneg _)
         _ = _ := by ring
  · have he : (evaluationForm B u φ - evaluationForm F u φ) z g =
        principalInclusion φ g ((B-F) (principalInclusion u z)) :=
      (map_sub (principalInclusion φ g) (B (principalInclusion u z)) (F (principalInclusion u z))).symm
    rw [he]
    calc
      _ ≤ ‖principalInclusion φ g‖ * ‖(B-F) (principalInclusion u z)‖ := (principalInclusion φ g).le_opNorm _
      _ ≤ (‖φ‖ * ‖g‖) * (‖B-F‖ * (‖u‖ * ‖z‖)) :=
        mul_le_mul (hφ g) (((B-F).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hu z) (norm_nonneg _))) (norm_nonneg _) (by positivity)
      _ = _ := by ring

universe u

/-- A positive map from a continuous-function space parametrises a whole order interval. -/
private theorem interval_model {Y : Type u} [NormedAddCommGroup Y] [Lattice Y]
    [IsOrderedAddMonoid Y] [BanachLattice Y] (v : Y) (hv : 0 ≤ v) :
    ∃ (K : Type u) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
      (J : C(K, ℝ) →L[ℝ] Y), Positive J.toLinearMap ∧ J 1 = v ∧
        J '' unitBall C(K, ℝ) = orderInterval v ∧ ‖J‖ ≤ ‖v‖ := by
  rcases hv.eq_or_lt with rfl | hv'
  · refine ⟨PUnit, inferInstance, inferInstance, inferInstance, 0, ?_, ?_, ?_, ?_⟩
    · exact fun _ _ => le_rfl
    · rfl
    · simp [unitBall, orderInterval, Set.Nonempty.image_const]
    · exact (show ‖(0 : C(PUnit, ℝ) →L[ℝ] Y)‖ ≤ 0 from
        ContinuousLinearMap.opNorm_le_bound _ le_rfl (fun _ => by simp)).trans_eq (norm_zero : ‖(0:Y)‖ = 0).symm
  let := isUniformlyCompleteVectorLattice_of_banachLattice Y
  let : AMSpaceWithUnit (GaugeIdeal v) := OrderIdeal.principalAMSpaceWithUnit hv'.le
    (IsUniformlyCompleteVectorLattice.complete_principal v hv')
  let K := AMSpaceWithUnit.LatticeCharacter (GaugeIdeal v)
  let e : BanachLatEquiv (GaugeIdeal v) C(K, ℝ) := OrderIdeal.principalKakutaniEquiv hv'
  let j : C(K, ℝ) →L[ℝ] GaugeIdeal v := e.toContinuousLinearEquiv.symm.toContinuousLinearMap
  let J := (principalInclusion v).comp j
  have hn (f : C(K, ℝ)) : ‖j f‖ = ‖f‖ := e.toLinearIsometryEquiv.symm.norm_map f
  refine ⟨K, inferInstance, inferInstance, inferInstance, J, ?_, ?_, ?_, ?_⟩
  · intro f hf
    have h := e.symm.toOrderIso.monotone hf
    change (0 : GaugeIdeal v) ≤ e.symm f
    exact (show 0 = e.symm 0 from (e.symm.toLinearIsometryEquiv.map_zero).symm).le.trans h
  · have h1 := e.toLinearIsometryEquiv.symm_apply_eq.mpr (principalKakutani_unit hv').symm
    exact congrArg (fun z : GaugeIdeal v => principalInclusion v z) h1
  · rw [← principal_unitBall hv'.le]
    change (fun f => principalInclusion v (j f)) '' _ = _
    rw [← Set.image_image]
    congr 1
    ext z
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact mem_closedBall_zero_iff.mpr ((hn f).le.trans (mem_closedBall_zero_iff.mp hf))
    · intro hz
      exact ⟨e z, mem_closedBall_zero_iff.mpr ((e.toLinearIsometryEquiv.norm_map z).le.trans
        (mem_closedBall_zero_iff.mp hz)), e.toLinearIsometryEquiv.symm_apply_apply z⟩
  · apply J.opNorm_le_bound (norm_nonneg _)
    intro f
    calc ‖J f‖ ≤ ‖principalInclusion v‖ * ‖j f‖ := (principalInclusion v).le_opNorm _
         _ ≤ ‖v‖ * ‖f‖ := by rw [hn]; exact mul_le_mul_of_nonneg_right (principalInclusion_norm_le _) (norm_nonneg _)

private def pairingOn {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (J : U →L[ℝ] X) (D : V →L[ℝ] StrongDual ℝ X)
    (T : X →L[ℝ] X) : RealBilinearForm U V :=
  ((dualOperator D).comp (ContinuousLinearMap.apply ℝ ℝ)).comp (T.comp J)

private theorem pairingOn_norm_le {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (J : U →L[ℝ] X) (D : V →L[ℝ] StrongDual ℝ X)
    (T : X →L[ℝ] X) : ‖pairingOn J D T‖ ≤ ‖J‖ * ‖D‖ * ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity)
  intro x y
  calc
    ‖D y (T (J x))‖ ≤ ‖D y‖ * ‖T (J x)‖ := (D y).le_opNorm _
    _ ≤ (‖D‖ * ‖y‖) * (‖T‖ * (‖J‖ * ‖x‖)) :=
      mul_le_mul (D.le_opNorm _) ((T.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (J.le_opNorm _) (norm_nonneg T))) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem lift_interval_net {K L : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [TopologicalSpace L] [CompactSpace L] [T2Space L] {A : X →L[ℝ] X} {u : X} {φ : StrongDual ℝ X}
    (J : C(K,ℝ) →L[ℝ] X) (D : C(L,ℝ) →L[ℝ] StrongDual ℝ X)
    (hJball : J '' unitBall C(K,ℝ) = orderInterval u) (hDball : D '' unitBall C(L,ℝ) = orderInterval φ)
    (hφ : 0 ≤ φ) {r : ℝ≥0} (hnet : HasInternalNet r (pairingOn J D A '' unitBall C(K,ℝ))) :
    ∃ Z ⊆ orderInterval u, Z.Finite ∧ ∀ z ∈ orderInterval u, ∃ w ∈ Z,
      dualIntervalSeminorm φ hφ (A (z-w)) ≤ r := by
  classical
  let a := pairingOn J D A
  change HasInternalNet r (a '' unitBall C(K,ℝ)) at hnet
  obtain ⟨N,hNa,hN,hcover⟩ := hnet
  choose fc hfc heq using fun n : N => hNa n.2
  let Z := range fun n : N => J (fc n)
  have : Finite N := hN.to_subtype
  refine ⟨Z, ?_, finite_range _, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact hJball ▸ mem_image_of_mem J (hfc n)
  · intro z hz
    obtain ⟨f, hf, rfl⟩ := hJball.symm ▸ hz
    obtain ⟨v, hv⟩ := mem_iUnion.mp (hcover.subset_iUnion_closedBall (mem_image_of_mem a hf))
    obtain ⟨hvN, hd⟩ := mem_iUnion.mp hv
    let n : N := ⟨v,hvN⟩
    refine ⟨_, mem_range_self n, ?_⟩
    apply csSup_le ((nonempty_Icc.mpr ((neg_nonpos.mpr hφ).trans hφ)).image _)
    rintro _ ⟨g, hg, rfl⟩
    change g ∈ orderInterval φ at hg
    rw [← hDball] at hg
    obtain ⟨q, hq, rfl⟩ := hg
    have hdist : ‖a f - a (fc n)‖ ≤ (r:ℝ) := by
      change dist (a f) v ≤ (r:ℝ) at hd
      simpa only [heq n, dist_eq_norm] using hd
    have happ : D q (A (J f - J (fc n))) = (a f - a (fc n)) q := by
      change D q (A (J f - J (fc n))) = D q (A (J f)) - D q (A (J (fc n)))
      rw [map_sub, map_sub]
    change |D q (A (J f - J (fc n)))| ≤ (r:ℝ)
    rw [happ]
    exact ((a f - a (fc n)).le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp hq)).trans hdist)

private theorem compact_interval_net {A B : X →L[ℝ] X} (hAB : Dominated A B)
    (hcomp : IsCompactOperator (dualOperator B)) {u : X} {φ : StrongDual ℝ X}
    (hu : 0 ≤ u) (hφ : 0 ≤ φ) {r : ℝ≥0} (hr : 0 < r) :
    ∃ Z ⊆ orderInterval u, Z.Finite ∧ ∀ z ∈ orderInterval u, ∃ w ∈ Z,
      dualIntervalSeminorm φ hφ (A (z-w)) ≤ r := by
  obtain ⟨K, _, _, _, J, hJpos, _, hJball, _⟩ := interval_model u hu
  obtain ⟨L, _, _, _, D, hDpos, _, hDball, _⟩ := interval_model φ hφ
  let a := pairingOn J D A
  let b := pairingOn J D B
  have ha : PositiveForm a := fun f g hf hg =>
    StrongDual.apply_nonneg_of_nonneg (hDpos g hg) (hAB.1 _ (hJpos f hf))
  have hab : PositiveForm (b-a) := fun f g hf hg =>
    sub_nonneg.mpr (StrongDual.apply_le_apply_of_nonneg (hDpos g hg) (sub_nonneg.mp (hAB.2 _ (hJpos f hf))))
  have hb : IsCompactOperator b.flip := (hcomp.comp_clm D).clm_comp (dualOperator J)
  exact lift_interval_net J D hJball hDball hφ (bilinear_internalNet_of_compact_flip ha hab hb hr)

/-- Proposition 3.1, proof. Finite net on the order interval in the dual seminorm. -/
theorem interval_seminorm_net {A B F : X →L[ℝ] X} (hAB : Dominated A B)
    (hB : ‖B‖ ≤ 1) (hF : FiniteRank F) {u : X} {φ : StrongDual ℝ X} (hu : 0 ≤ u)
    (hφ : 0 ≤ φ) {t : ℝ} (ht : 2 * ‖u‖ * ‖φ‖ * Real.sqrt ‖B - F‖ < t) :
    ∃ Z ⊆ orderInterval u, Z.Finite ∧ ∀ z ∈ orderInterval u, ∃ w ∈ Z,
      dualIntervalSeminorm φ hφ (A (z - w)) ≤ t := by
  classical
  obtain ⟨K, _, _, _, J, hJpos, hJ1, hJball, hJn⟩ := interval_model u hu
  obtain ⟨L, _, _, _, D, hDpos, hD1, hDball, hDn⟩ := interval_model φ hφ
  let a := pairingOn J D A
  let b := pairingOn J D B
  let k := pairingOn J D F
  have ha : PositiveForm a := fun f g hf hg =>
    StrongDual.apply_nonneg_of_nonneg (hDpos g hg) (hAB.1 _ (hJpos f hf))
  have hab : PositiveForm (b-a) := fun f g hf hg =>
    sub_nonneg.mpr (StrongDual.apply_le_apply_of_nonneg (hDpos g hg) (sub_nonneg.mp (hAB.2 _ (hJpos f hf))))
  have hk : FiniteRank k := (hF.precomp J).postcomp _
  let M := ‖u‖ * ‖φ‖
  have hM : 0 ≤ M := mul_nonneg (norm_nonneg u) (norm_nonneg φ)
  have he : b-k = pairingOn J D (B-F) := by
    ext f g; exact (map_sub (D g) (B (J f)) (F (J f))).symm
  have hη : ‖b-k‖ ≤ M * ‖B-F‖ := by
    rw [he]
    exact (pairingOn_norm_le ..).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hJn hDn (norm_nonneg D) (norm_nonneg u)) (norm_nonneg (B-F)))
  have hb1 : b 1 1 ≤ M := by
    change D 1 (B (J 1)) ≤ M
    rw [hJ1, hD1]
    exact (evaluationForm_bounds B F hB u φ).2.1
  have hsqrt : Real.sqrt (b 1 1 * ‖b-k‖) ≤ M * Real.sqrt ‖B-F‖ := by
    calc _ ≤ Real.sqrt (M^2 * ‖B-F‖) := Real.sqrt_le_sqrt (by
           simpa [sq, mul_assoc] using mul_le_mul hb1 hη (norm_nonneg (b-k)) hM)
         _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hM]
  let r : NNReal := ⟨t, (show 0 ≤ 2 * ‖u‖ * ‖φ‖ * Real.sqrt ‖B-F‖ by positivity).trans ht.le⟩
  have hthr : 2 * Real.sqrt (b 1 1 * ‖b-k‖) < (r : ℝ) :=
    (mul_le_mul_of_nonneg_left hsqrt (by norm_num : (0:ℝ) ≤ 2)).trans_lt
      (show 2 * (M * Real.sqrt ‖B-F‖) < t by simpa [M, mul_assoc] using ht)
  exact lift_interval_net J D hJball hDball hφ (bilinear_internalNet ha hab hk hthr)

/-- Proposition 3.1, proof. After the third application the centres have the form `A²w`. -/
theorem cube_cover_centres {A B F : X →L[ℝ] X} (hAB : Dominated A B) (hB : ‖B‖ ≤ 1)
    (hrank : FiniteRank F) {u : X} {φ : StrongDual ℝ X} (hu : 0 ≤ u) (hφ : 0 ≤ φ)
    (hF : BoundsUnitBalls F u φ) {t : ℝ} (ht : 2 * ‖u‖ * ‖φ‖ * Real.sqrt ‖B - F‖ < t) :
    ∃ Z ⊆ orderInterval u, Z.Finite ∧ ∀ x ∈ unitBall X, ∃ w ∈ Z,
      ‖(A ^ 3) x - (A ^ 2) w‖ ≤ (1 + 2 * ‖u‖) * ‖B - F‖ + t := by
  obtain ⟨Z, hZu, hZfin, hZ⟩ := interval_seminorm_net hAB hB hrank hu hφ ht
  have hnorm := (dominated_dual_norm hAB).2.trans hB
  have hA (y : X) : ‖A y‖ ≤ ‖y‖ :=
    (A.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg y) hnorm)
  have hint := image_subset_interval_add_ball hAB hu hφ hF
  refine ⟨Z, hZu, hZfin, fun x hx => ?_⟩
  obtain ⟨z, hz, e, he, hsum⟩ := Set.mem_add.mp (hint.1 (mem_image_of_mem A hx))
  obtain ⟨w, hw, hnet⟩ := hZ z hz
  have hd : ‖A x - z‖ ≤ ‖B-F‖ := by simpa [← hsum] using mem_closedBall_zero_iff.mp he
  have hwz : ‖A (z-w)‖ ≤ 2 * ‖u‖ := (hA _).trans ((norm_sub_le ..).trans
    (by linarith [norm_le_of_mem_interval hz, norm_le_of_mem_interval (hZu hw)]))
  refine ⟨w, hw, ?_⟩
  calc
    ‖(A^3) x - (A^2) w‖ = ‖A (A (A x - z)) + A (A (z-w))‖ := by
      change ‖A (A (A x)) - A (A w)‖ = _
      simp [map_sub]
    _ ≤ _ := norm_add_le _ _
    _ ≤ ‖B-F‖ + (t + ‖B-F‖ * (2 * ‖u‖)) :=
      add_le_add ((hA _).trans ((hA _).trans hd)) ((norm_le_dualIntervalSeminorm hφ (norm_nonneg _) hint.2 _).trans
        (add_le_add hnet (mul_le_mul_of_nonneg_left hwz (norm_nonneg _))))
    _ = _ := by ring

/-- Proposition 3.1 (`prop:cube`, (3.1)). The cubic covering estimate. -/
theorem cube_noncompactness_le {A B F : X →L[ℝ] X} (hAB : Dominated A B) (hB : ‖B‖ ≤ 1)
    (hrank : FiniteRank F) {u : X} {φ : StrongDual ℝ X} (hu : 0 ≤ u) (hφ : 0 ≤ φ)
    (hF : BoundsUnitBalls F u φ) :
    noncompactness ((A ^ 3 : X →L[ℝ] X) '' unitBall X) ≤
      (1 + 2 * ‖u‖) * ‖B - F‖ + 2 * ‖u‖ * ‖φ‖ * Real.sqrt ‖B - F‖ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨Z, _, hZ, hc⟩ := cube_cover_centres hAB hB hrank hu hφ hF
    (lt_add_of_pos_right (2 * ‖u‖ * ‖φ‖ * Real.sqrt ‖B-F‖) hε)
  apply noncompactness_le_cover (N := (A ^ 2 : X →L[ℝ] X) '' Z) (by positivity) (hZ.image _)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨w, hw, hd⟩ := hc x hx
  exact ⟨_, mem_image_of_mem _ hw, by simpa [dist_eq_norm, add_assoc] using hd⟩

private theorem small_error_radius {ε K : ℝ} (hε : 0 < ε) (hK : 0 ≤ K) :
    ∃ r : ℝ≥0, 0 < r ∧ K * (r:ℝ) ≤ ε := by
  let r : ℝ≥0 := ⟨ε/(K+1), (div_pos hε (by linarith)).le⟩
  refine ⟨r, div_pos hε (by linarith), ?_⟩
  change K*(ε/(K+1)) ≤ ε
  rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
  nlinarith

/-- Aliprantis–Burkinshaw on the real part. Approximate the primal and adjoint
compact images separately, choosing the dual radius after the first order bound. -/
theorem compact_real_cube {A B : X →L[ℝ] X} (hAB : Dominated A B) (hB : IsCompactOperator B) :
    IsCompactOperator (A^3 : X →L[ℝ] X) := by
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall (A^3 : X →L[ℝ] X).toLinearMap zero_lt_one).mpr
  apply compact_closure_of_small_covers
  intro ε hε
  let t := ε/3
  have ht : 0 < t := div_pos hε (by norm_num)
  obtain ⟨r,hr,herr⟩ := small_error_radius (show 0 < (t:ℝ) from ht) (sq_nonneg ‖A‖)
  obtain ⟨N,_,hN,hn⟩ := Metric.exists_finite_isCover_of_isCompact_closure hr.ne'
    (hB.isCompact_closure_image_closedBall (f := B.toLinearMap) 1)
  obtain ⟨u,hu,hA⟩ := interval_of_dominated_cover hAB hN hn
  obtain ⟨s,hs,herr'⟩ := small_error_radius (show 0 < (t:ℝ) from ht)
    (show 0 ≤ 2*‖A‖*‖u‖ by positivity)
  have hc := compact_dualOperator hB
  obtain ⟨M,_,hM,hm⟩ := Metric.exists_finite_isCover_of_isCompact_closure hs.ne'
    (hc.isCompact_closure_image_closedBall (f := (dualOperator B).toLinearMap) 1)
  obtain ⟨φ,hφ,hA'⟩ := interval_of_dominated_cover (dominated_dual_norm hAB).1 hM hm
  obtain ⟨Z,hZu,hZ,hnets⟩ := compact_interval_net hAB hc hu hφ ht
  refine ⟨(A^2 : X →L[ℝ] X) '' Z,hZ.image _,Metric.IsCover.of_subset_iUnion_closedBall ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨z,hz,e,he,hze⟩ := Set.mem_add.mp (hA (mem_image_of_mem A hx))
  obtain ⟨w,hw,hnet⟩ := hnets z hz
  refine mem_iUnion.mpr ⟨(A^2) w,mem_iUnion.mpr ⟨mem_image_of_mem _ hw,?_⟩⟩
  have hax : ‖A x-z‖ ≤ (r:ℝ) := by simpa [← hze] using mem_closedBall_zero_iff.mp he
  have hfirst : ‖A (A (A x-z))‖ ≤ (t:ℝ) := by
    calc _ ≤ ‖A‖ * (‖A‖ * r) := (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left
           ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left hax (norm_nonneg A))) (norm_nonneg A))
         _ ≤ _ := by simpa [pow_two,mul_assoc] using herr
  have hzwn : ‖A (z-w)‖ ≤ 2*‖A‖*‖u‖ := (A.le_opNorm _).trans (by
    have hh := (norm_sub_le z w).trans (add_le_add (norm_le_of_mem_interval hz) (norm_le_of_mem_interval (hZu hw)))
    nlinarith [mul_le_mul_of_nonneg_left hh (norm_nonneg A)])
  have hsecond := (norm_le_dualIntervalSeminorm hφ s.2 hA' (A (z-w))).trans
    (add_le_add hnet (mul_le_mul_of_nonneg_left hzwn s.2))
  change ‖A (A (z-w))‖ ≤ (t:ℝ) + (s:ℝ) * (2*‖A‖*‖u‖) at hsecond
  change dist (A (A (A x))) (A (A w)) ≤ ε
  rw [dist_eq_norm]
  calc
    ‖A (A (A x)) - A (A w)‖ = ‖A (A (A x-z)) + A (A (z-w))‖ := by simp [map_sub]
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := by
      have ht3 : 3*(t:ℝ) = ε := by dsimp [t]; ring
      nlinarith only [hfirst,hsecond,herr',ht3]

end DominationRiesz
