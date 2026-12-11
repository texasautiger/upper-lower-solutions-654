import GreenExistence650

open Set Filter MeasureTheory Topology Metric
open scoped Classical
namespace TimeScale.Inequalities.Green650.Window
noncomputable section
variable {T : TimeScale} (W : Window T)

/-- Green operator for a continuous assignment of forcing on pairs (s,r).
The measure in L samples r = σ(s). -/
def graphMap (N : C(W.J,ℝ) → C(W.Z,ℝ)) (_hN : Continuous N) (A B : ℝ)
    (x : C(W.J,ℝ)) : C(W.J,ℝ) :=
  ⟨fun t ↦ W.affine A B t + W.L (W.sectionK t * N x),
   (W.affine_cont A B).add (W.L.continuous.comp (W.sectionK_cont.mul continuous_const))⟩

variable {N : C(W.J,ℝ) → C(W.Z,ℝ)} (hN : Continuous N) (A B : ℝ)
theorem graphMap_cont : Continuous (W.graphMap N hN A B) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact ((W.affine_cont A B).comp continuous_snd).add (W.L.continuous.comp
    ((W.sectionK_cont.comp continuous_snd).mul (hN.comp continuous_fst)))

private theorem graph_compact {R Q : ℝ} (bound : ∀ x, ‖N x‖ ≤ Q)
    (hmap : MapsTo (W.graphMap N hN A B) (closedBall 0 R) (closedBall 0 R)) :
    IsCompact (closure (W.graphMap N hN A B '' closedBall 0 R)) := by
  let S := (W.graphMap N hN A B) '' closedBall 0 (R)
  let e := (ContinuousMap.isometryEquivBoundedOfCompact W.J ℝ).toHomeomorph
  have H : IsCompact (closure (e '' S)) := by
    apply BoundedContinuousFunction.arzela_ascoli (Icc (-(R)) (R)) isCompact_Icc
    · rintro _ t ⟨_, ⟨x,hx,rfl⟩,rfl⟩
      exact abs_le.mp (((W.graphMap N hN A B x).norm_coe_le_norm t).trans
        (mem_closedBall_zero_iff.mp (hmap hx)))
    · intro t
      rw [Metric.equicontinuousAt_iff_right]
      intro ε hε
      have hc : Continuous (fun v ↦ dist (W.affine A B t) (W.affine A B v) +
          ‖W.L‖ * dist (W.sectionK t) (W.sectionK v) * Q) :=
        (continuous_const.dist (W.affine_cont A B)).add
          ((continuous_const.mul (continuous_const.dist W.sectionK_cont)).mul continuous_const)
      have he := (hc.continuousAt (x := t)).eventually_lt (show ContinuousAt (fun _ : W.J ↦ ε) t from continuousAt_const) (by simpa)
      filter_upwards [he] with v hv
      rintro ⟨_, _, ⟨x,hx,rfl⟩, rfl⟩
      have hn := bound x
      apply lt_of_le_of_lt _ hv
      change dist (W.affine A B t + W.L (W.sectionK t * N x))
        (W.affine A B v + W.L (W.sectionK v * N x)) ≤ _
      refine (dist_add_add_le _ _ _ _).trans (add_le_add_right ?_ _)
      rw [dist_eq_norm, ← map_sub, ← sub_mul, dist_eq_norm]
      exact (W.L.le_opNorm _).trans (by
        calc _ ≤ ‖W.L‖ * (‖W.sectionK t - W.sectionK v‖ * ‖N x‖) :=
                  mul_le_mul_of_nonneg_left (norm_mul_le _ _) W.L.opNorm_nonneg
             _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hn (mul_nonneg W.L.opNorm_nonneg (norm_nonneg _)))
  rw [← e.image_closure] at H
  exact e.isCompact_image.mp H


theorem graph_fixed {Q : ℝ} (hQ : 0 ≤ Q) (bound : ∀ x, ‖N x‖ ≤ Q) :
    ∃ x, W.graphMap N hN A B x = x := by
  let z : C(W.J,ℝ) := ⟨_,W.affine_cont A B⟩
  let k : C(W.J,C(W.Z,ℝ)) := ⟨_,W.sectionK_cont⟩
  let R := ‖z‖ + ‖W.L‖ * (‖k‖ * Q)
  have hR : 0 ≤ R := add_nonneg (norm_nonneg z) (mul_nonneg W.L.opNorm_nonneg (mul_nonneg (norm_nonneg k) hQ))
  have hm : MapsTo (W.graphMap N hN A B) (closedBall 0 R) (closedBall 0 R) := by
    intro x _
    apply mem_closedBall_zero_iff.mpr
    apply (ContinuousMap.norm_le _ hR).mpr
    intro t
    refine (norm_add_le _ _).trans (add_le_add (z.norm_coe_le_norm t) ?_)
    exact (W.L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((norm_mul_le _ _).trans (mul_le_mul (k.norm_coe_le_norm t) (bound x) (norm_nonneg (N x)) (norm_nonneg k))) W.L.opNorm_nonneg)
  obtain ⟨x,_,hx⟩ := CompactSchauder.fixed_point isClosed_closedBall (convex_closedBall 0 R)
    ⟨0,mem_closedBall_self hR⟩ (W.graphMap_cont hN A B).continuousOn hm (W.graph_compact hN A B bound hm)
  exact ⟨x,hx⟩

private def clip (a b t : ℝ) := max a (min b t)
private theorem clip_mem {a b t : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) (ht : t ∈ T) :
    clip a b t ∈ interval T a b := by
  refine ⟨?_,le_max_left _ _,max_le hab (min_le_left _ _)⟩
  unfold clip
  rcases le_total b t with h | h
  · simpa [min_eq_left h,max_eq_right hab] using hb
  · rw [min_eq_right h]
    rcases le_total a t with e | e
    · simpa [max_eq_right e] using ht
    · simpa [max_eq_left e] using ha

private def coord {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) (s : ℝ) :
    interval T a b :=
  if h : s ∈ T then ⟨_,clip_mem ha hb hab h⟩ else ⟨a,ha,le_rfl,hab⟩
private theorem coord_cont {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) :
    ContinuousOn (coord ha hb hab) (T : Set ℝ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous (fun t : (T : Set ℝ) ↦ clip a b t) :=
    continuous_const.max (continuous_const.min continuous_subtype_val)
  convert hc.subtype_mk (fun t ↦ clip_mem ha hb hab t.property) using 1
  ext t
  simp [Set.domRestrict, coord]
private theorem coord_eq {a b s : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b)
    (hs : s ∈ interval T a b) : coord ha hb hab s = ⟨s,hs⟩ := by
  ext
  unfold coord
  split_ifs with h
  · exact (show clip a b s = s by simp [clip,min_eq_right hs.2.2,max_eq_right hs.2.1])
  · exact False.elim (h hs.1)

/-- Extend a continuous function on the compact product to rd-continuous
forcing on the ambient scale, retaining the shifted values on the window. -/
theorem extend_graph (h : C(W.Z,ℝ)) :
    ∃ g, T.IsRdContinuous g ∧ ∀ s : W.I, g s = h (s,W.jump s) := by
  let l := coord W.ha W.hb W.hab
  let r := coord W.ha (T.sigma_mem (T.sigma_mem W.hb)) W.had.le
  let v := T.sigmaComp r
  have hl := IsRdContinuous.of_continuousOn (coord_cont W.ha W.hb W.hab)
  have hr := (IsRdContinuous.of_continuousOn (coord_cont W.ha (T.sigma_mem (T.sigma_mem W.hb)) W.had.le)).sigmaComp
  have hp : T.IsRdContinuous (fun t ↦ (l t,v t)) := by
    constructor
    · intro t ht he
      exact (hl.continuousWithinAt_of_sigma_eq t ht he).prodMk (hr.continuousWithinAt_of_sigma_eq t ht he)
    · intro t ht
      obtain ⟨i,hi⟩ := hl.exists_left_limit t ht
      obtain ⟨j,hj⟩ := hr.exists_left_limit t ht
      exact ⟨(i,j),hi.prodMk_nhds hj⟩
  refine ⟨_,hp.comp_continuous h.continuous,fun s ↦ ?_⟩
  have h₁ : l s = s := coord_eq W.ha W.hb W.hab s.property
  have h₂ : v s = W.jump s := coord_eq W.ha (T.sigma_mem (T.sigma_mem W.hb)) W.had.le (W.jump s).property
  change h (l s,v s) = _
  rw [h₁,h₂]

/-- Identify a fixed point with the ambient twice-integrated representative. -/
theorem graph_ambient {x : C(W.J,ℝ)} (hx : W.graphMap N hN A B x = x) :
    ∃ y v w, IsC2rd T y v w ∧ y W.a = A ∧ y W.d = B ∧
      (∀ t : W.J, y t = x t) ∧ ∀ s : W.I, w s = N x (s,W.jump s) := by
  obtain ⟨g,hg,he⟩ := W.extend_graph (N x)
  have H := frozen (A := A) (B := B) W.ha W.had hg
  refine ⟨_,_,g,H.toIsC2rd,H.left,H.right,?_,he⟩
  intro t
  refine Eq.trans ?_ (DFunLike.congr_fun hx t)
  rw [green_eq_kernel W.ha W.hb W.hab W.had hg t.property]
  change W.affine A B t + _ = W.affine A B t + ∫ p, W.K t p * N x p ∂W.measure
  congr 1
  have hc : Continuous (fun p ↦ W.K t p * N x p) :=
    (W.K_cont.comp (continuous_const.prodMk continuous_id)).mul (N x).continuous
  unfold measure
  rw [integral_map W.sample_measurable.aemeasurable hc.aestronglyMeasurable,
    T.deltaIntegral_of_le _ (W.hab.trans (T.le_sigma _))]
  apply integral_congr_ae
  filter_upwards [W.sample_ae] with s hs
  rw [W.K_sample t hs,he ⟨s,hs⟩]
  simp only [sample,dite_eq_left hs]

end
end TimeScale.Inequalities.Green650.Window
