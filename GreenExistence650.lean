import CompactSchauder
import GreenOperator650
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Bohner and Peterson, Theorem 6.50

The measure on pairs (s, σ(s)) allows joint continuity of the kernel on a compact
product while retaining the atoms of the original delta integral. The radius
estimate uses the exact row integral. Arzelà–Ascoli gives compact closure of
the image of the closed ball. The final theorem applies compact-image Schauder
and the Green fixed-point equivalence on the ambient scale.
-/

open scoped Classical
open Set MeasureTheory Filter Topology Metric
open TimeScale.Inequalities
namespace TimeScale.Inequalities.Green650
noncomputable section

/-- Geometry of the equation and solution intervals. -/
structure Window (T : TimeScale) where
  a : ℝ
  b : ℝ
  ha : a ∈ T
  hb : b ∈ T
  hab : a ≤ b
  had : a < T.σ (T.σ b)

variable {T : TimeScale} (W : Window T)
namespace Window
abbrev c := T.σ W.b
abbrev d := T.σ W.c
abbrev I := interval T W.a W.b
abbrev J := interval T W.a W.d
abbrev Z := W.I × W.J
instance : CompactSpace W.I := isCompact_iff_compactSpace.mp (isCompact_Icc.inter_left T.isClosed)
instance : CompactSpace W.J := isCompact_iff_compactSpace.mp (isCompact_Icc.inter_left T.isClosed)
def leftI : W.I := ⟨W.a, W.ha, le_rfl, W.hab⟩
def leftJ : W.J := ⟨W.a, W.ha, le_rfl, W.had.le⟩
def jump (s : W.I) : W.J :=
  ⟨T.σ s, T.sigma_mem s.property.1, s.property.2.1.trans (T.le_sigma _),
    (T.sigma_mono W.hb s.property.2.2).trans (T.le_sigma _)⟩

def sample (s : ℝ) : W.Z := if h : s ∈ W.I then (⟨s,h⟩, W.jump ⟨s,h⟩) else (W.leftI,W.leftJ)

theorem sample_measurable : Measurable W.sample := by
  classical
  have hI : MeasurableSet W.I := (T.isClosed.inter isClosed_Icc).measurableSet
  have hσ := T.isRdContinuous_sigma.measurable_indicator
  have e₁ : (fun s ↦ ((W.sample s).1 : ℝ)) = W.I.piecewise id (fun _ ↦ W.a) := by
    funext s
    by_cases hs : s ∈ W.I
    · simp only [sample, dite_eq_left hs, Set.piecewise, ite_eq_left hs, id_eq]
    · simp only [sample, dite_eq_right hs, leftI, Set.piecewise, ite_eq_right hs]
  have e₂ : (fun s ↦ ((W.sample s).2 : ℝ)) = W.I.piecewise ((T : Set ℝ).indicator T.σ) (fun _ ↦ W.a) := by
    funext s
    by_cases hs : s ∈ W.I
    · simp only [sample, dite_eq_left hs, jump, Set.piecewise, ite_eq_left hs, indicator_of_mem hs.1]
    · simp only [sample, dite_eq_right hs, leftJ, Set.piecewise, ite_eq_right hs]
  have h₁ : Measurable (fun s ↦ ((W.sample s).1 : ℝ)) := e₁ ▸ measurable_id.piecewise hI measurable_const
  have h₂ : Measurable (fun s ↦ ((W.sample s).2 : ℝ)) := e₂ ▸ hσ.piecewise hI measurable_const
  exact Measurable.prodMk (h₁.subtype_mk (h := fun s ↦ (W.sample s).1.property))
    (h₂.subtype_mk (h := fun s ↦ (W.sample s).2.property))

def measure := (T.deltaMeasure.restrict (Ico W.a W.c)).map W.sample
instance : IsFiniteMeasure W.measure := by
  let _ : IsFiniteMeasure (T.deltaMeasure.restrict (Ico W.a W.c)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact T.deltaMeasure_Ico_lt_top W.ha (T.sigma_mem W.hb)⟩
  unfold measure
  infer_instance

theorem sample_ae : ∀ᵐ s ∂(T.deltaMeasure.restrict (Ico W.a W.c)), s ∈ W.I := by
  filter_upwards [ae_restrict_of_ae T.ae_mem_deltaMeasure, ae_restrict_mem (measurableSet_Ico (α := ℝ) (a := W.a) (b := W.c))] with s ht hs
  exact ⟨ht,hs.1,le_of_not_gt (fun h ↦ T.not_mem_of_lt_of_lt_sigma h hs.2 ht)⟩

/-- A continuous two-variable form agreeing with BP 4.76 on the sampled graph. -/
def K (t : W.J) (p : W.Z) : ℝ :=
  max ((t:ℝ)-(p.2:ℝ)) 0 - ((t:ℝ)-W.a)*(W.d-(p.2:ℝ))/(W.d-W.a)

theorem K_cont : Continuous (Function.uncurry W.K) := by unfold K Function.uncurry; fun_prop

theorem K_sample (t : W.J) {s : ℝ} (hs : s ∈ W.I) :
    W.K t (W.sample s) = kernel T W.a W.d t s := by
  simp only [K, sample, dite_eq_left hs, jump, kernel]
  have hden := sub_ne_zero.mpr W.had.ne'
  split_ifs with h
  · rw [max_eq_right (sub_nonpos.mpr (h.trans (T.le_sigma s)))]
    ring
  · rw [max_eq_left (sub_nonneg.mpr (T.sigma_le_of_lt t.property.1 (lt_of_not_ge h)))]
    field_simp
    ring

def lift (x : C(W.J,ℝ)) (t : ℝ) := if h : t ∈ W.J then x ⟨t,h⟩ else 0

theorem lift_cont (x : C(W.J,ℝ)) : ContinuousOn (W.lift x) W.J := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert x.continuous using 1
  ext t
  simp [Set.domRestrict,lift]

def affine (A B : ℝ) (t : W.J) := A + ((B-A)/(W.d-W.a))*((t:ℝ)-W.a)

def value (A B : ℝ) (f : ℝ → ℝ → ℝ) (x : C(W.J,ℝ)) (t : W.J) :=
  W.affine A B t + ∫ p, W.K t p * f p.1 (x p.2) ∂W.measure

theorem f_cont {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (W.I ×ˢ univ)) :
    Continuous (fun p : W.I × ℝ ↦ f p.1 p.2) :=
  hf.comp_continuous (f := fun p : W.I × ℝ ↦ ((p.1:ℝ),p.2)) (by fun_prop) (fun p ↦ ⟨p.1.property,trivial⟩)

theorem value_eq {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (W.I ×ˢ univ))
    (A B : ℝ) (x : C(W.J,ℝ)) (t : W.J) :
    W.value A B f x t = operator T W.a W.b A B f (W.lift x) t := by
  have hF : Continuous (fun p : W.Z ↦ f p.1 (x p.2)) :=
    (W.f_cont hf).comp (continuous_fst.prodMk (x.continuous.comp continuous_snd))
  have hi : Continuous (fun p : W.Z ↦ W.K t p * f p.1 (x p.2)) :=
    (W.K_cont.comp (continuous_const.prodMk continuous_id)).mul hF
  unfold value operator affine measure
  dsimp only
  rw [integral_map W.sample_measurable.aemeasurable
    hi.aestronglyMeasurable,
    T.deltaIntegral_of_le _ (W.hab.trans (T.le_sigma _))]
  congr 1
  apply integral_congr_ae
  filter_upwards [W.sample_ae] with s hs
  rw [W.K_sample t hs]
  have hs' : T.σ s ∈ W.J := (W.jump ⟨s,hs⟩).property
  simp only [sample, dite_eq_left hs, lift, dite_eq_left hs',jump]

/-- A pointwise majorant suffices, including the maximum D used by BP. -/
theorem mass_eq (t : W.J) :
    (∫ p, |W.K t p| ∂W.measure) = T.deltaIntegral (fun s ↦ |kernel T W.a W.d t s|) W.a W.c := by
  have hi : Continuous (fun p : W.Z ↦ |W.K t p|) := (W.K_cont.comp (continuous_const.prodMk continuous_id)).abs
  unfold measure
  rw [integral_map W.sample_measurable.aemeasurable
    hi.aestronglyMeasurable,
    T.deltaIntegral_of_le _ (W.hab.trans (T.le_sigma _))]
  apply integral_congr_ae
  filter_upwards [W.sample_ae] with s hs using congrArg abs (W.K_sample t hs)

theorem invariant {A B M Q D : ℝ} {f : ℝ → ℝ → ℝ} (x : C(W.J,ℝ)) (t : W.J)
    (hM : max |A| |B| < M) (hQ : 0 < Q) (hDQ : D ≤ M/Q)
    (hD : ∀ t : W.J, T.deltaIntegral (fun s ↦ |kernel T W.a W.d t s|) W.a W.c ≤ D)
    (hbnd : ∀ s ∈ W.I, ∀ u : ℝ, |u| ≤ 2*M → |f s u| ≤ Q) (hx : ‖x‖ ≤ 2*M) :
    |W.value A B f x t| ≤ 2*M := by
  have hA := (le_max_left |A| |B|).trans hM.le
  have hB := (le_max_right |A| |B|).trans hM.le
  let r := ((t:ℝ)-W.a)/(W.d-W.a)
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr t.property.2.1) (sub_nonneg.mpr W.had.le)
  have hr' : r ≤ 1 := (div_le_one (sub_pos.mpr W.had)).mpr (by linarith [t.property.2.2])
  have haff : |W.affine A B t| ≤ M := by
    have he : W.affine A B t = (1-r)*A + r*B := by unfold affine r; ring
    rw [he]
    calc _ ≤ |(1-r)*A| + |r*B| := abs_add_le _ _
         _ ≤ M := by rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hr'), abs_of_nonneg hr]; nlinarith [mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hr'),mul_le_mul_of_nonneg_left hB hr]
  have hk : Continuous (fun p ↦ |W.K t p|) := (W.K_cont.comp (continuous_const.prodMk continuous_id)).abs
  have hi : |∫ p, W.K t p * f p.1 (x p.2) ∂W.measure| ≤ ∫ p, Q * |W.K t p| ∂W.measure := by
    have hi' : Integrable (fun p ↦ Q * |W.K t p|) W.measure := ((continuous_const (y := Q)).mul hk).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le hi'
    apply Eventually.of_forall
    intro p
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbnd _ p.1.property _ ((x.norm_coe_le_norm p.2).trans hx)) (abs_nonneg _)
  rw [integral_const_mul, W.mass_eq] at hi
  exact (abs_add_le _ _).trans (by linarith [haff,hi,mul_le_mul_of_nonneg_left (hD t) hQ.le,(le_div_iff₀ hQ).mp hDQ, mul_comm D Q])
/-- Integration on the compact space of (time, shifted time) pairs. -/
def L : C(W.Z,ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ ∫ p, h p ∂W.measure
      map_add' := fun h k ↦ integral_add
        (h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (k.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun r h ↦ integral_const_mul r _ }
    (W.measure.real univ) (fun h ↦ by
      simpa [mul_comm] using norm_integral_le_of_norm_le_const (μ := W.measure)
        (Eventually.of_forall h.norm_coe_le_norm))

def sectionK (t : W.J) : C(W.Z,ℝ) :=
  ⟨W.K t, W.K_cont.comp (continuous_const.prodMk continuous_id)⟩

theorem sectionK_cont : Continuous W.sectionK :=
  ContinuousMap.continuous_of_continuous_uncurry _ W.K_cont

variable {f : ℝ → ℝ → ℝ}
variable (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (W.I ×ˢ univ))

def nonlinear (x : C(W.J,ℝ)) : C(W.Z,ℝ) :=
  ⟨_, (W.f_cont hf).comp (continuous_fst.prodMk (x.continuous.comp continuous_snd))⟩

theorem nonlinear_cont : Continuous (W.nonlinear hf) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (W.f_cont hf).comp (show Continuous (fun p : C(W.J,ℝ) × W.Z ↦ (p.2.1, p.1 p.2.2)) by fun_prop)

variable (A B : ℝ)
theorem affine_cont : Continuous (W.affine A B) := by unfold affine; fun_prop

def greenMap (x : C(W.J,ℝ)) : C(W.J,ℝ) :=
  ⟨W.value A B f x, (W.affine_cont A B).add (W.L.continuous.comp (W.sectionK_cont.mul (continuous_const (y := W.nonlinear hf x))))⟩

theorem greenMap_cont : Continuous (W.greenMap hf A B) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact ((W.affine_cont A B).comp continuous_snd).add (W.L.continuous.comp
    ((W.sectionK_cont.comp continuous_snd).mul ((W.nonlinear_cont hf).comp continuous_fst)))

variable {A B}
theorem maps_ball {M Q D : ℝ}
    (hM : max |A| |B| < M) (hQ : 0 < Q) (hDQ : D ≤ M/Q)
    (hD : ∀ t : W.J, T.deltaIntegral (fun s ↦ |kernel T W.a W.d t s|) W.a W.c ≤ D)
    (hbnd : ∀ s ∈ W.I, ∀ u : ℝ, |u| ≤ 2*M → |f s u| ≤ Q) :
    MapsTo (W.greenMap hf A B) (closedBall 0 (2*M)) (closedBall 0 (2*M)) := by
  intro x hx
  rw [mem_closedBall_zero_iff] at hx ⊢
  apply (ContinuousMap.norm_le _ (by linarith [(abs_nonneg A).trans (le_max_left |A| |B|)] : 0 ≤ 2*M)).mpr
  intro t
  exact W.invariant x t hM hQ hDQ hD hbnd hx

theorem compact_image {M Q : ℝ} (hQ : 0 ≤ Q)
    (hbnd : ∀ s ∈ W.I, ∀ u : ℝ, |u| ≤ 2*M → |f s u| ≤ Q)
    (hmap : MapsTo (W.greenMap hf A B) (closedBall 0 (2*M)) (closedBall 0 (2*M))) :
    IsCompact (closure ((W.greenMap hf A B) '' closedBall 0 (2*M))) := by
  let S := (W.greenMap hf A B) '' closedBall 0 (2*M)
  let e := (ContinuousMap.isometryEquivBoundedOfCompact W.J ℝ).toHomeomorph
  have H : IsCompact (closure (e '' S)) := by
    apply BoundedContinuousFunction.arzela_ascoli (Icc (-(2*M)) (2*M)) isCompact_Icc
    · rintro _ t ⟨_, ⟨x,hx,rfl⟩,rfl⟩
      exact abs_le.mp (((W.greenMap hf A B x).norm_coe_le_norm t).trans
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
      have hn : ‖W.nonlinear hf x‖ ≤ Q := (ContinuousMap.norm_le _ hQ).mpr (fun p ↦
        hbnd _ p.1.property _ ((x.norm_coe_le_norm p.2).trans (mem_closedBall_zero_iff.mp hx)))
      apply lt_of_le_of_lt _ hv
      change dist (W.affine A B t + W.L (W.sectionK t * W.nonlinear hf x))
        (W.affine A B v + W.L (W.sectionK v * W.nonlinear hf x)) ≤ _
      refine (dist_add_add_le _ _ _ _).trans (add_le_add_right ?_ _)
      rw [dist_eq_norm, ← map_sub, ← sub_mul, dist_eq_norm]
      exact (W.L.le_opNorm _).trans (by
        calc _ ≤ ‖W.L‖ * (‖W.sectionK t - W.sectionK v‖ * ‖W.nonlinear hf x‖) :=
                  mul_le_mul_of_nonneg_left (norm_mul_le _ _) W.L.opNorm_nonneg
             _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hn (mul_nonneg W.L.opNorm_nonneg (norm_nonneg _)))
  rw [← e.image_closure] at H
  exact e.isCompact_image.mp H

/-- The row integral of the absolute Dirichlet kernel. -/
def rowMass (t : W.J) :=
  T.deltaIntegral (fun s ↦ |kernel T W.a W.d t s|) W.a W.c

theorem rowMass_cont : Continuous W.rowMass := by
  let k (t : W.J) : C(W.Z,ℝ) :=
    ⟨fun p ↦ |W.K t p|, (W.K_cont.comp (continuous_const.prodMk continuous_id)).abs⟩
  have hc : Continuous k := ContinuousMap.continuous_of_continuous_uncurry _ W.K_cont.abs
  have he : W.rowMass = fun t ↦ W.L (k t) := funext fun t ↦ (W.mass_eq t).symm
  rw [he]
  exact W.L.continuous.comp hc

/-- The maximum D of BP 6.50. -/
def D := sSup (range W.rowMass)

theorem D_attained : ∃ t : W.J, W.rowMass t = W.D ∧ ∀ u, W.rowMass u ≤ W.D := by
  obtain ⟨t,_,ht⟩ := isCompact_univ.exists_isMaxOn (⟨W.leftJ,mem_univ _⟩ : (univ : Set W.J).Nonempty)
    W.rowMass_cont.continuousOn
  have hm : IsGreatest (range W.rowMass) (W.rowMass t) :=
    ⟨mem_range_self _, fun _ ⟨u,hu⟩ ↦ hu ▸ ht (mem_univ u)⟩
  exact ⟨t,hm.csSup_eq.symm,fun u ↦ (ht (mem_univ u)).trans_eq hm.csSup_eq.symm⟩

include hf in
theorem theorem650 {M Q : ℝ} (hM : max |A| |B| < M) (hQ : 0 < Q) (hDQ : W.D ≤ M/Q)
    (hbnd : ∀ s ∈ W.I, ∀ u : ℝ, |u| ≤ 2*M → |f s u| ≤ Q) :
    ∃ y v w, IsBVPSolution T f W.a W.b A B y v w ∧ ∀ t ∈ W.J, |y t| ≤ 2*M := by
  have hm : 0 ≤ M := ((abs_nonneg A).trans (le_max_left _ _)).trans hM.le
  have hD := W.D_attained.choose_spec.2
  have hmap := W.maps_ball hf hM hQ hDQ hD hbnd
  obtain ⟨x,hx,hfixed⟩ := CompactSchauder.fixed_point isClosed_closedBall (convex_closedBall 0 (2*M))
    ⟨0, mem_closedBall_self (by linarith)⟩ (W.greenMap_cont hf A B).continuousOn hmap
    (W.compact_image hf hQ.le hbnd hmap)
  have H := operator_iff_ambient W.ha W.hb W.hab W.had hf (W.lift_cont x) (A := A) (B := B)
  obtain ⟨y,v,w,hy,he⟩ := H.mp (by
    intro t ht
    calc W.lift x t = x ⟨t,ht⟩ := dite_eq_left ht
         _ = (W.greenMap hf A B x) ⟨t,ht⟩ := DFunLike.congr_fun hfixed.symm _
         _ = W.value A B f x ⟨t,ht⟩ := rfl
         _ = _ := W.value_eq hf A B x ⟨t,ht⟩)
  refine ⟨y,v,w,hy,fun t ht ↦ ?_⟩
  rw [← he ht]
  simpa [lift,ht] using (x.norm_coe_le_norm ⟨t,ht⟩).trans (mem_closedBall_zero_iff.mp hx)

#print axioms theorem650

end Window
end
end TimeScale.Inequalities.Green650
