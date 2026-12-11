import ShiftedMaximum
import TwoTimeGreen

/-! BP Theorem 6.54 on the ambient time scale of the Green window. -/
open Set Topology
namespace TimeScale.Inequalities.Green650.Window
noncomputable section
variable {T : TimeScale} (W : Window T)

private def trap (l u v : ℝ) := max l (min u v)
private def penalty (v : ℝ) := max (-1) (min 1 v)

private theorem penalty_abs (v : ℝ) : |penalty v| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
private theorem penalty_pos {v : ℝ} (hv : 0 < v) : 0 < penalty v :=
  lt_of_lt_of_le (lt_min (by norm_num) hv) (le_max_right _ _)
private theorem penalty_neg {v : ℝ} (hv : v < 0) : penalty v < 0 :=
  max_lt (by norm_num) ((min_le_right _ _).trans_lt hv)

private theorem regular_sub {y v w z p q : ℝ → ℝ} (hy : IsC2rd T y v w) (hz : IsC2rd T z p q) :
    IsC2rd T (fun s ↦ y s - z s) (fun s ↦ v s - p s) (fun s ↦ w s - q s) :=
  ⟨fun t ht ↦ (hy.hasDeltaDerivAt t ht).sub (hz.hasDeltaDerivAt t ht),
   fun t ht ↦ (hy.hasDeltaDerivAt_deriv t ht).sub (hz.hasDeltaDerivAt_deriv t ht),
   hy.rdContinuous.sub hz.rdContinuous⟩

/-- Ordered ambient lower and upper solutions bracketing both boundary values
yield an ambient solution trapped on the entire closed solution interval. -/
theorem theorem654 {f : ℝ → ℝ → ℝ} {A B : ℝ} {α α' α'' β β' β'' : ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (W.I ×ˢ univ))
    (hl : IsLowerSolution T f W.a W.b α α' α'')
    (hu : IsUpperSolution T f W.a W.b β β' β'')
    (hord : ∀ t ∈ W.J, α t ≤ β t)
    (ha : α W.a ≤ A ∧ A ≤ β W.a) (hd : α W.d ≤ B ∧ B ≤ β W.d) :
    ∃ y v w, IsBVPSolution T f W.a W.b A B y v w ∧
      ∀ t ∈ W.J, α t ≤ y t ∧ y t ≤ β t := by
  let l : C(W.J,ℝ) := ⟨fun t ↦ α t,
    (T.continuousOn_of_hasDeltaDerivAt hl.1.hasDeltaDerivAt).comp_continuous
      continuous_subtype_val (fun t ↦ t.property.1)⟩
  let u : C(W.J,ℝ) := ⟨fun t ↦ β t,
    (T.continuousOn_of_hasDeltaDerivAt hu.1.hasDeltaDerivAt).comp_continuous
      continuous_subtype_val (fun t ↦ t.property.1)⟩
  let P (p : W.Z × ℝ) := trap (l p.1.2) (u p.1.2) p.2
  have hP : Continuous P := by unfold P trap; fun_prop
  let H (p : W.Z × ℝ) := f p.1.1 (P p) + penalty (p.2 - P p)
  have hH : Continuous H := by
    change Continuous (fun p : W.Z × ℝ ↦ f p.1.1 (P p) + penalty (p.2 - P p))
    refine Continuous.add (f := fun p : W.Z × ℝ ↦ f p.1.1 (P p)) (g := fun p ↦ penalty (p.2 - P p)) ?_ ?_
    · exact (W.f_cont hf).comp ((continuous_fst.comp continuous_fst).prodMk hP)
    · unfold penalty
      exact continuous_const.max (continuous_const.min (continuous_snd.sub hP))
  let N (x : C(W.J,ℝ)) : C(W.Z,ℝ) :=
    ⟨fun p ↦ H (p,x p.2),hH.comp (continuous_id.prodMk (x.continuous.comp continuous_snd))⟩
  have hN : Continuous N := ContinuousMap.continuous_of_continuous_uncurry _
    (hH.comp (show Continuous (fun p : C(W.J,ℝ) × W.Z ↦ (p.2,p.1 p.2.2)) by fun_prop))
  let U := ‖l‖ + ‖u‖
  let S := W.I ×ˢ Icc (-U) U
  have hS : IsCompact S := (isCompact_Icc.inter_left T.isClosed).prod isCompact_Icc
  have hsub : S ⊆ W.I ×ˢ univ := fun p hp ↦ ⟨hp.1,trivial⟩
  obtain ⟨C,hC⟩ := hS.bddAbove_image ((hf.mono hsub).abs)
  have bound (x : C(W.J,ℝ)) : ‖N x‖ ≤ |C|+1 := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro p
    have hle : l p.2 ≤ u p.2 := hord _ p.2.property
    have h1 : -U ≤ l p.2 := by
      have := (abs_le.mp (l.norm_coe_le_norm p.2)).1
      dsimp [U]; linarith [norm_nonneg u]
    have h2 : u p.2 ≤ U := by
      have := (abs_le.mp (u.norm_coe_le_norm p.2)).2
      dsimp [U]; linarith [norm_nonneg l]
    have hm : ((p.1:ℝ),P (p,x p.2)) ∈ S :=
      ⟨p.1.property,h1.trans (le_max_left _ _),(max_le hle (min_le_left _ _)).trans h2⟩
    exact (abs_add_le _ _).trans (add_le_add ((hC (mem_image_of_mem _ hm)).trans (le_abs_self _))
      (penalty_abs _))
  obtain ⟨x,hx⟩ := W.graph_fixed hN A B (by positivity : 0 ≤ |C|+1) bound
  obtain ⟨y,v,w,hy,hya,hyd,hyx,hw⟩ := W.graph_ambient hN A B hx
  have eqn (s : W.I) : w s = f s (trap (α (T.σ s)) (β (T.σ s)) (y (T.σ s))) +
      penalty (y (T.σ s) - trap (α (T.σ s)) (β (T.σ s)) (y (T.σ s))) := by
    rw [hw s]
    change f s (trap (α (T.σ s)) (β (T.σ s)) (x (W.jump s))) +
      penalty (x (W.jump s) - trap (α (T.σ s)) (β (T.σ s)) (x (W.jump s))) = _
    rw [← hyx (W.jump s)]
    rfl
  have upper := W.shifted_maximum (regular_sub hy hu.1)
    (by simpa [hya] using sub_nonpos.mpr ha.2) (by simpa [hyd] using sub_nonpos.mpr hd.2)
    (by
      intro s hs h
      have e : β (T.σ s) < y (T.σ s) := sub_pos.mp h
      have ht : α (T.σ s) ≤ β (T.σ s) := hord _ (W.jump ⟨s,hs⟩).property
      have H := eqn ⟨s,hs⟩
      change w s = _ at H
      dsimp only at H
      rw [trap, min_eq_left e.le,max_eq_right ht] at H
      exact sub_nonneg.mpr (by linarith [hu.2 s hs,penalty_pos (sub_pos.mpr e)]))
  have lower := W.shifted_maximum (regular_sub hl.1 hy)
    (by simpa [hya] using sub_nonpos.mpr ha.1) (by simpa [hyd] using sub_nonpos.mpr hd.1)
    (by
      intro s hs h
      have e : y (T.σ s) < α (T.σ s) := sub_pos.mp h
      have ht : α (T.σ s) ≤ β (T.σ s) := hord _ (W.jump ⟨s,hs⟩).property
      have H := eqn ⟨s,hs⟩
      dsimp only at H
      rw [trap,min_eq_right (e.le.trans ht),max_eq_left e.le] at H
      exact sub_nonneg.mpr (by linarith [hl.2 s hs,penalty_neg (sub_neg.mpr e)]))
  have between (t : ℝ) (ht : t ∈ W.J) := And.intro (sub_nonpos.mp (lower t ht)) (sub_nonpos.mp (upper t ht))
  refine ⟨y,v,w,⟨hy,?_,hya,hyd⟩,between⟩
  intro s hs
  obtain ⟨h₁,h₂⟩ := between (T.σ s) (W.jump ⟨s,hs⟩).property
  simpa [trap,min_eq_right h₂,max_eq_right h₁,penalty] using eqn ⟨s,hs⟩

#print axioms theorem654
end
end TimeScale.Inequalities.Green650.Window
