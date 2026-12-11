import GreenExistence650

open Set Filter MeasureTheory Topology
namespace TimeScale.Inequalities.Green650.Window
variable {T : TimeScale} (W : Window T)

private theorem derivative_positive_somewhere {u v : ℝ → ℝ} {l k : ℝ}
    (hd : ∀ s ∈ T.kappa, T.HasDeltaDerivAt u (v s) s) (hv : T.IsRdContinuous v)
    (hl : l ∈ T) (hk : k ∈ T) (hlk : l ≤ k) (hinc : u l < u k) :
    ∃ p ∈ (T : Set ℝ) ∩ Ico l k, 0 < v p := by
  by_contra! h
  have H := T.deltaIntegral_mono hv (isRdContinuous_const T (0 : ℝ)) hl hk hlk h
  rw [T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hv hd hl hk, T.deltaIntegral_const hl hk] at H
  simp at H
  linarith

/-- On a positive excursion the velocity cannot change from positive to negative.
At a right-dense left endpoint the possible exception has zero delta measure. -/
theorem shifted_maximum {z v w : ℝ → ℝ} (hz : IsC2rd T z v w)
    (ha : z W.a ≤ 0) (hd : z W.d ≤ 0)
    (hsign : ∀ s ∈ W.I, 0 < z (T.σ s) → 0 ≤ w s) :
    ∀ k ∈ W.J, z k ≤ 0 := by
  intro k hk
  by_contra! hpos
  let D : W.J := ⟨W.d,T.sigma_mem (T.sigma_mem W.hb),W.had.le,le_rfl⟩
  have hzcont : ContinuousOn z (T : Set ℝ) := T.continuousOn_of_hasDeltaDerivAt hz.hasDeltaDerivAt
  have hc : Continuous (fun t : W.J ↦ z t) :=
    hzcont.comp_continuous continuous_subtype_val (fun t ↦ t.property.1)
  let L : Set W.J := {t | (t:ℝ) ≤ k ∧ z t ≤ 0}
  let R : Set W.J := {t | k ≤ (t:ℝ) ∧ z t ≤ 0}
  have hL : IsCompact L := ((isClosed_le continuous_subtype_val continuous_const).inter
    (isClosed_le hc continuous_const)).isCompact
  have hR : IsCompact R := ((isClosed_le continuous_const continuous_subtype_val).inter
    (isClosed_le hc continuous_const)).isCompact
  obtain ⟨l,hl,hmax⟩ := hL.exists_isMaxOn (⟨W.leftJ,hk.2.1,ha⟩ : L.Nonempty)
    (continuous_subtype_val.continuousOn : ContinuousOn (fun t : W.J ↦ (t:ℝ)) L)
  obtain ⟨r,hr,hmin⟩ := hR.exists_isMinOn (⟨D,hk.2.2,hd⟩ : R.Nonempty)
    (continuous_subtype_val.continuousOn : ContinuousOn (fun t : W.J ↦ (t:ℝ)) R)
  have hinter {t : ℝ} (ht : t ∈ T) (hlt : (l:ℝ) < t) (htr : t < (r:ℝ)) : 0 < z t := by
    by_contra! H
    let u : W.J := ⟨t,ht,l.property.2.1.trans hlt.le,htr.le.trans r.property.2.2⟩
    rcases le_total t k with h | h
    · exact (not_le_of_gt hlt) (hmax (show u ∈ L from ⟨h,H⟩))
    · exact (not_le_of_gt htr) (hmin (show u ∈ R from ⟨h,H⟩))
  have hv := IsRdContinuous.of_continuousOn (T.continuousOn_of_hasDeltaDerivAt hz.hasDeltaDerivAt_deriv)
  obtain ⟨p,hp,hvp⟩ := derivative_positive_somewhere hz.hasDeltaDerivAt hv l.property.1 hk.1 hl.1 (lt_of_le_of_lt hl.2 hpos)
  obtain ⟨q,hq,hvq⟩ := derivative_positive_somewhere (u := fun s ↦ -z s) (v := fun s ↦ -v s)
    (fun s hs ↦ (hz.hasDeltaDerivAt s hs).neg) hv.neg hk.1 r.property.1 hr.1 (by linarith [hr.2])
  have hpq := hp.2.2.trans_le hq.2.1
  have hqc : q ≤ W.c := le_of_not_gt (fun h ↦ T.not_mem_of_lt_of_lt_sigma h
    (hq.2.2.trans_le r.property.2.2) hq.1)
  have H : 0 ≤ T.deltaIntegral w p q := by
    rw [T.deltaIntegral_of_le _ hpq.le]
    apply integral_nonneg_of_ae
    have hex : ∀ᵐ s ∂T.deltaMeasure, s = (l:ℝ) → T.σ s = s → False := by
      by_cases he : T.σ l = l
      · filter_upwards [compl_mem_ae_iff.mpr (SelfAdjoint.deltaMeasure_singleton_eq_zero he)] with s hs h _
        exact hs (mem_singleton_iff.mpr h)
      · exact Eventually.of_forall (fun s h ↦ h ▸ he)
    filter_upwards [ae_restrict_of_ae T.ae_mem_deltaMeasure, ae_restrict_mem measurableSet_Ico,
      ae_restrict_of_ae hex] with s hs hI he
    have hls := hp.2.1.trans hI.1
    have hsb : s ≤ W.b := le_of_not_gt (fun h ↦ T.not_mem_of_lt_of_lt_sigma h (hI.2.trans_le hqc) hs)
    apply hsign s ⟨hs,l.property.2.1.trans hls,hsb⟩
    apply hinter (T.sigma_mem hs) _ ((T.sigma_le_of_lt hq.1 hI.2).trans_lt hq.2.2)
    exact lt_of_le_of_ne (hls.trans (T.le_sigma _)) (fun h ↦
      he (le_antisymm ((T.le_sigma s).trans h.ge) hls) (le_antisymm (h.ge.trans hls) (T.le_sigma s)))
  rw [T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hz.rdContinuous hz.hasDeltaDerivAt_deriv hp.1 hq.1] at H
  linarith

#print axioms shifted_maximum
end TimeScale.Inequalities.Green650.Window
