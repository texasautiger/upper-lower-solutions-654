import FixedPointTheorems.brouwer
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Analysis.Convex.StdSimplex

/-! Compact-image Schauder from finite-dimensional Brouwer. -/
open Set Metric Filter Topology
open scoped BigOperators

namespace CompactSchauder
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem approximate {K : Set E} (hcv : Convex ℝ K) (hne : K.Nonempty)
    {F : E → E} (hc : ContinuousOn F K) (hm : MapsTo F K K)
    (hcompact : IsCompact (closure (F '' K))) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ K, dist x (F x) ≤ ε := by
  classical
  obtain ⟨N,hN,hfin,hcover⟩ := exists_finite_cover_balls_of_isCompact_closure hcompact hε
  letI := hfin.fintype
  let U (i : N) := (fun x : K ↦ F x) ⁻¹' ball (i:E) ε
  have hc' : Continuous (fun x : K ↦ F x) := continuousOn_iff_continuous_domRestrict.mp hc
  have hU : (univ : Set K) ⊆ ⋃ i, U i := by
    intro x _
    obtain ⟨v,hv⟩ := mem_iUnion.mp (hcover (mem_image_of_mem F x.property))
    obtain ⟨hi,hv⟩ := mem_iUnion.mp hv
    exact mem_iUnion.mpr ⟨⟨v,hi⟩,hv⟩
  obtain ⟨ρ,hρ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite isClosed_univ U
    (fun _ ↦ isOpen_ball.preimage hc') (locallyFinite_of_finite U) hU
  let weights (x : K) : stdSimplex ℝ N := ⟨fun i ↦ ρ i x, fun i ↦ ρ.nonneg i x,
    by simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ x)⟩
  let bary (p : stdSimplex ℝ N) : K := ⟨∑ i, p.val i • (i:E),
    hcv.sum_mem (fun i _ ↦ p.property.1 i) p.property.2 (fun i _ ↦ hm.image_subset (hN i.property))⟩
  have hw : Continuous weights := Continuous.subtype_mk (continuous_pi (fun i ↦ (ρ i).continuous)) _
  have hb : Continuous bary := Continuous.subtype_mk (show Continuous (fun p : stdSimplex ℝ N ↦ ∑ i : N, p.val i • (i:E)) from continuous_finsetSum _ (fun i _ ↦ ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)) _
  obtain ⟨v,hv⟩ := brouwer_fixed_point (stdSimplex ℝ N) (convex_stdSimplex _ _)
    (isCompact_stdSimplex _ _) ⟨(weights ⟨hne.choose,hne.choose_spec⟩).val,(weights ⟨hne.choose,hne.choose_spec⟩).property⟩ ⟨weights ∘ bary, hw.comp hb⟩
  let x := bary v
  have eqv : weights x = v := hv
  have hnear := (convex_closedBall (F x) ε).finsum_mem
    (fun i ↦ ρ.nonneg i x) (ρ.sum_eq_one (mem_univ x))
    (z := fun i : N ↦ (i:E)) (by
      intro i hi
      have hu := hρ i (subset_closure (show x ∈ Function.support (ρ i) from hi))
      exact (dist_comm (i:E) (F x)).trans_le (show dist (F x) i < ε from hu).le)
  refine ⟨x,x.property,?_⟩
  change (x:E) ∈ closedBall (F x) ε
  have hx : (x:E) = ∑ i, ρ i x • (i:E) :=
    congrArg (fun p ↦ (bary p:E)) eqv.symm
  apply (congrArg (fun y ↦ y ∈ closedBall (F x) ε) hx).mpr
  simpa only [finsum_eq_sum_of_fintype] using hnear

/-- A continuous self-map of a nonempty closed convex set with relatively
compact image has a fixed point. Completeness of the ambient space is unnecessary. -/
theorem fixed_point {K : Set E} (hclosed : IsClosed K) (hcv : Convex ℝ K) (hne : K.Nonempty)
    {F : E → E} (hc : ContinuousOn F K) (hm : MapsTo F K K)
    (hcompact : IsCompact (closure (F '' K))) : ∃ x ∈ K, F x = x := by
  choose u hu hdist using fun n : ℕ ↦ approximate hcv hne hc hm hcompact
    (ε := 1/((n:ℝ)+1)) (by positivity)
  obtain ⟨x,hx,φ,hφ,hlim⟩ := hcompact.tendsto_subseq
    (fun n ↦ subset_closure (mem_image_of_mem F (hu n)))
  have hxK := closure_minimal hm.image_subset hclosed hx
  have hzero : Tendsto (fun n ↦ dist (F (u n)) (u n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (dist_comm _ _).trans_le (hdist n))
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hu' := hlim.congr_dist (hzero.comp hφ.tendsto_atTop)
  have hFx := (hc x hxK).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hu', Eventually.of_forall (fun n ↦ hu (φ n))⟩)
  exact ⟨x,hxK,tendsto_nhds_unique hFx hlim⟩

#print axioms fixed_point
end CompactSchauder
