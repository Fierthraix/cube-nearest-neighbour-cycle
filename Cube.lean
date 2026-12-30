import LoopFixed

/-! A cyclic chain of 87 points meeting even the tied-closest interpretation
of Tulleken's question (MSE 5155938, Update 1). -/
noncomputable section
namespace Loop87

def centered (t : Params) (i : Idx) : Space :=
  (1/1000500 : ℝ) • (shifted t i + WithLp.toLp 2 (fun _ : Fin 3 => (250:ℝ)))

theorem center_dist (t : Params) (i j : Idx) :
    dist (centered t i) (centered t j) =
    1/1000500 * ‖shifted t i - shifted t j‖ := by
  rw [centered,centered,dist_eq_norm,← smul_sub,add_sub_add_right_eq_sub,
    norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/1000500)]

theorem coordinates (t : Params) (i : Idx) (k : Fin 3) :
    0 < centered t i k ∧ centered t i k < 1 := by
  have hb := (PiLp.norm_apply_le (disp t i) k).trans (disp_bound t i)
  rw [Real.norm_eq_abs,abs_le] at hb
  rw [centered,shifted,PiLp.smul_apply,PiLp.add_apply,PiLp.sub_apply,PiLp.toLp_apply,
    smul_eq_mul]
  constructor <;> linarith only [hb.1,hb.2,(in_box i k).1,(in_box i k).2]

theorem extra (t : Params) {i j : Idx} (h : i ≠ j) (h1 : nextI i ≠ j) (h2 : nextI j ≠ i) :
    3/10 < dist (centered t i) (centered t j) := by
  have ha : point i - point j = shifted t i - shifted t j + (disp t i - disp t j) := by
    unfold shifted
    abel
  have hf := far h h1 h2
  rw [ha] at hf
  have hu := hf.trans (norm_add_le _ _)
  have hv := norm_sub_le (disp t i) (disp t j)
  rw [center_dist]
  linarith only [hu,hv,disp_bound t i,disp_bound t j]

theorem neighbours {t : Params} (ht : Function.IsFixedPt update t) (i : Idx) :
    dist (centered t (i+1)) (centered t i) = 3/10 := by
  have hn : i+1 = nextI i := by
    apply Fin.ext
    rw [Fin.val_add]
    rfl
  rw [hn,center_dist,exact_step ht]
  norm_num

/-- All coordinates are strictly interior. Cyclic adjacency uses addition
in Fin 87. The two neighbours are tied and strictly closer than all others. -/
theorem exists_cycle : ∃ Q : Fin 87 → EuclideanSpace ℝ (Fin 3),
    Function.Injective Q ∧
    (∀ i k, 0 < Q i k ∧ Q i k < 1) ∧
    (∀ i, dist (Q (i+1)) (Q i) = 3/10) ∧
    ∀ i j, i ≠ j → i+1 ≠ j → j+1 ≠ i → 3/10 < dist (Q i) (Q j) := by
  let t := ContractingWith.fixedPoint update contracts
  have ht : Function.IsFixedPt update t := contracts.fixedPoint_isFixedPt
  have ha := neighbours ht
  have hn (i : Idx) : i+1 = nextI i := by
    apply Fin.ext
    rw [Fin.val_add]
    rfl
  have he (i j : Idx) (h : i ≠ j) (h1 : i+1 ≠ j) (h2 : j+1 ≠ i) :
      3/10 < dist (centered t i) (centered t j) := by
    rw [hn] at h1 h2
    exact extra t h h1 h2
  refine ⟨centered t,?_,coordinates t,ha,he⟩
  intro i j hij
  by_contra h
  have hz : dist (centered t i) (centered t j) = 0 := dist_eq_zero.mpr hij
  by_cases h1 : i+1=j
  · rw [← h1,dist_comm,ha] at hz
    norm_num at hz
  by_cases h2 : j+1=i
  · rw [← h2,ha] at hz
    norm_num at hz
  linarith only [he i j h h1 h2,hz]

end Loop87

