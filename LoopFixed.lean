import LoopGeometry
import Mathlib.Topology.MetricSpace.Contracting

/-! An exact correction of the rational cycle to equal edge lengths.
Clipping the parameters makes the fixed-point map globally contracting. -/
noncomputable section
namespace Loop87

abbrev Params := Idx → ℝ
def clip (t : ℝ) := max (-(1/10000:ℝ)) (min (1/10000) t)
def disp (t : Params) (i : Idx) := clip (t i) • vel i
def delta (t : Params) (i : Idx) := disp t i - disp t (nextI i)
def err (i : Idx) := 300150^2 - ‖edge i‖^2
def update (t : Params) (i : Idx) :=
  (err i + bb i * clip (t (nextI i)) - ‖delta t i‖^2) / aa i

theorem aa_pos (i : Idx) : 0 < aa i := by linarith only [aa_bound i]

theorem clip_bound (t : ℝ) : |clip t| ≤ 1/10000 := by
  unfold clip
  rw [abs_le]
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem clip_diff (t s : Params) (i : Idx) :
    |clip (t i) - clip (s i)| ≤ dist t s := by
  have hc : LipschitzWith 1 clip := by
    have h := (LipschitzWith.const (-(1/10000:ℝ)) (α:=ℝ)).max
      ((LipschitzWith.const (1/10000:ℝ)).min LipschitzWith.id)
    unfold clip
    simpa [Function.id_def] using h
  have h := lipschitzWith_iff_dist_le_mul.mp hc (t i) (s i)
  rw [Real.dist_eq] at h
  simpa using h.trans (mul_le_mul_of_nonneg_left (dist_le_pi_dist t s i) (by norm_num))

theorem disp_bound (t : Params) (i : Idx) : ‖disp t i‖ ≤ 31 := by
  rw [disp,norm_smul,Real.norm_eq_abs]
  have h := mul_le_mul (clip_bound (t i)) (vel_bound i) (norm_nonneg _) (by norm_num)
  linarith only [h]

theorem disp_diff (t s : Params) (i : Idx) :
    ‖disp t i - disp s i‖ ≤ 310000 * dist t s := by
  rw [disp,disp,← sub_smul,norm_smul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul (vel_bound i) (clip_diff t s i) (abs_nonneg _) (by norm_num)

theorem delta_bound (t : Params) (i : Idx) : ‖delta t i‖ ≤ 62 := by
  unfold delta
  exact (norm_sub_le _ _).trans (by linarith only [disp_bound t i,disp_bound t (nextI i)])

theorem sq_diff (t s : Params) (i : Idx) :
    |‖delta t i‖^2 - ‖delta s i‖^2| ≤ 76880000 * dist t s := by
  have hd : |‖delta t i‖ - ‖delta s i‖| ≤ 620000 * dist t s := by
    apply (abs_norm_sub_norm_le _ _).trans
    rw [delta,delta,sub_sub_sub_comm]
    refine (norm_sub_le _ _).trans ?_
    linarith only [disp_diff t s i,disp_diff t s (nextI i)]
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hu : ‖delta t i‖ + ‖delta s i‖ ≤ 124 := by
    linarith only [delta_bound t i,delta_bound s i]
  have h := mul_le_mul hu hd (abs_nonneg _) (by norm_num)
  linarith only [h]

theorem update_bound (t : Params) (i : Idx) : |update t i| ≤ 1/10000 := by
  have h0 := aa_bound i
  have he : |err i| ≤ 600000 := by
    rw [abs_le,err]
    constructor <;> linarith only [(edge_sq i).1,(edge_sq i).2]
  have hb := mul_le_mul (bb_bound i) (clip_bound (t (nextI i))) (abs_nonneg _)
    (show 0 ≤ 94/100*aa i by linarith)
  have hd := pow_le_pow_left₀ (norm_nonneg _) (delta_bound t i) 2
  rw [update,abs_div,abs_of_pos (aa_pos i),div_le_iff₀ (aa_pos i)]
  apply (abs_sub _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  rw [abs_mul,abs_of_nonneg (sq_nonneg ‖delta t i‖)]
  linarith only [he,hb,hd,h0]

theorem update_diff (t s : Params) (i : Idx) :
    |update t i - update s i| ≤ 95/100 * dist t s := by
  have h0 := mul_le_mul_of_nonneg_right (aa_bound i) (dist_nonneg (x:=t) (y:=s))
  have hb := mul_le_mul (bb_bound i) (clip_diff t s (nextI i)) (abs_nonneg _)
    (show 0 ≤ 94/100*aa i by linarith only [aa_bound i])
  rw [update,update,← sub_div,sub_sub_sub_comm,add_sub_add_left_eq_sub,← mul_sub,
    abs_div,abs_of_pos (aa_pos i),div_le_iff₀ (aa_pos i)]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  linarith only [h0,hb,sq_diff t s i,dist_nonneg (x:=t) (y:=s)]

theorem contracts : ContractingWith (95/100) update := by
  refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro t s
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  rw [Real.dist_eq]
  simpa using update_diff t s i

def shifted (t : Params) (i : Idx) : Space := point i - disp t i

theorem exact_step {t : Params} (ht : Function.IsFixedPt update t) (i : Idx) :
    ‖shifted t (nextI i) - shifted t i‖ = 300150 := by
  have hm (j : Idx) : clip (t j) = t j := by
    have hu := update_bound t j
    rw [ht.eq,abs_le] at hu
    rw [clip,min_eq_right hu.2,max_eq_right hu.1]
  have h : update t i = t i := congrFun ht.eq i
  rw [update,div_eq_iff (aa_pos i).ne',err,aa,bb] at h
  have he : shifted t (nextI i) - shifted t i = edge i + delta t i := by
    unfold shifted edge delta
    abel
  have hd : inner ℝ (edge i) (delta t i) =
      t i * inner ℝ (edge i) (vel i) -
      clip (t (nextI i)) * inner ℝ (edge i) (vel (nextI i)) := by
    rw [delta,disp,disp,inner_sub_right,real_inner_smul_right,real_inner_smul_right,hm i]
  rw [he]
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 300150)).mp
  rw [norm_add_sq_real,hd]
  linarith only [h]

end Loop87

