import LoopData
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

noncomputable section
namespace Loop87

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Idx := Fin 87
def nextI (i : Idx) : Idx := ⟨(i.val+1)%87,Nat.mod_lt _ (by decide)⟩
def vec (u : Grid) : Space := WithLp.toLp 2 ![(u.1:ℝ), (u.2.1:ℝ), (u.2.2:ℝ)]
def point (i : Idx) := vec (p i.val)

private theorem cast_diff (a b : ℕ) : (diff2 a b : ℝ) = ((a:ℝ)-b)^2 := by
  unfold diff2
  rcases le_total a b with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_pow,Nat.cast_sub h]
    ring
  rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_pow,Nat.cast_sub h]

theorem cast_sq (i j : Idx) :
    ‖point i - point j‖ ^ 2 = (sqd (p i.val) (p j.val) : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp [point,vec,sqd,Real.norm_eq_abs,sq_abs,cast_diff]

theorem in_box (i : Idx) (k : Fin 3) : 0 ≤ point i k ∧ point i k ≤ 1000000 := by
  have h : inside (p i.val) :=
    of_decide_eq_true ((Bool.and_eq_true _ _).mp (use_check cert i.isLt)).1
  unfold inside at h
  fin_cases k <;> simp [point,vec] <;> omega

theorem order_test {i j : Idx} (h : j.val < i.val) :
    (near i.val j.val → 90089527902 ≤ ‖point i - point j‖ ^ 2 ∧
      ‖point i - point j‖ ^ 2 ≤ 90090534485) ∧
    (¬near i.val j.val → 90179901758 ≤ ‖point i - point j‖ ^ 2) := by
  have ht := use_check ((Bool.and_eq_true _ _).mp (use_check cert i.isLt)).2 h
  rw [cast_sq]
  unfold test at ht
  constructor
  · intro hn
    rw [ite_eq_left hn] at ht
    exact_mod_cast of_decide_eq_true ht
  · intro hn
    rw [ite_eq_right hn] at ht
    exact_mod_cast of_decide_eq_true ht

theorem far {i j : Idx} (h : i ≠ j) (h1 : nextI i ≠ j) (h2 : nextI j ≠ i) :
    300290 ≤ ‖point i - point j‖ := by
  have H : 90179901758 ≤ ‖point i - point j‖ ^ 2 := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with ha | ha
    · rw [norm_sub_rev]
      exact (order_test ha).2 (fun h' => h'.elim (fun v => h2 (Fin.ext v)) (fun v => h1 (Fin.ext v)))
    exact (order_test ha).2 (fun h' => h'.elim (fun v => h1 (Fin.ext v)) (fun v => h2 (Fin.ext v)))
  exact le_of_sq_le_sq (by linarith only [H]) (norm_nonneg _)

def edge (i : Idx) := point (nextI i) - point i
def speed (i : Idx) := (wt i.val:ℝ)/100
def vel (i : Idx) := speed i • edge i
def aa (i : Idx) := 2*inner ℝ (edge i) (vel i)
def bb (i : Idx) := 2*inner ℝ (edge i) (vel (nextI i))

theorem edge_sq (i : Idx) : 90089527902 ≤ ‖edge i‖^2 ∧ ‖edge i‖^2 ≤ 90090534485 := by
  have hn : (nextI i).val ≠ i.val := by unfold nextI; simp only; omega
  unfold edge
  rcases lt_or_gt_of_ne hn with h|h
  · rw [norm_sub_rev]
    exact (order_test h).1 (Or.inl rfl)
  exact (order_test h).1 (Or.inr rfl)

theorem speed_bound (i : Idx) : 93/100 ≤ speed i ∧ speed i ≤ 1 := by
  unfold speed wt
  split <;> norm_num

theorem vel_bound (i : Idx) : ‖vel i‖ ≤ 310000 := by
  obtain ⟨hl,hu⟩ := speed_bound i
  rw [vel,norm_smul_of_nonneg (show 0 ≤ speed i by linarith)]
  refine (mul_le_of_le_one_left (norm_nonneg _) hu).trans ?_
  exact le_of_sq_le_sq (by linarith only [(edge_sq i).2]) (by norm_num)

theorem aa_bound (i : Idx) : 160000000000 ≤ aa i := by
  rw [aa,vel,real_inner_smul_right,real_inner_self_eq_norm_sq]
  have h := mul_le_mul (speed_bound i).1 (edge_sq i).1 (by norm_num)
    (show 0 ≤ speed i by linarith [(speed_bound i).1])
  linarith only [h]

theorem bb_bound (i : Idx) : |bb i| ≤ 94/100 * aa i := by
  have h := use_check turns i.isLt
  let j := nextI i
  let k := nextI j
  have ht :
      100 * (wt j.val : ℝ) * (sqd (p i.val) (p k.val) : ℝ) ≤
        100 * (wt j.val : ℝ) * ((sqd (p i.val) (p j.val) : ℝ) + sqd (p j.val) (p k.val)) +
        188 * (wt i.val : ℝ) * (sqd (p i.val) (p j.val) : ℝ) ∧
      100 * (wt j.val : ℝ) * ((sqd (p i.val) (p j.val) : ℝ) + sqd (p j.val) (p k.val)) ≤
        100 * (wt j.val : ℝ) * (sqd (p i.val) (p k.val) : ℝ) +
        188 * (wt i.val : ℝ) * (sqd (p i.val) (p j.val) : ℝ) := by
    unfold turnTest at h
    dsimp only at h
    exact_mod_cast of_decide_eq_true h
  rw [← cast_sq i k,← cast_sq i j,← cast_sq j k,
      norm_sub_rev (point i) (point k), norm_sub_rev (point i) (point j),
      norm_sub_rev (point j) (point k),
      show point k - point i = edge i + edge j by unfold edge k j; abel,
      norm_add_sq_real] at ht
  rw [aa,bb,vel,vel,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,abs_le]
  unfold speed edge
  unfold edge k j at ht
  constructor <;> linarith only [ht.1,ht.2]

end Loop87

