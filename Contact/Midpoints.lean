import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Necessary geometry of an exact unit-step cycle, after scaling by 10/3. -/
noncomputable section
namespace Contact
open Finset
abbrev E := EuclideanSpace ℝ (Fin 3)
def mid (a b : E) : E := (1/2:ℝ) • (a+b)

theorem square_mid (p a b : E) :
    dist p (mid a b)^2 = (dist p a^2+dist p b^2)/2 - dist a b^2/4 := by
  simp only [dist_eq_norm,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,
    mid,PiLp.sub_apply,PiLp.smul_apply,PiLp.add_apply,smul_eq_mul,
    Real.norm_eq_abs,sq_abs]
  ring

theorem endpoint (a b : E) (h : dist a b = 1) :
    dist a (mid a b) = 1/2 := by
  have q := square_mid a a b
  rw [dist_self,h] at q
  nlinarith only [q,dist_nonneg (x:=a) (y:=mid a b)]

theorem nonincident (p a b : E) (h : dist a b = 1)
    (ha : 1 ≤ dist p a) (hb : 1 ≤ dist p b) :
    3/4 ≤ dist p (mid a b)^2 := by
  rw [square_mid,h]
  nlinarith only [ha,hb]

theorem adjacent (a b c : E) :
    dist (mid a b) (mid b c)^2 = dist a c^2/4 := by
  simp only [dist_eq_norm,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,
    mid,PiLp.sub_apply,PiLp.smul_apply,PiLp.add_apply,smul_eq_mul,
    Real.norm_eq_abs,sq_abs]
  ring

theorem opposite (a b c d : E) (h : dist a b = 1) (k : dist c d = 1)
    (hca : 1 ≤ dist c a) (hcb : 1 ≤ dist c b)
    (hda : 1 ≤ dist d a) (hdb : 1 ≤ dist d b) :
    1/2 ≤ dist (mid a b) (mid c d)^2 := by
  rw [square_mid,k,dist_comm (mid a b) c,dist_comm (mid a b) d]
  linarith only [nonincident c a b h hca hcb, nonincident d a b h hda hdb]

theorem radial {n : ℕ} (x : Fin n → E) (s : Equiv.Perm (Fin n))
    (h : ∀ i, dist (x i) (x (s i)) = 1) :
    (∑ i, ‖mid (x i) (x (s i))‖^2) = (∑ i, ‖x i‖^2) - n/4 := by
  have h1 (i : Fin n) : ‖mid (x i) (x (s i))‖^2 =
      (‖x i‖^2 + ‖x (s i)‖^2)/2 - 1/4 := by
    simpa [h i] using square_mid 0 (x i) (x (s i))
  simp only [h1,sum_sub_distrib,← sum_div,sum_add_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [Equiv.sum_comp s (fun i => ‖x i‖^2)]
  ring

theorem positive_block (A B C : ℝ) (ha : 0 < A) (hd : C^2 ≤ A*B)
    (r s : ℝ) : 0 ≤ r^2*A + 2*r*s*C + s^2*B := by
  apply nonneg_of_mul_nonneg_right _ ha
  nlinarith only [sq_nonneg (r*A + s*C),mul_le_mul_of_nonneg_right hd (sq_nonneg s)]

end Contact
