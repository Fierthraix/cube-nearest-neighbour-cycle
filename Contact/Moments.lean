import Midpoints
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! For any finite list of phase choices, the averaged centered Fourier block
is positive semidefinite. The application uses signed permutations of a frequency. -/
noncomputable section
namespace Contact
open Finset Real

variable {n : ℕ}
def cc (a : Fin n → ℝ) := ∑ i, cos (a i)
def ss (a : Fin n → ℝ) := ∑ i, sin (a i)
def pair (a b : Fin n → ℝ) := ∑ i, ∑ j, cos (a i - b j)

theorem pair_eq (a b : Fin n → ℝ) :
    pair a b = cc a * cc b + ss a * ss b := by
  simp only [pair,cc,ss,Real.cos_sub,sum_add_distrib,← mul_sum,← sum_mul]

theorem one_block (a b : Fin n → ℝ) (v w r s : ℝ) :
    0 ≤ r^2 * (pair a a - 2*v*cc a + v^2) +
        2*r*s * (pair a b - v*cc b - w*cc a + v*w) +
        s^2 * (pair b b - 2*w*cc b + w^2) := by
  rw [pair_eq,pair_eq,pair_eq]
  linarith only [sq_nonneg (r*(cc a-v)+s*(cc b-w)),sq_nonneg (r*ss a+s*ss b)]

theorem averaged {m : ℕ} (a b : Fin m → Fin n → ℝ) (x y : ℝ)
    (ha : (∑ k, cc (a k)) = m*(n*x)) (hb : (∑ k, cc (b k)) = m*(n*y))
    (r s : ℝ) :
    0 ≤ r^2 * ((∑ k, pair (a k) (a k)) - m*n^2*x^2) +
        2*r*s * ((∑ k, pair (a k) (b k)) - m*n^2*x*y) +
        s^2 * ((∑ k, pair (b k) (b k)) - m*n^2*y^2) := by
  have h := sum_nonneg (s:=univ) (fun k _ => one_block (a k) (b k) (n*x) (n*y) r s)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,ha,hb] at h
  linarith only [h]

/-- Numerical margin used by the external rational certificate. -/
theorem entry_error (x y z x' y' z' : ℝ) (hx : |x| ≤ 1) (hy : |y'| ≤ 1)
    (ex : |x-x'| ≤ 5/100000000) (ey : |y-y'| ≤ 5/100000000)
    (ez : |z-z'| ≤ 102*(5/100000000)) :
    |(z-102*x*y) - (z'-102*x'*y')| ≤ 16/1000000 := by
  have h1 : |x*(y-y')| ≤ 1*(5/100000000) := by
    rw [abs_mul]; exact mul_le_mul hx ey (abs_nonneg _) (by norm_num)
  have h2 : |(x-x')*y'| ≤ 5/100000000*1 := by
    rw [abs_mul]; exact mul_le_mul ex hy (abs_nonneg _) (by norm_num)
  rw [abs_le] at h1 h2 ez ⊢
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,ez.1,ez.2]

end Contact
