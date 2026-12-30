import Fourier

/-! Reduction from ordinary Euclidean separation to two trigonometric inequalities. -/
noncomputable section
namespace BoxLP
open Finset

def scaled (p : Space) : Pt := fun k => (1/3)*(p k - 1/2)
def square (x : Pt) := x 0^2 + x 1^2 + x 2^2

theorem scaled_distance (p q : Space) :
    square (scaled p - scaled q) = 1/9 * dist p q ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [square,scaled,Pi.sub_apply,PiLp.sub_apply,Real.norm_eq_abs,sq_abs]
  ring

def UpperTest (rs : List Row) :=
  ∀ x : Pt, (∀ k, |x k| ≤ 1/3) → 1/100 ≤ square x → F rs x ≤ (1:ℝ)/1000

end BoxLP
