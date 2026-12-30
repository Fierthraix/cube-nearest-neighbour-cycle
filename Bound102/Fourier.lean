import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Finite Fourier bound with an inhomogeneous lower test, for MSE 5155938.
The two continuum inequalities are explicit hypotheses, verified separately. -/
noncomputable section
namespace BoxLP
open Finset Real
abbrev Pt := Fin 3 → ℝ
abbrev Space := EuclideanSpace ℝ (Fin 3)

def Good (φ : Pt → ℝ) : Prop :=
  φ 0 = 1 ∧ ∀ (m : ℝ) {n : ℕ} (x : Fin n → Pt),
    n * (∑ i, (2*m*φ (x i)-m^2)) ≤ ∑ i, ∑ j, φ (x i-x j)

private theorem wave {L : Pt → ℝ} (hl : ∀ x y, L (x-y) = L x - L y) :
    Good (fun x => cos (L x)) := by
  constructor
  · have h := hl 0 0
    simp only [sub_self] at h
    simp only [h,Real.cos_zero]
  intro m n x
  have h : ∀ i j, cos (L (x i - x j)) =
      cos (L (x i)) * cos (L (x j)) + sin (L (x i)) * sin (L (x j)) :=
    fun i j => by rw [hl,Real.cos_sub]
  simp only [h,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith only [sq_nonneg ((∑ i, cos (L (x i))) - n*m),sq_nonneg (∑ i, sin (L (x i)))]

theorem product (a b c : ℝ) :
    Good (fun u => cos (a*u 0) * cos (b*u 1) * cos (c*u 2)) := by
  let A (x : Pt) := a*x 0 + b*x 1 + c*x 2
  let B (x : Pt) := a*x 0 + b*x 1 - c*x 2
  let C (x : Pt) := a*x 0 - b*x 1 + c*x 2
  let D (x : Pt) := a*x 0 - b*x 1 - c*x 2
  have ha : Good (fun x => cos (A x)) := wave (by intros; simp [A]; ring)
  have hb : Good (fun x => cos (B x)) := wave (by intros; simp [B]; ring)
  have hc : Good (fun x => cos (C x)) := wave (by intros; simp [C]; ring)
  have hd : Good (fun x => cos (D x)) := wave (by intros; simp [D]; ring)
  have e (x : Pt) : cos (a*x 0) * cos (b*x 1) * cos (c*x 2) =
      (cos (A x) + cos (B x) + cos (C x) + cos (D x))/4 := by
    simp only [A,B,C,D,cos_add,cos_sub,sin_add,sin_sub]
    ring
  refine ⟨by simp,?_⟩
  intro m n x
  have u := ha.2 m x
  have v := hb.2 m x
  have w := hc.2 m x
  have t := hd.2 m x
  simp only [e,sum_sub_distrib,← mul_sum,← sum_div,sum_add_distrib] at u v w t ⊢
  linarith only [u,v,w,t]

def avg (f g h j k l : Pt → ℝ) (u : Pt) :=
  (f u + g u + h u + j u + k u + l u)/6

theorem average {f g h j k l : Pt → ℝ} (hf : Good f) (hg : Good g)
    (hh : Good h) (hj : Good j) (hk : Good k) (hl : Good l) :
    Good (avg f g h j k l) := by
  refine ⟨by norm_num [avg,hf.1,hg.1,hh.1,hj.1,hk.1,hl.1],?_⟩
  intro m n x
  have a := hf.2 m x
  have b := hg.2 m x
  have c := hh.2 m x
  have d := hj.2 m x
  have e := hk.2 m x
  have r := hl.2 m x
  simp only [avg,sum_sub_distrib,← mul_sum,← sum_div,sum_add_distrib] at a b c d e r ⊢
  linarith only [a,b,c,d,e,r]

structure Row where
  a : ℕ
  b : ℕ
  c : ℕ
  w : ℕ
  m : ℤ

def prod (a b c : ℕ) (u : Pt) :=
  cos (2*π*a*u 0) * cos (2*π*b*u 1) * cos (2*π*c*u 2)

def basis (r : Row) :=
  avg (prod r.a r.b r.c) (prod r.a r.c r.b) (prod r.b r.a r.c)
    (prod r.b r.c r.a) (prod r.c r.a r.b) (prod r.c r.b r.a)

theorem basis_good (r : Row) : Good (basis r) := by
  unfold basis prod
  apply average <;> apply product

def weight (r : Row) := (r.w : ℝ)/1000000000
def moment (r : Row) := (r.m : ℝ)/1000000000

def F : List Row → Pt → ℝ
  | [], _ => 0
  | r::rs, x => weight r * basis r x + F rs x

def G : List Row → Pt → ℝ
  | [], _ => 0
  | r::rs, x => weight r * (2*moment r*basis r x - moment r^2) + G rs x

def mass : List Row → ℕ
  | [] => 0
  | r::rs => r.w + mass rs

theorem at_zero (rs : List Row) : F rs 0 = (mass rs : ℝ)/1000000000 := by
  induction rs with
  | nil => simp [F,mass]
  | cons r rs ih =>
    rw [F, (basis_good r).1, ih,mass,Nat.cast_add,weight]
    ring

theorem quadratic (rs : List Row) {n : ℕ} (x : Fin n → Pt) :
    n * (∑ i, G rs (x i)) ≤ ∑ i, ∑ j, F rs (x i - x j) := by
  induction rs with
  | nil => simp [F,G]
  | cons r rs ih =>
    have h := (basis_good r).2 (moment r) x
    have hw : 0 ≤ weight r := by unfold weight; positivity
    simp only [F,G,sum_add_distrib,← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left h hw,ih]

end BoxLP
