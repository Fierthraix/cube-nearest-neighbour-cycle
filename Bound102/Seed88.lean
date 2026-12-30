import Fourier

/-! A neighbourhood of the 88-point checkerboard in which no
nearest-neighbour tour exists, even allowing ties at second place. -/
noncomputable section
namespace Seed88
open BoxLP
abbrev I := Fin 88
abbrev Grid := ℕ × ℕ × ℕ

def raw (i : ℕ) : Grid :=
  let m := if i < 52 then 2*(i%13) else 2*((i-52)%12)+1
  let l := if i < 52 then 2*(i/13) else 2*((i-52)/12)+1
  (3*(m%5),2*l,3*(m/5))

def witness (i : ℕ) (a : ℕ) : ℕ :=
  let m := 2*(i%13)
  let b := if a = 0 then (if m%5 = 4 then m-1 else m+1)
           else (if m/5 = 4 then m-5 else m+5)
  52 + 12*(min (i/13) 2) + b/2

def diff2 (a b : ℕ) := ((a-b)+(b-a))^2
def sqd (u v : Grid) := diff2 u.1 v.1 + diff2 u.2.1 v.2.1 + diff2 u.2.2 v.2.2

def check (q : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => check q i && q i

theorem use_check {q : ℕ → Bool} {n : ℕ} (h : check q n = true)
    {i : ℕ} (hi : i < n) : q i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [check, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
    · exact h.2
    exact ih h.1 hlt

def test (i : ℕ) :=
  let a := witness i 0
  let b := witness i 1
  decide (52 ≤ a ∧ a < 88 ∧ 52 ≤ b ∧ b < 88 ∧ a ≠ b ∧
      sqd (raw i) (raw a) = 13 ∧ sqd (raw i) (raw b) = 13) &&
  check (fun j => decide (i = j ∨ 16 ≤ sqd (raw i) (raw j))) 52

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem cert : check test 52 = true := by decide +kernel

def point (i : I) : Space :=
  let u := raw i
  WithLp.toLp 2 ![(u.1:ℝ)/12,(u.2.1:ℝ)/12,(u.2.2:ℝ)/12]

private theorem cast_diff (a b : ℕ) : (diff2 a b : ℝ) = ((a:ℝ)-b)^2 := by
  unfold diff2
  rcases le_total a b with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_pow,Nat.cast_sub h]
    ring
  rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_pow,Nat.cast_sub h]

theorem dist_sq (i j : I) :
    dist (point i) (point j) ^ 2 = (sqd (raw i) (raw j) : ℝ)/144 := by
  rw [dist_eq_norm,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp [point,sqd,Real.norm_eq_abs,sq_abs,cast_diff]
  ring

theorem far (i j : I) (hi : i.val < 52) (hj : j.val < 52) (hne : i ≠ j) :
    1/3 ≤ dist (point i) (point j) := by
  have ht := use_check ((Bool.and_eq_true _ _).mp (use_check cert hi)).2 hj
  have h : 16 ≤ sqd (raw i) (raw j) :=
    (of_decide_eq_true ht).resolve_left (fun h => hne (Fin.ext h))
  have hu : (16:ℝ) ≤ sqd (raw i) (raw j) := by exact_mod_cast h
  apply le_of_sq_le_sq _ dist_nonneg
  rw [dist_sq]
  linarith only [hu]

theorem close (i : I) (hi : i.val < 52) (k : I) :
    ∃ j : I, 52 ≤ j.val ∧ j ≠ k ∧ dist (point i) (point j) = Real.sqrt 13 /12 := by
  have ht := of_decide_eq_true ((Bool.and_eq_true _ _).mp (use_check cert hi)).1
  obtain ⟨ha,ha',hb,hb',hne,da,db⟩ := ht
  have aux (j : I) (h : sqd (raw i) (raw j) = 13) :
      dist (point i) (point j) = Real.sqrt 13 /12 := by
    rw [← Real.sqrt_sq dist_nonneg,dist_sq,h]
    norm_num [Real.sqrt_div]
    rw [show Real.sqrt 144 = 12 by
      convert Real.sqrt_sq (show (0:ℝ) ≤ 12 by norm_num) using 2; norm_num]
  by_cases h : (⟨witness i 0,ha'⟩ : I) = k
  · exact ⟨⟨_,hb'⟩,hb,fun v => hne (congrArg Fin.val (h.trans v.symm)),aux _ db⟩
  exact ⟨⟨_,ha'⟩,ha,h,aux _ da⟩

/-- Any injective assignment of nontrivial successors, even before imposing
nearest-neighbour conditions, uses an even-layer to even-layer arc. -/
theorem forced (s : I → I) (hs : Function.Injective s) :
    ∃ i : I, i.val < 52 ∧ (s i).val < 52 := by
  by_contra! h
  let e : Fin 52 → I := fun i => ⟨i.val,by omega⟩
  have he (i : Fin 52) : 52 ≤ (s (e i)).val := h _ i.isLt
  let f : Fin 52 → Fin 36 := fun i => ⟨(s (e i)).val-52,by omega⟩
  have hf : Function.Injective f := by
    intro i j hij
    have hh : (s (e i)).val-52 = (s (e j)).val-52 := congrArg Fin.val hij
    have eq : s (e i) = s (e j) := by
      apply Fin.ext
      have := he i
      have := he j
      omega
    exact Fin.ext (congrArg (fun a : I => a.val) (hs eq))
  have bad := Fintype.card_le_of_injective f hf
  norm_num at bad

/-- The predecessor map may be arbitrary. The successor must be no farther
than any label other than the two neighbours and the point itself. -/
theorem must_move (q : I → Space) (s p : I → I) (hs : Function.Injective s)
    (hfix : ∀ i, i ≠ s i)
    (hn : ∀ i j, i ≠ j → s i ≠ j → p i ≠ j →
      dist (q i) (q (s i)) ≤ dist (q i) (q j)) :
    ∃ i, (4-Real.sqrt 13)/48 ≤ dist (point i) (q i) := by
  by_contra! h
  obtain ⟨i,hi,hsi⟩ := forced s hs
  obtain ⟨j,hj,hjp,hnear⟩ := close i hi (p i)
  have ha := far i (s i) hi hsi (hfix i)
  have hb := hn i j (fun h' => by rw [h'] at hi; omega) (fun h' => by rw [h'] at hsi; omega) hjp.symm
  have hc := dist_triangle (point i) (q i) (point (s i))
  have hd := dist_triangle (q i) (q (s i)) (point (s i))
  have he := dist_triangle (q i) (point i) (q j)
  have hf := dist_triangle (point i) (point j) (q j)
  rw [dist_comm (q (s i))] at hd
  rw [dist_comm (q i) (point i)] at he
  linarith only [ha,hb,hc,hd,he,hf,hnear,h i,h (s i),h j]

theorem fixed_length (q : I → Space) (s : I → I) (hs : Function.Injective s)
    (hfix : ∀ i, i ≠ s i) (hd : ∀ i, dist (q i) (q (s i)) = 3/10) :
    ∃ i, 1/60 ≤ dist (point i) (q i) := by
  by_contra! h
  obtain ⟨i,hi,hsi⟩ := forced s hs
  have ha := far i (s i) hi hsi (hfix i)
  have hc := dist_triangle (point i) (q i) (point (s i))
  have he := dist_triangle (q i) (q (s i)) (point (s i))
  rw [dist_comm (q (s i))] at he
  linarith only [ha,hc,he,hd i,h i,h (s i)]

end Seed88
