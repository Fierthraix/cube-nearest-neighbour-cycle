import FourierBound
import Mathlib.Tactic.FinCases

/-! Projection from a face layer and the new one-point correction for the cube LP. -/
noncomputable section
namespace BoxLP.Layers
open Finset

abbrev Pair := Fin 2 → ℝ
def d2 (a b : Pair) := (a 0 - b 0)^2 + (a 1 - b 1)^2

/-- The only external planar packing input. -/
def Square19 : Prop :=
  ∀ q : Fin 19 → Pair, (∀ i k, 0 ≤ q i k ∧ q i k ≤ 1) →
    ∃ i j, i ≠ j ∧ d2 (q i) (q j) ≤ ((2896:ℝ)/10000)^2

def proj (p : Space) (k : Fin 3) : Pair := fun j =>
  if k = 0 then (if j = 0 then p 1 else p 2)
  else if k = 1 then (if j = 0 then p 0 else p 2)
  else (if j = 0 then p 0 else p 1)

theorem decomp (p q : Space) (k : Fin 3) :
    dist p q ^ 2 = d2 (proj p k) (proj q k) + (p k - q k)^2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply,Real.norm_eq_abs,sq_abs]
  fin_cases k <;> norm_num [d2,proj] <;> ring

abbrev shallow (k : Fin 3) (s : ℝ) (x : Pt) := 211/1500 < s*x k

theorem face_count (hs : Square19) {n : ℕ} (p : Fin n → Space)
    (hb : ∀ i k, 0 ≤ p i k ∧ p i k ≤ 1)
    (hd : ∀ i j, i ≠ j → 3/10 ≤ dist (p i) (p j)) (k : Fin 3)
    (s : ℝ) (sgn : s = 1 ∨ s = -1) :
    (∑ i, if shallow k s (scaled (p i)) then (1:ℝ) else 0) ≤ 18 := by
  classical
  let I := univ.filter (fun i => shallow k s (scaled (p i)))
  have hn : I.card ≤ 18 := by
    by_contra! h
    have he : Nonempty (Fin 19 ↪ I) := by
      apply Function.Embedding.nonempty_of_card_le
      rw [Fintype.card_fin, Fintype.card_coe]
      exact h
    obtain ⟨e⟩ := he
    let q : Fin 19 → Pair := fun i => proj (p (e i)) k
    have hq (i : Fin 19) (j : Fin 2) : 0 ≤ q i j ∧ q i j ≤ 1 := by
      unfold q proj
      split_ifs <;> apply hb
    obtain ⟨i,j,hij,hij'⟩ := hs q hq
    have hd' := hd (e i) (e j) (fun h => hij (e.injective (Subtype.ext h)))
    have hdist := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/10) hd' 2
    rw [decomp _ _ k] at hdist
    have mem (a : Fin 19) := (mem_filter.mp (e a).property).2
    have hi := mem i
    have hj := mem j
    unfold shallow scaled at hi hj
    have hgap : |p (e i) k - p (e j) k| ≤ 78/1000 := by
      rcases sgn with rfl|rfl <;> rw [abs_le] <;> constructor <;>
        linarith only [hi,hj,(hb (e i) k).1,(hb (e j) k).1,(hb (e i) k).2,(hb (e j) k).2]
    have hgap2 := pow_le_pow_left₀ (abs_nonneg _) hgap 2
    rw [sq_abs] at hgap2
    unfold q at hij'
    linarith only [hij',hdist,hgap2]
  rw [← sum_filter]
  change (∑ _i ∈ I, (1:ℝ)) ≤ 18
  simpa using (show (I.card:ℝ) ≤ 18 by exact_mod_cast hn)

def hits (x : Pt) : ℝ := by
  classical
  exact ∑ k, ((if shallow k 1 x then (1:ℝ) else 0) +
    (if shallow k (-1) x then (1:ℝ) else 0))

theorem total_count (hs : Square19) {n : ℕ} (p : Fin n → Space)
    (hb : ∀ i k, 0 ≤ p i k ∧ p i k ≤ 1)
    (hd : ∀ i j, i ≠ j → 3/10 ≤ dist (p i) (p j)) :
    ∑ i, hits (scaled (p i)) ≤ 108 := by
  classical
  unfold hits
  rw [sum_comm]
  have h (k : Fin 3) :
      (∑ i, ((if shallow k 1 (scaled (p i)) then (1:ℝ) else 0) +
        (if shallow k (-1) (scaled (p i)) then (1:ℝ) else 0))) ≤ 36 := by
    rw [sum_add_distrib]
    linarith only [face_count hs p hb hd k 1 (.inl rfl),face_count hs p hb hd k (-1) (.inr rfl)]
  exact (sum_le_sum (s:=univ) (fun k _ => h k)).trans (by norm_num)

def LayerTest (rs : List Row) :=
  ∀ x : Pt, (∀ k, |x k| ≤ 1/6) →
    (4999:ℝ)/5000 ≤ G rs x + (147288032/1000000000)*(hits x - 108/103)

theorem occupancy {rs : List Row} (hm : mass rs ≤ 102850000000)
    (hlo : LayerTest rs) (hhi : UpperTest rs)
    {n : ℕ} (p : Fin n → Space) (hb : ∀ i k, 0 ≤ p i k ∧ p i k ≤ 1)
    (hd : ∀ i j, i ≠ j → 3/10 ≤ dist (p i) (p j)) : 0 < n →
    (n:ℝ)*(4999/5000) -
      (147288032/1000000000)*((∑ i, hits (scaled (p i))) - n*(108/103)) ≤
      10285/100 + n*(1/1000) := by
  intro hn
  let x : Fin n → Pt := fun i => scaled (p i)
  have hbox (i : Fin n) (k : Fin 3) : |x i k| ≤ 1/6 := by
    unfold x scaled
    rw [abs_le]
    constructor <;> linarith only [(hb i k).1,(hb i k).2]
  have h0 : F rs 0 ≤ 10285/100 := by
    rw [at_zero]
    have hh : (mass rs : ℝ) ≤ 102850000000 := by exact_mod_cast hm
    linarith only [hh]
  have h1 (i j : Fin n) : F rs (x i-x j) ≤
      (if i = j then (10285:ℝ)/100 else 0) + 1/1000 := by
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl,sub_self]
      linarith only [h0]
    rw [ite_eq_right hij,zero_add]
    apply hhi
    · intro k
      rw [Pi.sub_apply]
      exact (abs_sub _ _).trans (by linarith only [hbox i k,hbox j k])
    · unfold x
      rw [scaled_distance]
      linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/10) (hd i j hij) 2]
  have h2 (i : Fin n) : ∑ j, F rs (x i-x j) ≤ (10285:ℝ)/100 + n * (1/1000) := by
    refine (sum_le_sum (s:=univ) (fun j _ => h1 i j)).trans ?_
    simp [sum_add_distrib]
  have h3 : (n:ℝ)*(4999/5000) - (147288032/1000000000)*((∑ i, hits (x i)) - n*(108/103)) ≤ ∑ i, G rs (x i) := by
    have he := sum_le_sum (s:=univ) (fun i _ => hlo (x i) (hbox i))
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib,← mul_sum,
      sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
    linarith only [he]
  have h4 := sum_le_sum (s:=univ) (fun i _ => h2 i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h4
  have h5 := ((mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ n)).trans
    (quadratic rs x)).trans h4
  exact le_of_mul_le_mul_left h5 (by exact_mod_cast hn : (0:ℝ) < n)

theorem packing {rs : List Row} (hm : mass rs ≤ 102850000000)
    (hs : Square19) (hlo : LayerTest rs) (hhi : UpperTest rs)
    {n : ℕ} (p : Fin n → Space) (hb : ∀ i k, 0 ≤ p i k ∧ p i k ≤ 1)
    (hd : ∀ i j, i ≠ j → 3/10 ≤ dist (p i) (p j)) : n ≤ 102 := by
  by_contra! hn
  have hn' : (103:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have h1 := occupancy hm hlo hhi p hb hd (by omega)
  have h2 := total_count hs p hb hd
  linarith only [h1,h2,hn']

end BoxLP.Layers
