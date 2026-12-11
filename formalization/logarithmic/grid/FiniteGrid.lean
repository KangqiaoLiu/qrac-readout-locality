import Mathlib.Tactic

/-! Explicit signed coordinate grid for the l1 unit sphere. -/
noncomputable section
open scoped BigOperators
namespace QRAC.LogGrid
abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Grid (n K : ℕ) := Fin n → Bool × Fin (K+1)

def l1 {n : ℕ} (x : Vec n) : ℝ := ∑ i, |x i|
def dist1 {n : ℕ} (x y : Vec n) : ℝ := ∑ i, |x i-y i|
def project {n : ℕ} (x y : Vec n) : ℝ := ∑ i, x i * y i
lemma l1_nonneg {n : ℕ} (x : Vec n) : 0 ≤ l1 x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _
lemma coordinate_le {n : ℕ} (x : Vec n) (i : Fin n) : |x i| ≤ l1 x :=
  Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
lemma l1_le_add_dist {n : ℕ} (x y : Vec n) : l1 x ≤ l1 y + dist1 x y := by
  unfold l1 dist1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ = |y i + (x i-y i)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
lemma dist1_symm {n : ℕ} (x y : Vec n) : dist1 x y = dist1 y x := by
  unfold dist1
  apply Finset.sum_congr rfl
  intro i _
  exact abs_sub_comm _ _
lemma dist1_triangle {n : ℕ} (x y z : Vec n) : dist1 x z ≤ dist1 x y + dist1 y z := by
  unfold dist1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ = |(x i-y i)+(y i-z i)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
def unit {n : ℕ} (x : Vec n) : Vec n := fun i => x i / l1 x
lemma l1_unit {n : ℕ} {x : Vec n} (h : 0 < l1 x) : l1 (unit x) = 1 := by
  unfold l1 unit
  simp only [abs_div, abs_of_pos h]
  change (∑ i, |x i| / l1 x) = 1
  rw [← Finset.sum_div]
  exact div_self h.ne'
lemma dist1_unit {n : ℕ} {x : Vec n} (h : 0 < l1 x) : dist1 x (unit x) = |l1 x-1| := by
  calc
    _ = ∑ i, |x i| * |1-1/l1 x| := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← abs_mul]
      unfold unit
      congr 1
      ring
    _ = |l1 x| * |1-1/l1 x| := by rw [← Finset.sum_mul, abs_of_pos h]; rfl
    _ = _ := by rw [← abs_mul]; congr 1; field_simp [h.ne']
def raw {n K : ℕ} (z : Grid n K) : Vec n := fun i =>
  if (z i).1 then (((z i).2.val : ℝ)/K) else -(((z i).2.val : ℝ)/K)
def direction {n K : ℕ} (hn : 0 < n) (z : Grid n K) : Vec n :=
  if l1 (raw z)=0 then fun i => if i = ⟨0,hn⟩ then 1 else 0 else unit (raw z)
lemma direction_unit {n K : ℕ} (hn : 0<n) (z : Grid n K) :
    l1 (direction hn z)=1 := by
  by_cases h : l1 (raw z)=0
  · rw [direction,ite_eq_left h]; simp [l1,abs_ite]
  · rw [direction, ite_eq_right h]
    exact l1_unit (lt_of_le_of_ne (l1_nonneg _) (Ne.symm h))
def rounded {n K : ℕ} (x : Vec n) (hx : l1 x=1) : Grid n K := fun i =>
  (decide (0 ≤ x i), ⟨⌊(K:ℝ)*|x i|⌋₊, by
    apply Nat.lt_succ_of_le
    apply Nat.floor_le_of_le
    have hi := (coordinate_le x i).trans hx.le
    simpa using mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) K)⟩)
lemma raw_error {n K : ℕ} (hK : 0<K) (x : Vec n) (hx : l1 x=1) (i : Fin n) :
    |x i - raw (rounded (K:=K) x hx) i| ≤ 1/(K:ℝ) := by
  let a : ℝ := |x i|
  let v : ℝ := ⌊(K:ℝ)*a⌋₊
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  have hlo : v ≤ (K:ℝ)*a := Nat.floor_le (mul_nonneg hk.le (abs_nonneg _))
  have hhi : (K:ℝ)*a < v+1 := Nat.lt_floor_add_one _
  have hvle : v/(K:ℝ) ≤ a := (div_le_iff₀ hk).mpr (by simpa [mul_comm] using hlo)
  have herr : a-v/(K:ℝ) ≤ 1/(K:ℝ) := by
    apply (le_div_iff₀ hk).mpr
    rw [sub_mul,div_mul_cancel₀ _ hk.ne']
    nlinarith
  by_cases hs : 0 ≤ x i
  · have ha : a=x i := abs_of_nonneg hs
    change |x i - (if decide (0 ≤ x i) = true then v/K else -(v/K))| ≤ _
    simp only [hs,decide_true,ite_eq_left]
    rw [←ha, abs_of_nonneg (sub_nonneg.mpr hvle)]
    exact herr
  · have ha : a= -x i := abs_of_neg (lt_of_not_ge hs)
    change |x i - (if decide (0 ≤ x i) = true then v/K else -(v/K))| ≤ _
    simp only [hs,decide_false,Bool.false_eq_true,ite_false,sub_neg_eq_add]
    rw [abs_of_nonpos (by linarith : x i+v/K ≤ 0)]
    linarith
lemma grid_dist {n K : ℕ} (hK : 0<K) (x : Vec n) (hx : l1 x=1) :
    dist1 x (raw (rounded (K:=K) x hx)) ≤ (n:ℝ)/(K:ℝ) := by
  calc
    _ ≤ ∑ _i : Fin n, 1/(K:ℝ) := Finset.sum_le_sum (fun i _ => raw_error hK x hx i)
    _ = _ := by simp [div_eq_mul_inv]
theorem cover {n K : ℕ} (hn : 0<n) (hK : n<K) (x : Vec n) (hx : l1 x=1) :
    ∃ z : Grid n K, dist1 x (direction hn z) ≤ 2*(n:ℝ)/K := by
  let z := rounded (K:=K) x hx
  let y := raw z
  have g : dist1 x y ≤ (n:ℝ)/K := grid_dist (lt_trans hn hK) x hx
  have hk : (0:ℝ)<K := by exact_mod_cast lt_trans hn hK
  have hnK : (n:ℝ)/K < 1 := (div_lt_one hk).mpr (by exact_mod_cast hK)
  have lower := l1_le_add_dist x y
  have upper := l1_le_add_dist y x
  rw [dist1_symm y x] at upper
  rw [hx] at lower upper
  have hy : 0<l1 y := by linarith
  have hd : |l1 y-1| ≤ (n:ℝ)/K := by rw [abs_le]; constructor <;> linarith
  refine ⟨z, ?_⟩
  have he : direction hn z = unit y := ite_eq_right hy.ne'
  rw [he]
  calc
    _ ≤ dist1 x y + dist1 y (unit y) := dist1_triangle x y _
    _ ≤ _ := by rw [dist1_unit hy,mul_div_assoc]; linarith
theorem card_grid (n K : ℕ) : Fintype.card (Grid n K) = (2*(K+1))^n := by
  simp [Grid]
lemma project_lipschitz {n : ℕ} (x y d : Vec n) (hd : ∀ i, |d i|≤1) :
    project y d ≤ project x d + dist1 x y := by
  unfold project dist1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h : (y i-x i)*d i ≤ |x i-y i| := calc
    _ ≤ |(y i-x i)*d i| := le_abs_self _
    _ = |x i-y i| * |d i| := by rw [abs_mul,abs_sub_comm (y i)]
    _ ≤ |x i-y i| * 1 := mul_le_mul_of_nonneg_left (hd i) (abs_nonneg _)
    _ = _ := mul_one _
  linarith
theorem extend {n K : ℕ} (hn : 0<n) (hK : n<K) {U : Type*}
    (D : U → Vec n) (hD : ∀ u i, |D u i| ≤ 1) (b : ℝ)
    (hit : ∀ z : Grid n K, ∃ u, b ≤ project (direction hn z) (D u))
    (x : Vec n) (hx : l1 x=1) : ∃ u, b-2*(n:ℝ)/K ≤ project x (D u) := by
  obtain ⟨z,hz⟩ := cover hn hK x hx
  obtain ⟨u,hu⟩ := hit z
  exact ⟨u, by linarith [project_lipschitz x (direction hn z) (D u) (hD u)]⟩
#print axioms cover
#print axioms extend
#print axioms card_grid
end QRAC.LogGrid
