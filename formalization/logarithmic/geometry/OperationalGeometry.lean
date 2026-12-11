import HullDistribution
import HullSeparation
import PrivateRAC

open scoped BigOperators
namespace QRAC.Logarithmic
def biasCube (n : ℕ) (s : ℝ) := {y : Fin n → ℝ | ∀ i, |y i| ≤ s}
def supportsBias {n M : ℕ} (v : Fin M → Fin n → ℝ) (s : ℝ) : Prop :=
  ∀ a : Fin n → ℝ, ∃ u : Fin M, s * (∑ i, |a i|) ≤ ∑ i, a i*v u i
def withRowsAchievable {n M : ℕ} (v : Fin M → Fin n → ℝ) (s : ℝ) : Prop :=
  ∃ P : PrivateRAC n M, P.answer = v ∧ Guarantees P s

theorem cube_in_hull_of_support {n M : ℕ} (v : Fin M → Fin n → ℝ) {s : ℝ}
    (h : supportsBias v s) : biasCube n s ⊆ convexHull ℝ (Set.range v) := by
  intro y hy
  apply (hull_iff_direction v y).mpr
  intro a
  obtain ⟨u,hu⟩ := h a
  refine ⟨u,le_trans ?_ hu⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  calc
    a i*y i ≤ |a i*y i| := le_abs_self _
    _ = |a i| * |y i| := abs_mul _ _
    _ ≤ |a i| * s := mul_le_mul_of_nonneg_left (hy i) (abs_nonneg _)
    _ = _ := mul_comm _ _

theorem achievable_of_cube_in_hull {n M : ℕ} (v : Fin M → Fin n → ℝ)
    (hv : ∀ u i, |v u i| ≤ 1) {s : ℝ} (hs : 0 ≤ s)
    (hc : biasCube n s ⊆ convexHull ℝ (Set.range v)) : withRowsAchievable v s := by
  classical
  let vertex (x : Fin n → Bool) (i : Fin n) := s * inputSign (x i)
  have hvert (x : Fin n → Bool) : vertex x ∈ biasCube n s := by
    intro i
    cases h : x i <;> simp [vertex, inputSign,h,abs_of_nonneg hs]
  choose p hp hmass hexact using fun x =>
    (mem_convexHull_range_iff_exists_distribution v (vertex x)).mp (hc (hvert x))
  refine ⟨⟨v,hv,p,hp,hmass⟩,rfl,?_⟩
  intro x i
  change s ≤ inputSign (x i) * ∑ u, p x u*v u i
  rw [←hexact x i]
  cases h : x i <;> simp [vertex,inputSign,h]

theorem achievable_of_support {n M : ℕ} (v : Fin M → Fin n → ℝ) (hv : ∀ u i, |v u i| ≤ 1)
    {s : ℝ} (hs : 0 ≤ s) (h : supportsBias v s) :
    ∃ P : PrivateRAC n M, P.answer=v ∧ Guarantees P s :=
  achievable_of_cube_in_hull v hv hs (cube_in_hull_of_support v h)

theorem achievable_iff_support {n M : ℕ} (v : Fin M → Fin n → ℝ)
    (hv : ∀ u i, |v u i| ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    withRowsAchievable v s ↔ supportsBias v s := by
  constructor
  · rintro ⟨P,hv',hg⟩
    subst v
    exact support_of_guarantees P hg
  · exact achievable_of_support v hv hs

theorem achievable_iff_cube {n M : ℕ} (v : Fin M → Fin n → ℝ)
    (hv : ∀ u i, |v u i| ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    withRowsAchievable v s ↔ biasCube n s ⊆ convexHull ℝ (Set.range v) :=
  ⟨fun h => cube_in_hull_of_support v ((achievable_iff_support v hv hs).mp h),
    achievable_of_cube_in_hull v hv hs⟩

#print axioms achievable_of_support
#print axioms achievable_iff_support
#print axioms achievable_iff_cube
end QRAC.Logarithmic
