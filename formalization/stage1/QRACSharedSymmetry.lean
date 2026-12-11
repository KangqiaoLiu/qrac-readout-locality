import Mathlib.InformationTheory.Hamming
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace QRAC.SharedSymmetry

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Word (I : Type*) := I → Bool

def translation (a : Word I) : Word I ≃ Word I where
  toFun r j := a j ^^ r j
  invFun r j := a j ^^ r j
  left_inv r := funext fun j => by simp
  right_inv r := funext fun j => by simp

def error (f : Word I → Word I) (y : Word I) (j : I) : ℝ :=
  if f y j ≠ y j then 1 else 0

/-- Relabel coordinates by `σ`, xor by the seed mask `r`, then reconstruct. -/
def maskedInput (x r : Word I) (σ : Equiv.Perm I) : Word I :=
  translation (x ∘ σ.symm) r

/-- Undo the seed's xor at the coordinate corresponding to input query `i`. -/
def decoded (f : Word I → Word I) (x r : Word I) (σ : Equiv.Perm I) (i : I) : Bool :=
  f (maskedInput x r σ) (σ i) ^^ r (σ i)

omit [Fintype I] [DecidableEq I] in
theorem decoded_error (f : Word I → Word I) (x r : Word I) (σ : Equiv.Perm I) (i : I) :
    (if decoded f x r σ i ≠ x i then (1 : ℝ) else 0) = error f (maskedInput x r σ) (σ i) := by
  unfold decoded error
  have hh : maskedInput x r σ (σ i) = (x i ^^ r (σ i)) := by simp [maskedInput, translation]
  rw [hh]
  apply if_congr _ rfl rfl
  have hb (u v w : Bool) : ((u ^^ w) ≠ v) ↔ u ≠ (v ^^ w) := by
    cases u <;> cases v <;> cases w <;> decide
  exact hb _ _ _

theorem sum_permutation (g : I → ℝ) (i : I) :
    (Fintype.card I : ℝ) * (∑ σ : Equiv.Perm I, g (σ i)) =
      (Fintype.card (Equiv.Perm I) : ℝ) * (∑ j : I, g j) := by
  classical
  have hs (j : I) : (∑ σ : Equiv.Perm I, g (σ j)) = ∑ σ : Equiv.Perm I, g (σ i) := calc
    _ = ∑ σ : Equiv.Perm I, g ((σ * Equiv.swap i j) i) := by
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    _ = _ := Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) (fun σ => g (σ i))
  calc
    _ = ∑ j : I, ∑ σ : Equiv.Perm I, g (σ j) := by simp_rw [hs]; simp
    _ = ∑ σ : Equiv.Perm I, ∑ j : I, g (σ j) := Finset.sum_comm
    _ = _ := by simp_rw [Equiv.sum_comp]; simp

/-- For every fixed input and original coordinate, the uniform seed error
probability equals the original uniform bit error probability. The seed
consists of an independent uniform mask and coordinate permutation. -/
theorem uniform_mask_permutation_error (f : Word I → Word I) (x : Word I) (i : I) :
    (∑ σ : Equiv.Perm I, ∑ r : Word I, if decoded f x r σ i ≠ x i then (1 : ℝ) else 0) /
        ((Fintype.card (Equiv.Perm I) : ℝ) * Fintype.card (Word I)) =
      (∑ y : Word I, (hammingDist (f y) y : ℝ)) /
        ((Fintype.card (Word I) : ℝ) * Fintype.card I) := by
  classical
  have : Nonempty I := ⟨i⟩
  have : Nonempty (Word I) := ⟨fun _ => false⟩
  simp_rw [decoded_error]
  have hm (σ : Equiv.Perm I) :
      (∑ r : Word I, error f (maskedInput x r σ) (σ i)) = ∑ y : Word I, error f y (σ i) :=
    Equiv.sum_comp (translation (x ∘ σ.symm)) (fun y => error f y (σ i))
  have hd (y : Word I) : (hammingDist (f y) y : ℝ) = ∑ j : I, error f y j := by
    unfold hammingDist error
    rw [← Finset.sum_filter]
    simp
  simp_rw [hm, hd]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Equiv.Perm I)))]
  have h :=
    congrArg (fun z : Word I → ℝ => ∑ y : Word I, z y)
      (funext fun y : Word I => sum_permutation (error f y) i)
  simp only [← Finset.mul_sum] at h
  field_simp
  rw [mul_comm _ (Fintype.card I : ℝ), h, mul_comm]

#print axioms decoded_error
#print axioms sum_permutation
#print axioms uniform_mask_permutation_error

end QRAC.SharedSymmetry
