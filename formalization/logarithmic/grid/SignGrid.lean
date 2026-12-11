import GridOperational
import CubeTransfer

/-! The sampled Boolean sign book is used as its actual decoder. -/
noncomputable section
open scoped BigOperators
namespace QRAC.LogGrid

theorem sign_rac_of_grid {n K M : ℕ} (hn : 0<n) (hK : n<K)
    (C : Fin M → Fin n → Bool) (b : ℝ) (hs : 0 ≤ b-2*(n:ℝ)/K)
    (hit : ∀ z : Grid n K, ∃ j : Fin M, b ≤
      ∑ k, direction hn z k * QRAC.LogLower.sign (C j k)) :
    ∃ P : QRAC.Logarithmic.PrivateRAC n M,
      P.answer=(fun j k => QRAC.LogLower.sign (C j k)) ∧
      QRAC.Logarithmic.Guarantees P (b-2*(n:ℝ)/K) := by
  apply achievable_of_grid hn hK (fun j k => QRAC.LogLower.sign (C j k)) _ b hs hit
  intro j k
  cases h : C j k <;> norm_num [QRAC.LogLower.sign,h]

#print axioms sign_rac_of_grid
end QRAC.LogGrid
