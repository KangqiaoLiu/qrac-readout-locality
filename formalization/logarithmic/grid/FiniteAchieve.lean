import SignGrid
import RandomBook

/-! Finite achievability for concrete values of n, M and threshold b. -/
noncomputable section
open scoped BigOperators
namespace QRAC.LogGrid

theorem finite_achieve {n M : ℕ} (hn : 2≤n) (b s : ℝ) (hb : 0≤b) (hu : b≤1/2)
    (hs : 0≤s) (hmargin : s≤b-2/(n:ℝ))
    (hsize : (n:ℝ)*Real.log (2*((n:ℝ)^2+1)) <
      (M:ℝ)*Real.exp (-(QRAC.LogLower.logMajorant b n))/24) :
    ∃ (C : Fin M→Fin n→Bool) (P : QRAC.Logarithmic.PrivateRAC n M),
      P.answer = (fun j k=>QRAC.LogLower.sign (C j k)) ∧ QRAC.Logarithmic.Guarantees P s := by
  have hn₀ : 0<n := by omega
  have hK : n<n^2 := by nlinarith [Nat.mul_self_le_mul_self hn]
  have hc : 0<(Fintype.card (Grid n (n^2)):ℝ) := by rw [card_grid]; positivity
  have hl : Real.log (Fintype.card (Grid n (n^2)):ℝ) =
      (n:ℝ)*Real.log (2*((n:ℝ)^2+1)) := by rw [card_grid]; push_cast; rw [Real.log_pow]
  have hcard : (Fintype.card (Grid n (n^2)):ℝ) <
      Real.exp ((M:ℝ)*QRAC.LogLower.oneHit b n) := by
    apply (Real.log_lt_iff_lt_exp hc).mp
    rw [hl,QRAC.LogLower.oneHit]
    simpa only [mul_div_assoc] using hsize
  obtain ⟨C,hC⟩ := QRAC.LogLower.sign_book_on_net (M:=M)
    (fun z : Grid n (n^2) => direction hn₀ z) (direction_unit hn₀) b hb hu hcard
  have hmargin' : s ≤ b-2*(n:ℝ)/(n^2:ℕ) := by rw [sq_mesh_cost n hn]; exact hmargin
  obtain ⟨P,hP,hg⟩ := sign_rac_of_grid hn₀ hK C b (hs.trans hmargin') hC
  exact ⟨C,P,hP, fun x i => hmargin'.trans (hg x i)⟩

#print axioms finite_achieve
end QRAC.LogGrid
