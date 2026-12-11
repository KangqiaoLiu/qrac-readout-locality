import Mathlib.Tactic
import Mathlib.Combinatorics.Pigeonhole
open scoped BigOperators
namespace QRAC.LogUpper

def exceptions {U A : Type*} [Fintype U] [DecidableEq A] (a0 : A) (p : U → A) : Finset U :=
  Finset.univ.filter fun u => p u ≠ a0

def unpackSlots {U A : Type*} [DecidableEq U] (a0 : A) :
    (k : Nat) → (Fin k → Option (U × A)) → U → A
  | 0, _ => fun _ => a0
  | k+1, c =>
    let tail := unpackSlots a0 k (fun i => c i.succ)
    match c 0 with
    | none => tail
    | some (j,a) => Function.update tail j a

theorem none_unpacks {U A : Type*} [DecidableEq U] (a0 : A) (k : Nat) :
    unpackSlots (U:=U) a0 k (fun _ => none) = fun _ => a0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem encodable_exception_pattern {U A : Type*} [Fintype U] [DecidableEq U] [DecidableEq A]
    (a0 : A) (k : Nat) (p : U → A) (h : (exceptions a0 p).card ≤ k) :
    ∃ s : Fin k → Option (U×A), unpackSlots a0 k s = p := by
  classical
  induction k generalizing p with
  | zero =>
    have hz : exceptions a0 p = ∅ := Finset.card_eq_zero.mp (by omega)
    refine ⟨fun _ => none,funext fun u => ?_⟩
    change a0 = p u
    have hd : p u = a0 := by
      by_contra hh
      have : u ∈ exceptions a0 p := by simp [exceptions,hh]
      simp [hz] at this
    exact hd.symm
  | succ k ih =>
    by_cases hall : ∀ u, p u = a0
    · exact ⟨fun _ => none, (none_unpacks a0 (k+1)).trans (funext fun u => (hall u).symm)⟩
    · obtain ⟨u,hu⟩ := not_forall.mp hall
      let q := Function.update p u a0
      have hmem : u ∈ exceptions a0 p := by simp [exceptions,hu]
      have hq : exceptions a0 q = (exceptions a0 p).erase u := by
        ext i
        by_cases hi : i=u <;> simp [exceptions,q,hi,Function.update_of_ne]
      have hk : (exceptions a0 q).card ≤ k := by
        rw [hq,Finset.card_erase_of_mem hmem]
        omega
      obtain ⟨s,hs⟩ := ih q hk
      let head : Fin (k+1) → Option (U×A) := Fin.cases (some (u,p u)) s
      refine ⟨head,?_⟩
      simp only [head,unpackSlots,Fin.cases_zero,Fin.cases_succ,hs]
      funext i
      by_cases he : i=u <;> simp [he,q,Function.update_of_ne]

theorem exception_count_swap {X U A : Type*} [Fintype X] [Fintype U] [DecidableEq A]
    (a0 : A) (r : X→U→A) :
    (∑ x, (exceptions a0 (r x)).card) =
    ∑ u, (Finset.univ.filter (fun x => r x u ≠ a0)).card := by
  simp only [exceptions,Finset.card_filter]; exact Finset.sum_comm

theorem exists_large_sparse_fiber {X U A : Type*} [Fintype X] [Fintype U] [Fintype A]
    [DecidableEq A] [DecidableEq U]
    (a0 : A) (r : X → U → A) (K : Nat)
    (h : 2 * (∑ u, (Finset.univ.filter (fun x => r x u ≠ a0)).card)
      ≤ (K+1) * Fintype.card X) :
    ∃ y : U → A, Fintype.card X ≤
      2 * (1 + Fintype.card U * Fintype.card A)^K *
        (Finset.univ.filter (fun x => r x = y)).card := by
  classical
  let d x := (exceptions a0 (r x)).card
  let G := Finset.univ.filter fun x => d x ≤ K
  let B := Finset.univ.filter fun x => ¬d x ≤ K
  have hpart : G.card+B.card=Fintype.card X := by
    simpa [G,B] using
      (Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun x => d x ≤ K))
  have hm : (K+1) * B.card ≤ ∑ x, d x := calc
    _ = ∑ _x ∈ B, (K+1) := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ B, d x := Finset.sum_le_sum fun x hx => by have hx' := (Finset.mem_filter.mp hx).2; omega
    _ ≤ ∑ x, d x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; omega)
  have hm2 : (K+1)*(2*B.card) ≤ (K+1)*Fintype.card X := calc
    _ = 2*((K+1)*B.card) := by ring
    _ ≤ 2*(∑ x, d x) := Nat.mul_le_mul_left _ hm
    _ = 2*(∑ u, (Finset.univ.filter (fun x => r x u ≠ a0)).card) :=
      congrArg (2*·) (exception_count_swap a0 r)
    _ ≤ _ := h
  have hhalf : Fintype.card X ≤ 2 * G.card := by
    have hb : 2*B.card ≤ Fintype.card X := (Nat.le_of_mul_le_mul_left hm2 (by omega))
    omega
  let tag (x : X) : Fin K → Option (U×A) :=
    if hx : d x ≤ K then Classical.choose (encodable_exception_pattern a0 K (r x) hx)
    else (fun _ => none)
  have htag {x : X} (hx : x∈G) : unpackSlots a0 K (tag x) = r x := by
    have hgood := (Finset.mem_filter.mp hx).2
    simp only [tag, dite_eq_left hgood]
    exact Classical.choose_spec (encodable_exception_pattern a0 K (r x) hgood)
  let fcount := fun (y : U → A) => (Finset.univ.filter (fun x => r x = y)).card
  have hn : (Finset.univ : Finset (U→A)).Nonempty := ⟨fun _ => a0,Finset.mem_univ _⟩
  obtain ⟨y,_,hy⟩ := Finset.exists_max_image Finset.univ fcount hn
  have hG : G.card ≤ (1+Fintype.card U*Fintype.card A)^K * fcount y := calc
    _ = ∑ c : Fin K → Option (U×A), (G.filter fun x => tag x=c).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ c : Fin K → Option (U×A), fcount y := by
      apply Finset.sum_le_sum
      intro c _
      apply le_trans _ (hy (unpackSlots a0 K c) (Finset.mem_univ _))
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (htag hx).symm.trans (by rw [he])⟩
    _ = _ := by simp [Nat.add_comm]
  exact ⟨y, hhalf.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hG)⟩
#print axioms exists_large_sparse_fiber
end QRAC.LogUpper
