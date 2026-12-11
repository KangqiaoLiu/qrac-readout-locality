import Likelihood
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
/-! Counting a deterministic sign book that simultaneously covers a finite family. -/
noncomputable section
namespace QRAC.LogLower
set_option autoImplicit false
open scoped BigOperators
open Finset

theorem cube_unif_count (n : ℕ) (f : List Bool → ℝ) :
    (2:ℝ)^n * cube 0 n f = ∑ x : Fin n → Bool, f (List.ofFn x) := by
  classical
  induction n generalizing f with
  | zero => simp [cube]
  | succ n ih =>
    have es := (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp
      (fun x => f (List.ofFn x))
    rw [←es, Fintype.sum_prod_type, Fintype.sum_bool]
    change _ = (∑ y:Fin n→Bool, f (List.ofFn (Fin.cons true y))) +
                 ∑ y:Fin n→Bool, f (List.ofFn (Fin.cons false y))
    simp only [List.ofFn_cons]
    rw [←ih (fun x=>f (true::x)),←ih (fun x=>f (false::x))]
    simp [cube,pow_succ]; ring

theorem weight_sum {n : ℕ} (a : Fin n→ℝ) :
    ((List.ofFn a).map abs).sum = ∑ i, |a i| := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ, Fin.sum_univ_succ]; simp only [List.map_cons,List.sum_cons,ih]

theorem coord_score {n : ℕ} (a : Fin n→ℝ) (x : Fin n→Bool) :
    centered 0 (List.ofFn a) (List.ofFn x) = ∑ i, a i*sign (x i) := by
  induction n with
  | zero => simp [centered]
  | succ n ih => rw [List.ofFn_succ,List.ofFn_succ (f:=x),Fin.sum_univ_succ]; simp [centered,ih]

def hits {n : ℕ} (a : Fin n→ℝ) (b : ℝ) : Finset (Fin n→Bool) :=
  univ.filter (fun x=> b ≤ ∑ i, a i*sign (x i))

def oneHit (b : ℝ) (n : ℕ) : ℝ := Real.exp (-(logMajorant b n))/24

theorem hit_count {n : ℕ} (a : Fin n→ℝ) (b : ℝ) (hb : 0≤b) (hu : b≤1/2)
    (hw : ∑ i, |a i| = 1) :
    oneHit b n * (Fintype.card (Fin n→Bool):ℝ) ≤ (hits a b).card := by
  classical
  have h := uniform_projection_tail b hb hu (List.ofFn a) ((weight_sum a).trans hw)
  simp only [List.length_ofFn] at h
  have h' := mul_le_mul_of_nonneg_left h (by positivity : 0≤(2:ℝ)^n)
  rw [cube_unif_count] at h'
  simpa [oneHit,hits,coord_score, hit, sub_nonneg, Finset.sum_boole, mul_comm] using h'

theorem oneHit_nonneg (b : ℝ) (n : ℕ) : 0≤oneHit b n := by
  exact div_nonneg (Real.exp_pos _).le (by norm_num)
theorem oneHit_le_one (b : ℝ) (hb : 0≤b) (n : ℕ) : oneHit b n ≤ 1 := by
  have hK : 0≤logMajorant b n := by unfold logMajorant aCut; positivity
  have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hK)
  unfold oneHit; linarith

theorem finite_hitbook {I X : Type*} [Fintype I] [Fintype X] [Nonempty X]
    (M : ℕ) (g : I → Finset X) (q : ℝ) (_hq : q ≤ 1)
    (hrow : ∀ i, q*(Fintype.card X:ℝ) ≤ (g i).card)
    (hsize : (Fintype.card I:ℝ)*(1-q)^M < 1) :
    ∃ C : Fin M→X, ∀ i, ∃ j, C j ∈ g i := by
  classical
  by_contra! hn
  let B (i:I) := Fintype.piFinset (fun _:Fin M => (g i)ᶜ)
  have hcover : (univ : Finset (Fin M→X)) ⊆ univ.biUnion B := by
    intro C _
    obtain ⟨i,hi⟩ := hn C
    exact mem_biUnion.mpr ⟨i,mem_univ _,Fintype.mem_piFinset.mpr (fun j => mem_compl.mpr (hi j))⟩
  have hN : Fintype.card (Fin M→X) ≤ ∑ i, (B i).card :=
    card_univ.symm.le.trans ((card_le_card hcover).trans card_biUnion_le)
  have hR : ((Fintype.card X:ℝ)^M) ≤ ∑ i, ((B i).card:ℝ) := by
    rw [Fintype.card_pi_const] at hN; exact_mod_cast hN
  let N : ℝ := Fintype.card X
  have hNpos : 0<N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  have hSm (i:I) : ((B i).card:ℝ) ≤ (N*(1-q))^M := by
    dsimp [B]; rw [Fintype.card_piFinset_const, Nat.cast_pow]
    apply pow_le_pow_left₀ (by positivity)
    have hh : ((g i)ᶜ.card:ℝ)+((g i).card:ℝ) = N := by
      dsimp [N]; exact_mod_cast Finset.card_compl_add_card (g i)
    nlinarith only [hh, hrow i]
  have hS := hR.trans (Finset.sum_le_sum (fun i _ => hSm i))
  simp only [sum_const,card_univ,nsmul_eq_mul] at hS
  rw [mul_pow] at hS
  have hContr := mul_lt_mul_of_pos_right hsize (pow_pos hNpos M)
  change N^M ≤ (Fintype.card I:ℝ)*(N^M*(1-q)^M) at hS
  nlinarith only [hS,hContr]

theorem finite_hitbook_exp {I X : Type*} [Fintype I] [Fintype X] [Nonempty X]
    (M : ℕ) (g : I → Finset X) (q : ℝ) (hq : q ≤ 1)
    (hrow : ∀ i, q*(Fintype.card X:ℝ) ≤ (g i).card)
    (hsize : (Fintype.card I:ℝ) < Real.exp ((M:ℝ)*q)) :
    ∃ C : Fin M→X, ∀ i, ∃ j, C j ∈ g i := by
  apply finite_hitbook M g q hq hrow
  have h₂ : 1-q ≤ Real.exp (-q) := by linarith [Real.add_one_le_exp (-q)]
  calc
    _ ≤ (Fintype.card I:ℝ) * (Real.exp (-q))^M :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hq) h₂ M) (by positivity)
    _ = (Fintype.card I:ℝ)*Real.exp (-((M:ℝ)*q)) := by rw [←Real.exp_nat_mul]; congr 2; ring
    _ < Real.exp ((M:ℝ)*q)*Real.exp (-((M:ℝ)*q)) :=
      mul_lt_mul_of_pos_right hsize (Real.exp_pos _)
    _ = _ := by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]

theorem sign_book_on_net {n M : ℕ} {I : Type*} [Fintype I]
    (dirs : I→Fin n→ℝ) (hn : ∀ i, ∑ k, |dirs i k| = 1)
    (b : ℝ) (hb : 0≤b) (hu : b≤1/2)
    (hsize : (Fintype.card I:ℝ) < Real.exp ((M:ℝ)*oneHit b n)) :
    ∃ C : Fin M→Fin n→Bool, ∀ i, ∃ j, b ≤ ∑ k, dirs i k * sign (C j k) := by
  classical
  obtain ⟨C,hC⟩ := finite_hitbook_exp M (fun i=> hits (dirs i) b) (oneHit b n)
    (oneHit_le_one b hb n) (fun i=>hit_count _ _ hb hu (hn i)) hsize
  refine ⟨C,?_⟩
  intro i
  obtain ⟨j,hj⟩ := hC i
  exact ⟨j,(Finset.mem_filter.mp hj).2⟩

#print axioms sign_book_on_net
end QRAC.LogLower
