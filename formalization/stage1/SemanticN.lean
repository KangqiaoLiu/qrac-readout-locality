import TwoProbe
import Mathlib.Tactic
namespace QRAC.TwoProbe
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 8192
def cols : List Nat := [3, 7, 15, 31, 63, 127, 255, 511, 507, 1019, 2043, 2011, 2009, 4057, 3801, 3785, 7881, 6857, 6729, 6721, 4673, 4161, 4097, 1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096]
theorem colsEq : cols=columns := by decide
def packedLabel : Nat := 0x9246db8e492492591c6e49246db6d26e491b8dc6d36e491c8e48e38e48e4925b246e49247236da7248e392491b7249249249246e46e496496472472492491b92d92491c91c92591c8dc8dc69b69b91c91c6e46e49249238e48e391c91c9249248e491b69b8dc8dc6d36e491c6db6d269b8db69348a69b6d38e491b69b8dc92491b6e49247236da6e49236db6d26e491b8e49246e492492471c72471c8e491b8e491c8dc6d38dc6d38e491c69b8dc92491c6e46e49249238e4b2492491b92491c9258e49258e471c92471c9249248db9248e391c91c91cb248dc69b8dc69b71c8e471c8e46db69a6db69a71c8e371c8e396492c7246e471c92471c724964b249248e391cb2491c92491c8e48dc69b71c9249246e471c8e36db69a71c9249248e39259246e492471c71c72492492491b8e4b248dc6d38e491c9248e36e48e496492372492c7236da7248e37236da72492392492472492471c71c71c71cb24b24924b2491c91c91c91c924b248e48e49649249246e49249239248e392492392491b8e46e48e48e492591c92492592491b8e49248dc6d38dc91c69b69b69b69b8dc8dc8dc8dc8e48e38e48e491c91c91c91c8e49258e46e492491c92471c8e491c8e471c8dc6d38dc6d38dc8dc69b69b91c91c8e48e4924b248e48e391c91cb2491c8e491c69b8dc8dc6d38e491c8dc6d369b8dc69348a69b6d369b8dc69b8dc8e491c8e491c8e491b8e4b248dc6d38e491c69b8dc69b8dc8dc6d38dc6d369b6d369b6d369348a69348a69b8dc69b8dc8e491c8e491c8e491c8e491c8dc6d38dc6d36e46e49248e471c924964924924924b2592491c91c91c9248dc69b8dc69b91c8e491c8e49248e39248e391cb2491c92492492d9246e471c9249647249249249246db91c91c91c71c91c8e48dc69b71c9249246e471c8e36db69a71c9249246db6e49248e4b2471c71c92492492491c8e4b248dc6d38e491c8e48e48e48e492492492592492c92392cb2492491b92491b6e49248e492492491c92471c8e491c8e491c8dc6d38dc6d36e49248e48e49249249246db6e49249248db6e491b6db6d26db49b91b6e49246e46db9246db4926db6db9246db6db9248dc69b91c8e49248e46db9246db69a71c8e39248e371b9249246e492472496472471c7249246db924924b2492491c91cb258e48e48e49249246db9249248e392492396492491b9249246e48e492592471c9249659246db8e49248dc6d38e491c8e48e48e4b2492d9249249249248e392492392491b9249238e492492496592472471c71c8e4924b2491c8e491c8dc6d38e49248e49249249246db6db92492492492392492491b91b6e46e492492472472471c9249246db92492396592491cb248dc69b91c8e37248e471c9246db69a71b6da7248e371c92372472472472472472471c72492c92496492392492491c91c9258e49248e372492c9249247248e37236da72492492491b6e492472496472472472496492492392c92392491b92491b6e48e37249237249237249237236da7236da7236da7236da6e492472496472472471c71c8e4b2492491b8e491c8dc6d36e492492c9237249249246db6e49237236da6e491b6db6d26db49b91b6e49246e491b9249246db92492492471c91b91c69b69b8dc8dc8e48e491c91c8e48e3924b24b2492491b91c8e46e492472492c72492471c8e471c92471c8e471c8dc6d38e48e48e48e492492592492492c92492492392492491b91b6e46e48e492492471cb2491c8e491c8e491c8dc6d38dc6d369b8dc8e491c8e4924b2491c8e4b24b2cb6492491c92491b69b8dc8e491c8e471c8dc6d369b8dc8dc6d369b6d369348a69b8dc8e491c8e492492491b6e492492491b6e491b6db6d249b49b6db6db6e46e491b91b6e46e492492492492491b91b69b69b8dc8dc8e48e491c91c8e48e392492392492491b91b6e46e492492472492492491c8e492492491b8e491c8dc6d36e48e49248e372492492491b6e49237236da6e491b6db6d249b6db6e491b6e472492491b6e492492491c8e491c8dc6d369b8dc8e491c8e492492491b6e492392491b6e491b6db6d249b6db6e491b6e491c8dc6d369b8dc8dc6d369b6d369348a49b6db6e491b6e491b6db6d249b6db6db6d249b6d24924896db4d38e371c8e471c69b8dc69348a69b6d38dc6d369b8dc92471c8e48e48e491c69b8dc8dc6d38e491c92491b8e392492471c6e46e4b249248e48e48dc6d38e471c91c91c8e49248dc8dc69b69b8dc8dc69b69b91c91c8e48e491c91c8e38e48dc6d369b8dc8dc6d369b8dc69348a69b6d369348a69b6d38e491c69b8dc8e491b69b8dc8dc6d36e491c6db6d26e491b92591c6e4924b2591c8e48e48dc6d38e491c8dc6d38e491b8dc91c69b8dc8dc8dc69b69b91c91c8e4b2492491b8e38e372471c92c7249249658e49248dc6d38e471c91c91c8e49249246e49246e49249248e48e49246db9246db9249239249249649247246e4924b2c9248e491c91c92471c91cb24b2492491c8e48dc69b91c8e48dc69b91c9249246db91cb249248e372491c6e492492491c8e4b248dc6d38e491c8dc6d38e491c9259246e49249249238e48e492491b7249247236da72492372496472492c9249249248e491c91c92592492491c92492371c9248e48e491c8e48dc69b71c9249249237249237236da7234db7237249247248e39248dc6d38e491c92491b8e39246e46e46e46e49249248e492492591c92c92496492392392492472472472492496492c92492491c92471c92491b92491b9249246e46e4924b248e48e49659249248e39649239238e372471c6e492492471b8e49248dc6d36e491c6db6d26e491b6e49246e492492c9238e4b2492491b7249647236da7249236e49246e492492491b92491b6e491b6e491b6db6d26db6d26e49246e49249249238e48e37249237249237236da7236da4db4db72372371c72492392371c71c92492491c9249239237246e49246e492492cb248e49659249248e39649239238e371c7247246e471c9249248e491c9249246db91cb249248e371c8e48dc69b71c8e48dc69b71c8e36db69a71c8e36db69a4db71b72492371c71c92492371c91c924b2491c91b92492372492472492c9249239248e37249237249237236da7236da4db7237249237249249248e371c92492492372491b7236da4db7237248e371c8e36db69a4db7237236da4db6da4da4914da2926da4db6e34db69a6db49228a69a4d36db4d369a6db7234db8e37248e371c69a6db6db4d38e371c92371c6da7237234db92372492c7248e39246db4d38e371c92471c8e392492471c8e38e48e371c69a6db92471c9239249237246da7237234db8e372492471c8e39246db4d38e371c8dc6d38e391c9247248e49249249248e38e392471c92c96492491b92392372472492c9249249248e38e371c71c92491c92491c92391b71c71c8e38e36db6db69a69a71c71c9239237237236da6da4db4db7237237247248e39236db4d38e371c92471c8e39237246e492492492c9248e39249246db92491b92c92392392372472472472492c92c92492c92471c92491c9249649249237249249248e49249248e38e372492492491b7249237236da4db72372492372492492c92371c71c92491c92491b92491b7249247249249249239248e372491b72491b7236da7236da4db72372492372492c9248e371c92492491b7249237236da4db7237248e371c8e36db69a4db7237236da4db6da4da4914da2926da4db7234db6da7236db4d38e371c92371c6da7236e34db92372492c7248e392492471c9239649237246da7237234db92372492c72492392492471c92471c92c92492391b72472492c92c92c9248e39237247249239237237236da6da4db4db72372372472492392372471c92c96492491b92391b6e472492c96492c92c92c92372496496c9237249237236da4db72372492372492492491b6e492492491b6e491b6db6d24db7237249237249236e36da4db7237236da4db6da4da4912922924da4da4db4db6da6da4db4db7237237237236da6da4db4db7237237247249239237247249239237237236da6da4db4db72372372472492392372472492491b7249237236da4db7237248e37249237236da4db7237236da4db6da4da4912924da4db6da4db7237236da4db7237249237249237236da4db7237249237249237236da4db7237236da4db6da4da4912924da4db6da4db7237236da4db7237236da4db6da4da4912924da4db6da4db6da4da4912924da4da491292491291248
def rNat (s : Nat) : Nat := (packedLabel >>> (3*s)) &&& 7
def checkPoint (s : Nat) : Bool :=
 (decide (rNat s = 0 ↔ s = 0)) &&
 (cols.all fun g => decide (rNat s ≤ rNat (s ^^^ g) + 1)) &&
 (decide (s=0) || cols.any fun g => decide (rNat (s ^^^ g)+1 = rNat s))
def block (k : Nat) : Bool := (List.range 256).all fun j => checkPoint (256*k+j)
private theorem ck0 : block 0 = true := by decide
private theorem ck1 : block 1 = true := by decide
private theorem ck2 : block 2 = true := by decide
private theorem ck3 : block 3 = true := by decide
private theorem ck4 : block 4 = true := by decide
private theorem ck5 : block 5 = true := by decide
private theorem ck6 : block 6 = true := by decide
private theorem ck7 : block 7 = true := by decide
private theorem ck8 : block 8 = true := by decide
private theorem ck9 : block 9 = true := by decide
private theorem ck10 : block 10 = true := by decide
private theorem ck11 : block 11 = true := by decide
private theorem ck12 : block 12 = true := by decide
private theorem ck13 : block 13 = true := by decide
private theorem ck14 : block 14 = true := by decide
private theorem ck15 : block 15 = true := by decide
private theorem ck16 : block 16 = true := by decide
private theorem ck17 : block 17 = true := by decide
private theorem ck18 : block 18 = true := by decide
private theorem ck19 : block 19 = true := by decide
private theorem ck20 : block 20 = true := by decide
private theorem ck21 : block 21 = true := by decide
private theorem ck22 : block 22 = true := by decide
private theorem ck23 : block 23 = true := by decide
private theorem ck24 : block 24 = true := by decide
private theorem ck25 : block 25 = true := by decide
private theorem ck26 : block 26 = true := by decide
private theorem ck27 : block 27 = true := by decide
private theorem ck28 : block 28 = true := by decide
private theorem ck29 : block 29 = true := by decide
private theorem ck30 : block 30 = true := by decide
private theorem ck31 : block 31 = true := by decide
private theorem check_blocks {k : Nat} (hk : k<32) : block k = true := by
    interval_cases k
    · exact ck0
    · exact ck1
    · exact ck2
    · exact ck3
    · exact ck4
    · exact ck5
    · exact ck6
    · exact ck7
    · exact ck8
    · exact ck9
    · exact ck10
    · exact ck11
    · exact ck12
    · exact ck13
    · exact ck14
    · exact ck15
    · exact ck16
    · exact ck17
    · exact ck18
    · exact ck19
    · exact ck20
    · exact ck21
    · exact ck22
    · exact ck23
    · exact ck24
    · exact ck25
    · exact ck26
    · exact ck27
    · exact ck28
    · exact ck29
    · exact ck30
    · exact ck31
theorem every_point (s : Nat) (hs : s<8192) : checkPoint s = true := by
  have hb := check_blocks (k:=s/256) (by omega)
  have hh := (List.all_eq_true.mp hb) (s%256) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simpa [Nat.div_add_mod] using hh
private theorem cols_lt : ∀ g ∈ cols, g<8192 := by decide
private theorem bounded_move (s g : Nat) (hs : s<8192) (hg : g∈cols) : (s ^^^ g)<8192 :=
  @Nat.xor_lt_two_pow s g 13 hs (cols_lt g hg)
private theorem local_properties (s : Nat) (hs : s<8192) :
    (rNat s=0 ↔ s=0) ∧
    (∀ g∈cols, rNat s ≤ rNat (s ^^^ g)+1) ∧
    (s=0 ∨ ∃g∈cols, rNat (s ^^^ g)+1=rNat s) := by
  have h := every_point s hs
  simpa only [checkPoint,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    List.all_eq_true,List.any_eq_true,and_assoc] using h
def walkN (s : Nat) (moves : List Nat) : Nat := moves.foldl (· ^^^ ·) s
private theorem construct_walk (k s : Nat) (hs : s<8192) (hk : rNat s=k) :
    ∃ l : List Nat, (∀ g∈l, g∈cols) ∧ walkN s l=0 ∧ l.length=rNat s := by
  induction k generalizing s with
  | zero =>
    have hz := (local_properties s hs).1.mp hk
    exact ⟨[],by simp,by simpa [walkN] using hz, by simp [hk]⟩
  | succ k ih =>
    obtain ⟨hz,_,he⟩ := local_properties s hs
    have hn : s≠0 := fun h => by have hh := hz.mpr h; omega
    obtain ⟨g,hg,hd⟩ := he.resolve_left hn
    obtain ⟨l,hgood,hw,hl⟩ := ih (s ^^^ g) (bounded_move _ _ hs hg) (by omega)
    refine ⟨g::l,?_, hw, by simp [hl,hd]⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|h
    · exact hg
    · exact hgood j h
private theorem lower_walk (l : List Nat) (s : Nat) (hs : s<8192)
    (hgood : ∀g∈l,g∈cols) (hw : walkN s l=0) : rNat s≤l.length := by
  induction l generalizing s with
  | nil =>
    have hh : s=0 := hw
    simpa only [List.length_nil,Nat.le_zero] using (local_properties s hs).1.mpr hh
  | cons g l ih =>
    have hg := hgood g List.mem_cons_self
    have hl := ih (s ^^^ g) (bounded_move _ _ hs hg) (fun j hj => hgood j (List.mem_cons_of_mem g hj)) hw
    have hstep := (local_properties s hs).2.1 g hg
    simp only [List.length_cons]
    omega
theorem shortestN (s : Nat) (hs : s<8192) :
    (∃ l : List Nat, (∀ g ∈ l, g ∈ cols) ∧ walkN s l=0 ∧ l.length=rNat s) ∧
    (∀ l : List Nat, (∀ g ∈ l, g ∈ cols) → walkN s l=0 → rNat s≤l.length) :=
  ⟨construct_walk _ _ hs rfl, fun l => lower_walk l s hs⟩
theorem rank_sum_list : ((List.range 8192).map rNat).sum = 28992 := by decide
theorem rank_hist_list :
    (List.range 6).map (fun k => ((List.range 8192).map rNat).count k) =
    [1,36,486,2844,4673,152] := by decide
#print axioms shortestN
#print axioms rank_sum_list
#print axioms rank_hist_list
end QRAC.TwoProbe
