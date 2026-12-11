import Std

/-! Exact integer certificate for the two-probe code based on a 24-cycle plus
the matching with offsets 12,+7,-7. All equalities below are checked by the
ordinary Lean kernel (decide), not by a native evaluator. -/
namespace QRAC.TwoProbe
set_option exponentiation.threshold 8192

def matching : List (Nat × Nat) :=
  (List.range 24).filterMap fun i =>
    let j := (i + ([12,7,17][i % 3]!)) % 24
    if i < j then some (i,j) else none

def chords := (0,23) :: matching

def columns : List Nat :=
  (List.range 23).map (fun u => (chords.zipIdx).foldl
      (fun s entry => if entry.1.1 ≤ u ∧ u < entry.1.2
                      then s + 2^entry.2 else s) 0)
  ++ (List.range chords.length).map (fun i => 2^i)

theorem graph_dimensions : chords.length = 13 ∧ columns.length = 36 := by decide

/-- Indicator bitmap of the 8192 consecutive syndrome indices. -/
def fullMask : Nat := 2^8192 - 1
/-- Periodic runs of 2^j low bits set, then 2^j bits unset. -/
def lowMask (j : Nat) := fullMask / (2^(2^j) + 1)
/-- Swap adjacent blocks of width 2^j in a bitmap, implementing s ↦ s XOR 2^j. -/
def swap (j v : Nat) : Nat :=
  let b := 2^j
  let a := lowMask j
  ((v &&& a) <<< b) ||| ((v >>> b) &&& a)
/-- Move each set syndrome by XOR with a parity-check column. -/
def translate (h v : Nat) : Nat :=
  (List.range 13).foldl (fun w j => if h.testBit j then swap j w else w) v
/-- Ball of radius r+1 is the ball of radius r plus one generator. -/
def expand (v : Nat) : Nat :=
  columns.foldl (fun w h => w ||| translate h v) v
def ball : Nat → Nat
  | 0 => 1
  | r+1 => expand (ball r)
/-- Parallel binary summation of the population counts in each block. -/
def pop (v : Nat) : Nat :=
  (List.range 13).foldl (fun w j =>
    (w &&& lowMask j) + ((w >>> (2^j)) &&& lowMask j)) v

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem ballCounts :
    [pop (ball 0), pop (ball 1), pop (ball 2), pop (ball 3),
     pop (ball 4), pop (ball 5)] = [1,37,523,3367,8040,8192] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem covers : ball 5 = fullMask := by decide

def countsD (b : List Nat) := List.zipWith (· - ·) b (0::b)
def totalD (ds : List Nat) : Nat :=
  (ds.zipIdx).foldl (fun t x => t+x.1*x.2) 0
theorem histogram :
  countsD [pop (ball 0),pop (ball 1),pop (ball 2),pop (ball 3),pop (ball 4),pop (ball 5)]
    = [1,36,486,2844,4673,152] := by rw [ballCounts]; decide
theorem numerator : totalD [1,36,486,2844,4673,152] = 28992 := by decide
/-- Integer success numerator and denominator reduce to 1385/1536. -/
theorem successCross : (8192*36-28992)*1536 = 1385*(8192*36) := by decide
/-- Strict comparison of squared biases, without floating-point arithmetic. -/
theorem strictlyAbove : (2*1385-1536)^2*36 > 23*1536^2 := by decide
theorem squaredGap : (2*1385-1536)^2*36*589824 =
    (23*589824 + 3857*36)*1536^2 := by decide
#print axioms graph_dimensions
#print axioms ballCounts
#print axioms covers
#print axioms histogram
#print axioms numerator
#print axioms successCross
#print axioms strictlyAbove
#print axioms squaredGap
end QRAC.TwoProbe
