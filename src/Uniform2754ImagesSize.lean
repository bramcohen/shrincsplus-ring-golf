import Std
namespace Alias29.U2754.Images.Format
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 24000

def path (a b : Nat) : List Nat :=
  let n := 3 + a + b
  [8] ++ ([7,9,9,4,4].take n).reverse ++
  [0] ++ [6,8,9,7,6,5,5].reverse ++
  [0] ++ ([6,8,9,7,6,5,4,4].take (8-a)).reverse ++
  [0] ++ [6,9,9,7,6,5,5].reverse ++
  [0] ++ ([8,7,6,4,4,4].take (6-b)).reverse

def widths (a b : Nat) := (path a b).map (fun n => 120-n)
theorem stream : ∀ a b : Fin 2, (widths a.val b.val).length = 36 ∧
    (widths a.val b.val).sum = 4112 := by decide +kernel

def front : List Nat := List.replicate 133 (2^120) ++ [2^4112,16,2^4] ++
  List.replicate 4 (2^104) ++ [2^80,2^88,2^128]
def tail : List Nat := [1,1,1,1,10,9,10,12,5,557,79,78,79,78,2,1,135] ++
  List.replicate 168 131
theorem space : front.length = 143 ∧ tail.length = 185 ∧
    front.prod = 256^2599 ∧ 256^154 < tail.prod ∧ tail.prod ≤ 256^155 := by
  decide +kernel

theorem minimal : 256^2753 < front.prod * tail.prod ∧ front.prod * tail.prod ≤ 256^2754 := by
  decide +kernel
#print axioms stream
#print axioms minimal
end Alias29.U2754.Images.Format
