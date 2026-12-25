import Uniform2753Compact
namespace Uniform2753.Bridge.Tree.Levels.Storage
open ShrincsGolfCandidate.Match
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

abbrev Schedule := List (ℕ × ℕ)

def fits : Schedule → ℕ → Shape → Bool
  | [], r, .join m n _ (.leaf x) (.leaf y) => decide (m = 1 ∧ n ≤ r ∧ x ≤ r ∧ y ≤ r)
  | [], r, .leaf n => decide (n ≤ r)
  | [], _, _ => false
  | (_,c) :: _, _, .leaf n => decide (n ≤ 2*c)
  | (b,c) :: xs, r, .join m n _ l u =>
    decide (m ≤ b ∧ n ≤ c) && fits xs r l && fits xs r u

def bytes (r : ℕ) (d : ℕ) : Schedule → ℕ × ℕ
  | [] => (2^(d+1)*24*r, 2^(d+1)*8*(if d = 0 then 1 else 2))
  | (b,c)::xs =>
    let t := bytes r (d+1) xs
    (2^(d+1)*24*2*c + t.1, 2^(d+1)*8*(if d = 0 then 1 else 2)*b + t.2)

def room (s : Schedule) (r shift a b : ℕ) : Prop :=
  let t := bytes r 0 s
  0x190000 + t.1 + shift + a = 0x58c000 ∧
  0x5b8000 + t.2 + b = 0xdd3000 + shift

def h0 : Schedule := [(124,10611),(512,2430),(256,861),(128,385),(64,198),(32,112),(16,72),(16,64)]
def h1 : Schedule := [(78,9270),(512,2283),(256,841),(128,385),(54,185),(32,112),(16,75),(16,68),(1,9)]
def h2 : Schedule := [(90,10988),(512,2482),(256,878),(128,395),(60,199),(32,118),(16,79),(8,61)]
def h3 : Schedule := [(524288,7183),(256,1492),(128,543),(56,263),(32,180),(16,144),(16,140),(1,14)]

theorem shapes : fits h0 8 first.shape = true ∧ fits h1 3 middle.shape = true ∧
    fits h2 8 last.shape = true := by decide +kernel

theorem margins : room h0 8 0 91104 8226880 ∧ room h1 3 0 11520 8216352 ∧
    room h2 8 0 4608 8262240 ∧ room h3 5 16384 962528 2048 := by
  unfold room
  decide +kernel
#print axioms shapes
#print axioms margins
end Uniform2753.Bridge.Tree.Levels.Storage
