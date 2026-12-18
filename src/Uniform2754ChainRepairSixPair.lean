import Uniform2754ChainRepairSixRound
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins

namespace Fees
abbrev Pay := Bool → ℕ

def exactToll (J g : ℕ) (x : Wide.Ticket) : ℚ :=
  if x.j=0 then 1 else min 1 ((x.credit J:ℚ)/g)

def hit (s J g : ℕ) (x : Wide.Ticket) (b : Bool) :=
  exactToll J g x * markedFee s x 1 b

def PaidFor (s J g : ℕ) (x : Wide.Ticket) (v : Pay) :=
  ∀ b,hit s J g x b ≤ (v b:ℚ)/resolution

def item (s J g t i : ℕ) (x : List Wide.Ticket) :=
  if x.length=t then tariffRow J g x * evolve s x (unit i) else 0

def onePay (v : Pay) (i : ℕ) :=
  v false * (if i=0 then 1 else 0) + v true * (if i=1 then 1 else 0)

def pairPay (v w : Pay) (i : ℕ) :=
  w false * onePay v i + w true *
    (v false * (if i=1 then 1 else 0) + v true * (if i=2 then 1 else 0))

theorem hitNN (s J g : ℕ) (x : Wide.Ticket) (b : Bool) :
    0≤hit s J g x b := by
  unfold hit exactToll markedFee tenth
  split_ifs <;> positivity

theorem oneEq (s J g i : ℕ) (x : Wide.Ticket) :
    item s J g 1 i [x]=hit s J g x false * unit i 0 + hit s J g x true * unit i 1 := by
  simp only [item,hit,exactToll,tariffRow,evolve,List.length_cons,List.length_nil,Nat.reduceAdd,mul_one,if_true]
  ring!

theorem pairEq (s J g i : ℕ) (x y : Wide.Ticket) (a : x.j≠0) :
    let h := g-x.credit J
    item s J g 2 i [x,y]=
      hit s J h y false * (hit s J g x false * unit i 0 + hit s J g x true * unit i 1) +
      hit s J h y true * (hit s J g x false * unit i 1 + hit s J g x true * unit i 2) := by
  simp only [item,hit,exactToll,a,if_false,tariffRow,evolve,List.length_cons,
    List.length_nil,Nat.reduceAdd,mul_one,if_true]
  ring!
#print axioms pairEq
end Fees

end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

