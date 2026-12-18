import Uniform2754HighSourceOrbitPort
import Uniform2754HighSourceOrbitIndependent
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch Deck
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000

variable {n : ℕ} (k : Fin 3) (i : ℕ) (hn : 3≤n) (hi : i<44) (y : Ticket)
    (s : Shape) (cut : ℕ) (x : Bucket 3) (b : Bucket n)

def detached (v : Bool) (z : Ticket) :=
  let t := clock s i hi
  if Event.turn (x 2) t.val=(firstFrame k y i).turnBit false then
    Masks.ind (raw s k y i hn b (Function.update x 2 (actualTicket t cut (x 2) z v)))
  else 0

def transfer (v : Bool) := avg (detached k i hn hi y s cut x b v)

theorem inward (z : Ticket) :
    detached k i hn hi y s cut x b true z =
    branch k i hn hi y s (changedLast (clock s i hi) cut x z) b true := by
  simp only [detached,branch,actualTicket,if_true,changedLast,mirror,
    Function.update_self,Function.update_idem,edge]

theorem outwardEq (z : Ticket) :
    detached k i hn hi y s cut x b false z =
    branch k i hn hi y s x b false := by
  simp only [detached,branch,actualTicket,Bool.false_eq_true,if_false,Function.update_eq_self]

theorem transferEq (v : Bool) :
    avg (fun a => transfer k i hn hi y s cut a b v) =
    avg (fun a => branch k i hn hi y s a b v) := by
  cases v with
  | false =>
    apply congrArg avg
    funext a
    exact (congrArg avg (funext fun z => outwardEq k i hn hi y s cut a b z)).trans (avgConst _)
  | true =>
    refine Eq.trans ?_ (refreshed (clock s i hi) cut (fun a => branch k i hn hi y s a b true))
    exact congrArg avg (funext fun a => congrArg avg (funext fun z => inward k i hn hi y s cut a b z))

def pairCost :=
  transfer k i hn hi y s cut x b false + transfer k i hn hi y s cut x b true

theorem pairAvg :
    avg (fun a => avg (pairCost k i hn hi y s cut a)) = avg (marginal s k y i hn hi) := by
  unfold marginal
  rw [Paired.swapAvg,Paired.swapAvg (fun a b => due s k y i hn hi b a)]
  apply congrArg avg
  funext w
  unfold pairCost
  simp_rw [foldedBoth]
  rw [avgPlus,avgPlus,transferEq,transferEq]
#print axioms pairAvg
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
