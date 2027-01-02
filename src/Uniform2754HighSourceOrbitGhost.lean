import Uniform2754HighSourceOrbitPort
import Uniform2754HighSourceOrbitFlip
import Uniform2754HighSourceOwnership
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch Deck
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000
section
variable (t : Fin 46) (c : ℕ)

def refillTail (x z : Ticket) := deal.symm (Deck.append t c (deal x) (deal z))
theorem returnTail (x z : Ticket) :
    refillTail t c (refillTail t c x z) (refillTail t c z x) = x := by
  simp only [refillTail,Equiv.apply_symm_apply,Deck.back,Equiv.symm_apply_apply]

def swapTail : Equiv.Perm (Ticket × Ticket) :=
  Function.Involutive.toPerm (fun w => (refillTail t c w.1 w.2,refillTail t c w.2 w.1))
    (fun _ => Prod.ext (returnTail t c _ _) (returnTail t c _ _))

def changedLast (x : Bucket 3) (z : Ticket) :=
  Function.update x 2 (refillTail t c (x 2) z)

theorem refreshed (F : Bucket 3 → ℚ) :
    avg (fun x => avg (fun z => F (changedLast t c x z))) = avg F := by
  have e := sameAvg (transport (n:=3) 2 (swapTail t c)) (fun z => F z.1)
  rw [avgProd,avgProd] at e
  simp only [avgConst] at e
  exact e

theorem edge (x z : Ticket) : Event.turn (refillTail t c x z) t.val = Event.turn x t.val := by
  change (deal (refillTail t c x z)).2.1 t = (deal x).2.1 t
  rw [refillTail,Equiv.apply_symm_apply]
  simp [Deck.append]

theorem preservedTail (x z : Ticket) : known t c (refillTail t c x z) x := by
  unfold known refillTail
  rw [Equiv.apply_symm_apply]
  exact ⟨rfl,fun j h => if_neg (not_lt.mpr h.le),fun j h => if_neg (not_le.mpr h)⟩

theorem forcedTail (x z : Ticket) : holds t c (refillTail t c x z) z := by
  unfold holds refillTail
  rw [Equiv.apply_symm_apply]
  exact ⟨fun j h => if_pos h,fun j h => if_pos h,rfl⟩
#print axioms refreshed
#print axioms forcedTail
end

section
variable (t : Fin 46) (c : ℕ) (out : Bool) (x z : Ticket)

def actualTicket (v : Bool) := if v then invert t (refillTail t c x z) else x
def virtualTicket (v : Bool) := if v then refillTail t c x z else invert t (refillTail t c x z)

theorem invertKnown (x : Ticket) : known t c (invert t x) x := by
  unfold known invert
  rw [Equiv.apply_symm_apply]
  exact ⟨rfl,fun j h => if_neg (ne_of_lt h),fun _ _ => rfl⟩

theorem invertHolds (x : Ticket) : holds t c (invert t x) x := by
  unfold holds invert
  rw [Equiv.apply_symm_apply]
  exact ⟨fun j h => if_neg (ne_of_gt h),fun _ _ => rfl,rfl⟩

theorem knownTrans {a b d : Ticket} (u : known t c a b) (v : known t c b d) : known t c a d :=
  ⟨u.1.trans v.1,fun j h => (u.2.1 j h).trans (v.2.1 j h),
    fun j h => (u.2.2 j h).trans (v.2.2 j h)⟩

theorem independent (v : Bool) : holds t c (virtualTicket t c x z v) z := by
  have q := forcedTail t c x z
  cases v with
  | true => exact q
  | false =>
    have p := invertHolds t c (refillTail t c x z)
    exact ⟨fun j h => (p.1 j h).trans (q.1 j h),
      fun j h => (p.2.1 j h).trans (q.2.1 j h),p.2.2.trans q.2.2⟩

theorem branchBridge (v : Bool) (e : Event.turn x t.val=out) :
    bridge t c out (actualTicket t c x z v) (virtualTicket t c x z v) x := by
  cases v with
  | false =>
    refine ⟨knownTrans t c (invertKnown t c _) (preservedTail t c x z),?_,?_⟩
    · exact (invertTime t _).trans (congrArg (!·) (edge t c x z))
    · simp only [actualTicket,Bool.false_eq_true,if_false,e,if_true]
      exact ⟨fun _ _ => rfl,fun _ _ => rfl,rfl⟩
  | true =>
    have u := invertKnown t c (refillTail t c x z)
    refine ⟨⟨u.1.symm,fun j h => (u.2.1 j h).symm,fun j h => (u.2.2 j h).symm⟩,?_,?_⟩
    · simp only [actualTicket,virtualTicket,if_true,invertTime,Bool.not_not]
    · have h := invertHolds t c (refillTail t c x z)
      have n : (!out) ≠ out := by cases out <;> decide
      simp only [actualTicket,virtualTicket,if_true,invertTime,edge,e,if_neg n]
      exact ⟨fun j m => (h.1 j m).symm,fun j m => (h.2.1 j m).symm,h.2.2.symm⟩
#print axioms branchBridge
#print axioms independent
end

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
