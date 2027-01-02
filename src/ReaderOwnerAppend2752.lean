import ReaderOwnerMenuPair2752
import SignLogA5FirstAppend2752

/-! See ReaderOwnerCache2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Append
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.OwnerTip
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

variable {s t u v : MachineState} {p lo hi : Word} {a b n k f : Nat} {im : Image}

open Alias29.U2752.Signer.Scan.Stores
open Alias29.U2752.Signer.OwnerMenu
open Cache (Slot Paired addrOf credit)
open Uniform2752.Digest (Place)
variable {q : Hash} {h : Owner.Height} {L M : Finset (Slot h)} {d : Place}
  {s' t' u' v' : MachineState}

theorem commitPairBorn (e : Entry s p f a n) (e' : Entry t p f a n)
    (rows : Rows L s t a n) (sub : L ⊆ M)
    (pass : s.getReg .x7 = 0) (pass' : t.getReg .x7 = 0)
    (twins : t.getReg .x26 = s.getReg .x26)
    (pair : Sides.ResultPair q M s t u' v' p f a n) (d : Place)
    (joint : Sides.Joint q d L M s t u' v' p f a n) :
    ∃ x y m, GoodBlocks q Issue.ownerStop (.leaf d) u' x m 0 ∧ GoodBlocks q Issue.ownerStop (.leaf d) v' y m 0 ∧
      BornExtended q d L M s t x y p f a n ∧ m ≤ 7*n+9 := by
  obtain ⟨u,v,l,r,eq,grow,root,stable⟩ := joint
  have same := samePlan rows eq
  obtain ⟨x,run,dx,X,xpc⟩ := resumeBlocks (d := d) e l pass
  obtain ⟨y,run',dy,Y,ypc⟩ := resumeBlocks (d := d) e' r pass'
  have len : cost v' a n = cost u' a n := by
    rw [cost,cost,l.lookup_eq e,r.lookup_eq e',same,exitCost,exitCost,
      l.saved .x7 (by decide),r.saved .x7 (by decide),pass,pass']
  rw [len] at run'
  have fresh := (keep e l dx M).body
  have finalKeep : ∀ z ∈ M, Cache.Unchanged u x z :=
    fun z hz => Cache.joinCell (stable z hz) (fresh z hz)
  have growth : Cache.Growth q d L M s x := by
    refine ⟨sub,fun z hz => Cache.joinCell (grow.keep z hz) (finalKeep z (sub hz)),?_⟩
    intro start old
    exact ⟨Cache.copies old.copy (tipPreserves e X).2,
      fun _ hz => (grow.advance old).weaken (fun _ hm => hm) finalKeep hz⟩
  have birth : Cache.Birth q d L M s x p f a n :=
    ⟨growth,⟨⟨u,u',l,dx,X,root.move (fun _ hm => hm) fresh⟩⟩⟩
  refine ⟨x,y,_,run,run',⟨⟨pair.cache.move (keep e l dx M) (keep e' r dy M),
    ?_,xpc,ypc,?_,⟨u,_,l,dx,X⟩,u,v,X,Y,eq,same⟩,birth⟩,cost_bound⟩
  · intro k hk
    by_cases lt : k < n
    · have old := prior e' r dy Y k lt
      rw [same] at old
      exact extendOld (rows k lt) sub (prior e l dx X k lt) old
    · rw [show k = n by omega]
      exact appendNew e e' X Y eq same pair
  · rw [Y.twins,X.twins,same]
    cases (plan q s u f a n).found with
    | none => exact twins
    | some _ => rfl

theorem runBorn (q : Hash) (data : MenuData h s t) (cache : Paired L s t)
    (la : OfferAt d s) (lb : OfferAt d t) (e : Entry s p f a n) (e' : Entry t p f a n)
    (same : args t f a n = args s f a n) {o : Fin h.count}
    (owner : (args s f a n).owner.toNat = o.val)
    (rows : Rows L s t a n) (pass : s.getReg .x7 = 0) (pass' : t.getReg .x7 = 0)
    (twins : t.getReg .x26 = s.getReg .x26) :
    ∃ x y len M fillBlocks, GoodBlocks q Issue.ownerStop (.leaf d) s x len (fillBlocks+1) ∧
      GoodBlocks q Issue.ownerStop (.leaf d) t y len (fillBlocks+1) ∧ Cache.blockCredit M + fillBlocks = Cache.blockCredit L ∧
      BornExtended q d L M s t x y p f a n ∧ L ⊆ M ∧ len + credit M ≤ 264 + 7*n + credit L := by
  obtain ⟨u,v,m,M,fillBlocks,first,second,debit,pair,joint,sub,price⟩ := Sides.runBorn q data cache la lb e e' same owner
  obtain ⟨x,y,k,l,r,out,bound⟩ := commitPairBorn e e' rows sub pass pass' twins pair d joint
  exact ⟨x,y,m+k,M,fillBlocks,
    by simpa only [Nat.add_zero] using first.trans l,
    by simpa only [Nat.add_zero] using second.trans r,debit,
    out,sub,by omega⟩

#print axioms commitPairBorn
#print axioms runBorn
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Append
