import Uniform2752NonceTrackedRoot
import SignLogA5FirstAppend2752

/-! NonceTrackedTip2752. -/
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

theorem resumeTracked {K : Slot h → Prop} {d : Place} (e : Entry s p f a n) (back : Back q s u v p f a n)
    (pass : s.getReg .x7 = 0) :
    ∃ t, GoodAt d q K v t (cost v a n) ∧ Alias29.U2752.Signer.OwnerTip.Done v t p f a n ∧
      Alias29.U2752.Signer.OwnerMenu.Result q s u t p f a n ∧ t.pc = resumePC p := by
  obtain ⟨t,run,done⟩ := finishAt (placed e.site) back.toReturned
  have out := installed e back done
  have pc : t.pc = resumePC p := by rw [out.pc,dispatch,if_pos pass]
  have stop : ¬ Direct.inside Issue.OwnerExit.windows t.pc := by
    rw [pc]
    rcases e.site with rfl|rfl|rfl <;> decide
  exact ⟨t,GoodAt.noCalls (Sides.quiet q d run stop),done,out,pc⟩

theorem commitPairTracked {oracle : Hash} (e : Entry s p f a n) (e' : Entry t p f a n)
    (rows : Rows L s t a n) (sub : L ⊆ M)
    (pass : s.getReg .x7 = 0) (pass' : t.getReg .x7 = 0)
    (twins : t.getReg .x26 = s.getReg .x26)
    (pair : Sides.ResultPairFor q oracle M s t u' v' p f a n) (d : Place)
    (joint : Sides.Joint q oracle d L M s t u' v' p f a n) :
    ∃ x y m, good q Issue.ownerStop (.leaf d) u' x m ∧ GoodAt d oracle (fun w : Slot h => w ∈ M) v' y m ∧
      BornExtendedFor q oracle d L M s t x y p f a n ∧ m ≤ 7*n+9 := by
  obtain ⟨u,v,l,r,eq,grow,root,stable⟩ := joint
  have same := samePlan rows eq
  obtain ⟨x,run,dx,X,xpc⟩ := resume (d := d) e l pass
  obtain ⟨y,run',dy,Y,ypc⟩ := resumeTracked (d := d) (K := fun z : Slot h => z ∈ M) e' r pass'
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

theorem runTracked (q : Hash) {oracle : Hash} {o : Fin h.count}
    (data : Sides.TrackedProbe q oracle d (args s f a n) o L s t)
    (answers : Sides.RootAnswers q oracle d) (cache : Paired L s t)
    (la : OfferAt d s) (lb : OfferAt d t) (e : Entry s p f a n) (e' : Entry t p f a n)
    (same : args t f a n = args s f a n)
    (owner : (args s f a n).owner.toNat = o.val)
    (rows : Rows L s t a n) (pass : s.getReg .x7 = 0) (pass' : t.getReg .x7 = 0)
    (twins : t.getReg .x26 = s.getReg .x26) :
    ∃ x y len, ∃ (M : Finset (Slot h)), good q Issue.ownerStop (.leaf d) s x len ∧ GoodAt d oracle (fun w : Slot h => w ∈ M) t y len ∧
      BornExtendedFor q oracle d L M s t x y p f a n ∧ L ⊆ M ∧ len + credit M ≤ 264 + 7*n + credit L := by
  obtain ⟨u,v,m,M,first,second,pair,joint,sub,price⟩ := Sides.runTracked q data answers cache la lb e e' same owner
  obtain ⟨x,y,k,l,r,out,bound⟩ := commitPairTracked e e' rows sub pass pass' twins pair d joint
  exact ⟨x,y,m+k,M,goodTrans _ _ _ _ _ _ _ _ first l,second.trans r,
    out,sub,by omega⟩

#print axioms resumeTracked
#print axioms commitPairTracked
#print axioms runTracked
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Append
