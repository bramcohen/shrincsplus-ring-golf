import SignLogA5ReachCommit2752

/-! Finish the menu with the live tip rows and cache credit. See A5Reach2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Append
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.OwnerTip
open Signer (OwnerMenu OwnerTip)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

variable {s t u v : MachineState} {p lo hi : Word} {a b n k f : Nat} {im : Image}

open Alias29.U2752.Signer.Scan.Stores
open OwnerMenu
open Cache (Slot Paired addrOf credit)
open Uniform2752.Digest (Place)
variable {q : Hash} {h : Owner.Height} {L M : Finset (Slot h)} {d : Place}
  {s' t' u' v' : MachineState}

theorem payCommit (e : Entry s p f a n) (e' : Entry t p f a n)
    (rows : Rows L s t a n) (sub : L ⊆ M)
    (pass : s.getReg .x7 = 0) (pass' : t.getReg .x7 = 0)
    (twins : t.getReg .x26 = s.getReg .x26)
    (pair : Sides.ResultPair q M s t u' v' p f a n) (d : Place) :
    ∃ x y m, Meter q d u' x m 0 0 ∧ Meter q d v' y m 0 0 ∧
      Extended q M s t x y p f a n ∧ m ≤ 7*n+9 := by
  obtain ⟨u,v,l,r,eq⟩ := pair.calls
  have same := samePlan rows eq
  obtain ⟨x,run,dx,X,xpc⟩ := payResume (d := d) e l pass
  obtain ⟨y,run',dy,Y,ypc⟩ := payResume (d := d) e' r pass'
  have len : cost v' a n = cost u' a n := by
    rw [cost,cost,l.lookup_eq e,r.lookup_eq e',same,exitCost,exitCost,
      l.saved .x7 (by decide),r.saved .x7 (by decide),pass,pass']
  rw [len] at run'
  refine ⟨x,y,_,run,run',⟨pair.cache.move (keep e l dx M) (keep e' r dy M),
    ?_,xpc,ypc,?_,u,v,X,Y,eq,same⟩,cost_bound⟩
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

theorem payRun (q : Hash) (data : MenuData h s t) (cache : Paired L s t)
    (la : OfferAt d s) (lb : OfferAt d t) (e : Entry s p f a n) (e' : Entry t p f a n)
    (same : args t f a n = args s f a n) {o : Fin h.count}
    (owner : (args s f a n).owner.toNat = o.val)
    (rows : Rows L s t a n) (pass : s.getReg .x7 = 0) (pass' : t.getReg .x7 = 0)
    (twins : t.getReg .x26 = s.getReg .x26) :
    ∃ x y len M, Meter q d s x len 49 116 ∧ Meter q d t y len 49 116 ∧
      Extended q M s t x y p f a n ∧ L ⊆ M ∧ len + credit M ≤ 264 + 7*n + credit L := by
  obtain ⟨u,v,m,M,first,second,pair,sub,price⟩ := Sides.payRun q data cache la lb e e' same owner
  obtain ⟨x,y,k,l,r,out,bound⟩ := payCommit e e' rows sub pass pass' twins pair d
  exact ⟨x,y,m+k,M,Meter.trans first l,Meter.trans second r,
    out,sub,by omega⟩

#print axioms payCommit
#print axioms payRun
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Append
