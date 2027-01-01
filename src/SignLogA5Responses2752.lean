import SignLogA5Callback2752
import SignLogOwnerSelection2752
import SignLogA5Budget2752

/-! Synchronize the status, veto and remaining offer count.
See SignLogA5Offers2752.md. -/
namespace Alias29.U2752.LogCap.OwnerPass
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.OwnerOffer (Tree query count OfferCells)
open Stores.OwnerOffer.Callback (status drawn Done Back Veto Resume)
open SignerLog.Scan (RetryCut)
open Uniform2752.Digest (Place)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {l : Tree} {s t u v : MachineState} {h : Hash} {p : Place} {a : BitVec 256}

structure OfferAgreement (s u : MachineState) : Prop where
  same : query u = query s
  target : u.getMem 0x18f0 = s.getMem 0x18f0
  pad : u.getMem 0x18f8 = s.getMem 0x18f8
  number : count u = count s
  veto : Veto u ↔ Veto s

theorem agreementOfCells {k : Fin 4} {r : ℕ}
    (f : OfferCells s u) (c : PathWire.OwnerCells k r s u)
    (pad : u.getMem 0x18f8 = s.getMem 0x18f8) (number : count u = count s) :
    OfferAgreement s u := ⟨f.query_eq c,f.target,pad,number,f.veto⟩

theorem OfferAgreement.statusEq (agree : OfferAgreement s u) (h : Hash) :
    status u (h (query u)) = status s (h (query s)) := by
  rw [agree.same]
  have eq : drawn u (h (query s)) ↔ drawn s (h (query s)) := by
    unfold drawn
    rw [agree.target]
  simp only [status,eq,agree.pad]

def branches (l : Tree) (s t : MachineState) (a : BitVec 256) : Prop :=
  if status s a = 1 ∧ ¬ Veto s then Stores.OwnerOffer.Callback.Done l s t a ∧ t.getReg .x10 = 1
  else if status s a = 0 ∧ count s - 1 ≠ 0 then Stores.OwnerOffer.Callback.Done l s t a ∧ Resume l s t ∧ status s a = 0
  else Stores.OwnerOffer.Callback.Back l t 0

theorem response.casesAt (r : response l s t a) : branches l s t a := by
  unfold branches
  rcases r with ⟨four,back⟩ | ⟨ord,done⟩
  · rw [if_neg (fun x => absurd (four.symm.trans x.1) (by decide)),
      if_neg (fun x => absurd (four.symm.trans x.1) (by decide))]
    exact back
  cases done.exit with
  | stop four _ =>
    rcases ord with z|z <;> exact absurd (four.symm.trans z) (by decide)
  | last zero empty back =>
    rw [if_neg (fun x => absurd (zero.symm.trans x.1) (by decide)),
      if_neg (fun x => x.2 empty)]
    exact back
  | resume zero more go =>
    rw [if_neg (fun x => absurd (zero.symm.trans x.1) (by decide)),if_pos ⟨zero,more⟩]
    exact ⟨done,go,zero⟩
  | veto yes bad back =>
    rw [if_neg (fun x => x.2 bad),if_neg (fun x => absurd (yes.symm.trans x.1) (by decide))]
    exact back
  | select yes ok back _ =>
    rw [if_pos ⟨yes,ok⟩]
    exact ⟨done,back.2⟩

theorem retryOfBack (back : Stores.OwnerOffer.Callback.Back l t 0) : RetryCut t .owner 49 := by
  cases l with
  | four => exact .zero .owner4 back.1 back.2
  | five => exact .zero .owner5 back.1 back.2
  | six => exact .zero .owner6 back.1 back.2

theorem OfferAgreement.pairedBack (agree : OfferAgreement s u)
    (first : response l s t (h (query s))) (second : response l u v (h (query u))) :
    (Back l t 0 ∧ Back l v 0) ∨
    (Stores.OwnerOffer.Callback.Done l s t (h (query s)) ∧ Stores.OwnerOffer.Callback.Done l u v (h (query u)) ∧
      ((t.getReg .x10 = 1 ∧ v.getReg .x10 = 1) ∨ (Resume l s t ∧ Resume l u v ∧ status s (h (query s)) = 0))) := by
  have x := first.casesAt
  have y := second.casesAt
  unfold branches at x y
  simp only [agree.statusEq h,agree.veto,agree.number] at y
  by_cases yes : status s (h (query s)) = 1 ∧ ¬ Veto s
  · rw [if_pos yes] at x y
    exact .inr ⟨x.1,y.1,.inl ⟨x.2,y.2⟩⟩
  rw [if_neg yes] at x y
  by_cases again : status s (h (query s)) = 0 ∧ count s - 1 ≠ 0
  · rw [if_pos again] at x y
    exact .inr ⟨x.1,y.1,.inr ⟨x.2.1,y.2.1,x.2.2⟩⟩
  rw [if_neg again] at x y
  exact .inl ⟨x,y⟩

theorem OfferAgreement.paired (agree : OfferAgreement s u)
    (first : response l s t (h (query s))) (second : response l u v (h (query u))) :
    (RetryCut t .owner 49 ∧ RetryCut v .owner 49) ∨
    (Done l s t (h (query s)) ∧ Done l u v (h (query u)) ∧
      ((t.getReg .x10 = 1 ∧ v.getReg .x10 = 1) ∨ (Resume l s t ∧ Resume l u v ∧ status s (h (query s)) = 0))) := by
  rcases agree.pairedBack first second with ⟨x,y⟩|other
  · exact .inl ⟨retryOfBack x,retryOfBack y⟩
  · exact .inr other

#print axioms OfferAgreement.pairedBack

#print axioms agreementOfCells
#print axioms OfferAgreement.statusEq
#print axioms response.casesAt
#print axioms retryOfBack
#print axioms OfferAgreement.paired
end Alias29.U2752.LogCap.OwnerPass
