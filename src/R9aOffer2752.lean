import R9aReads2752

/-! See R9aTraversal2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open Alias29.Shortage (Ans)
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place Mark pick)
open Alias29.U2752.Signer.Scan
open Attached.Route (height)
open Tickets (BothSeeks Openable)
open Alias29.Images.FieldTree (Node)

open Alias29.U2752.LogCap.OwnerPass (slots credit Ready)
open Stores.OwnerOffer (count query)
open Stores.OwnerOffer.Callback (Done Resume)

variable {x : Duo} {a b s t : MachineState} {h : Stores.Owner.Height} {c : ℕ → ℕ}

theorem Starting.offerPair {L R : ℕ} (f : Starting x a b)
    (k : Held a b s t) (p : Roots h c s t)
    (l : Station x.caller s) (r : Station x.caller t) (more : count s ≠ 0)
    (ml : 84845 ≤ L) (mr : 84845 ≤ R)
    (select : ∀ i j, Done x.caller s i (x.h (query s)) → Done x.caller t j (x.h (query t)) →
      i.getReg .x10 = 1 → j.getReg .x10 = 1 → readsAt x.p x.a s ∧ readsAt x.p x.b t)
    (again : ∀ i j, Done x.caller s i (x.h (query s)) → Done x.caller t j (x.h (query t)) →
      Resume x.caller s i → Resume x.caller t j → Held a b i j → j.pc = i.pc →
      j.getMem 0x2008 = i.getMem 0x2008 → slots i < slots s →
      pairBudget x.h x.p i j (L + credit i) (R + credit j)) :
    pairBudget x.h x.p s t (L + credit s) (R + credit t) := by
  obtain ⟨ls,rs,agree⟩ := p.agree f.run.pair.offer k
  have left : Ready x.caller s :=
    ⟨l.pc,l.ctrl,l.link,l.stack,more,ls,fun m hm n hn => k.ltables.1 m hm n hn⟩
  have right : Ready x.caller t :=
    ⟨r.pc,r.ctrl,r.link,r.stack,by rw [k.number]; exact more,rs,
      fun m hm n hn => k.rtables.1 m hm n hn⟩
  apply agree.step left right (f.offers.1.move k.left) (f.offers.2.move k.right) k.small ml mr
  · intro i j dn dn' hit hit'
    obtain ⟨v,v'⟩ := select i j dn dn' hit hit'
    exact ⟨typedOne (f.openings.1.move k.left k.lh) v x.h ls dn hit,
      typedOne (f.openings.2.move k.right k.rh) v' x.h rs dn' hit'⟩
  · intro i j dn dn' back back' dec lim num pads
    apply again i j dn dn' back back'
      (k.move (.callback dn.frame) (.callback dn'.frame) num pads lim)
    · rw [back'.pc,back.pc,p.pass]
    · rw [back'.pos,back.pos,k.lp,k.rp,f.run.pair.inventory.position]
    · omega

#print axioms Starting.offerPair
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
