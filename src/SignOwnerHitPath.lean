import SignOwnerHitResume

/-! Compose owner list charges and paid offers without recharging either
on a resume. Keep the actual owner words, including both salt words. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner.Heap.Seek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (word loc Kept)
open Lazy (source peer frame_nat)
open Attached.Route (WalkFrame OwnerInputs)
open OwnerOffer
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

variable {h : Height} {s t u v w : MachineState} {i j k n m r : Nat}
  {d : Nat → Nat} {q : Hash} {a : BitVec 256}

def credits (s : MachineState) := (count s).toNat

theorem Path.credits (r : Path h q s t) : Seek.credits t = Seek.credits s := by
  change (extractWord32 (t.getMem 0x100010) 0).toNat =
    (extractWord32 (s.getMem 0x100010) 0).toNat
  rw [r.control _ (by decide) (by decide)]

structure Travel (h : Height) (q : Hash) (s t : MachineState) : Prop where
  inputs : OwnerInputs s t
  credit : credits t ≤ credits s
  paid : ∃ b, MenuMiss.Path q s t (b + (credits s - credits t)) ∧
    b + remaining h t ≤ remaining h s

theorem Travel.trans (x : Travel h q s t) (y : Travel h q t u) : Travel h q s u := by
  obtain ⟨b,run,head⟩ := x.paid
  obtain ⟨c,tail,last⟩ := y.paid
  have f := x.credit
  have g := y.credit
  refine ⟨x.inputs.trans y.inputs,g.trans f,⟨b+c,?_,by omega⟩⟩
  rw [show b+c+(credits s-credits u) = b+(credits s-credits t)+(c+(credits t-credits u))
    by omega]
  exact run.trans tail

theorem Path.travel (x : Path h q s t) : Travel h q s t := by
  obtain ⟨b,run,lim⟩ := x.paid
  refine ⟨x.inputs,x.credits.le,⟨b,?_,by omega⟩⟩
  rw [x.credits,Nat.sub_self,Nat.add_zero]
  exact run

theorem Dispatch.travel (r : Dispatch h q s t) (x : RootHit h s d) : Travel h q s t := by
  have bill : credits t + VisitData.offerFee s = credits s := r.debit
  have eq := r.heap.funds h
  refine ⟨r.inputs,by omega,⟨0,?_,by omega⟩⟩
  rw [show 0+(credits s-credits t) = VisitData.offerFee s by omega]
  exact (r.run x).piece rfl

theorem Travel.budget (r : Travel h q s t) :
    ∃ b, MenuMiss.Path q s t b ∧ b + (remaining h t + credits t) ≤ remaining h s + credits s := by
  obtain ⟨b,p,lim⟩ := r.paid
  have := r.credit
  exact ⟨_,p,by omega⟩

/-- View the preserved records at the final offer entry, before the
callback writes the screen output and the refusal counter. -/
theorem Travel.before {p : Uniform2752.Digest.Place} {old decoded : MachineState}
    (path : Travel h q s t) (call : Dispatch h q u t)
    (f : Attached.Route.SaltRecords p a old decoded s) :
    Nonempty (Attached.Route.SaltRecords p a old decoded (offer h u)) := by
  have keep : OwnerInputs s (offer h u) := fun i hi =>
    (call.inputs i hi).symm.trans (path.inputs i hi)
  exact ⟨keep.records f⟩

#print axioms Travel.trans
#print axioms Travel.budget
#print axioms Travel.before
end Alias29.U2752.Signer.Scan.Stores.Owner.Heap.Seek
