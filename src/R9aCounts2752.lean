import R9aContext2752

/-! See R9aContext2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Tickets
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
open Stores.Owner.LogRows (alike paired heads_zero)
open Retry.A5 (FreshCounters seekQuiet)
open Issue (Prefix ownerStop)
open RingRows.Twin.Cross (toClear)
attribute [local irreducible] RingRows.price
variable {s t u v : MachineState} {p : Place} {a b : BitVec 256}
    {sa sb : Salt} {sk : SecretKey} {m : Message} {h : Hash} {mark : Mark}

open Retry.A5
open Alias29.U2752.LogCap (HasCounts)
open Alias29.Images.FieldTree (Node)
variable {f : Hash} {w : MachineState} {y : ℕ}

theorem launchCounts {pair : Node × Node} {tree : MachineState}
    (root : evalWithAnswerFn h (Top.root Top.scanFull sk) = some pair)
    (boot : LogCap.BootProof.Returned sk m h pair tree) :
    HasCounts (evalWithAnswerFn h (launch sk m)) := by
  obtain ⟨frame,room,safe,span⟩ := boot.boot
  have front := (frame.front room safe span root).2
  have limit := room.trans (show 4416150000 ≤ CYCLE_LIMIT by decide +kernel)
  have start := LogCap.startup_eq_first frame.pc limit frame.state frame.counter frame.paid
  rw [front.launch_eq.1,start]
  apply allCounts.preserve frame.counts
  intro q hq
  have := hq.bounds
  exact LogCap.first_mem _ q (by omega)

theorem installedCounts (base : HasCounts v) (sa : Salt) (a : BitVec 256) (p : Place) (y : ℕ) :
    HasCounts (ownerStart v sa a p y) := by
  apply allCounts.preserve base
  intro q hq
  have bound := hq.bounds
  have mem : (install (decode (pay v sa a p)) y
      (Attached.Route.cursor p .ht0 + Attached.Route.depth p .ht0)
      (Attached.afterReveal .ht0)).getMem q = (decode (pay v sa a p)).getMem q := by
    simp only [install,MachineState.getMem_setPC,MachineState.writeWords]
    iterate 3 rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd bound (by decide))]
  refine mem.trans ((Stores.attached_frame' (t := pay v sa a p) rfl rfl
    (paid_decode v sa a p).1 q ?_).trans ?_)
  · refine ⟨by unfold Alias29.Images.Fields.Outside; omega,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (e|e|e|e|e|e|e|e|e) <;> rw [e] at bound <;> exact absurd bound (by decide)
  · simp only [pay,MachineState.getMem_setPC,MachineState.getMem_setReg,MachineState.writeWords]
    iterate 6 rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd bound (by decide))]

theorem seekCounts (base : HasCounts v)
    (start : SearchStart (height p) (entered v sa a p y) u) : HasCounts u := by
  apply allCounts.preserve (installedCounts base sa a p y)
  intro q hq
  have := hq.bounds
  exact start.storage q (.inl (.inl (.inl (by omega))))

theorem BothSeeks.held (run : BothSeeks f v p y sa sb a b u w)
    (base : HasCounts v) : Held u w u w := by
  have fresh := run.pair.fresh
  exact ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,
    seekCounts base run.pair.first,seekCounts base run.pair.second,
    fresh.2.1.trans fresh.1.1.symm,fresh.2.2.trans fresh.1.2.symm,
    by rw [fresh.1.amount.2.1]; decide,rfl,rfl⟩

#print axioms launchCounts
#print axioms installedCounts
#print axioms seekCounts
#print axioms BothSeeks.held
end Alias29.U2752.SignerLog.Scan.TargetStages.Tickets
end
