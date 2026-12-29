import SignLogCapState2752
import SignLogRoute2752
import SignLogScan2752

/-! See docs/reduction/SignLogCapScan2752.md. -/
namespace Alias29.U2752.LogCap
open Alias29.U2752.Signer.Scan
open Alias29.U2752.Signer.Scan.Log (copy_at' salt_at' gate_at' test_at')
open Alias29.U2752.SignerLog.Scan (here' tracked_regs callCoordinates' advanceMarked_steps' first_word log_outside)
open Alias29.U2752.SignerLog.History (select' select'_some check')
open Alias29.U2752.SignerLog.Keys (LogInv)
open Uniform2752.Digest (Place)
open Uniform2752.Loop (History)
set_option autoImplicit false
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open Alias29.Contest.SaltWire Alias29.Contest.SaltWire.Machine
open Alias29.Contest.SaltWire.Machine.Example (scanCode)
open Alias29.Images
open Alias29.U2754.Digest (limbs chunks base p)
open DigestGate (v z combine ticks nextPC)
open Uniform2752.Digest (Mark good)
open Alias29.U2752.SignerLog.History (im)
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000


attribute [local irreducible] Alias29.Contest.SaltWire.index Alias29.Contest.SaltWire.hide
variable {entry tree s t : MachineState} {h : Hash} {i j : ℕ} {mark : Mark} {place : Place}
  {a : BitVec 256} {fs : History Place}

theorem call (ready : ScanAt entry tree h mark fs i j s) :
    Call im s (atHash s) 12 12 (Alias29.Contest.SaltWire.index entry h i) := by
  have first : fetch im s = some (.base (.ADDI .x18 .x25 0)) :=
    (CodeAt.fetch_at copy_at' 0 _ rfl s ready.pc).trans rfl
  have pc : (copied s).pc = 0x123c := congrArg (· + 4) ready.pc
  have count : Counter (copied s) (h (seed entry)) i := by
    refine ⟨ready.lo, ready.hi, ?_⟩
    change s.getReg .x25 + 0#64 = _
    rw [BitVec.add_zero, ready.ix]
  have words : Packet entry (atHash s) 3 (low (copied s)) (high (copied s)) :=
    ⟨⟨ready.header.first, ready.header.m0, ready.header.m1, ready.header.m2,
      ready.header.m3, ready.header.pad⟩, rfl, rfl⟩
  have run := scan_call (symRun_sound prepare salt_at' (copied s) pc True.intro)
    ⟨symRun_ecall prepare salt_at' (copied s) True.intro rfl, rfl, rfl, rfl, rfl⟩ count words
  exact ⟨.step first rfl run.prep, run.atHash, run.one, run.dst⟩

/-- The 36 ordinary instructions after the hash need 54 cycles. -/
theorem parse (ready : ScanAt entry tree h mark fs i j s) (a : BitVec 256) :
    Steps im (reply s a) 36 54 (parsed s a) ∧
    (parsed s a).pc = 0x12fc ∧ DigestGate.Parsed a (parsed s a) ∧
    Frame s (parsed s a) := by
  have pc : (reply s a).pc = 0x126c := rfl
  have atGate : CodeAt im (reply s a).pc DigestGate.block := by rw [pc]; exact gate_at'
  have data : readBuffer (reply s a) 4160 32 = a :=
    (Pack.read_iff _ 4160 4 a (by decide) (by decide)).mpr ((call ready).answer a)
  obtain ⟨run,_,out,_,regs,mem⟩ := DigestGate.full atGate rfl data
  have kept := reply_frame s a
  refine ⟨run, rfl, out, ⟨?_, fun p hp => (mem p).trans (kept.mem p hp)⟩⟩
  intro r hr
  apply (regs r ?_).trans (kept.regs r hr)
  cases r <;> first | decide | exact absurd hr (by decide)

theorem route (r : ScanAt entry tree h mark fs i j s) (target : TargetReady s mark) (a : BitVec 256) :
    ∃ t, Steps im (reply s a) (59 + ticks a) (89 + ticks a) t ∧
      t.pc = nextPC 0x1358 mark a ∧ Frame s t ∧
      ∀ p, t.getMem p = (reply s a).getMem p := by
  obtain ⟨front, pc, out, f⟩ := parse r a
  obtain ⟨u, compute, up, aim, regs, mem⟩ := Signer.Scan.Log.target_run pc out (f.ready target)
  have code : CodeAt im u.pc DigestGate.test := by rw [up]; exact test_at'
  have compare := DigestGate.dispatch code out (regs _ (by decide)) (regs _ (by decide)) aim
  rw [up] at compare
  exact ⟨_, (front.trans compute).trans compare, rfl, (f.target regs mem).setPC _,
    fun p => mem p⟩

theorem coordinates (ready : ScanAt entry tree h mark fs i j s)
    (lim : Alias29.U2752.Signer.Scan.Coordinates.Limits s)
    (picked : Uniform2752.Digest.pick mark a = some place) (pc : t.pc = 0x1378)
    (frame : Frame s t) (mem : ∀ p, t.getMem p = (reply s a).getMem p) :
    ∃ j c u, Steps im t j c u ∧ j ≤ c ∧ c ≤ 122 ∧ u.pc = 0x1384 ∧
      Arguments u a place ∧ Advanced s u i a := by
  let v := (t.setReg .x1 0x137c).setPC 0x1564
  have data : Alias29.Images.Check.Words v a := by
    change Alias29.Images.Check.Words t a
    unfold Alias29.Images.Check.Words
    rw [mem, mem, mem, mem]
    exact ⟨(call ready).answer a 0 (by decide), (call ready).answer a 1 (by decide),
      (call ready).answer a 2 (by decide), (call ready).answer a 3 (by decide)⟩
  have ok : Alias29.U2752.Signer.Scan.Coordinates.Limits v := by
    apply lim.preserve
    intro p hp
    refine frame.mem p ⟨?_,?_,.inr (by omega)⟩ <;> intro e <;> rw [e] at hp <;>
      exact absurd hp (by decide)
  have result := Alias29.U2752.Signer.Scan.Coordinates.marked picked ok data
  have run := Alias29.Images.Check.part0 here' v rfl
  rw [result] at run
  obtain ⟨j,c,u,steps,hj,hc,memory,regs,ret,ans⟩ := run
  obtain ⟨_,counter,keep⟩ := tracked_regs regs
  have retpc : u.pc = 0x137c := by
    rw [ret, show v.getReg .x1 = 0x137c#64 from rfl]; decide
  have ix : u.getReg .x25 = BitVec.ofNat 64 i :=
    counter.trans ((frame.regs _ (by decide)).trans ready.ix)
  obtain ⟨hit,token,col,slot,row⟩ := ans
  have go : u.getReg .x10 ≠ 0 := by rw [hit]; decide
  have path := ((callCoordinates' pc).trans steps).trans (advanceMarked_steps' retpc ix)
  refine ⟨_,_,_, path, by omega, by omega, if_neg go,
    ⟨⟨row,slot⟩,hit,token,col⟩, rfl, ?_, ?_⟩
  · intro r hr
    refine Eq.trans ?_ ((keep r hr).trans ?_)
    · cases r <;> first | rfl | exact absurd hr (by decide)
    · refine Eq.trans ?_ (frame.regs r ?_)
      · cases r <;> first | rfl | exact absurd hr (by decide)
      · cases r <;> first | decide | exact absurd hr (by decide)
  · intro p
    change u.getMem p = _
    rw [MachineState.getMem, memory]
    exact mem p

theorem low_of_pick (ready : ScanAt entry tree h mark fs i j s)
    (picked : Uniform2752.Digest.pick mark a = some place) :
    ((reply s a).getMem 4160#64).toNat % 512 = place.1.val := by
  have w := (call ready).answer a 0 (by decide)
  have f := congrArg BitVec.toNat (first_word picked)
  change (reply s a).getMem 4160#64 = _ at w
  rw [w, ← Nat.and_two_pow_sub_one_eq_mod _ 9]
  rw [BitVec.toNat_and, BitVec.toNat_ofNat] at f
  rw [show (511 : Word).toNat = 2^9 - 1 from rfl] at f
  rw [f, Nat.mod_eq_of_lt (by omega)]

/-- **The redesign `Live.history`.** -/
theorem history (ready : ScanAt entry tree h mark fs i j s)
    (ok : Alias29.U2752.Signer.Scan.Bitmap.inv fs (Alias29.U2752.Signer.Scan.Bitmap.mem s))
    (lim : Alias29.U2752.Signer.Scan.Coordinates.Limits s) (log : LogInv fs s)
    (picked : Uniform2752.Digest.pick mark a = some place) (pc : t.pc = 0x1378)
    (f : Frame s t) (mem : ∀ p, t.getMem p = (reply s a).getMem p) :
    ∃ j d u, Steps im t j d u ∧ j ≤ d ∧ d ≤ 314 ∧
      ((select' mark fs a = none ∧ u.pc = 0x1220 ∧ Advanced s u i a) ∨
       (select' mark fs a = some place ∧ Alias29.U2752.Signer.Scan.Paying s u i a place)) := by
  obtain ⟨j, d, v, run, le, cap, init, args, adv⟩ := coordinates ready lim picked pc f mem
  have state := Alias29.U2752.Signer.Scan.Bitmap.preserve (t := v) ok
    (fun p hp => adv.outside p hp.outside)
  have logv : LogInv fs v := Alias29.U2752.SignerLog.Keys.LogInv.frame log
    (fun j hj => adv.outside _ (log_outside j hj))
  have lowv : (v.getMem 4160#64).toNat % 512 = place.1.val := by
    rw [adv.memory]; exact low_of_pick ready picked
  obtain ⟨u, k, steps, kb, out, regs, memu⟩ := check' init args.toIndices state logv args.column lowv
  have fin : Advanced s u i a := by
    refine ⟨(regs _ (by decide)).trans adv.counter, ?_,
      fun p => (memu p).trans (adv.memory p)⟩
    intro r hr
    refine (regs r ?_).trans (adv.keep r hr)
    cases r <;> first | decide | exact absurd hr (by decide)
  refine ⟨_, _, u, run.trans steps, by omega, by omega, ?_⟩
  rcases out with ⟨ex, dest⟩ | ⟨ne, dest, r18, r19, r20⟩
  · left
    refine ⟨?_, dest, fin⟩
    cases e : select' mark fs a with
    | none => rfl
    | some q =>
      obtain ⟨hq, nq⟩ := (select'_some mark fs a q).mp e
      rw [picked] at hq; cases hq; exact absurd ex nq
  · have keep : ∀ r, r ∉ Alias29.U2752.Signer.Scan.Bitmap.touched ++ SignerLog.Log.clob →
        u.getReg r = v.getReg r := regs
    exact .inr ⟨(select'_some mark fs a place).mpr ⟨picked, ne⟩, fin, dest, r18, r19, r20,
      ⟨⟨(keep _ (by decide)).trans args.row, (keep _ (by decide)).trans args.slot⟩,
        (keep _ (by decide)).trans args.valid, (keep _ (by decide)).trans args.token,
        (keep _ (by decide)).trans args.column⟩⟩

#print axioms call
#print axioms route
#print axioms coordinates
#print axioms history
end Alias29.U2752.LogCap
