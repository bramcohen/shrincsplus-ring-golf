import SignLogCapLive2752
import SignLogRoute2752
import SignLogHistory2752
import SignLogAppend2752
import SignHistoryPath

/-!
The redesign's `Live.history` (`docs/reduction/FSOwnerImage2752.md` §2: "Live.history' can use
… select' instead of select"), on `SignerLog.image`.

* `coordinates'`: main's `Ready.coordinates` on the redesign image. The call at `0x1378`, the
  94-word coordinates routine at `0x1564` and the return at `0x137c` are installed words
  (`SignLogTransport2752.codeAt`).
* `history'`: from the marked state at `0x1378`, the run reaches `restore_target` (`0x1220`) with
  `select' = none` and `Advanced`, or `select' = some place` and main's `Paying` (the paid prologue
  `0x13c0`, row, pair and bit registers, `Arguments`). This is main's `Live.history` with `select'`;
  `live_history'` states it from `Live` and `Records` exactly as main does.

The state facts are taken as hypotheses at the scan state `s`: the bitmap invariant and the
coordinate limits (from `Records` on `main`), and `LogInv`. The reply word at `4160` carries
`place.1` in its low nine bits (`low_of_pick`).
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Cap (Ready)
open Alias29.U2752.Signer.Scan (Frame reply reply_frame Outside Advanced Arguments
  stableRegs advanceMarked)
open Alias29.U2752.Signer.Scan.Bitmap (addr3 addr2 mask)
open Alias29.U2752.SignerLog.History (im select' select'_some check')
open Alias29.U2752.SignerLog.Keys (LogInv)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
attribute [local irreducible] Alias29.Contest.SaltWire.index Alias29.Contest.SaltWire.hide

variable {entry s t : MachineState} {h : Hash} {i : ℕ} {mark : Mark} {place : Place}
  {a : BitVec 256} {fs : History Place}

/-! ### The installed words -/

def markedCode : List (BitVec 32) := [0x1ec000ef, 0x001c8c93, 0xea0500e3]

theorem marked_at' : CodeAt im 0x1378 markedCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem here' : Alias29.Images.Check.Here im 0x1564 :=
  Alias29.U2752.SignerLog.codeAt Alias29.U2752.Signer.Scan.Coordinates.here (by decide)

theorem callCoordinates' (pc : s.pc = 0x1378) :
    Steps im s 1 1 ((s.setReg .x1 0x137c).setPC 0x1564) := by
  have op : fetch im s = some (.base (.JAL .x1 492)) :=
    (CodeAt.fetch_at marked_at' 0 _ rfl s pc).trans rfl
  have step : ordinaryStep s (.base (.JAL .x1 492)) =
      some ((s.setReg .x1 (s.pc + 4)).setPC (s.pc + signExtend21 492)) := rfl
  rw [pc] at step
  exact .step op step (.refl _)

theorem advanceMarked_steps' (pc : s.pc = 0x137c) (ix : s.getReg .x25 = BitVec.ofNat 64 i) :
    Steps im s 2 2 (advanceMarked s i) := by
  let v := execInstrBr s (.ADDI .x25 .x25 1)
  have plus : fetch im s = some (.base (.ADDI .x25 .x25 1)) :=
    (CodeAt.fetch_at marked_at' 1 _ rfl s pc).trans rfl
  have vp : v.pc = 0x1380 := congrArg (· + 4) pc
  have op : fetch im v = some (.base (.BEQ .x10 .x0 (BitVec.ofInt 13 (-352)))) :=
    (CodeAt.fetch_at marked_at' 2 _ rfl v vp).trans rfl
  have val : s.getReg .x25 + 1 = BitVec.ofNat 64 (i+1) := by
    rw [ix, BitVec.ofNat_add]; rfl
  have eq : (v.getReg .x10 == v.getReg .x0) = true ↔ s.getReg .x10 = 0 := beq_iff_eq
  have step : ordinaryStep v (.base (.BEQ .x10 .x0 (BitVec.ofInt 13 (-352)))) =
      some (advanceMarked s i) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, if_true, eq, vp,
      advanceMarked, ← val]
    split <;> rfl
  exact .step plus rfl (.step op step (.refl _))

theorem tracked_regs {u t : MachineState}
    (same : Alias29.Images.Check.tracked u = Alias29.Images.Check.tracked t) :
    u.getReg .x1 = t.getReg .x1 ∧ u.getReg .x25 = t.getReg .x25 ∧
    ∀ r ∈ stableRegs, u.getReg r = t.getReg r := by
  simp only [Alias29.Images.Check.tracked, Prod.mk.injEq] at same
  rcases same with ⟨e1,e2,e3,e4,e8,e9,_,_,_,_,_,_,_,_,e25,e26,e27,e31⟩
  refine ⟨e1, e25, ?_⟩
  intro r hr
  cases r <;> first | assumption | exact absurd hr (by decide)

/-- **`Ready.coordinates` on the redesign image.** -/
theorem coordinates' (ready : Ready entry h i s)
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
    exact ⟨ready.call.answer a 0 (by decide), ready.call.answer a 1 (by decide),
      ready.call.answer a 2 (by decide), ready.call.answer a 3 (by decide)⟩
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

theorem log_outside (j : ℕ) (hj : j ≤ 26) : Outside (BitVec.ofNat 64 (0x58200 + 8 * j)) := by
  have e : (BitVec.ofNat 64 (0x58200 + 8 * j)).toNat = 0x58200 + 8 * j := by
    rw [BitVec.toNat_ofNat]; omega
  refine ⟨fun h => ?_, fun h => ?_, .inr (by rw [e]; omega)⟩ <;>
    (have := congrArg BitVec.toNat h; rw [e] at this; simp at this; omega)

/-- main's `first_word` (private in `SignHistoryAttached`). -/
theorem first_word (picked : Uniform2752.Digest.pick mark a = some place) :
    a.extractLsb' 0 64 &&& 511 = BitVec.ofNat 64 place.1.val := by
  unfold Uniform2752.Digest.pick at picked
  split at picked
  · dsimp only at picked
    split at picked
    · cases Option.some.inj picked
      apply BitVec.eq_of_toNat_eq
      let b := Alias29.U2754.Digest.chunks a.toFin
      let j := b.2.1.val + 2^14 * (b.2.2.2.1.val + 4*b.2.2.2.2.2.1.val)
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.extractLsb'_toNat]
      change (a.toNat % 2^64 &&& 511) = (a.toNat%2^64 + 2^64*j)%512%2^64
      rw [Nat.and_two_pow_sub_one_eq_mod _ 9]
      omega
    · contradiction
  · contradiction

/-- The reply's first word carries `place.1` in its low nine bits. -/
theorem low_of_pick (ready : Ready entry h i s)
    (picked : Uniform2752.Digest.pick mark a = some place) :
    ((reply s a).getMem 4160#64).toNat % 512 = place.1.val := by
  have w := ready.call.answer a 0 (by decide)
  have f := congrArg BitVec.toNat (first_word picked)
  change (reply s a).getMem 4160#64 = _ at w
  rw [w, ← Nat.and_two_pow_sub_one_eq_mod _ 9]
  rw [BitVec.toNat_and, BitVec.toNat_ofNat] at f
  rw [show (511 : Word).toNat = 2^9 - 1 from rfl] at f
  rw [f, Nat.mod_eq_of_lt (by omega)]

/-- **The redesign `Live.history`.** -/
theorem history' (ready : Ready entry h i s)
    (ok : Alias29.U2752.Signer.Scan.Bitmap.inv fs (Alias29.U2752.Signer.Scan.Bitmap.mem s))
    (lim : Alias29.U2752.Signer.Scan.Coordinates.Limits s) (log : LogInv fs s)
    (picked : Uniform2752.Digest.pick mark a = some place) (pc : t.pc = 0x1378)
    (f : Frame s t) (mem : ∀ p, t.getMem p = (reply s a).getMem p) :
    ∃ j d u, Steps im t j d u ∧ j ≤ d ∧ d ≤ 314 ∧
      ((select' mark fs a = none ∧ u.pc = 0x1220 ∧ Advanced s u i a) ∨
       (select' mark fs a = some place ∧ Alias29.U2752.Signer.Scan.Paying s u i a place)) := by
  obtain ⟨j, d, v, run, le, cap, init, args, adv⟩ := coordinates' ready lim picked pc f mem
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
  · have keep : ∀ r, r ∉ Alias29.U2752.Signer.Scan.Bitmap.touched ++ Log.clob →
        u.getReg r = v.getReg r := regs
    exact .inr ⟨(select'_some mark fs a place).mpr ⟨picked, ne⟩, fin, dest, r18, r19, r20,
      ⟨⟨(keep _ (by decide)).trans args.row, (keep _ (by decide)).trans args.slot⟩,
        (keep _ (by decide)).trans args.valid, (keep _ (by decide)).trans args.token,
        (keep _ (by decide)).trans args.column⟩⟩

/-- **`Live.history` on the redesign image**, in main's form: the same hypotheses plus the log
invariant `LogInv st.1 s`, and `select'` in place of `select`. -/
theorem live_history' {n k : ℕ} {inv : Alias29.U2752.Signer.Scan.Invariant} {st : Uniform2752.GiveUp.St}
    (live : Alias29.U2752.SignerLog.Cap.Live entry h mark inv (n+1) (k+1) st s)
    (record : Alias29.U2752.Signer.Scan.Records inv) (log : LogInv st.1 s)
    (picked : Uniform2752.Digest.pick mark a = some place) (pc : t.pc = 0x1378) (f : Frame s t)
    (mem : ∀ p, t.getMem p = (reply s a).getMem p) :
    let i := 2^25 - (n+1)
    ∃ j d u, Steps im t j d u ∧ j ≤ d ∧ d ≤ 314 ∧
      ((select' mark st.1 a = none ∧ u.pc = 0x1220 ∧ Advanced s u i a) ∨
       (select' mark st.1 a = some place ∧ Alias29.U2752.Signer.Scan.Paying s u i a place)) := by
  intro i
  obtain ⟨ok, lim⟩ := record _ _ live.tables
  exact history' live.ready ok lim log picked pc f mem

#print axioms coordinates'
#print axioms live_history'
#print axioms low_of_pick
#print axioms history'

end Alias29.U2752.SignerLog.Scan
