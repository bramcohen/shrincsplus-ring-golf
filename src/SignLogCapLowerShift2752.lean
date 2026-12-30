import SignLogCapLowerPosition2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count cut addr)
open Uniform2752.JoinLabel (divisor)
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000

open LowerFrames (leaf_index)
open LogHeads.Append (pointer)
open LowerFrames (base addr_nat count_le w)
open TopSeek.Deep (Changed)
open TopSeek (stateAddr incWord)
open WordMem
open LowerFrames (seekPC tipPC)
open LogHeads.FreshDraw (RootFresh)
open Uniform2752.Digest (Place)
variable {l : Layer} {a : Account} {s t : MachineState} {i d step : Nat}

open Signer.Scan.Attached.Route.LowerCall (Safe Again)
variable {h : Hash} {x : Word} {r : Nat}

theorem pass_change (hi : i < count l) (ptr : s.getReg .x4 = addr i)
    (chg : Changed s t x) : Pass s t := by
  have upper := hi.trans_le (count_le l)
  have loc : 0x92000 ≤ (stateAddr s).toNat ∧ (stateAddr s).toNat < 0xb2000 := by
    rw [stateAddr,ptr,offset_num hi (by decide : (24 : Word).toNat < 64),base,
      show (24 : Word).toNat = 24 by rfl]
    omega
  have keep (z : Word) (hz : Safe z ∨ z = 0xb2000 ∨ z = 0xb2010 ∨ z = 0x18f8) :
      t.getMem z = s.getMem z := by
    apply chg.keep
    intro eq
    rw [eq] at hz
    rcases hz with safe|e|e|e
    · unfold Safe at safe; omega
    all_goals rw [e] at loc; exact absurd loc (by decide)
  exact ⟨⟨chg.regs _ (by decide),keep _ (.inr (.inl rfl)),keep _ (.inr (.inr (.inl rfl))),
    fun z hz => keep z (.inl hz)⟩,keep _ (.inr (.inr (.inr rfl)))⟩

theorem Others.kept (rows : Others l a s i) (keep : TopSeek.Kept s t) : Others l a t i :=
  fun j hj ne => (rows j hj ne).move (congrFun keep.mem _) (fun _ _ => rfl) rfl

theorem AllRows.kept (rows : AllRows l a s) (keep : TopSeek.Kept s t) : AllRows l a t :=
  fun j hj => (rows j hj).move (congrFun keep.mem _) (fun _ _ => rfl) rfl

theorem Scanning.kept (row : Scanning a s i step r x) (keep : TopSeek.Kept s t) :
    Scanning a t i step r x :=
  ⟨row.ctrl.move (congrFun keep.mem _),row.len,row.index,row.le⟩

theorem AllRows.resume (rows : AllRows l a s) (go : Again h l s t) : AllRows l a t := by
  intro j hj
  have := Finset.mem_Ico.mp hj
  exact (rows j hj).move (again_frame go (by omega : j < count l) (by decide))
    (fun _ _ => rfl) rfl

theorem AllRows.root_step (rows : AllRows l a s) (e : ExceptRoot s t) : AllRows l a t := by
  intro j hj
  have bounds := Finset.mem_Ico.mp hj
  have high := count_le l
  refine (rows j hj).move (e _ ?_) (fun _ _ => rfl) rfl
  intro eq
  have h := congrArg BitVec.toNat eq
  rw [offset_num (by omega : j < count l) (by decide),base,show (24 : Word).toNat = 24 from rfl,
    show (0x92058 : Word).toNat = 0x92058 from rfl] at h
  omega

theorem Core.root_step (c : Core l a s) (e : ExceptRoot s t)
    (regs : ∀ z : Reg, z ∉ .x1 :: TopSeek.scratch → t.getReg z = s.getReg z) : Core l a t := by
  refine ⟨c.toSettings.move (rs := .x1 :: TopSeek.scratch) regs
    (by intro z; cases z <;> decide),c.frames.root_step e,c.arena.root e⟩

#print axioms pass_change
#print axioms AllRows.resume
#print axioms AllRows.root_step
#print axioms Core.root_step
end Alias29.U2752.LogHeap.Meter
