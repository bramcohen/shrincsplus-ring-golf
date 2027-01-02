import SignRouteOfferLoop
import SignLowerStartup

/-! The first-pass partner loop at the root either advances the
cursor to the next step or jumps to the offer. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (layer unrank_ok)
open Stores.UpperOffer (Tree Pair regs Snapshot)
open Stores.UpperOffer.Callback (Back Completed Resume Veto)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

variable {A : Word → Prop} {old decoded s t u : MachineState} {p : Place}
  {v : BitVec 256} {n b : Nat} {l : Layer} {pairs : Lower.Pairs}
open TopSeek (loc Span Skipped slot label Write incWord stateAddr)
open LowerFrames (seekPC site)
open Stores.UpperOffer (Entry)

private def pc (l : Layer) := loc (seekPC l) (LowerSeek.matchedIndex (seekPC l))

private theorem edge (l : Layer) : CodeAt image (pc l) [0x24620063] := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

abbrev rootBranch.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .eq (.reg .x4) (.reg .x6) (.c 0x1240#64) (.c 0x1004#64)), .branch, 1, 1⟩
theorem rootBranch : (symRun {} [0x24620063] 0x1000 1) = some rootBranch.res := by rfl

/-- The BEQ at the matched label adds 576 bytes for every layer. -/
private theorem jump (hp : s.pc = loc (seekPC l) (LowerSeek.matchedIndex (seekPC l)))
    (root : s.getReg .x4 = s.getReg .x6) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = (parent l).base ∧
      RegsPreserved [] s t ∧ t.mem = s.mem := by
  have run := symRun_reloc rootBranch (by decide) (edge l) s hp trivial
  refine ⟨_,run,?_,SymState.regsPreserved (st:=rootBranch.res.st) rfl s _,rfl⟩
  change (if s.getReg .x4 == s.getReg .x6 then 0x1240#64 else 0x1004#64) +
    (pc l - 0x1000#64) = _
  rw [root,if_pos (by simp)]
  cases l <;> rfl

theorem transfer (c : LowerSeek.Control s t) : Transfer s t := by
  refine ⟨c.state,c.mem _ (by decide),c.mem _ (by decide),?_⟩
  intro x safe
  apply c.mem
  unfold Safe at safe
  omega

private theorem slot_ok (start : 0xc0000 ≤ (s.getReg .x16).toNat)
    (space : Span (s.getReg .x16) (32*n)) {i : Nat} (hi : i < n) : Entry (slot s i) := by
  obtain ⟨al,lim⟩ := space
  unfold MEMORY_BYTES at lim
  unfold Entry slot
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 32*i < 2^64),
    Nat.mod_eq_of_lt (by omega)]
  omega

structure Candidate (l : Layer) (s : MachineState) : Prop where
  pc : s.pc = (parent l).base
  ctrl : s.getReg .x3 = 0xb2000
  pair : Pair (regs s)

theorem Candidate.stop (ready : Candidate l s)
    (trail : Stores.UpperOffer.count s ≠ 0 → ¬ Veto s → ∃ pairs, Trail p l pairs s) :
    Stop p l s := ⟨ready.ctrl,.inr ready.pc,fun _ _ => ready.pair,fun _ => trail⟩

/-- Scan from the current partner pointer. A match remembers the
advanced cursor, the first matching index and both child addresses. -/
theorem partners (hp : s.pc = loc (seekPC l) 39)
    (ctrl : s.getReg .x3 = 0xb2000)
    (root : s.getReg .x4 = 0x92040) (ref : s.getReg .x6 = 0x92040)
    (draw : Entry (s.getReg .x20)) (start : 0xc0000 ≤ (s.getReg .x16).toNat)
    (space : Span (s.getReg .x16) (32*n))
    (endOfRow : (s.getReg .x22).toNat = (s.getReg .x16).toNat + 32*n) :
    ∃ t k, Steps image s k k t ∧ k ≤ 4*n+6 ∧ Transfer s t ∧
      ((Skipped s n ∧ t.pc = seekPC l ∧ Write s t (incWord s)) ∨
        ∃ i < n, Skipped s i ∧ s.getReg .x21 = label s (slot s i) ∧
          Write s t (replaceWord32 (s.getMem (stateAddr s)) 1 ((slot s i + 32).truncate 32)) ∧
          t.getReg .x17 = (if s.getReg .x14 != 0 then slot s i else s.getReg .x20) ∧
          t.getReg .x18 = (if s.getReg .x14 != 0 then s.getReg .x20 else slot s i) ∧
          Candidate l t) := by
  have d : LowerSeek.Entry (s.getReg .x20) := by
    unfold Entry at draw
    unfold LowerSeek.Entry
    omega
  obtain ⟨u,k,st,lim,c,out⟩ := (site l).partners hp (by rw [root]; decide)
    (by rw [root]; decide) (by rw [root]; decide) d (by omega) n space endOfRow
  rcases out with miss|⟨i,hi,no,yes,atMatch,w,left,right,_⟩
  · exact ⟨u,k,st,by omega,transfer c,.inl miss⟩
  obtain ⟨t,step,atOffer,regs',mem⟩ := jump atMatch
    (w.frame.trans (root.trans ((w.regs .x6 (by decide)).trans ref).symm))
  have agree (x : Word) : t.getMem x = u.getMem x := congrFun mem x
  have carry : LowerSeek.Control s t :=
    ⟨(regs' _ (by decide)).trans c.state,fun x hx => (agree x).trans (c.mem x hx)⟩
  have a := (regs' .x17 (by decide)).trans left
  have b := (regs' .x18 (by decide)).trans right
  refine ⟨t,k+1,st.trans step,by omega,transfer carry,.inr ⟨i,hi,no,yes,
    ⟨w.regs.trans regs' (fun _ h => h) (fun _ h => nomatch h),
      (regs' _ (by decide)).trans w.frame,(agree _).trans w.stored,
      fun x hx => (agree x).trans (w.keep x hx)⟩,a,b,atOffer,
    (regs' _ (by decide)).trans ((w.regs _ (by decide)).trans ctrl),?_⟩⟩
  change Entry (t.getReg .x17) ∧ Entry (t.getReg .x18)
  rw [a,b]
  have good := slot_ok start space hi
  split
  · exact ⟨good,draw⟩
  · exact ⟨draw,good⟩

#print axioms partners
#print axioms Candidate.stop
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
