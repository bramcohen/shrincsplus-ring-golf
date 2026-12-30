import SignLogLinear2752
import SignLogLeafOpen2752
import SignLogRowLimits2752

/-! See docs/reduction/SignLogPorts2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Attached (Layer resultPC)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
open Uniform2752.Digest (Place)
open LowerFrames (choose resumePC low ports1 ports2)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def portOffers (l : Layer) : Word := choose l 1100000 1090041 1328199

theorem offers_eq (l : Layer) : (portOffers l).toNat =
    Uniform2752.GiveUp.LogRows.offers (choose l 1 2 3) := by cases l <;> decide +kernel

def portCode (l : Layer) : List (BitVec 32) :=
  [0x000b21b7,choose l 0x0010d437 0x0010a437 0x00144437,choose l 0x8e040413 0x1f940413 0x44740413,
   0x0081a823,0x00000293,0x00002537,0x04000593,0x04050613,0x0081b403,0x00853423]

private theorem port_at (l : Layer) : CodeAt image (resumePC l) (portCode l) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

private def zeroResult : Result :=
  (symRun {} (portCode .ht0) (resumePC .ht0) 10).get (by decide)

private def ports (l : Layer) := choose l zeroResult ports1.res ports2.res

private theorem ports_exec (l : Layer) :
    symRun {} (portCode l) (resumePC l) 10 = some (ports l) := by
  cases l
  · exact ports2
  · exact ports1
  · rfl

variable {s t old decoded : MachineState} {l : Layer} {n b : ℕ} {p : Place}

structure Ports (l : Layer) (s t : MachineState) : Prop where
  pc : t.pc = LowerFrames.start l
  control : t.getReg .x3 = 0xb2000
  mode : t.getReg .x5 = 0
  packet : t.getReg .x10 = 0x2000
  size : t.getReg .x11 = 64
  output : t.getReg .x12 = 0x2040
  index : t.getMem 0x2008 = s.getMem 0xb2008
  count : t.getMem 0xb2010 = low (s.getMem 0xb2010) (portOffers l)
  mem : ∀ a, a ≠ 0x2008 → a ≠ 0xb2010 → t.getMem a = s.getMem a
  kept : RegsPreserved [.x3,.x5,.x8,.x10,.x11,.x12] s t

theorem ports_run {im : Image} (code : CodeAt im (resumePC l) (portCode l)) (hp : s.pc = resumePC l) : ∃ t, Steps im s 10 10 t ∧ Ports l s t := by
  have ok : (ports l).obligs s := by cases l <;> trivial
  have run : Steps im s 10 10 ((ports l).toState s) := by
    have h := symRun_sound (ports_exec l) code s hp ok
    cases l <;> exact h
  have mem (a : Word) : ((ports l).toState s).getMem a =
      if a = 0x2008 then s.getMem 0xb2008 else if a = 0xb2010 then
        low (s.getMem 0xb2010) (portOffers l) else s.getMem a := by cases l <;> rfl
  refine ⟨_,run,by cases l <;> rfl,by cases l <;> rfl,by cases l <;> rfl,by cases l <;> rfl,
    by cases l <;> rfl,by cases l <;> rfl,?_,?_,?_,
    SymState.regsPreserved (st := (ports l).st) (by cases l <;> rfl) s _⟩
  · rw [mem,if_pos rfl]
  · rw [mem,if_neg (by decide),if_pos rfl]
  · intro a h1 h2
    rw [mem,if_neg h1,if_neg h2]

theorem ports_prefix (h : Hash) (pc : s.pc = resumePC l) :
    ∃ t, Prefix image h (stop l) s t 10 ∧ TracePrefix h (stop l) s t 10 [] ∧
      Ports l s t ∧ LowerFrame s t := by
  obtain ⟨t,run,port⟩ := ports_run (port_at l) pc
  obtain ⟨steps,trace⟩ := (linear_prefix l (port_at l) (n := 10) (by cases l <;> rfl)
    (by cases l <;> decide) (by cases l <;> decide) (by cases l <;> decide) pc run).sound h
  refine ⟨t,steps,trace,port,LowerFrame.of_full ?_⟩
  intro x hx
  apply port.mem
  · rintro rfl
    rcases hx with hr|bm|(path|⟨i,hi,e⟩)|counter|field
    · exact absurd hr (by unfold RetryWord; decide)
    · exact absurd bm (by unfold Bitmap.Region; decide)
    · rcases path with region|seed|pack
      · exact absurd region (by unfold SavedPath.region; decide)
      · exact absurd seed (by decide)
      · exact absurd pack.bounds (by decide)
    · have band := region_band (q := 0x2008) (.inr (.inr ⟨i,hi,e⟩))
      exact absurd band (by decide)
    · exact absurd counter (by unfold Attached.Route.Counter; decide)
    · exact absurd field (by unfold Attached.Route.Fields; decide)
  · have band := (away hx).2
    rintro rfl
    exact absurd band (by decide)

theorem open_ports (h : Hash) (req : Attached.Route.Request retryExtra old decoded p n b l s) :
    ∃ a t u j qs, Prefix image h (stop l) s u (4+j+10) ∧
      TracePrefix h (stop l) s u (4+j+10) qs ∧ qs.length = LowerLeaf.All.blocks l ∧
      j ≤ leafSteps l ∧ LowerFrames.Leaf l (resultPC l) s a ∧ Leaf.Built l h a t ∧
      Ports l t u ∧ u.getReg .x2 = 0x18d0 ∧ u.getMem 0xb2000 = resultPC l ∧
      u.getMem 0x2008 = s.getReg .x11 ∧ LowerFrame s u := by
  obtain ⟨a,t,j,qs,x,y,len,cap,lead,out,pc,stack,saved,idx,fr⟩ := leaf_open h req
  obtain ⟨u,steps,tr,data,last⟩ := ports_prefix h pc
  exact ⟨a,t,u,j,qs,x.trans steps,by simpa only [List.append_nil] using y.trans tr,
    len,cap,lead,out,data,(data.kept .x2 (by decide)).trans stack,
    (data.mem _ (by decide) (by decide)).trans saved,data.index.trans idx,fr.trans last⟩

end Alias29.U2752.SignerLog.Scan.PathWindow
