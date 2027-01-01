import SignLogCapIssueSearchLoop2752
import SignLogCapIssueFrame2752
import SignLogCapIssueExits2752

/-! The owner search on the given trace to a successful halt T (trace spec, "Bounded
composition for PaidHalt", on bramcohen/w2-installed-grid). From the paying state u no
cut is reached, so a zero or four status at an owner caller cannot lie on the trace:
zero reaches the cut (backZero, zeroCut) and four rejects (fourPath). `owner_search`
applies `search_loop` with every checkpoint, offer and exit carrying its arrival
from u. The seek and callback transitions and the selected continuation are its
premises. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open SignerLog.Refusal (Row)
open SignerLog.Scan (failedStage)
open SignerLog.CapIssue (Arrived Reaches Positive)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
set_option autoImplicit false

variable {entry tree s u v T : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : ℕ} {p : Place} {r : Row}

private theorem arrived_trans {x y z : MachineState} (a : Arrived x h y) (b : Arrived y h z) :
    Arrived x h z :=
  Issued.Path.bind a fun _ e => by subst e; exact b

/-- An owner caller exit, Zero or Four of the trace spec. -/
def CallerExit (entry tree : MachineState) (h : Hash) (mark : Mark) (fs : History Place)
    (i j : ℕ) (p : Place) (v : MachineState) : Prop :=
  ∃ r : Row, failedStage r = .owner ∧ v.pc = r.caller ∧
    OwnerFrame entry tree h mark fs i j p v ∧ (v.getReg .x10 = 0 ∨ v.getReg .x10 = 4)

/-- A caller exit cannot lie on a cut-free trace to a successful halt. -/
theorem CallerExit.absurd (scan : ScanAt entry tree h mark fs i j s) (w : Windows SignerLog.image)
    (e : CallerExit entry tree h mark fs i j p v)
    (past : Arrived u h v) (run : Arrived v h T) (halt : Issued.Halt SignerLog.History.im T)
    (no : ¬ Reaches u h (Cut (Ready entry tree h mark) (i+1) (j+1))) : False := by
  obtain ⟨r,owner,pc,f,zero|four⟩ := e
  · obtain ⟨y,reach,cut⟩ := (f.back scan owner pc).zero_reaches w zero
    exact no ⟨y,arrived_trans past reach,cut⟩
  · have rej : Issued.Path h SignerLog.image True (fun _ => False) v := four_path r pc four
    exact SignerLog.CapIssue.Arrived.halt_post run halt rej fun _ f => f.elim

/-- `search_loop` for the owner: J are the seek checkpoints, O the offers and S the selected
returns. Caller exits on the way are excluded by `CallerExit.absurd`. -/
theorem owner_search {J O S : MachineState → Prop} {P : MachineState → Prop}
    (scan : ScanAt entry tree h mark fs i j s) (w : Windows SignerLog.image)
    (halt : Issued.Halt SignerLog.History.im T)
    (no : ¬ Reaches u h (Cut (Ready entry tree h mark) (i+1) (j+1)))
    (seek : ∀ x, J x → Arrived x h T → ∃ v, Positive h SignerLog.History.im x v ∧
      (CallerExit entry tree h mark fs i j p v ∨ O v))
    (callback : ∀ v, O v → Arrived v h T → ∃ y, Arrived v h y ∧
      (CallerExit entry tree h mark fs i j p y ∨ S y ∨ J y))
    (selected : ∀ y, S y → Arrived y h T → Issued.Path h SignerLog.History.im True P y)
    (jx : J v) (past : Arrived u h v) (run : Arrived v h T) :
    Issued.Path h SignerLog.History.im True P v := by
  refine SignerLog.CapIssue.search_loop (J := fun x => J x ∧ Arrived u h x)
    (O := fun x => O x ∧ Arrived u h x)
    (Q := fun x => (CallerExit entry tree h mark fs i j p x ∨ S x) ∧ Arrived u h x)
    halt ?_ ?_ ?_ ⟨jx,past⟩ run
  · rintro x ⟨jx,ax⟩ arr
    obtain ⟨v,pos,out⟩ := seek x jx arr
    have av := arrived_trans ax pos.path
    rcases out with e|o
    · exact ⟨v,pos,.inl ⟨.inl e,av⟩⟩
    · exact ⟨v,pos,.inr ⟨o,av⟩⟩
  · rintro x ⟨o,ax⟩ arr
    obtain ⟨y,pre,out⟩ := callback x o arr
    have ay := arrived_trans ax pre
    rcases out with e|sy|jy
    · exact ⟨y,pre,.inl ⟨.inl e,ay⟩⟩
    · exact ⟨y,pre,.inl ⟨.inr sy,ay⟩⟩
    · exact ⟨y,pre,.inr ⟨jy,ay⟩⟩
  · rintro y ⟨e|sy,ay⟩ arr
    · exact (e.absurd scan w ay arr halt no).elim
    · exact selected y sy arr

#print axioms CallerExit.absurd
#print axioms owner_search
end Alias29.U2752.LogCap
