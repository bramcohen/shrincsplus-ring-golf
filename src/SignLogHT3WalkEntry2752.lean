import HT3LaunchSigner2752
import HT3LaunchBound2752
import HT3FrameFiveLayout2752
import HT3ResumeLengths2752
import SignLogHT3Adapter2752

/-! See docs/reduction/SignLogHT3WalkEntry2752.md. -/
namespace Alias29.U2752.HT3.Launch.First
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open SignerLog.HT3Walk (Shape Heap frame)
open TopBatch (read)
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 900000

variable {sk : SecretKey} {h : Hash} {r t : MachineState} {l : Resume.Level}

theorem shape (a : First sk h r) : Shape r Frames.modulus := Layout.walkShape a

theorem heap (a : First sk h r) :
    Heap r r Layout.initialCount Layout.initialStep (fun _ => 0) := Layout.walkHeap a

theorem registers (a : First sk h r) :
    r.pc = 0x5a3c ∧ r.getReg .x4 = frame 256 ∧ r.getReg .x6 = frame 1 ∧ r.getReg .x7 = 0 ∧
    TopHash.Ports r ∧ r.getReg .x2 = 0x18d0 ∧ r.getReg .x26 = 0 :=
  ⟨a.pc,Layout.walkRegisters a⟩

theorem installed (a : First sk h r) : Grandchild.Installed r 0x1010 := by
  obtain ⟨initial,u,v,hp,_,same⟩ := Loaded.common a
  exact ⟨initial,u,v,hp,same⟩

theorem header (a : First sk h r) : FrameFive.Header r := by
  obtain ⟨u,v,hp,kept⟩ := Loaded.beforeStep a
  have band : ∀ q ∈ FrameFive.extra, 0x92040 ≤ q ∧ q < 0x96018 := by decide
  exact FrameFive.header hp fun q hq => kept q (band q hq).1 (band q hq).2

theorem installed_at (a : First sk h r) (keep : Before.Preserved r t)
    (extra : Grandchild.Same r t) : Grandchild.Installed t 0x1010 := by
  obtain ⟨initial,u,v,hp,same⟩ := installed a
  exact ⟨initial.move keep,u,v,hp,fun q hq => (extra q hq).trans (same q hq)⟩

theorem header_at (a : First sk h r) (extra : FrameFive.Same r t) : FrameFive.Header t := by
  have fields := header a
  cases fields
  constructor <;> rw [extra _ (by decide)] <;> assumption

theorem ready_at (a : First sk h r) (starts : Resume.retained r t)
    (dynamic : Resume.Lists l t) : Resume.Ready l t := by
  obtain ⟨u,v,hp,kept⟩ := Loaded.beforeStep a
  have band : ∀ q ∈ Resume.starts, 0x92040 ≤ q ∧ q < 0x96018 := by decide
  exact dynamic.ready hp fun q hq =>
    (starts q hq).trans (kept q (band q hq).1 (band q hq).2)

#print axioms shape
#print axioms heap
#print axioms registers
#print axioms installed
#print axioms header
#print axioms installed_at
#print axioms header_at
#print axioms ready_at
end Alias29.U2752.HT3.Launch.First
