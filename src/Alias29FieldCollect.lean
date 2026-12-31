import Alias29FieldStore
namespace Alias29.Images.Fields
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Sections
set_option maxHeartbeats 20000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
variable {im : Image} {base : Word}
theorem loaded.cast {s : MachineState} {a i j : Nat} (h : loaded s a i) (e : i = j) :
 loaded s a j := e ▸ h
theorem Preserve.mid {s t : MachineState} (g : Preserve s t) : Fields.mid t = Fields.mid s := by
 unfold Fields.mid limbW limbZ
 rw [g 4176 (by unfold Outside;decide),g 4184 (by unfold Outside;decide)]
theorem mdigit {x y : Word} {n : Nat} (h : Lane x y n) :
 (combine x y).toNat%1445 = n%1445 := digitLane h
def leftOp (e : E) : E := match e with | .bin _ a _ => a | _ => e
theorem divOp (s : MachineState) (e : E) (w : Word)
  (h : e = .bin .divu (leftOp e) (.c w)) :
  e.eval s = rv64_divu ((leftOp e).eval s) w :=
 congrArg (E.eval s) h
theorem divX14 (s : MachineState) (r : Result) (base : Word) (i : Nat) (u w : Word)
  (h : r.st.regs.get .x14 = .bin .divu (leftOp (r.st.regs.get .x14)) (.c w))
  (he : (leftOp (r.st.regs.get .x14)).eval s = u) :
  (readHalf (post base i r s) 0).getReg .x14 = rv64_divu u w :=
 (divOp s _ w h).trans (congrArg (fun x => rv64_divu x w) he)
theorem divX16 (s : MachineState) (r : Result) (base : Word) (i : Nat) (u w : Word)
  (h : r.st.regs.get .x16 = .bin .divu (leftOp (r.st.regs.get .x16)) (.c w))
  (he : (leftOp (r.st.regs.get .x16)).eval s = u) :
  (readHalf (post base i r s) 0).getReg .x16 = rv64_divu u w :=
 (divOp s _ w h).trans (congrArg (fun x => rv64_divu x w) he)
def seq12 (m : Mem) (u v : Nat) : Mem := write m 10 Alias29.Alphabet.last (v/1445/1445/1445/1445/1445/1445/2025/2025%2025)
def seq11 (m : Mem) (u v : Nat) : Mem := seq12 (write m 9 Alias29.Alphabet.last (v/1445/1445/1445/1445/1445/1445/2025%2025)) u v
def seq10 (m : Mem) (u v : Nat) : Mem := seq11 (write m 8 Alias29.Alphabet.last (v/1445/1445/1445/1445/1445/1445%2025)) u v
def seq9 (m : Mem) (u v : Nat) : Mem := seq10 (write m 7 Alias29.Alphabet.middle (v/1445/1445/1445/1445/1445%1445)) u v
def seq8 (m : Mem) (u v : Nat) : Mem := seq9 (write m 6 Alias29.Alphabet.middle (v/1445/1445/1445/1445%1445)) u v
def seq7 (m : Mem) (u v : Nat) : Mem := seq8 (write m 5 Alias29.Alphabet.middle (v/1445/1445/1445%1445)) u v
def seq6 (m : Mem) (u v : Nat) : Mem := seq7 (write m 4 Alias29.Alphabet.middle (v/1445/1445%1445)) u v
def seq5 (m : Mem) (u v : Nat) : Mem := seq6 (write m 3 Alias29.Alphabet.middle (v/1445%1445)) u v
def seq4 (m : Mem) (u v : Nat) : Mem := seq5 (write m 2 Alias29.Alphabet.middle (v%1445)) u v
def seq3 (m : Mem) (u v : Nat) : Mem := seq4 (write m 11 Alias29.Alphabet.guard (u/255/255%255)) u v
def seq2 (m : Mem) (u v : Nat) : Mem := seq3 (write m 1 Alias29.Alphabet.second (u/255%255)) u v
def seq1 (m : Mem) (u v : Nat) : Mem := seq2 (write m 0 Alias29.Alphabet.top (u%255)) u v
end Alias29.Images.Fields
