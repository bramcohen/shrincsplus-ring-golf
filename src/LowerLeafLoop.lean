import LowerLeafMarks

/-! The lower signer chain loop uses the same coefficient table at
every digit. The selected leaf advances a contiguous mark pointer. -/

namespace Alias29.U2752.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LeafMark (Runs endpointAddr endpoint_nat)
open LeafMark.Fold (total)
set_option autoImplicit false
set_option maxRecDepth 7600
set_option maxHeartbeats 1200000

variable {l : Layer} {h : Hash} {s t u : MachineState} {flag : Word} {n d : Nat}

def chainSteps (l : Layer) (flag : Word) (n d : Nat) :=
  20 + 46*n + bodySteps l flag d
def chainCycles (l : Layer) (flag : Word) (n d : Nat) :=
  23 + 67*n + bodyCycles l flag d
def loopRegs := LeafPoly.chainRegs ++ bodyRegs

structure Chain (l : Layer) (h : Hash) (flag : Word) (n d : Nat) (s t : MachineState) : Prop where
  run : Exact h s t (chainSteps l flag n d) (chainCycles l flag n d) (rounds l)
  setup : ∃ u, Steps Signer.image s (20+46*n) (23+67*n) u ∧
    AtMark l u flag d 0 ∧ PacketExit l s u ∧
    LeafPoly.acc u = LeafPoly.horner (LeafPoly.words s) (LeafPoly.evalPoint s) 131 n (0,0,0) ∧
    Body l h flag d u t
  next : AtChain l t flag n (d+1)
  regs : RegsPreserved loopRegs s t

theorem one_chain (h : Hash) (c : AtChain l s flag n d) (hd : d < chains l)
    (pos : 0 < n) (bound : n ≤ 25) : ∃ t, Chain l h flag n d s t := by
  obtain ⟨u,r,e,a,val⟩ := c.run hd pos bound
  obtain ⟨t,b⟩ := body h e hd
  have run := Exact.trans (Exact.steps r) b.run
  have regs : RegsPreserved loopRegs s t := a.regs.trans b.regs (by decide) (by decide)
  exact ⟨t,Exact.price_eq run rfl rfl (Nat.zero_add _),⟨u,r,e,a,val,b⟩,
    ⟨b.pc,⟨(regs _ (by decide)).trans c.ports.mode,(regs _ (by decide)).trans c.ports.input,
      (regs _ (by decide)).trans c.ports.len,(regs _ (by decide)).trans c.ports.output,
      (regs _ (by decide)).trans c.ports.radix⟩,(regs _ (by decide)).trans c.top,
      (regs _ (by decide)).trans c.ends,b.digit,(regs _ (by decide)).trans c.delta,b.dest⟩,regs⟩

inductive Via (l : Layer) (h : Hash) (flag : Word) (n : Nat) :
    Nat → MachineState → MachineState → Prop
  | endAt (s : MachineState) : Via l h flag n (chains l) s s
  | next {d : Nat} {s u t : MachineState} (hd : d < chains l) (c : Chain l h flag n d s u)
      (rest : Via l h flag n (d+1) u t) : Via l h flag n d s t

theorem Via.regs (path : Via l h flag n d s t) : RegsPreserved loopRegs s t := by
  induction path with
  | endAt => exact .refl _ _
  | next _ c _ ih => exact fun x hx => (ih x hx).trans (c.regs x hx)

theorem Via.frame (path : Via l h flag n d s t) (p : Word)
    (hp : unaffected l flag (slot l d 0) p) (far : awayEnd d p) : t.getMem p = s.getMem p := by
  induction path with
  | endAt => rfl
  | @next d s u t hd c _ ih =>
    obtain ⟨v,-,-,a,-,b⟩ := c.setup
    have inc : slot l d 0 ≤ slot l (d+1) 0 := by unfold slot; rw [Nat.mul_succ]; omega
    have next : awayEnd (d+1) p := by unfold awayEnd at *; omega
    have safe : LeafPoly.OutsidePacket p := by
      have tmp := hp.1
      unfold awayPacket at tmp
      unfold LeafPoly.OutsidePacket
      omega
    exact (ih (hp.mono inc) next).trans ((b.frame hd p hp far).trans (a.frame p safe))

private theorem walk (h : Hash) (c : AtChain l s flag n d) (pos : 0 < n) (bound : n ≤ 25)
    (j : Nat) (stop : d+j = chains l) :
    ∃ t, Exact h s t (total (chainSteps l flag n) d j) (total (chainCycles l flag n) d j)
      (rounds l*j) ∧ Via l h flag n d s t ∧ AtChain l t flag n (chains l) := by
  induction j generalizing d s with
  | zero =>
    rw [Nat.add_zero] at stop
    subst d
    exact ⟨s,Exact.steps (.refl _),.endAt s,c⟩
  | succ j ih =>
    obtain ⟨u,x⟩ := one_chain h c (by omega) pos bound
    obtain ⟨t,r,path,last⟩ := ih x.next (by omega)
    exact ⟨t,Exact.price_eq (Exact.trans x.run r) rfl rfl (by rw [Nat.mul_succ,Nat.add_comm]),
      .next (by omega) x path,last⟩

def loopSteps (l : Layer) (flag : Word) (n : Nat) :=
  total (chainSteps l flag n) 0 (chains l)
def loopCycles (l : Layer) (flag : Word) (n : Nat) :=
  total (chainCycles l flag n) 0 (chains l)
def loopCalls (l : Layer) := rounds l * chains l

theorem all_chains (h : Hash) (c : AtChain l s flag n 0) (pos : 0 < n) (bound : n ≤ 25) :
    ∃ t, Exact h s t (loopSteps l flag n) (loopCycles l flag n) (loopCalls l) ∧
      Via l h flag n 0 s t ∧ AtChain l t flag n (chains l) :=
  walk h c pos bound (chains l) (Nat.zero_add _)

end Alias29.U2752.LowerLeaf
