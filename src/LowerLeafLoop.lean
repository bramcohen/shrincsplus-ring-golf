import LowerLeafRound

namespace Alias29.U2752.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LeafMark (Runs endpointAddr endpoint_nat)
open LeafMark.Fold (total)
set_option autoImplicit false

set_option maxHeartbeats 1200000
set_option maxRecDepth 7600

section
variable {l : Layer} {h : Hash} {s t u : MachineState} {flag : Word} {n d k : Nat}

inductive ViaMarks (l : Layer) (h : Hash) (flag : Word) (d : Nat) :
    Nat → MachineState → MachineState → Prop
  | endAt {s : MachineState} (e : AtMark l s flag d (rounds l)) : ViaMarks l h flag d (rounds l) s s
  | next {k : Nat} {s t u : MachineState} (e : AtMark l s flag d k) (bound : k < rounds l)
      (r : Turn l h flag d k s t) (rest : ViaMarks l h flag d (k+1) t u) :
      ViaMarks l h flag d k s u

theorem unaffected.mono {i j : Nat} {p : Word} (a : unaffected l flag i p) (le : i ≤ j) :
    unaffected l flag j p := by
  refine ⟨a.1,fun z => ?_⟩
  have := a.2 z
  omega

theorem ViaMarks.frame (q : ViaMarks l h flag d k s t) (p : Word)
    (hp : unaffected l flag (slot l d k) p) : t.getMem p = s.getMem p := by
  induction q with
  | endAt => rfl
  | next _ _ r _ ih => exact (ih (hp.mono (by unfold slot; omega))).trans (r.frame p hp)

theorem ViaMarks.regs (q : ViaMarks l h flag d k s t) : RegsPreserved roundRegs s t := by
  induction q with
  | endAt => exact .refl _ _
  | next _ _ r _ ih => exact fun x hx => (ih x hx).trans (r.regs x hx)

private theorem loop (h : Hash) (e : AtMark l s flag d k) (hd : d < chains l)
    (n : Nat) (stop : k+n = rounds l) :
    ∃ t, Exact h s t (total (roundSteps l flag d) k n) (total (roundCycles l flag d) k n) n ∧
      ViaMarks l h flag d k s t ∧ AtMark l t flag d (rounds l) := by
  induction n generalizing s k with
  | zero =>
    rw [Nat.add_zero] at stop
    subst k
    exact ⟨s,Exact.steps (.refl _),.endAt e,e⟩
  | succ n ih =>
    obtain ⟨u,r⟩ := turn_run h e hd (by omega)
    obtain ⟨t,q,via,last⟩ := ih r.next (by omega)
    refine ⟨t,Exact.price_eq (Exact.trans r.run q) rfl rfl (by omega),.next e (by omega) r via,last⟩

def bodySteps (l : Layer) (flag : Word) (d : Nat) :=
  total (roundSteps l flag d) 0 (rounds l) + (saveCost flag + 1) + 9
def bodyCycles (l : Layer) (flag : Word) (d : Nat) :=
  total (roundCycles l flag d) 0 (rounds l) + (saveCost flag + 1) + 12
def bodyRegs := [.x9,.x20] ++ roundRegs

structure Body (l : Layer) (h : Hash) (flag : Word) (d : Nat) (s t : MachineState) : Prop where
  run : Exact h s t (bodySteps l flag d) (bodyCycles l flag d) (rounds l)
  path : ∃ u v, ViaMarks l h flag d 0 s u ∧ AtMark l u flag d (rounds l) ∧
    Saved l flag u v (slot l d (rounds l)) ∧ RegsPreserved [.x24] u v ∧ Endpoint l v t d
  regs : RegsPreserved bodyRegs s t
  pc : t.pc = if d+1 < chains l then chainPC l else tailPC l
  digit : t.getReg .x9 = BitVec.ofNat 64 (d+1)
  dest : t.getReg .x24 = ptr l flag (slot l (d+1) 0)

theorem body (h : Hash) (e : AtMark l s flag d 0) (hd : d < chains l) :
    ∃ t, Body l h flag d s t := by
  obtain ⟨u,r,path,last⟩ := loop h e hd (rounds l) (Nat.zero_add _)
  obtain ⟨v,q,pc,regs,ptr',effect⟩ := mark last hd le_rfl
  rw [if_pos rfl] at pc
  obtain ⟨t,b,out⟩ := endpoint pc ((regs _ (by decide)).trans last.digit) hd
    ((regs _ (by decide)).trans last.ends)
  have all := Exact.trans (Exact.trans r (Exact.steps q))
    (Exact.steps b)
  have same : RegsPreserved roundRegs s v := path.regs.trans regs (fun _ h => h) (by decide)
  refine ⟨t,all,⟨u,v,path,last,effect,regs,out⟩,same.trans out.regs (by decide) (by decide),
    out.pc,out.digit,?_⟩
  rw [out.regs _ (by decide),ptr']
  congr 1
  cases l <;> simp [slot,rounds,width,Nat.mul_succ]

def awayEnd (d : Nat) (p : Word) := p.toNat < 0x6000 + 24*d ∨ 0x6210 ≤ p.toNat

theorem Body.frame (q : Body l h flag d s t) (hd : d < chains l) (p : Word)
    (hp : unaffected l flag (slot l d 0) p) (far : awayEnd d p) : t.getMem p = s.getMem p := by
  obtain ⟨u,v,path,-,effect,-,out⟩ := q.path
  have small := lt_of_lt_of_le hd (max_chains l)
  have a := endpoint_nat small
  have add (k : Word) (hk : k.toNat ≤ 16) : (endpointAddr d+k).toNat = 0x6000+24*d+k.toNat := by
    rw [BitVec.toNat_add,a,Nat.mod_eq_of_lt (by omega)]
  have b : (endpointAddr d+8).toNat = 0x6000+24*d+8 := add _ (by decide)
  have c : (endpointAddr d+16).toNat = 0x6000+24*d+16 := add _ (by decide)
  unfold awayEnd at far
  rw [out.frame p (ne_of_apply_ne BitVec.toNat (by omega)) (ne_of_apply_ne BitVec.toNat (by omega))
    (ne_of_apply_ne BitVec.toNat (by omega))]
  refine (effect.frame p ?_).trans (path.frame p hp)
  intro hit
  have := hp.2 hit
  have := slot_lt hd (le_refl (rounds l))
  have le : slot l d 0 ≤ slot l d (rounds l) := by unfold slot; omega
  omega
end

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
