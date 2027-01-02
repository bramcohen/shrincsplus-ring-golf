import LowerLeafRound

/-! All rounds of one chain including the last mark, the endpoint
write and dispatch. Earlier selected marks and endpoints are framed. -/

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

end Alias29.U2752.LowerLeaf
