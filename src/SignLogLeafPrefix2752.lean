import SignLogHeadTrace2752
import SignLogRetryLeaf2752

/-! See docs/reduction/SignLogLeafPrefix2752.md. -/
namespace Alias29.U2752.SignerLog.Leaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Attached (Layer)
open LowerLeaf (base tailPC Exact)
open LowerLeaf.All (blocks)
open Scan.TargetStages (stop)
open Scan.TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

variable {l : Layer} {s t : MachineState} {h : Hash} {k c b : ℕ}

theorem Inside.no_stop (here : Inside l s) (r : Word) :
    ¬ stop l (relink r s) := by
  rw [here.active]
  have range : 0x3000 ≤ s.pc.toNat ∧ s.pc.toNat < 0x6000 := by
    have low : 0x3000 ≤ (base l).toNat := by cases l <;> decide
    have helperLow : 0x3000 ≤ (tailPC l).toNat + 100 := by cases l <;> decide
    have high : (tailPC l).toNat + 284 ≤ 0x6000 := by cases l <;> decide
    rcases here with a | ⟨a,_⟩
    · simp only [body,decide_eq_true_eq] at a
      omega
    · simp only [helper,decide_eq_true_eq] at a
      omega
  have same : (s.setReg .x1 r).pc = s.pc := rfl
  unfold stop
  rw [same]
  rintro (e|e|e) <;> rw [e] at range <;> cases l <;> exact absurd range (by decide)

private theorem single (a : Steps image s 1 c t)
    {cut : MachineState → Prop} (go : ¬ cut s) (h : Hash) :
    Prefix image h cut s t 1 ∧ TracePrefix h cut s t 1 [] := by
  cases a with
  | step op step rest =>
    cases rest
    exact ⟨.ordinary go op step,.ordinary go op step⟩

theorem Invariant.ordinary_prefix_avoiding (inv : Invariant l s) (r : Word) (h : Hash)
    {cut : MachineState → Prop} (avoid : ∀ u, Inside l u → ¬ cut (relink r u))
    (run : Steps Signer.image s k c t) :
    Prefix image h cut (relink r s) (relink r t) k ∧
      TracePrefix h cut (relink r s) (relink r t) k [] := by
  induction run with
  | refl => exact ⟨.refl,.refl⟩
  | @step s u t i n cost op step _ ih =>
    have here := (inv.fetched op).2.1
    obtain ⟨next,part⟩ := inv.steps r (.step op step (.refl _))
    obtain ⟨a,b⟩ := single part (avoid _ here) h
    obtain ⟨x,y⟩ := ih next
    rw [Nat.add_comm n 1]
    exact ⟨a.trans x,b.trans y⟩

theorem Invariant.both_avoiding (inv : Invariant l s) (r : Word)
    {cut : MachineState → Prop} (avoid : ∀ u, Inside l u → ¬ cut (relink r u)) (run : Exact h s t k c b) :
    Invariant l t ∧ Prefix image h cut (relink r s) (relink r t) k ∧
    ∃ qs o, Trace h (relink r s) (relink r t) qs k o ∧
      TracePrefix h cut (relink r s) (relink r t) k qs ∧
      qs.length = b ∧ c = o + 130*b := by
  induction run with
  | steps st =>
    obtain ⟨next,part⟩ := inv.steps r st
    obtain ⟨x,y⟩ := inv.ordinary_prefix_avoiding r h avoid st
    exact ⟨next,x,_,_,.steps part,y,rfl,rfl⟩
  | @hash s op mode valid one =>
    have go := avoid _ (inv.fetched op).2.1
    obtain ⟨next,ask,eq⟩ := inv.hash r (h (hashInput s)) op mode valid
    have x := Prefix.hash (h := h) go ask.op ask.mode ask.valid
    have y := TracePrefix.hash (h := h) go ask.op ask.mode ask.valid
    rw [ask.input] at x y
    rw [← eq]
    exact ⟨next,x,_,_,.hash ask one,y,rfl,rfl⟩
  | trans _ _ first last =>
    obtain ⟨mid,f,_,_,x,u,a,j⟩ := first inv
    obtain ⟨next,g,_,_,y,v,d,k⟩ := last mid
    exact ⟨next,f.trans g,_,_,x.trans y,u.trans v,by rw [List.length_append,a,d],by omega⟩

theorem Invariant.ordinary_prefix (inv : Invariant l s) (r : Word) (h : Hash)
    (run : Steps Signer.image s k c t) :
    Prefix image h (stop l) (relink r s) (relink r t) k ∧
      TracePrefix h (stop l) (relink r s) (relink r t) k [] :=
  inv.ordinary_prefix_avoiding r h (fun _ here => here.no_stop r) run

theorem Invariant.both (inv : Invariant l s) (r : Word) (run : Exact h s t k c b) :
    Invariant l t ∧ Prefix image h (stop l) (relink r s) (relink r t) k ∧
    ∃ qs o, Trace h (relink r s) (relink r t) qs k o ∧
      TracePrefix h (stop l) (relink r s) (relink r t) k qs ∧
      qs.length = b ∧ c = o + 130*b :=
  inv.both_avoiding r (fun _ here => here.no_stop r) run

private theorem linked_part (inv : Invariant l s) (r : Word) (seg : LowerLeaf.All.Segment h s t) :
    Invariant l t ∧ Segment h (relink r s) (relink r t) := by
  obtain ⟨_,_,_,run⟩ := seg
  obtain ⟨endAt,_,_,trace,-,-⟩ := inv.trace r run
  exact ⟨endAt,_,_,_,trace⟩

theorem build_prefix (h : Hash) (pc : s.pc = base l) (sp : s.getReg .x2 = 0x18d0) :
    ∃ t tr k o, Prefix image h (stop l) s t k ∧ TracePrefix h (stop l) s t k tr ∧
      Trace h s t tr k o ∧ tr.length = blocks l ∧ k ≤ leafSteps l ∧
      Scan.LowerFrame s t ∧
      o + 130 * tr.length ≤ LowerLeaf.All.cycleBound l ∧ Built l h s t := by
  let a := s.setReg .x1 0
  let r := s.getReg .x1
  have here : Inside l a := .inl (by change body l s.pc = true; rw [pc]; cases l <;> decide)
  have inv : Invariant l a := ⟨rfl,.inr here⟩
  have start : relink r a = s := by
    rw [here.active]
    apply MachineState.ext' <;> try rfl
    funext x
    cases x <;> rfl
  obtain ⟨t,k,c,run,price,out⟩ := LowerLeaf.All.build (s := a) h pc sp
  obtain ⟨_,path,tr,o,trace,calls,len,charge⟩ := inv.both r run
  rw [start] at trace path calls
  have bound := trace.instructions
  suffices built : Built l h s (relink r t) from
    ⟨_,_,_,_,path,calls,trace,len,by unfold leafSteps; omega,Scan.LowerFrame.leaf built,by omega,built⟩
  refine ⟨?_,rfl,out.stack,out.fixed,⟨t,out,rfl⟩,?_⟩
  · have stop : t.pc = 0 := by rw [out.pc, inv.1]; decide
    change (if t.pc = 0 then r &&& ~~~1#64 else t.pc) = _
    rw [if_pos stop]
  · intro g hg
    obtain ⟨v,w,ready,group,x,y,z,keep,stored⟩ := out.cuts g hg
    obtain ⟨iv,first⟩ := linked_part inv r x
    obtain ⟨iw,middle⟩ := linked_part iv r y
    rw [start] at first
    exact ⟨v,w,ready,group,first,middle,(linked_part iw r z).2,keep,stored.values,stored.marks⟩

#print axioms Inside.no_stop
#print axioms Invariant.ordinary_prefix_avoiding
#print axioms Invariant.both_avoiding
#print axioms build_prefix
end Alias29.U2752.SignerLog.Leaf
