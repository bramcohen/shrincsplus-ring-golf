import SignLogA5Front2752
import SignLogA5OwnerBody2752

/-! Independent first-seek budgets. See SignLogA5Rows2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.U2752.LogCap (HasCounts)
open Uniform2752.Digest (Place)
open Issue (Prefix ownerStop haltRun)
open Issue.Opening (Typed)
open Alias29.U2752.Retained (Kept)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

def pairBudgetFor (P : MachineState → Prop) (h : Hash) (p : Place) (s t : MachineState) (L R : ℕ) : Prop :=
  ∃ u w i j, good h ownerStop (.leaf p) s u i ∧ good h ownerStop (.leaf p) t w j ∧
    ((P u ∧ Typed w ∧ i+84845 ≤ L ∧ j+84845 ≤ R) ∨
      ∃ k l, RetryCut u .owner k ∧ RetryCut w .owner l ∧
        u.getReg .x2 = 0x18d0 ∧ LowerFrame s u ∧ countFrame s u ∧ Kept s u ∧
        i+(k-45) ≤ L ∧ j+(l-45) ≤ R)

abbrev pairBudget := pairBudgetFor Typed

/-- An upper bound on the actual physical tape through the Owner exit. -/
def OwnerBlockRun (P : MachineState → Prop) (h : Hash) (p : Place)
    (s : MachineState) (B : ℕ) : Prop :=
  ∃ t steps blocks, GoodBlocks h ownerStop (.leaf p) s t steps blocks ∧ blocks ≤ B ∧
    (P t ∨ ∃ k, RetryCut t .owner k ∧ t.getReg .x2 = 0x18d0 ∧
      LowerFrame s t ∧ countFrame s t ∧ Kept s t)

theorem OwnerBlockRun.weaken {P : MachineState → Prop} {h : Hash} {p : Place}
    {s : MachineState} {B C : ℕ} (run : OwnerBlockRun P h p s B) (le : B ≤ C) :
    OwnerBlockRun P h p s C := by
  obtain ⟨t,steps,blocks,trace,cost,out⟩ := run
  exact ⟨t,steps,blocks,trace,cost.trans le,out⟩

theorem OwnerBlockRun.prepend {P : MachineState → Prop} {h : Hash} {p : Place}
    {s u : MachineState} {i b B : ℕ} (tail : OwnerBlockRun P h p u B)
    (path : GoodBlocks h ownerStop (.leaf p) s u i b)
    (frame : LowerFrame s u) (counts : countFrame s u) (kept : Kept s u) :
    OwnerBlockRun P h p s (b+B) := by
  obtain ⟨t,j,c,trace,cost,out⟩ := tail
  refine ⟨t,i+j,b+c,path.trans trace,Nat.add_le_add_left cost b,?_⟩
  rcases out with ok|⟨k,cut,sp,f,g,kp⟩
  · exact .inl ok
  · exact .inr ⟨k,cut,sp,frame.trans f,countTrans _ _ _ counts g,kept.trans kp⟩

theorem pairBudgetFor.prepend {P : MachineState → Prop} {h : Hash} {p : Place} {s t a b : MachineState}
    {i j L R M N : ℕ} (tail : pairBudgetFor P h p a b L R)
    (left : good h ownerStop (.leaf p) s a i) (fr : LowerFrame s a) (cf : countFrame s a) (kept : Kept s a)
    (right : good h ownerStop (.leaf p) t b j) (ml : i+L ≤ M) (nr : j+R ≤ N) :
    pairBudgetFor P h p s t M N := by
  obtain ⟨u,w,m,n,pl,pr,alt⟩ := tail
  refine ⟨u,w,i+m,j+n,goodTrans h ownerStop (.leaf p) _ _ _ _ _ left pl,
    goodTrans h ownerStop (.leaf p) _ _ _ _ _ right pr,?_⟩
  rcases alt with ⟨a,b,c,d⟩ | ⟨k,l,ck,cl,sp,f,g,kp,c,d⟩
  · exact .inl ⟨a,b,by omega,by omega⟩
  · exact .inr ⟨k,l,ck,cl,sp,fr.trans f,countTrans _ _ _ cf g,kept.trans kp,by omega,by omega⟩

/-- Join the permitted physical and model first-seek traces to the search. -/
theorem Front.prependBudget {P : MachineState → Prop} {x : Paid}
    {d w u s a b : MachineState} {y : ℕ} (front : Front x d w y u s a b)
    (tail : pairBudgetFor P x.h x.p a b 666311421 (CYCLE_LIMIT - 33688580)) :
    pairBudgetFor P x.h x.p s (model x y) 700000000 CYCLE_LIMIT := by
  obtain ⟨i,left,il⟩ := front.actualTrace
  obtain ⟨j,path,jl⟩ := front.permittedRun
  have room : 33688580 ≤ CYCLE_LIMIT := by decide
  have both := goodTrans x.h ownerStop (.leaf x.p) _ _ _ _ _ front.jump path
  exact tail.prepend left front.lower front.counts front.kept both (by omega) (by omega)

theorem ownerBodyFromSeeks {x : Paid} {d w u s a b : MachineState} {y : ℕ}
    (front : Front x d w y u s a b)
    (tail : pairBudget x.h x.p a b 666311421 (CYCLE_LIMIT - 33688580)) :
    finished x.h ownerStop (.leaf x.p) (model x y) ∧
    ((evalWithAnswerFn x.h (owner x.v x.r x.a x.p y)).2 = some () →
      Succeeds image x.h u (700000359+1)) ∧
    ((evalWithAnswerFn x.h (owner x.v x.r x.a x.p y)).2 = none →
      Miss u (haltRun x.h u).1 .owner (haltRun x.h u).2.steps 700000359 ∧
      HasCounts (haltRun x.h u).1 ∧ BankFrom x.old (haltRun x.h u).1) := by
  obtain ⟨a',b',i,j,left,right,alt⟩ := front.prependBudget tail
  exact ownerBodyFromPair (v := x.v) (r := x.r) (a := x.a) (p := x.p) (y := y)
    front.pre front.frame front.table front.topBank ⟨a',b',i,j,left.1,right,alt⟩

#print axioms pairBudgetFor.prepend
#print axioms Front.prependBudget
#print axioms ownerBodyFromSeeks
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
