import SignLogRecordedEarliest2752

/-! See SignLogRecordedOrder2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.CapIssue.Recorded
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3400000

open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.LogCap (tailEntry VisitProgram answer saltAt)
open Alias29.U2752.SignerLog.History (im)
open Alias29.U2752.SignerLog.Scan.TargetStages (visit startup program)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (ScanKept)
open Uniform2752.Digest (Place Mark)
open Uniform2752.GiveUp.Phys (selectPhys)
open Uniform2752.Loop (History)
open Uniform2754.Calls.Digest (Stage)
attribute [local irreducible] Alias29.Contest.SaltWire.index Alias29.Contest.SaltWire.hide

variable {sk : SecretKey} {m : Message} {h : Hash} {roots : Node × Node}
    {tree z s T : MachineState} {i j : Nat} {fs : History Place}
open Uniform2752.PhysSelect (addrEq)
open Uniform2752.GiveUp.Phys (selectPhys_some)
variable {tag : Mark} {V : VisitProgram} {p : Place}

abbrev PaymentList := Nat → Nat → Nat → History Place → List Place

def PaymentStep (z : MachineState) (h : Hash) (tag : Mark) (V : VisitProgram)
    (B : PaymentList) : Prop :=
  ∀ n i j fs, LogCap.Active i j →
    B (n+1) i j fs =
      match selectPhys tag fs (answer z h i) with
      | none => B n (i+1) j fs
      | some q =>
        q :: match evalWithAnswerFn h (V (saltAt z h i) (answer z h i) q) with
          | .inr _ => []
          | .inl f => B n (i+1) (j+1) ((q,f)::fs)

variable {B : PaymentList}

theorem Trace.account (trace : Trace z h tag V i j fs)
    (step : PaymentStep z h tag V B) (live : LogCap.Active i j) (fuel : Nat) :
    B (i+fuel) 0 0 [] = (fs.map Prod.fst).reverse ++ B fuel i j fs := by
  induction trace generalizing fuel with
  | start => rw [Nat.zero_add]; rfl
  | @skip i j fs _ miss ih =>
    have prev : LogCap.Active i j := ⟨live.1,
      Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_succ i) _) live.2⟩
    rw [Nat.add_right_comm i 1 fuel,Nat.add_assoc,ih prev (fuel+1),step _ _ _ _ prev,miss]
  | @retry i j fs q f _ sel bad ih =>
    have prev : LogCap.Active i j := ⟨Nat.lt_of_succ_lt live.1,
      Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_succ i)
        (Nat.mul_le_mul_left _ (Nat.le_succ j))) live.2⟩
    rw [Nat.add_right_comm i 1 fuel,Nat.add_assoc,ih prev (fuel+1),
      step _ _ _ _ prev,sel]
    simp only [bad,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem Trace.paymentOrder (trace : Trace z h tag V i j fs)
    (step : PaymentStep z h tag V B) (live : LogCap.Active i j)
    (sel : selectPhys tag fs (answer z h i) = some p)
    (yes : evalWithAnswerFn h (V (saltAt z h i) (answer z h i) p) = Sum.inr ()) :
    B (2^25) 0 0 [] = (fs.map Prod.fst).reverse ++ [p] := by
  have cap : i + (2^25 - (i+1) + 1) = 2^25 := by
    have hi : i < 2^25 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) live.2
    rw [← Nat.add_assoc,Nat.add_right_comm]
    exact Nat.add_sub_of_le hi
  have eq := trace.account step live (2^25 - (i+1) + 1)
  rw [cap,step _ _ _ _ live,sel] at eq
  simpa only [yes] using eq

theorem Trace.distinct (trace : Trace z h tag V i j fs)
    (sel : selectPhys tag fs (answer z h i) = some p) :
    ((fs.map Prod.fst).reverse ++ [p]).Nodup := by
  rw [← List.reverse_cons]
  apply List.pairwise_reverse.mpr
  apply List.pairwise_cons.mpr
  constructor
  · intro q mem same
    change q = p at same
    subst q
    obtain ⟨e,he,eq⟩ := List.mem_map.mp mem
    apply (selectPhys_some sel).2
    refine ⟨e,he,?_⟩
    rw [← eq]
    cases e.2 <;> rfl
  · apply List.pairwise_map.mpr
    apply trace.separated.imp
    intro a b safe eq
    apply safe
    change b.1 = a.1 at eq
    rw [eq]
    cases b.2 <;> rfl

theorem SelectionAt.paymentOrder (hit : SelectionAt sk m h roots tree T)
    (step : PaymentStep (tailEntry sk m) h (Signer.TopTokens.mark roots) (visit sk m) B) :
    let z := tailEntry sk m
    let tag := Signer.TopTokens.mark roots
    let pays := B (2^25) 0 0 []
    ∃ i j fs p L, Trace z h tag (visit sk m) i j fs ∧
      Ledger z h tag (visit sk m) i j fs L ∧
      selectPhys tag fs (answer z h i) = some p ∧
      evalWithAnswerFn h (visit sk m (saltAt z h i) (answer z h i) p) = Sum.inr () ∧
      pays = (fs.map Prod.fst).reverse ++ [p] ∧
      pays.length = j+1 ∧ j+1 ≤ 15 ∧ pays.Nodup ∧
      HaltResult z h m (packetKey h roots) (2^25-(i+1)) T := by
  obtain ⟨i,j,fs,p,s,y,tr,scan,_,sel,yes,_,_,halt⟩ := hit
  obtain ⟨L,d⟩ := tr.ledger
  have order := tr.paymentOrder step scan.1.live sel yes
  refine ⟨i,j,fs,p,L,tr,d,sel,yes,order,?_,scan.1.live.1,?_,halt⟩
  · rw [order,List.length_append,List.length_reverse,List.length_map,scan.1.length] <;> rfl
  · rw [order]
    exact tr.distinct sel

#print axioms Trace.account
#print axioms Trace.paymentOrder
#print axioms Trace.distinct
#print axioms SelectionAt.paymentOrder
end Alias29.U2752.SignerLog.CapIssue.Recorded
end
