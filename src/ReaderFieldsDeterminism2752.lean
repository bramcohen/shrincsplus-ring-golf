import ReaderFieldsOffered2752
import SignLogCapIssueBoot2752

/-! Actual successful runs for a fixed signer. See R9aFields2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open _root_.Alias29.Contest
open _root_.Alias29.U2752.LogCap (tailEntry)
open _root_.Alias29.U2752.SignerLog.CapIssue (Arrived)
open _root_.Alias29.U2752.SignerLog.CapIssue.Writer (returned)
open _root_.Alias29.U2752.SignerLog.History (im)
open _root_.Alias29.U2752.SignerLog.Reader (Plan)
open _root_.Alias29.U2752.Signer.Scan.PathWire.Selected (Offer)
open _root_.Alias29.U2752.Issued (Halt)
open Uniform2752.Digest (Place)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open ReaderService (Panel)
open Uniform2752.Reader.Program (queryList queryList_cons)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
noncomputable section

theorem common_queries {β : Type} (h g : Hash) (u : OracleComp HashSpec β)
    (same : ∀ q ∈ queryList h u, q ∈ queryList g u → h q = g q) :
    evalWithAnswerFn h u = evalWithAnswerFn g u := by
  induction u using OracleComp.inductionOn with
  | pure b => rfl
  | query_bind q f ih =>
    rw [queryList_cons,queryList_cons] at same
    have head := same q List.mem_cons_self List.mem_cons_self
    change evalWithAnswerFn h (f (h q)) = evalWithAnswerFn g (f (g q))
    rw [← head] at same ⊢
    exact ih (h q) fun z hz gz =>
      same z (List.mem_cons_of_mem _ hz) (List.mem_cons_of_mem _ gz)

def Reached (sk : SecretKey) (h : Hash) (m : Message) (T : MachineState) : Prop :=
  Arrived (tailEntry sk m) h T ∧ Halt im T

theorem Reached.unique {sk : SecretKey} {h : Hash} {m : Message} {T U : MachineState}
    (ht : Reached sk h m T) (hu : Reached sk h m U) : T = U := by
  exact ht.1.halt_post ht.2
    (hu.1.continueWith (P := fun v => v = U) (.next rfl)) (fun v e => e ▸ hu.2)

def fixedReply (sk : SecretKey) (h : Hash) (m : Message) : Option (Signature size) :=
  if e : ∃ T, Reached sk h m T then returned e.choose else none

theorem Reached.reply {sk : SecretKey} {h : Hash} {m : Message} {T : MachineState}
    (ht : Reached sk h m T) : fixedReply sk h m = returned T := by
  have e : ∃ U, Reached sk h m U := ⟨T,ht⟩
  rw [fixedReply,dif_pos e,e.choose_spec.unique ht]

def fixedPanel {K : Type} (base : Panel size K) (sk : SecretKey) (h : Hash) : Panel size K :=
  { base with payload := fun _ m _ _ => fixedReply sk h m }

theorem Trial.offered_fixed {K : Type} (w : Trial K) (b : PanelData w)
    (es : History size) (m : Message) (rel : K × Coord → Bool)
    (a : Plan) (i : ℕ) (p : Place)
    (base : Panel size K) (panel : b.panel = fixedPanel base w.sk w.h)
    {T : MachineState} (success : Reached w.sk w.h m T)
    {s y : MachineState} {k : Fin 4} {r : ℕ}
    (f : Offer s y k r w.h (b.d.line (b.r m) i))
    (atY : Arrived (tailEntry w.sk m) w.h y) : w.Offered b es m rel a i p := by
  refine (w.offered_iff b es m rel a i p success.1 success.2).mpr
    ⟨⟨s,y,k,r,f,atY⟩,?_⟩
  intro _
  rw [Trial.panelCall,panel]
  exact success.reply

#print axioms common_queries
#print axioms Reached.unique
#print axioms Reached.reply
#print axioms Trial.offered_fixed
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.CappedWriter
