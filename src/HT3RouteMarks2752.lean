import HT3RouteMarksState
import HT3RouteMarksFrame

set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
namespace Alias29.U2752.HT3.Launch
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer
section
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
variable {h : Hash} {sk : SecretKey} {s u z : MachineState}
  {k n f : Nat}
  {S : Uniform2752.Visit.HT3.OpenScan} {a : Top.Top2752 S.toScan}
  {p : Uniform2752.Digest.Place} {o : Uniform2752.Visit.HT3.Opened}

open Uniform2752.Visit.HT3 (open3 open3_index)

private theorem outputTriple {ls : List Top.Leaf} (lt : f < ls.length)
    (out : HT3Coeff.Output s f (ls.getD f [])) :
    HT3Marks.Triple s f ((Top.triples ls).getD f (0,0,0)) := by
  have triple := out.triple
  rw [List.getD_eq_getElem _ _ lt] at triple
  rw [Top.triples, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact lt),
    List.getElem_map]
  exact triple

theorem LeafValues.triples (a : LeafValues sk h s) (hf : f < 412) :
    HT3Marks.Triple s f
      ((Top.triples (evalWithAnswerFn h (Top.leaves sk))).getD f (0,0,0)) := by
  have lt : f < (evalWithAnswerFn h (Top.leaves sk)).length := by
    rw [(Top.leaves_shape h sk).1]
    exact hf
  exact outputTriple lt (a.outputs f hf)

theorem LeafValues.opened (values : LeafValues sk h s)
    (cache : evalWithAnswerFn h (Top.cached S.toScan sk) = some a)
    (opened : open3 S a p = some o) : HT3Coeff.Output s o.index o.leaf := by
  have hf := (open3_index _ _ _ opened).2.1
  have out := values.outputs o.index hf
  rw [HT3Coeff.leaf_eq _ _ hf] at out
  rw [HT3Coeff.opened_eq cache opened]
  exact out

theorem LeafValues.disclose (values : LeafValues sk h s) (marks : Retained.Range h z s 0 389340 n)
    (cache : evalWithAnswerFn h (Top.cached S.toScan sk) = some a)
    (opened : open3 S a p = some o) (ready : HT3Disclose.Ready u o k)
    (kept : Retained.SelectionsKept s u) :
    ∃ v, HT3Disclose.Run u v o.leaf (HT3Disclose.digits k) ∧
      Retained.Revealed h z s n u v := by
  have entry := ready.entry opened
  have d := HT3Disclose.Decoded.of_output ready.output ready.rank
  have shape := HT3Disclose.Shape.cached cache opened
  have bank := (values.opened cache opened).bank
  rw [← ready.index] at bank
  have src := bank.selected kept d
  obtain ⟨v,run⟩ := HT3Disclose.run entry d shape src
  exact ⟨v,run,run.revealed d shape src marks kept entry.bound⟩
end
section
open ShrincsGolf RiscvZkvm.Rv64
open LeafMark (Runs)
variable {h : Hash} {sk : SecretKey} {s t u v x z y : MachineState}
  {i j k n c f : Nat}
  {entry : MachineState} {p q : Nat}

open Alias29.U2752.HT3.Launch.Group (Exit64 Route)
open Signer.Scan.PathWire (SamePads ZeroPads)

structure Signer64 (sk : SecretKey) (h : Hash) (entry s v x z y : MachineState)
    (p q i j n : Nat) : Prop where
  first : First sk h s
  start : ∃ a b, Runs .sign h entry s a b 380724 ∧ LeafReturn sk h entry s a b ∧
    Retained.Range h entry s 0 389340 a
  workspace : Root.Workspace entry s
  pads : SamePads entry s
  zero : ZeroPads s
  before : Runs .sign h entry z p q 380737
  route : Route .sign h s v x z y i j n
  run : Runs .sign h entry y (p+i) (q+j) (380737+n)
  limits : p ≤ 31227766 ∧ q ≤ 89051089 ∧ p+i ≤ 31227906 ∧ q+j ≤ 89051376
  prior : Retained.Range h entry z 0 389340 p
  marks : Retained.Range h entry y 0 389340 (p+i)
  values : LeafValues sk h y
  control : Exit64 y n

theorem signer_route64_values (sk : SecretKey) (msg : Message) (h : Hash) :
    let entry := initialState legacy2752 .sign (sk,msg)
    ∃ s v x z y p q i j n, Signer64 sk h entry s v x z y p q i j n := by
  obtain ⟨s,a,b,front,ha,hb,first,marks,space,pads,zero,leaves⟩ :=
    loaded_signer_leaves sk msg h
  obtain ⟨v,x,z,y,k,i,j,n,_,hk,through,route⟩ := Loaded.route64 first
  obtain ⟨_,_,frame,last⟩ := route.leafFrames
  have prior := LeafAll.join front through
  have records := frame.extend marks through
  have endMarks := records.trans (Retained.skip ⟨j,n,route.run⟩ records.bound route.marks)
  obtain ⟨ci,cj,cap⟩ := route.cost
  exact ⟨s,v,x,z,y,a+(1267+k),b+(3178+k),i,j,n,first,⟨a,b,front,leaves,marks⟩,space,pads,zero,
    prior,route,LeafAll.join prior route.run,⟨by omega,by omega,by omega,by omega⟩,
    records,endMarks,last.values leaves.values,route.control first⟩

theorem Signer64.cuts (r : Signer64 sk h entry s v x z y p q i j n) :
    LeafValues sk h s ∧ LeafValues sk h v ∧ LeafValues sk h x ∧ LeafValues sk h z := by
  obtain ⟨_,_,_,leaves,_⟩ := r.start
  obtain ⟨f,g,d,_⟩ := r.route.leafFrames
  have data := leaves.values
  exact ⟨data,f.values data,g.values data,d.values data⟩

theorem Signer64.extend (r : Signer64 sk h entry s v x z y p q i j n)
    (run : Runs .sign h y t k c f) (kept : Retained.Kept y t) :
    Runs .sign h entry t (p+i+k) (q+j+c) (380737+n+f) ∧
    Retained.Range h entry t 0 389340 (p+i+k) := by
  exact ⟨LeafAll.join r.run run,
    r.marks.trans ⟨le_rfl, le_rfl, ⟨c,f,run⟩, kept, fun _ _ _ _ _ _ _ _ => by omega⟩⟩

theorem Signer64.caller (r : Signer64 sk h entry s v x z y p q i j n)
    (stack : t.getReg .x2 = y.getReg .x2)
    (frame : ∀ a, Signer.Scan.StartupWord a ∨ (0x10000 ≤ a.toNat ∧ a.toNat < 0x40000) →
      t.getMem a = s.getMem a) (pads : SamePads s t) :
    Root.Workspace entry t ∧ SamePads entry t ∧ ZeroPads t :=
  ⟨⟨stack.trans r.control.stack, fun a ha => (frame a ha).trans (r.workspace.frame a ha)⟩,
    r.pads.trans pads, pads.zero r.zero⟩
end
#print axioms signer_route64_values
#print axioms Signer64.cuts
#print axioms Signer64.extend
#print axioms Signer64.caller
end Alias29.U2752.HT3.Launch
