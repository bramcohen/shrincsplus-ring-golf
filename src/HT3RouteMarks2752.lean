import HT3RouteMarksFrame
import HT3RouteMarksLeaves

/-! The loaded signer through either continuation of comparison 64,
retaining the actual stores, ideal results, saved words and price. -/

namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer
open LeafMark (Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

variable {h : Hash} {sk : SecretKey} {s t u v x z y : MachineState}
  {i j k n c f : Nat}
  {entry : MachineState} {p q : Nat}

open Alias29.U2752.HT3.Launch.Group (Exit64 Route)
open Signer.Scan.PathWire (SamePads ZeroPads)

/-- The two cuts at the comparison and the following seek share
the same prefix. The startup workspace and path padding are recorded
at the first parent seek, before the lazy traversal. -/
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

/-- No hypothesis on the key, initial memory, HASH answers or the
branch taken. The original route still exposes both child records. -/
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

/-- To move the mark witnesses to a later root cut, only the
preservation after this branch remains. -/
theorem Signer64.extend (r : Signer64 sk h entry s v x z y p q i j n)
    (run : Runs .sign h y t k c f) (kept : Retained.Kept y t) :
    Runs .sign h entry t (p+i+k) (q+j+c) (380737+n+f) ∧
    Retained.Range h entry t 0 389340 (p+i+k) := by
  exact ⟨LeafAll.join r.run run,
    r.marks.trans ⟨le_rfl, le_rfl, ⟨c,f,run⟩, kept, fun _ _ _ _ _ _ _ _ => by omega⟩⟩

/-- The live heap covers the triples and control area. For root
startup, the outlying caller words and padding still require a
separate frame from the first seek. -/
theorem Signer64.caller (r : Signer64 sk h entry s v x z y p q i j n)
    (stack : t.getReg .x2 = y.getReg .x2)
    (frame : ∀ a, Signer.Scan.StartupWord a ∨ (0x10000 ≤ a.toNat ∧ a.toNat < 0x40000) →
      t.getMem a = s.getMem a) (pads : SamePads s t) :
    Root.Workspace entry t ∧ SamePads entry t ∧ ZeroPads t :=
  ⟨⟨stack.trans r.control.stack, fun a ha => (frame a ha).trans (r.workspace.frame a ha)⟩,
    r.pads.trans pads, pads.zero r.zero⟩

#print axioms signer_route64_values
#print axioms Signer64.cuts
#print axioms Signer64.extend
#print axioms Signer64.caller
end Alias29.U2752.HT3.Launch
