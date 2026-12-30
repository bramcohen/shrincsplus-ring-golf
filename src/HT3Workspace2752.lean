import HT3WorkspaceGroup
import HT3RouteMarks2752

/-! The loaded signer, including the stack pointer, caller workspace
and unmodified packer inputs at both frame-64 exits. -/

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
  {entry : MachineState} {p q : Nat} {msg : Message}

open Signer.Scan.PathWire (SamePads ZeroPads same_of_range)

theorem CallerFrame.startup (frame : CallerFrame s t) (a : Word)
    (ha : Signer.Scan.StartupWord a ∨ (0x10000 ≤ a.toNat ∧ a.toNat < 0x40000)) :
    t.getMem a = s.getMem a := by
  apply frame
  unfold CallerAddr
  rcases ha with (listed|hist|high)|count
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · unfold Signer.Scan.Bitmap.Region at hist
    omega
  · exact .inr (.inr high)
  · omega

theorem CallerFrame.pads (frame : CallerFrame s t) : SamePads s t :=
  same_of_range fun a lo hi => frame a (.inr (.inl (by omega)))

theorem CallerFrame.packer (frame : CallerFrame s t) (a : Word)
    (lo : 0x70000 ≤ a.toNat) (hi : a.toNat < 0x710e0) :
    t.getMem a = s.getMem a := frame a (.inr (.inl (by omega)))

/-- The caller data already exposed by the original loaded route,
transported to the resumed seek with no further assumptions. -/
theorem Signer64.workspaceExit (r : Signer64 sk h entry s v x z y p q i j n) :
    Root.Workspace entry y ∧ SamePads entry y ∧ ZeroPads y := by
  have last := (r.route.callerFrames r.first).2.2.2
  exact r.caller rfl last.startup last.pads

structure CallerState (entry t : MachineState) : Prop where
  workspace : Root.Workspace entry t
  pads : SamePads entry t
  zero : ZeroPads t
  packer : ∀ a : Word, 0x70000 ≤ a.toNat → a.toNat < 0x710e0 → t.getMem a = entry.getMem a
  clear : ∀ a : Word, 0x70000 ≤ a.toNat → a.toNat < 0x710e0 → t.getMem a = 0

theorem CallerState.move (a : CallerState entry s) (stack : t.getReg .x2 = s.getReg .x2)
    (frame : CallerFrame s t) : CallerState entry t :=
  ⟨⟨stack.trans a.workspace.state,
    fun q hq => (frame.startup q hq).trans (a.workspace.frame q hq)⟩,
    a.pads.trans frame.pads,frame.pads.zero a.zero,
    fun q lo hi => (frame.packer q lo hi).trans (a.packer q lo hi),
    fun q lo hi => (frame.packer q lo hi).trans (a.clear q lo hi)⟩

/-- The exact instruction count at the 412-leaf return aligns the
recorded cut with the call from the contest loader. -/
theorem LeafReturn.packer
    (a : LeafReturn sk h (initialState images2752 .sign (sk,msg)) s n c)
    (q : Word) (lo : 0x70000 ≤ q.toNat) (hi : q.toNat < 0x710e0) :
    s.getMem q = (initialState images2752 .sign (sk,msg)).getMem q := by
  let z := initialState images2752 .sign (sk,msg)
  let w := Signer.Entry.treeState z
  obtain ⟨start,inv⟩ := Signer.Entry.start sk msg
  have key : readBuffer w 0 32 = sk := (Prod.mk.inj (show
    (readBuffer z 0 32,readBuffer z 48 32) = (sk,msg) from (Signer.Entry.initial sk msg).inputs)).1
  obtain ⟨v,entry,out⟩ := TopCall.signer.call inv.pc
  obtain ⟨t,r,leaves⟩ := LeafAll.tree .sign out.pc ((out.regs _ (by decide)).trans inv.index)
    (out.seed key) h
  have run := LeafAll.join (LeafAll.steps (m := .sign) (h := h) (start.trans entry)) r
  obtain ⟨_,u,_,_,_,_,_,old,_,_,_,_,below⟩ := a.trace
  have same : u = t :=
    Retained.Trace.unique (h := h) (s := z) (n := 31165291) ⟨_,_,old⟩ ⟨_,_,run⟩
  have outside : LeafAll.OutsideGroups .sign 0 q := by
    unfold LeafAll.OutsideGroups LeafPoly.OutsideCoeffs LeafPoly.OutsideAnswers
      LeafAll.OutsideLoop LeafMark.Outside
    refine ⟨⟨by omega,by omega⟩,⟨⟨by omega,fun _ => by omega⟩,by omega⟩,by omega,by omega⟩
  rw [below q (.inr (by omega)),same,leaves.frame q outside]
  exact (out.frame q (by rintro rfl; exact absurd hi (by decide))
    (by rintro rfl; exact absurd hi (by decide))).trans (congrFun inv.mem q)

/-- The same caller data at the first parent, tip 516, the two sides
of the comparison, and the resumed traversal. -/
theorem Signer64.callerStates
    (r : Signer64 sk h (initialState images2752 .sign (sk,msg)) s v x z y p q i j n) :
    let entry := initialState images2752 .sign (sk,msg)
    CallerState entry s ∧ CallerState entry v ∧ CallerState entry x ∧
      CallerState entry z ∧ CallerState entry y := by
  intro entry
  obtain ⟨_,_,_,leaves,_⟩ := r.start
  have first : CallerState entry s := by
    refine ⟨r.workspace,r.pads,r.zero,leaves.packer,?_⟩
    intro a lo hi
    rw [leaves.packer a lo hi]
    exact (Signer.Entry.initial sk msg).zero a (.inr (by omega)) (by rw [Signer.base_eq]; omega)
  obtain ⟨f,g,b,last⟩ := r.route.callerFrames r.first
  obtain ⟨_,_,_,_,_,_,d⟩ := r.route.history
  exact ⟨first,first.move (d.before.seek.live.regs _ (by decide)) f,
    first.move (d.before.group.live.regs _ (by decide)) g,
    first.move (d.live.regs _ (by decide)) b,
    first.move (r.route.nextSeek.live.regs _ (by decide)) last⟩

/-- Both exits keep all previous timing, mark and value statements.
No choice of continuation or data-dependent condition is assumed. -/
theorem signer_route64_workspace (sk : SecretKey) (msg : Message) (h : Hash) :
    let entry := initialState images2752 .sign (sk,msg)
    ∃ s v x z y p q i j n, Signer64 sk h entry s v x z y p q i j n ∧ CallerState entry y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,r⟩ := signer_route64_values sk msg h
  exact ⟨_,_,_,_,_,_,_,_,_,_,r,r.callerStates.2.2.2.2⟩

#print axioms Signer64.workspaceExit
#print axioms CallerState.move
#print axioms LeafReturn.packer
#print axioms Signer64.callerStates
#print axioms signer_route64_workspace
end Alias29.U2752.HT3.Launch
