import SignOwnerSeekRoot

/-! From the installed search in the loaded signer, run the first pass
to the first root hit or full frame. Keep the same saved walk, path
records and salt at that endpoint. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open Stores Owner.Heap
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

variable {A : Word → Prop} {old d s t u : MachineState} {p : Place}
  {n b : Nat} {q : Hash} {a : BitVec 256}

structure FirstPass (A : Word → Prop) (old d : MachineState) (p : Place)
    (n b : Nat) (q : Hash) (t u : MachineState) : Prop extends Saved A old d p n b u where
  path : Seek.Path (Route.height p) q t u
  done : ∃ counts, Seek.Exit (Route.height p) u counts
  frame : WalkFrame A t u
  cursor : u.getMem 0x1908 = HT3.dst (Route.cursor p .ht0 + depth p .ht0)
  link : u.getMem 0x100000 = (Route.height p).link

theorem FirstPass.salt (x : FirstPass A old d p n b q t u) (f : SaltRecords p a old d t) :
    Nonempty (SaltRecords p a old d u) :=
  ⟨x.path.inputs.records f⟩

theorem Search.first_pass (r : Search A old d p n b s t) (q : Hash)
    (support : ∀ x, A x → Retained x) :
    ∃ u cost, MenuMiss.Path q t u cost ∧
      cost + Seek.remaining (height p) u ≤ Seek.allowance (height p) ∧
      FirstPass A old d p n b q t u := by
  obtain ⟨u,counts,cost,run,bound,path,out⟩ := Seek.run r.installed r.seek q
  have frame := path.walk support
  exact ⟨u,cost,run,bound,r.toSaved.move frame.frame (frame.base.trans r.base),path,
    ⟨counts,out⟩,frame,(path.inputs _ (by decide)).trans r.cursor,frame.link.trans r.seek.link⟩

theorem Search.first_pass_salt (r : Search A old d p n b s t) (q : Hash)
    (support : ∀ x, A x → Retained x) (f : SaltRecords p a old d t) :
    PaidSign.Piece image q (fun u =>
      FirstPass A old d p n b q t u ∧ Nonempty (SaltRecords p a old d u)) t
      (Seek.allowance (height p)) := by
  obtain ⟨u,cost,⟨extra,run⟩,bound,out⟩ := r.first_pass q support
  have paid : PaidSign.Piece image q (Eq u) t (Seek.allowance (height p)) :=
    ⟨extra,run.weaken (by omega) le_rfl⟩
  refine PaidSign.Piece.bind (c := 0) paid ?_
  rintro _ rfl
  exact ⟨0,.next ⟨out,out.salt f⟩⟩

#print axioms FirstPass.salt
#print axioms Search.first_pass
#print axioms Search.first_pass_salt
end Alias29.U2752.Signer.Scan.Attached.Route
