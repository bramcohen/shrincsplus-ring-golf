import SignMenuRoutePaid

/-! The same storage is available at the owner seek as at the original
scan. The row-2 copy uses a subrange of the retry memory, so require
the support of the caller's projection to avoid its label buffer. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place Mark)
open Stores.Owner (Height)
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1100000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

variable {A : Word → Prop} {old decoded s t : MachineState} {p : Place} {n b : Nat}
  {entry : MachineState} {q : Hash} {a : BitVec 256} {mark : Mark}
  {P : Projection} {st : St} {budget : Layer → Nat}

theorem Frame.seek (support : ∀ x, A x → RingRows.Storage x) {h : Height}
    (out : Stores.Menu.AtSeek h s t) (mem : ∀ x, RingRows.Storage x → t.getMem x = s.getMem x) :
    Frame A s t := by
  intro x hx
  rcases hx with retry|history|extra|counter|fields
  · exact out.retry x retry
  · exact out.history x history
  · exact mem x (support x extra)
  · simp only [Counter,List.mem_cons,List.not_mem_nil,or_false] at counter
    rcases counter with rfl|rfl|rfl|rfl|rfl <;>
      exact out.saved _ (by decide) (by decide) (by decide)
  · rcases fields with data|data|rfl
    · exact out.fields _ (by omega) (by omega)
    · exact out.fields _ (by omega) (by omega)
    · exact out.saved _ (by decide) (by decide) (by decide)

structure Search (A : Word → Prop) (old decoded : MachineState) (p : Place)
    (n b : Nat) (s t : MachineState) : Prop extends Saved A old decoded p n b t where
  ring : Ring A old decoded p n b s
  installed : Stores.Owner.Installed (Route.height p) t
  seek : Stores.Menu.AtSeek (Route.height p) s t
  cursor : t.getMem 0x1908 = HT3.dst (Route.cursor p .ht0 + depth p .ht0)
  storage : ∀ x, RingRows.Storage x → t.getMem x = s.getMem x

theorem Ring.seek_storage (r : Ring A old decoded p n b s) (q : Hash)
    (support : ∀ x, A x → RingRows.Storage x) :
    ∃ t, RingRows.Run q s t (RingRows.price (height p).value.toNat 44) ∧
      Search A old decoded p n b s t := by
  obtain ⟨t,run,inst,seek,frame⟩ := Stores.Menu.to_seek_storage q r.parameters r.pc r.base r.height
  have next := r.toSaved.move (Frame.seek support seek frame) seek.state
  exact ⟨t,run,next,r,inst,seek,
    (seek.saved 0x1908 (by decide) (by decide) (by decide)).trans r.cursor,frame⟩

theorem Search.memory {w : MachineState} (r : Search A old decoded p n b w t)
    (stable : Stable P A) (h : P (Bitmap.mem old)) : P (Bitmap.mem t) :=
  stable.keep _ _ h (fun x hx => r.extra x.val hx)

theorem to_seek_storage (live : Live entry q mark (withMemory entry q P) (n+1) (b+1) st old)
    (stable : Stable P A) (support : ∀ x, A x → RingRows.Storage x)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (high : Stores.Menu.High (initialState legacy2752 .sign input) old)
    (select : Digest.select mark st.1 a = some p)
    (pay : Paying old s (2^25 - (n+1)) a p)
    (heap : HT3.Children old)
    (calls : Calls q budget A old p n b) :
    Piece image q (fun t =>
      (∃ d w, AttachedEntry entry q old d n b a p ∧ Search A old d p n b w t ∧
        P (Bitmap.mem t)) ∨ (∃ l, Retry entry q mark P n b st p l t)) s
      (allowance budget (RingRows.price (height p).value.toNat 44)) := by
  refine visit live stable input high select pay heap calls (fun l _ out => .inr ⟨l,out⟩) ?_
  intro d w hit r
  obtain ⟨_,path,last⟩ := r.seek_storage q support
  exact path.piece (.inl ⟨d,w,hit,last,last.memory stable live.tables.2⟩)

#print axioms Frame.seek
#print axioms Ring.seek_storage
#print axioms Search.memory
#print axioms to_seek_storage
end Alias29.U2752.Signer.Scan.Attached.Route
