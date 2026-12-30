import SignSaltMenus
import SignSaltWinner
import SignOwnerPrefixOutput

/-! Salt, selectors and prior records from the paid PC through the
third owner visit. Resume at the right full handler with an actual run
and memory frame for the intervening owner work. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place Mark)
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open PathWire (Span Prior SamePads profile owner ownerStart ownerRow)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

variable {A : Word → Prop} {old d s t u entry : MachineState} {p : Place}
  {n b rest : Nat} {q : Hash} {a : BitVec 256} {mark : Mark} {l : Layer}
  {P : Projection} {st : St} {budget : Layer → Nat} {post : MachineState → Prop}

theorem OwnerInputs.retained (keep : Stores.OwnerOffer.Batch.Retains s t) :
    OwnerInputs s t := fun x hx => keep x (by omega)

theorem OwnerInputs.callback {h : Stores.OwnerOffer.Tree}
    (done : Stores.OwnerOffer.Callback.Done h s t a) : OwnerInputs s t := by
  have unchanged : Stores.OwnerOffer.Batch.Untouched s t := done.frame
  exact .retained unchanged.retains

theorem OwnerInputs.header (keep : OwnerInputs s t) (header : PathWire.Header s) :
    PathWire.Header t := by
  refine header.move (header.table.transfer (fun x lo _ => keep x (by omega))) ?_
  intro x hx
  apply keep
  rcases hx with rfl|rfl <;> decide

/-- Both salt words, the walk inputs and the selector bits belong to
the same paid visit. The third menu may have reused a cached half. -/
theorem to_third_salt (live : Live entry q mark (withMemory entry q P) (n+1) (b+1) st old)
    (stable : Stable P A) (support : ∀ x, A x → RingRows.Storage x)
    (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (high : Stores.Menu.High (initialState legacy2752 .sign input) old)
    (select : Digest.select mark st.1 a = some p)
    (pay : Paying old s (2^25 - (n+1)) a p)
    (heap : HT3.Children old)
    (calls : SaltCalls q budget A old p n b) :
    Piece image q (fun t =>
      (∃ d w v, AttachedEntry entry q old d n b a p ∧ Search A old d p n b w v ∧
        Third A old d p n b q w v t ∧ P (Bitmap.mem t) ∧
        Nonempty (SaltRecords p a old d t) ∧ PathWire.Header t) ∨
      (∃ l, Retry entry q mark P n b st p l t)) s
      (allowance budget (RingRows.price (height p).value.toNat 44) + 148) := by
  refine (to_seek_salt live stable support input high select pay heap calls).bind ?_
  rintro v (⟨d,w,hit,seek,_,⟨f⟩⟩|retry)
  · refine PaidSign.Piece.bind (c := 0) (seek.third_salt q stable.bounds f) ?_
    rintro t ⟨visit,records⟩
    have moved : P (Bitmap.mem t) :=
      stable.keep _ _ live.tables.2 (fun x hx => visit.extra x.val hx)
    exact ⟨0,.next (.inl ⟨d,w,v,hit,seek,visit,moved,records,
      visit.owner_inputs.header seek.path_header⟩)⟩
  · exact ⟨0,.weaken (.next (.inr retry)) (by decide) le_rfl⟩

#print axioms OwnerInputs.callback
#print axioms OwnerInputs.header
#print axioms to_third_salt
end Alias29.U2752.Signer.Scan.Attached.Route

namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch.Prefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open RingRows (Run)
open PathWire (Header)
open Attached.Route (SameSalt SaltRecords OwnerInputs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {s start root t old d : MachineState} {h : Tree} {q : Hash}
  {p : Place} {a : BitVec 256} {i n b work : Nat} {l g : HT3.Loop.Layout}

/-- Keep the precise winning offer on the same execution that supplies
the output. The caller can use either the offer or the root lists with
the winning pointers installed. -/
def Winning (f : SaltRecords p a old d start) (run : Passage h q l start root t n b) :=
  ∃ u k, b = k+1 ∧ Run q start u (n+k) ∧
    ∃ win : Winner h q root u t k, SameSalt d u ∧ SameSalt d (withPair root u) ∧
      query u = query (withPair root u) ∧
      let keep := run.children.saved.retains
      Outputs ((keep.trans win.kept.retains).records f.toRecords) q start t (n+b) ∧
      Outputs ((keep.trans (Retains.withPair root u)).records f.toRecords) q start t (n+b)

theorem Selected.winning {run : Passage h q l start root t n b}
    (selected : Selected p run) (f : SaltRecords p a old d start)
    (header : Header start) : Winning f run := by
  obtain ⟨u,k,fee,_,prefixRun,win,eq,outputs⟩ := selected
  obtain ⟨actual,other,_⟩ := win.salt (f.salt.trans run.children.saved.retains.salt)
  exact ⟨u,k,fee,prefixRun,win,actual,other,eq,outputs header f.toRecords⟩

/-- In particular s may be the third menu return in to_third_salt.
The open owner segment ends at the right full handler. Both child
batches, scans and callbacks after that point supply their own frames. -/
theorem Both.to_salt (children : Both h l g i start) (ctrl : Control h start)
    (caller : h.link = (Attached.Route.height p).link)
    (f : SaltRecords p a old d s) (header : Header s)
    (middle : Run q s start work) (keep : OwnerInputs s start) :
    ∃ root t n b, ∃ run : Passage h q l start root t n b,
      Run q s t (work+(n+b)) ∧ SameSalt d t ∧
      (Retry h q start t (n+b) ∨ Rejected h q start t (n+b) ∨ Winning (keep.records f) run) := by
  obtain ⟨root,t,n,b,run,out⟩ := children.to_output ctrl caller q
  refine ⟨root,t,n,b,run,middle.trans run.run,(keep.records f).salt.trans run.keep.salt,?_⟩
  rcases out with retry|stop|selected
  · exact .inl retry
  · exact .inr (.inl stop)
  · exact .inr (.inr (selected.winning _ (keep.header header)))

#print axioms Selected.winning
#print axioms Both.to_salt
end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch.Prefix
