import Uniform2752JoinRowPass
import Uniform2752JoinRowEdit
import Uniform2752JoinCaller

/-! A physical path can change only frames at or above the request
index. The reserve accounts for every charged hash operation. -/

namespace Alias29.U2752.JoinSweep.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (base addr lists count count_le list_span capacity modulus Fields)
open TopBatch (w read small)
open Uniform2752.JoinHeap Uniform2752.JoinProducer
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (layer)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 19000


variable {l : Layer} {s t : MachineState} {j i n : Nat}

open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (Focus AnyAdded)
open JoinPick (changes)

open Signer.Scan.Attached.Route.LowerCall.Physical (Graph Point bump)
open Signer.Scan.Attached.Route.LowerCall.Tip (blocks)
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (Same step_any)
open LowerFrames (seekPC)
open Signer.Scan.RingRows (Run)
open TopSeek (loc)

open Signer.Scan.Attached.Route.LowerCall (Again)
open JoinBand (Band)
open JoinLoop (Updated fieldNat)
variable {q : Hash} {u : MachineState} {m a p : Nat}

open Signer.Scan.Attached.Route.LowerCall (Transfer)
open Signer.Scan.Attached.Route.LowerCall.Batch (retained_transfer)

structure Path (l : Layer) (q : Hash) (i : Nat) (s t : MachineState) (n : Nat) : Prop where
  run : Run q s t n
  regs : RegsPreserved (.x26 :: changes) s t
  memory : Retained s t
  earlier : Band s t 0x2060 (base i)
  tree : t.getMem 0x2008 = s.getMem 0x2008
  state : State l t
  price : n + reserve l t = reserve l s
  kids : read t (base 1+16) = read s (base 1+16)
  grows : ∀ j, 2 ≤ j → j < count l → delivered s l j ≤ delivered t l j

theorem Path.trans (h : Path l q i s t n) (k : Path l q i t u m) :
    Path l q i s u (n+m) := by
  refine ⟨h.run.trans k.run,fun x hx => (k.regs x hx).trans (h.regs x hx),
    fun z hz r => (k.memory z hz r).trans (h.memory z hz r),
    fun z v b hz => (k.earlier z v b hz).trans (h.earlier z v b hz),
    k.tree.trans h.tree,k.state,?_,k.kids.trans h.kids,fun j lo hi => (h.grows j lo hi).trans (k.grows j lo hi)⟩
  rw [Nat.add_assoc,k.price,h.price]

theorem Path.lower (h : Path l q i s t n) (le : j ≤ i) : Path l q j s t n :=
  {h with earlier := fun z low b v => h.earlier z low (by unfold base at b ⊢;omega) v}

theorem Path.before (h : Path l q i s t n) (hi : i < count l) (lt : j < i) :
    delivered t l j = delivered s l j ∧ stepAt t j = stepAt s j ∧
    cursorAt t j = cursorAt s j := by
  have := count_le l
  have same (x : Nat) (al : x%4 = 0) (bound : x ≤ 60) :
      read t (base j+x) = read s (base j+x) := by
    apply h.earlier
    · unfold base;omega
    · unfold base;omega
    · constructor <;> unfold base <;> omega
  rw [delivered,delivered,stepAt,stepAt,cursorAt,cursorAt,same 4 (by decide) (by decide),
    same 24 (by decide) (by decide),same 28 (by decide) (by decide)]
  exact ⟨rfl,rfl,rfl⟩

theorem Path.transfer (h : Path l q i s t n) :
    Transfer s t ∧ t.getMem 0xb2008 = s.getMem 0xb2008 :=
  retained_transfer h.run h.memory (h.regs _ (by decide))

theorem Path.quiet (st : State l s) (path : Steps Signer.image s n m t)
    (keep : TopSeek.Kept s t) : Path l q i s t 0 := by
  have mem (z : Nat) : read t z = read s z := TopBatch.read_congr keep.mem z
  refine ⟨.steps path,?_,fun z _ _ => mem z,fun z _ _ _ => mem z,congrFun keep.mem _,
    st.quiet keep.mem,?_,mem _,?_⟩
  · exact fun r hr => keep.regs r (fun e => hr (List.mem_cons_of_mem _ (List.mem_append_left _ e)))
  · rw [Nat.zero_add];exact reserve_eq fun j _ _ => by rw [delivered,delivered,mem]
  · intro j _ _
    rw [delivered,delivered,mem]

theorem Path.write (hi : i < count l) (path : Run q s t n)
    (regs : RegsPreserved (.x26 :: changes) s t) (patch : Patch l i s t) (st : State l t)
    (price : n + reserve l t = reserve l s)
    (grows : ∀ j, 2 ≤ j → j < count l → delivered s l j ≤ delivered t l j) :
    Path l q i s t n := by
  have := count_le l
  have lo : 0xc0000 ≤ start l i := (list_span hi.le).1
  have endPos := end_eq hi
  have bound := (list_span (j := i+1) hi).2.1
  change start l (i+1) ≤ 0xfcf000 at bound
  unfold buffer at endPos
  refine ⟨path,regs,?_,?_,patch.tree,st,price,?_,grows⟩
  · intro z v ok
    apply patch.keep z v
    all_goals unfold base at *;omega
  · intro z low b v
    exact patch.keep z v (.inr low) (.inl b) (.inl (by unfold base at b;omega))

  · apply patch.keep
    all_goals unfold base; first | omega | constructor <;> omega

theorem Edit.path (e : Edit l i s t) (hi : i < count l) (run : Run q s t 0) :
    Path l q i s t 0 :=
  .write hi run e.regs e.patch e.state
    ((Nat.zero_add _).trans (reserve_eq fun j _ => e.same j)) (fun j _ b => (e.same j b).ge)

theorem Sent.path (e : Sent l i s t) (hi : i < count l) (run : Run q s t n)
    (cost : n = if count l/2 ≤ i then blocks l else 1) : Path l q i s t n := by
  refine .write hi run e.write.regs e.appended.patch e.state (by rw [cost,e.appended.debit]) ?_
  intro j lo b
  by_cases eq : i = j
  · subst j;rw [e.appended.added];omega
  · exact (e.appended.same j (by omega) b eq).ge

#print axioms Path.transfer
#print axioms Edit.path
#print axioms Sent.path
end
end Alias29.U2752.JoinSweep.Physical
