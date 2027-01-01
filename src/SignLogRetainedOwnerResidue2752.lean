import SignLogRetainedOwnerBands2752

/-! See SignLogRetainedOwnerPath2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (bump beginAt endAt limitAt)
open Signer.OwnerTip (w read small)
open WordMem
variable {h : Height} {s t u : MachineState} {A c d f : ℕ → ℕ}
  {j i k b : ℕ} {B : (ℕ → ℕ) → MachineState → ℕ → ℕ → Prop}
open Uniform2752.Digest (Place)
open PathWire (profile owner observed)
open OwnerPath (top chosen sibling)
open Attached.Route (height)
open Verifier.PathBudget (width repeats start)
open Verifier.Descriptors (profileIndex)
variable {K : Fin 4} {m R : ℕ} {x : Paid} {L : Finset (Cache.Slot h)}
variable {entry call ringState out : MachineState} {r : Retained x entry call ringState s out}
open Stores.Owner.LogRows (rootTag)

theorem OwnerView.memberTag (view : OwnerView x A c L s) (eq : h = height x.p)
    (lt : m < OwnerPath.top (PathWire.owner (profile x.p))) {ptr : Word}
    (mem : At A c j ptr) (same : j / 2 = paidRow x (m+1)) :
    StoredTag (packCell s ptr) (ownerMod (profile x.p) m) (stamp s ptr) := by
  have le : m+1 ≤ OwnerPath.top (PathWire.owner (profile x.p)) := lt
  obtain ⟨lo,_,hi⟩ := paidRange x le
  have inside := hi (by omega)
  have even : h.count % 2 = 0 := by cases h <;> decide
  obtain ⟨_,_,bound⟩ := paidRange x lt.le
  have route : paidRow x m = 2*paidRow x (m+1)+x.rowIndex / 2^m % 2 :=
    ownerStep _ _ lt.le
  rw [← eq] at inside bound
  by_cases zero : m = 0
  · subst m
    rw [paidTip,← eq] at route
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,tag,_⟩ :=
      view.origins.tipRead view.lane.layout (by omega) (by omega) mem
    rw [(ownerEnds _).1]
    exact tag
  · have smaller := bound (by omega)
    have tag := (view.origins.inner view.lane.layout (by omega) (by omega) mem).stored
    rw [same,eq,(paidBands x lt).2] at tag
    exact tag

def CommonStamp (s : MachineState) (M : ℕ) (ps : Word × Word) :=
  ∃ t, StoredTag (packCell s ps.1) M t ∧ StoredTag (packCell s ps.2) M t

theorem OwnerView.comparison (view : OwnerView x A c L s) (eq : h = height x.p)
    (lt : m < OwnerPath.top (PathWire.owner (profile x.p))) :
    CommonStamp s (ownerMod (profile x.p) m) (observed (profile x.p) x.rowIndex s m) := by
  have same := (view.parent eq lt).matched
  rw [PathWire.observed_next lt] at same
  have slots := view.atPair eq lt.le
  have left := view.memberTag eq lt slots.1 (by omega)
  have right := view.memberTag eq lt slots.2 (by omega)
  rw [same] at left
  exact ⟨_,left,right⟩

theorem stampKey {p : Word} {t : ℕ} (tag : StoredTag (packCell s p) 128 t) :
    t = (rootTag (s.getMem p)).val := by
  rw [← tag.value,packCell,BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt (s.getMem p).isLt,Nat.shiftLeft_eq]
  change _ = (s.getMem p).toNat % 128
  omega

theorem OwnerView.rootStamp (view : OwnerView x A c L s) (eq : h = height x.p) :
    CommonStamp s (ownerMod (profile x.p) (OwnerPath.top (PathWire.owner (profile x.p))))
      (observed (profile x.p) x.rowIndex s (OwnerPath.top (PathWire.owner (profile x.p)))) := by
  have size : 3 < h.count := by cases h <;> decide
  have l := (view.origins.inner view.lane.layout (by decide) (by omega) view.first).stored
  have r := (view.origins.inner view.lane.layout (by decide) size view.second).stored
  have key : rowKey h 1 = 128 := by rw [eq,← routeHeight_eq]; exact (ownerEnds _).2.2
  rw [show 2/2 = (1:ℕ) by decide,key] at l
  rw [show 3/2 = (1:ℕ) by decide,key] at r
  rw [PathWire.observed_top,(ownerEnds _).2.1]
  rw [stampKey l,view.keys,← stampKey r] at l
  exact ⟨_,l,r⟩

theorem OwnerView.compared (view : OwnerView x A c L s) (eq : h = height x.p)
    (r : Retained x entry call ringState s out) : Compared r 0 := by
  intro m lt j pos
  dsimp only
  intro _
  rw [r.idx,(routeFacts _).2.2.1] at lt
  rw [r.idx,(routeFacts _).2.2.2.2,Nat.zero_add] at pos
  have slot : ownerMod (profile x.p) m = Wire.pathMod (profileIndex r.a) j := by
    rw [ownerMod,r.idx,← pos]
    exact congrArg (Wire.pathMod _) (Fin.ext (Nat.mod_eq_of_lt j.isLt))
  have both : CommonStamp s (ownerMod (profile x.p) m) (observed (profile x.p) x.rowIndex s m) := by
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ lt) with earlier|last
    · exact view.comparison eq earlier
    · rw [last]
      exact view.rootStamp eq
  obtain ⟨t,l,g⟩ := both
  rw [← slot]
  let ps := observed (profile x.p) x.rowIndex s
  refine ⟨t,?_⟩
  change StoredTag (packCell s (chosen x.rowIndex m ps)) _ t ∧
    StoredTag (BitVec.ofNat 128 (readSibling s (sibling x.rowIndex m ps))) _ t
  rw [pack_read,chosen,sibling]
  split
  · exact ⟨l,g⟩
  · exact ⟨g,l⟩

#print axioms OwnerView.memberTag
#print axioms OwnerView.comparison
#print axioms stampKey
#print axioms OwnerView.rootStamp
#print axioms OwnerView.compared
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
end
