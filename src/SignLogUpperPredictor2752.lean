import SignLogUpperCatalog2752

/-! See SignLogUpperCatalog2752.md. -/
namespace Alias29.U2752.LogHeap.Logical.Upper
open Uniform2752.GiveUp.LogRows.Orders
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (w count cut choose)
open Traverse
open Alias29.Shortage (Ans)
open scoped Classical
variable {l : Layer} {M : ℕ → List Label} {H G : Heap} {a j n u : ℕ}
  {t : ℕ} {cu : BitVec 32} {xs : List Index} {I : Inputs} {h : Hash} {s : MachineState}

open Signer.Scan.Attached.Route.LowerCall (parent Preserved)
open Signer.Scan.Stores.UpperOffer (query)

variable {i : ℕ} {L : Ledger} {o : MachineState} {f : Index → Ans}

theorem Walk.matched (cat : Catalog l I h M) (live : Live l I ⟨H,.matched i j,L⟩ s)
    (w : Walk l M ⟨H,.matched i j,L⟩ xs) : Walk l M (matchedNext l I h H i j L) xs := by
  have a : MatchAt l I H s i j := live.1.1
  have hi := a.here.active.2
  have two := a.deep
  obtain ⟨n,b,need,d,read⟩ := w
  obtain ⟨fresh,eq,lt⟩ := cat.next two hi (cat.join H s i j a read)
  let v := h (pairQuery l I H i j)
  have old : Shows (LogHeap.modulus l (H.active/2)) H.top.recs
      ((M H.active).take H.top.recs.length) := (b.data _ two hi).2
  unfold matchedNext
  split
  next deep =>
    obtain ⟨clear,shown⟩ := old.merge i j fresh
    have grow := insert_grow (G := H.matched l i j v none) two (matchedFrame l H i j v none)
      rfl rfl (matchedFrame_length l H i j v none) rfl rfl (by simp [Heap.matched])
    rw [clear]
    exact b.insert need d live.1.2.2 (.inl rfl) grow eq lt shown
  next child =>
    have bound := cat.buckets H.active (by omega) (H.top.recs.length+1)
    rw [eq] at bound
    obtain ⟨ok,shown⟩ := old.child i j (by omega) fresh bound
    have grow := insert_grow (G := H.appended l i j v) two (appendedFrame l H i j v)
      rfl rfl (appended_len l H i j v) rfl rfl rfl
    rw [if_pos ok]
    exact b.insert need d live.1.2.2 (.inl rfl) grow eq lt shown

theorem Catalog.step (cat : Catalog l I h M) (c : Config) (s : MachineState)
    (x : Index) (xs : List Index) (live : Live l I c s) (go : c.phase ≠ .stopped)
    (w : Walk l M c (x::xs)) : Walk l M (succ l I h c) (x::xs) := by
  obtain ⟨H,ph,L⟩ := c
  cases ph with
  | seek => exact Walk.seek cat.toSizes live w
  | tip => exact Walk.tip cat live w
  | row => exact Walk.row cat.toSizes live w h
  | matched i j => exact Walk.matched cat live w
  | resume k => exact Walk.resume cat.toSizes live w h
  | stopped => exact absurd rfl go

def ReadsRoot (l : Layer) (I : Inputs) (h : Hash) (o : MachineState) (f : Index → Ans) : Prop :=
  ∀ H t i, RootHit l I H t → Preserved o t →
    i < (H.frame (H.pa 1)).recs.length →
    (H.frame 1).cur = (recAddr l (H.pa 1) i + 28).truncate 32 →
    h (query (parent l) t) = f (pack (rootPair H i))

theorem Catalog.predicts (cat : Catalog l I h M) (read : ReadsRoot l I h o f) :
    Predicts l I h o f (Walk l M) := by
  refine ⟨cat.step,fun _ _ _ w stop => w.at_root stop,?_⟩
  intro c x xs t w stop hit kept
  obtain ⟨clear,tail,i,lt,link,head⟩ := w.emit stop
  exact ⟨clear,by rw [head]; exact read _ _ i hit kept lt link,tail⟩

theorem Catalog.start (cat : Catalog l I h M) (read : ReadsRoot l I h o f)
    (order : xs <+: (line l M 1).allPairs.map pack) :
    ∃ A, Predicts l I h o f A ∧ A (initial l) xs :=
  ⟨Walk l M,cat.predicts read,Walk.initial cat.toSizes order⟩

#print axioms Walk.matched
#print axioms Catalog.step
#print axioms Catalog.predicts
#print axioms Catalog.start
end Alias29.U2752.LogHeap.Logical.Upper
