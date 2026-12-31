import SignVisitPath
import SignMenuRoutePaid

/-! Reduce paid visits to the three tree bodies, agreement at reached
misses and the owner work after the three successful lower calls. -/
namespace Alias29.U2752.Signer.Scan.VisitData
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Attached (Layer)
open Attached.Route (Request Report Ring Retry Calls allowance)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1200000
attribute [local irreducible] SaltWire.index SaltWire.hide

def region (x : Word) :=
  (SavedPath.region x ∨ CountCell x) ∨ Stores.Menu.payloadWords x

theorem supported (entry : MachineState) (mark : Mark) : Stable (memory entry mark) region :=
  ((stable entry mark).and stable_allCounts).and (Stores.Menu.payloadStable entry)

variable {entry tree old d s t : MachineState} {h : Hash} {mark : Mark}
  {p : Place} {n b : Nat} {a : BitVec 256} {st : St} {budget : Layer → Nat}
  {input : ShrincsGolf.Input legacy2752.sizes .sign}

structure Data (entry tree s : MachineState) (mark : Mark) : Prop where
  choice : Chosen entry mark tree
  heap : SavedPath.Data tree s
  counts : allCounts (Bitmap.mem s)
  high : Stores.Menu.High entry s

theorem data (live : Live entry h mark (inv entry h mark) n b st old) :
    ∃ tree, Data entry tree old mark := by
  obtain ⟨tree,choice,saved⟩ := live.tables.2.1.1
  exact ⟨tree,choice,SavedPath.projected.mp saved,live.tables.2.1.2,
    Stores.Menu.payload_iff.mp live.tables.2.2⟩

theorem Data.move (a : Data entry tree old mark)
    (frame : ∀ x, region x → s.getMem x = old.getMem x) : Data entry tree s mark :=
  ⟨a.choice,a.heap.transfer (fun _ hx => frame _ (.inl (.inl hx))),
    allCounts.preserve a.counts (fun _ hx => frame _ (.inl (.inr hx))),
    fun x hx => (frame x (.inr hx)).trans (a.high x hx)⟩

def Bodies (h : Hash) (entry tree old : MachineState) (mark : Mark) (p : Place)
    (n b : Nat) (budget : Layer → Nat) :=
  ∀ {d l s}, Request region old d p n b l s → Data entry tree s mark →
    Piece image h (Report region p l s) s (budget l)

theorem calls (start : Data entry tree old mark)
    (bodies : Bodies h entry tree old mark p n b budget) :
    Calls h budget region old p n b := by
  intro d l s req
  exact bodies req (start.move req.extra)

/-- The fixed HASH prefix and its actual block count accompany either
outcome, even when the three trees use a common upper bound. -/
theorem to_ring (live : Live (initialState legacy2752 .sign input) h mark
      (inv (initialState legacy2752 .sign input) h mark) (n+1) (b+1) st old)
    (select : Digest.select mark st.1 a = some p)
    (pay : Paying old s (2^25 - (n+1)) a p)
    (start : Data (initialState legacy2752 .sign input) tree old mark)
    (bodies : Bodies h (initialState legacy2752 .sign input) tree old mark p n b budget) :
    let z := initialState legacy2752 .sign input
    Piece image h (Endpoint h s (allowance budget 0) (fun t =>
        (∃ d, AttachedEntry z h old d n b a p ∧ Ring region old d p n b t) ∨
        (∃ l, Retry z h mark (memory z mark) n b st p l t))) s (allowance budget 0) :=
  reached (Attached.Route.to_ring live (supported _ _) input start.high select pay
    start.heap.children (calls start bodies))

#print axioms supported
#print axioms Data.move
#print axioms to_ring
end Alias29.U2752.Signer.Scan.VisitData
