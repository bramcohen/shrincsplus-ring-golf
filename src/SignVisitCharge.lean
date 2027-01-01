import SignVisitRoute

/-! Charge a continuation for the blocks remaining after an actual path.
The upper bounds on earlier pieces need not have been tight. -/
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

variable {start s t : MachineState} {h : Hash} {b o limit cap spent : Nat}
    {post final : MachineState → Prop}

private theorem charge_from (r : FixedSegment image h post s b o)
    (path : Path h start s spent) (bound : spent+b ≤ cap) (fits : cap ≤ limit)
    (tail : ∀ t i, post t → i ≤ cap → Path h start t i →
      Piece image h final t (limit-i)) :
    Piece image h final s (limit-spent) := by
  induction r generalizing spent with
  | next hp => exact tail _ _ hp bound path
  | closed run => exact ⟨_,.closed (run.weaken (by omega) le_rfl)⟩
  | steps run _ ih =>
    obtain ⟨_,more⟩ := ih (path.steps run) bound
    exact ⟨_,.steps run more⟩
  | @hash s b o op mode valid _ ih =>
    obtain ⟨_,more⟩ := ih (path.hash op mode valid) (by omega)
    rw [show limit - spent = (hashInput s).blocks +
      (limit - (spent + (hashInput s).blocks)) by omega]
    exact ⟨_,.hash op mode valid more⟩
  | weaken _ hb _ ih => exact ih path (by omega)

theorem charge (r : Piece image h post s cap) (bound : cap ≤ limit)
    (tail : ∀ t i, post t → i ≤ cap → Path h s t i →
      Piece image h final t (limit-i)) :
    Piece image h final s limit := by
  obtain ⟨_,run⟩ := r
  exact charge_from run .refl (by omega) bound tail

variable {input : ShrincsGolf.Input legacy2752.sizes .sign}
    {mark : Mark} {loop : PaidLoop St (BitVec 256)}

/-- The charge includes the salt query already made on the way to
the paying PC. The owner receives the difference between its visit
budget and the compressions on this specific prefix. -/
def Remaining (z : MachineState) (h : Hash) (mark : Mark)
    (loop : PaidLoop St (BitVec 256)) :=
  ∀ n b st old, Live z h mark (inv z h mark) (n+1) (b+1) st old →
    let i := 2^25 - (n+1)
    let a := h (SaltWire.index z h i)
    ∀ p, Digest.select mark st.1 a = some p →
    ∃ budget, 1 + allowance budget 0 ≤ loop.charge n b st a ∧
    ∀ s tree, Paying old s i a p → Data z tree old mark →
      Bodies h z tree old mark p n b budget ∧
      ∀ t j, j ≤ allowance budget 0 → Path h s t j →
        (∀ l, Retry z h mark (memory z mark) n b st p l t →
          after z h mark (inv z h mark) n b (loop.visit n b st a) t) ∧
        (∀ d, AttachedEntry z h old d n b a p → Ring region old d p n b t →
          Data z tree t mark →
          Piece image h (after z h mark (inv z h mark) n b (loop.visit n b st a))
            t (loop.charge n b st a - 1 - j))

theorem paid (rem : Remaining (initialState legacy2752 .sign input) h mark loop) :
    let z := initialState legacy2752 .sign input
    PaidOnly z h mark (inv z h mark) loop := by
  intro z n k st old live i a p selected
  obtain ⟨budget,bound,body⟩ := rem n k st old live p selected
  change 1 + allowance budget 0 ≤ loop.charge n k st a at bound
  refine ⟨by omega,?_⟩
  intro s pay
  obtain ⟨tree,init⟩ := data live
  obtain ⟨work,finish⟩ := body s tree pay init
  have path := to_ring live selected pay init work
  apply charge path (by omega)
  rintro t j ⟨cases',_,_,_⟩ hj walked
  rcases cases' with ⟨d,hit,ring⟩ | ⟨l,retry⟩
  · exact (finish t j hj walked).2 d hit ring (init.move ring.extra)
  · exact ⟨0,(FixedSegment.next ((finish t j hj walked).1 l retry)).weaken (by omega) le_rfl⟩

#print axioms charge
#print axioms paid
end Alias29.U2752.Signer.Scan.VisitData
