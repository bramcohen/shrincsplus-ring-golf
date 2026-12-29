import SignLogRingTwinSearch2752

/-! Pair a paid physical request with its normalized one-step owner
entry, retaining the actual first seeks. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Alias29.Contest.SaltWire (Salt)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place Mark)
open Stores.RingMeta (SameInputs)
open Attached.Route (Ring)
open Issue (Prefix ownerStop)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {entry tree old t d s : MachineState} {p : Place} {n k : ℕ}
  {mark : Mark} {h : Hash} {st : St} {a : BitVec 256}

theorem live_words (live : Live' entry h mark (scanMemoryPlus entry h tree) n k st s) :
    Seeded entry s := by
  intro q hq
  have out : Outside q := by rcases hq with rfl|rfl <;> unfold Outside <;> decide
  exact live.1.tables.2.2.2 ⟨q,out⟩ hq

theorem paid_search {sk : SecretKey} {m : Message} {steps : ℕ}
    (top : TopTravel sk m h mark steps) (room : steps ≤ CYCLE_LIMIT)
    (live : Live' (tailEntry sk m) h mark (scanMemoryPlus (tailEntry sk m) h tree)
      (n+1) (k+1) st old)
    (paid : Paying old t (2^25 - (n+1)) a p) (run : Steps image t 310 424 d)
    (ring : Ring retryExtra old d p n k s)
    (pick : Uniform2752.Digest.pick mark a = some p)
    (sa : Salt) (salt : SaltWords sa s) :
    let z := ownerStart (evalWithAnswerFn h (startup sk m)) sa a p (readTarget s)
    Prefix image h ownerStop z (z.setPC 0x69cc) 1 ∧
      ∃ u v, ComparedSearch h p a sa s (z.setPC 0x69cc) u v := by
  intro z
  obtain ⟨_,_,front⟩ := top.front_full room
  have high := loaded_high front.live
  have init : tailEntry sk m = initialState images2752 .sign (sk,m) := initial_sign_eq _
  rw [init] at high
  obtain ⟨jump,primed⟩ := top.primed room sa (readTarget s) pick
  obtain ⟨eq,guard⟩ := paid_inputs_guard (sk,m) live init paid run ring high pick sa (readTarget s)
  have legal := legal_left eq guard (legal_owner (sk,m) high pick sa (readTarget s))
  have other : Seeded (tailEntry sk m) z :=
    owner_seed (live_words front.live) sa a p (readTarget s)
  have same : SameInputs s (z.setPC 0x69cc) :=
    ⟨eq.packedPos,eq.bitsWord,eq.row,eq.height,eq.caps,eq.digits⟩
  exact ⟨jump,compared_search ring primed same (base_of_ring ring eq pick rfl) guard
    legal salt (live_words live) (fun q hq => other q hq) h⟩

#print axioms live_words
#print axioms paid_search
end Alias29.U2752.SignerLog.Scan.TargetStages
