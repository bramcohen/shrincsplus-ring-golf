import SignMenuParameters2752
import SignMemoryRetry
import SignFirstScan

/-! The high words supporting the decoder, owner table and ring caps
form a stable projection at every scan admission. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Uniform2754.Calls.Digest (Stage)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {entry s t : MachineState} {h : Hash} {mark : Mark}
  {n k : Nat} {st : St} {p : Place} {f : Stage}
  {P : Projection} {a : BitVec 256}

namespace Stores.Menu

def payloadWords (x : Word) := 0xff6000 ≤ x.toNat

def payloadMemory (entry : MachineState) : Projection := fun m =>
  ∀ x, payloadWords x.val → m x = entry.getMem x.val

theorem payloadStable (entry : MachineState) : Stable (payloadMemory entry) payloadWords :=
  ⟨fun _ hx => .inr hx,fun _ _ p e x hx => (e x hx).trans (p x hx)⟩

theorem payload_iff : payloadMemory entry (Bitmap.mem s) ↔ High entry s := by
  constructor
  · intro ok x hx
    have retained : Retained x := .inr hx
    exact ok ⟨x,retained.outside⟩ hx
  · exact fun eq x hx => eq x.val hx

end Stores.Menu

open Stores.Menu (payloadMemory payloadStable payload_iff)

/-- The counting-table output frame includes every payload word.
Narrowing, the seed spill and resume all stay below these words. -/
theorem Counted.menu_first (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (d : Counted (initialState legacy2752 .sign input) mark s) (h : Hash) :
    let z := initialState legacy2752 .sign input
    FixedSegment image h (Live z h mark (withMemory z h (payloadMemory z))
      (2^25) 26 ([],fun _ => 0)) s 1 3646 := by
  intro z
  refine d.first_of_high (BeforeSeed.initial input) h ?_
  intro v high live
  apply live.add_memory
  apply payload_iff.mpr
  intro x hx
  exact (high x (by omega)).trans (d.frame x (.inr (.inr hx)))


theorem Counted.payload_after_rows (d : Counted entry mark s) {v : MachineState}
    (narrow : Narrow.Done s t)
    (high : ∀ x : Word, 0x10000 ≤ x.toNat → v.getMem x = t.getMem x) :
    payloadMemory entry (Bitmap.mem v) := by
  apply payload_iff.mpr
  intro x hx
  exact (high x (by omega)).trans
    ((narrow.frame x (.inr (by omega))).trans (d.frame x (.inr (.inr hx))))

/-- Add the high words to a caller's existing projection without
changing its initialization proof. -/
theorem Counted.first_with_payload (d : Counted entry mark s) (initial : BeforeSeed entry entry)
    (h : Hash) (P : Projection)
    (init : ∀ t v, Narrow.Done s t →
      (∀ x : Word, 0x10000 ≤ x.toNat → v.getMem x = t.getMem x) → P (Bitmap.mem v)) :
    FixedSegment image h (Live entry h mark
      (withMemory entry h (fun m => P m ∧ payloadMemory entry m))
      (2^25) 26 ([],fun _ => 0)) s 1 3646 := by
  apply d.first_of_rows initial h
  intro t v done high live
  exact live.add_memory ⟨init t v done high,d.payload_after_rows done high⟩

theorem Live.menu_attached (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (live : Live entry h mark (withMemory entry h P) (n+1) (k+1) st s)
    (saved : ∀ m, P m → payloadMemory (initialState legacy2752 .sign input) m)
    (select : Digest.select mark st.1 a = some p)
    (pay : Paying s t (2^25 - (n+1)) a p) :
    ∃ u, Steps image t 310 424 u ∧ AttachedEntry entry h s u n k a p ∧
      Stores.Menu.Parameters u :=
  live.menu_parameters input (payload_iff.mp (saved _ live.tables.2)) select pay

/-- RetryWord already contains every high word. No new preservation
condition is needed at a failed visit. -/
theorem Live.failed_payload
    (live : Live entry h mark (withMemory entry h (payloadMemory entry)) (n+1) (k+1) st s)
    (site : FailureAt t p f) (base : t.getReg .x2 = 0x18d0)
    (paid : (t.getMem 0x18d8).toNat + k = 26)
    (ix : 0 < k → t.getMem 0x18d0 = BitVec.ofNat 64 (2^25 - n))
    (keep : ∀ x, RetryWord x ∨ Bitmap.Region x → t.getMem x = s.getMem x) :
    let a := h (SaltWire.index entry h (2^25 - (n+1)))
    let next : St := ((p,f)::st.1, Function.update st.2 (Refresh.pos (2^25) n) a)
    Piece image h (after entry h mark (withMemory entry h (payloadMemory entry)) n k
      (.retry next)) t 0 := by
  refine live.failed_memory (payloadStable entry) site base paid ix ?_
  intro x hx
  apply keep
  rcases hx with retry | history | high
  · exact .inl retry
  · exact .inr history
  · exact .inl (.inr high)


theorem Live.failed_with_payload {A : Word → Prop}
    (live : Live entry h mark (withMemory entry h (fun m => P m ∧ payloadMemory entry m))
      (n+1) (k+1) st s)
    (stable : Stable P A)
    (site : FailureAt t p f) (base : t.getReg .x2 = 0x18d0)
    (paid : (t.getMem 0x18d8).toNat + k = 26)
    (ix : 0 < k → t.getMem 0x18d0 = BitVec.ofNat 64 (2^25 - n))
    (keep : ∀ x, RetryWord x ∨ Bitmap.Region x ∨ A x → t.getMem x = s.getMem x) :
    let a := h (SaltWire.index entry h (2^25 - (n+1)))
    let next : St := ((p,f)::st.1, Function.update st.2 (Refresh.pos (2^25) n) a)
    Piece image h (after entry h mark (withMemory entry h (fun m => P m ∧ payloadMemory entry m))
      n k (.retry next)) t 0 := by
  refine live.failed_memory (stable.and (payloadStable entry)) site base paid ix ?_
  intro x hx
  apply keep
  rcases hx with retry | history | prior | high
  · exact .inl retry
  · exact .inr (.inl history)
  · exact .inr (.inr prior)
  · exact .inl (.inr high)

#print axioms Counted.first_with_payload
#print axioms Live.failed_with_payload
#print axioms Counted.menu_first
#print axioms Live.menu_attached
#print axioms Live.failed_payload
end Alias29.U2752.Signer.Scan
