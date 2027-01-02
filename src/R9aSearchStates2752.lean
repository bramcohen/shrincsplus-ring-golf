import R9aSearchRootStart2752
import SignLogA5States2752

/-! See R9aTraversal2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr Lazy)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Uniform2752.Digest (Place)
open Attached.Route (height)
open Stores.Owner.LogRows (JoinHeaders OffCursor)
open Stores.Owner.Heap (width)
open TopSeek (word)

variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Stores.Owner.Heap (Active)
open Alias29.U2752.LogCap.OwnerPass (slots credit)
open Reserve (rank suffix)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {x : Duo} {a b : MachineState}
  {B M : ℕ}

structure BothAcross (x : Duo) (A c : ℕ → ℕ) (L : Finset (Slot h)) (s t : MachineState) : Prop where
  ok : Sound A c L s t
  ctx : Context h x.p s t
  dir : Directory A c s t
  heads : HeadRoom s
  left : Active h s c
  right : Active h t c
  space : Spacing h s
  other : Spacing h t
  ctrl : ControlAcross x s
  ctrl' : ControlAcross x t
  twins : t.getReg .x26 = s.getReg .x26
  more : Stores.OwnerOffer.count s ≠ 0

structure SeekingAcross (x : Duo) (A c : ℕ → ℕ) (L : Finset (Slot h))
    (s t : MachineState) (j : ℕ) : Prop where
  both : BothAcross x A c L s t
  lo : 1 ≤ j
  hi : j < 2*h.count
  pc : s.pc = h.seek
  pc' : t.pc = h.seek
  ptr : s.getReg .x4 = framePtr j
  ptr' : t.getReg .x4 = framePtr j
  spine : Spine h c s t j
  rest : Resting h A c s t 0

structure NewRowAcross (x : Duo) (A c : ℕ → ℕ) (L : Finset (Slot h))
    (s t : MachineState) (j n : ℕ) : Prop where
  both : BothAcross x A c L s t
  deep : 1 < j
  hi : j < h.count
  room : endAt s j < limitAt s j
  draw : Drawn c j n
  zero : word s (framePtr j) 28 = 0
  zero' : word t (framePtr j) 28 = 0
  left : Deep.Ready h s j n
  right : Deep.Ready h t j n
  spine : Spine h c s t j
  rest : Resting h A c s t j

inductive BoundaryAcross (x : Duo) (h : Height) (s t : MachineState) : ℕ → Prop where
  | seek {A c : ℕ → ℕ} {L : Finset (Slot h)} {j : ℕ} (atNode : SeekingAcross x A c L s t j) :
      BoundaryAcross x h s t (rank A c L s j)
  | fresh {A c : ℕ → ℕ} {L : Finset (Slot h)} {j n : ℕ} (row : NewRowAcross x A c L s t j n) :
      BoundaryAcross x h s t (rank A c L s j + suffix n 0)

def WithinAcross (x : Duo) (s t : MachineState) (B : ℕ) :=
  pairBudget x.h x.p s t (B+40*slots s+credit s) (B+40*slots s+credit t)

def SmallerAcross (x : Duo) (h : Height) (a b : MachineState) (B : ℕ) :=
  ∀ {s t M}, M < B → Held a b s t → BoundaryAcross x h s t M → WithinAcross x s t M

theorem WithinAcross.mono (a : WithinAcross x s t M) (le : M ≤ B) : WithinAcross x s t B := by
  unfold WithinAcross at *
  exact a.weaken (by omega) (by omega)

theorem WithinAcross.prepend (tail : WithinAcross x u v M) (walk : OwnerWalk x.h x.p s t u v n)
    (price : M+n ≤ B) : WithinAcross x s t B := by
  have same : slots u = slots s := congrArg BitVec.toNat walk.left.quiet.number
  unfold WithinAcross at *
  exact (walk.prepend tail).weaken (by omega) (by omega)

theorem SmallerAcross.walk (ih : SmallerAcross x h a b B) (held : Held a b s t)
    (go : OwnerWalk x.h x.p s t u v n) (next : BoundaryAcross x h u v M)
    (cost : M+n ≤ B) (pos : 0 < n) : WithinAcross x s t B :=
  (ih (by omega : M < B) (go.held held) next).prepend go cost

#print axioms BothAcross
#print axioms SeekingAcross
#print axioms NewRowAcross
#print axioms BoundaryAcross
#print axioms WithinAcross
#print axioms SmallerAcross
#print axioms WithinAcross.mono
#print axioms WithinAcross.prepend
#print axioms SmallerAcross.walk
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
