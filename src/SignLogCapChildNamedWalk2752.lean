import SignLogCapChildNamedCall2752
import SignLogCapChildValueResult2752

/-! See docs/reduction/SignLogCapChildNamedPackets2752.md. -/
noncomputable section
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.NamedCalls
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.GiveUp.LogRows.Orders (TreeModel lowBits stopStep)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel
open Alias29.Shortage (Ans)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (joinHeader joinValue tipValue)
open ShrincsGolfCandidate.S2795.Wire (mkQuery packWords packWords_toNat)
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.Digest (Place)
open Uniform2754.Calls
open Alias29.U2752.SignerLog
open Signer.MenuChain (Triple)
set_option exponentiation.threshold 600
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

variable {p : Place} {x y : Endpoint} {l r : Triple} {s : MachineState} {g : Hash}

open Signer.MenuChain (walk absorb serial zero)
open Signer.MenuMiss (header)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (chain)
variable {a : Atom → Ans}

def iter {α : Type} (f : Fin 8 → α → α) : Nat → α → α
  | 0, x => x
  | k+1, x => iter f k (f ⟨k%8,Nat.mod_lt _ (by decide)⟩ x)

theorem iterSucc {α : Type} (f : Fin 8 → α → α) (k : Nat) (lt : k < 8) (x : α) :
    iter f (k+1) x = iter f k (f ⟨k,lt⟩ x) := by
  have he : (⟨k%8,Nat.mod_lt _ (by decide)⟩ : Fin 8) = ⟨k,lt⟩ := Fin.ext (Nat.mod_eq_of_lt lt)
  rw [iter,he]

theorem iterSeven {α : Type} (f : Fin 8 → α → α) (x : α) :
    iter f 7 x = f 0 (f 1 (f 2 (f 3 (f 4 (f 5 (f 6 x)))))) := rfl

theorem runSucc (q : Hash) (hdr : Word) (base d k : Nat) (t : Triple) :
    (Signer.MenuChain.walk q hdr base d (k+1) t).1 =
    (Signer.MenuChain.walk q hdr base d k (absorb q hdr (serial base k) t zero)).1 := by
  rw [Signer.MenuChain.walk]

theorem runZero (q : Hash) (hdr : Word) (base d : Nat) (t : Triple) :
    (Signer.MenuChain.walk q hdr base d 0 t).1 = t := by
  rw [Signer.MenuChain.walk]

theorem walkResult (ok : Agrees p g a) (hp : (s.getMem 4320).toNat = Keys.pos p)
    (row : Fin 2) (site : Fin 256) (d k : Nat) (hk : k ≤ 7) (u : Represents l x) :
    Represents (walk g (header s) (baseAt row site) d k l).1 (iter (TipRead.advance a row site) k x) := by
  induction k generalizing x l with
  | zero =>
    rw [runZero,iter]
    exact u
  | succ k ih =>
    rw [runSucc,iterSucc _ k (by omega)]
    exact ih (by omega) (link ok hp row site ⟨k,by omega⟩ u)

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.NamedCalls
end
