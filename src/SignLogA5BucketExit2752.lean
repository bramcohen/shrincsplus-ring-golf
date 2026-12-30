import SignLogA5RootExit2752
import SignLogRetainedBucket2752

/-! See SignLogA5RootExit2752.md. -/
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

open Reload
open Alias29.U2752.LogHeads.Scan (scratch)
open Alias29.U2752.LogCap.OwnerPass (slots credit)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {l r : MachineState} {x : Paid}
  {xs ys : List Word} {q : Word}


theorem bucketExit {a b e w y z : MachineState} {target B : ℕ}
    (f : Front x e w target y z a b) (launch : Launch x e w) (init : nextBank .ht0 x.v)
    (eq : h = height x.p) (room : 84845 ≤ B) (held : Held a b l r)
    (st : BucketState h c l r ys q) (live : Evidence A c L l r ys)
    (origins : Origins x.h x.p h A c l) (ctx : Context h x.p l r) (dir : Directory A c l r)
    (rest : Resting h A c l r 1) (carry : RootCarry h l r n)
    (small : n+1 < 2^21) (draw : Drawn c 1 n)
    (empty : ∀ {i j}, Held a b i j → Sound A c L i j → Context h x.p i j →
      Directory A c i j → Origins x.h x.p h A c i → RootExit x h A c i j → Update l i 1 0 →
      pairBudget x.h x.p i j (B+40*slots i+credit i) (B+40*slots i+credit j)) :
    pairBudget x.h x.p l r (B+18+40*slots l+credit l) (B+18+40*slots l+credit r) := by
  apply bucketDirectory f launch init eq room held st live ctx dir
  intro s t u v i j path now scan moved keep sound next tables
  exact empty keep sound next tables
    ((origins.reach live path).advance (live.reach path).book.left now scan moved)
    ((carry.reach path).exit eq small draw now scan moved (rest.reach path)) (rootEnd path now scan moved)

#print axioms bucketExit
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
