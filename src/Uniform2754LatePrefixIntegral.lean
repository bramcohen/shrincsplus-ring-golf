import Uniform2754LatePrefixTree
import Uniform2754LatePrefixPropagate

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

namespace Prefix
variable {price : Price} {a h m : ℕ}

theorem RouteLaw.integral (k : Fin 3) (j : ℕ)
    (L : RouteLaw price ⟨Event.width k,n,j⟩ a h m (Node n) Node.charge Node.cap) (B : Bill n)
    (init : ∀ o S, L.valid 0 (rootNode k B o S)) :
    avg (fun x => avg (B x)) ≤ (numerator price ⟨Event.width k,n,j⟩ a h m : ℚ) / 2^256 := by
  let row : Row := ⟨Event.width k,n,j⟩
  refine le_trans (box_root k B j (future price row a h m 0) ?_)
    (backward price row a h m (Event.limits k).1)
  intro o S
  simpa only [Node.charge,Node.cap,rootNode,one_mul] using
    L.bound (Nat.zero_le _) _ (init o S)

#print axioms RouteLaw.integral
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
