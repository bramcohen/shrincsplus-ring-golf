import SignLogCapChildValueSteps2752

/-! See docs/reduction/SignLogCapChildTipSelectors2752.md. -/
noncomputable section
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.TipRead
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.GiveUp.LogRows.Orders (TreeModel lowBits stopStep)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel
open Alias29.Shortage (Ans)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (joinHeader joinValue tipValue)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

variable {Q V : Type} {e : Atom ↪ Q} {z : Q → Ans} {s : Shape} {m n : Nat}

def advance (a : Atom → Ans) (row : Fin 2) (site : Fin 256) (d : Fin 8) (x : Endpoint) :=
  menuDec (a (.ring row site d 0 x 0))

def links (a : Atom → Ans) (row : Fin 2) (site : Fin 256) (x : Endpoint) :=
  let f := advance a row site
  f 0 (f 1 (f 2 (f 3 (f 4 (f 5 (f 6 x))))))

theorem finishRun {i len rank : Nat} {f : Nat → Endpoint}
    (K : Kit Endpoint s menuDec) (same : s.old = s.cap) (done : s.extra = [])
    (row : Fin 2) (site : Fin 256)
    (base : (if row.val = 1 then site.val else 2*site.val) = i)
    (height : (if row.val = 1 then 0 else 8) = rank)
    (r : Named K.Port i len rank) (pos : 0 < len)
    (run : Gives (K.build (r.run.trans e)).tree z n f) :
    Gives ((seven K same done).build ((Named.finish row site base height r pos).run.trans e)).tree
      z n (fun j => links (z ∘ e) row site (f j)) := by
  let p := (Named.finish row site base height r pos).run.trans e
  let K1 := K.unary same done menuDec menu_low
  let K2 := K1.unary same done menuDec menu_low
  let K3 := K2.unary same done menuDec menu_low
  let K4 := K3.unary same done menuDec menu_low
  let K5 := K4.unary same done menuDec menu_low
  let K6 := K5.unary same done menuDec menu_low
  have r1 := unary K same done (lhs (lhs (lhs (lhs (lhs (lhs p)))))) run
  have r2 := unary K1 same done (lhs (lhs (lhs (lhs (lhs p))))) r1
  have r3 := unary K2 same done (lhs (lhs (lhs (lhs p)))) r2
  have r4 := unary K3 same done (lhs (lhs (lhs p))) r3
  have r5 := unary K4 same done (lhs (lhs p)) r4
  have r6 := unary K5 same done (lhs p) r5
  have r7 := unary K6 same done p r6
  exact r7

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.TipRead
end
