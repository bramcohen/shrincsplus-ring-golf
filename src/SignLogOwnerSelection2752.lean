import SignLogOwnerCells2752
import SignOwnerReturned

/-! Agreement of the selection bit on an issued pair. See
SignLogOwnerSlots2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Callback (Done Veto)
open PathWire (OwnerCells)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

structure OfferCells (s u : MachineState) : Prop where
  tag : u.getMem 4328 = s.getMem 4328
  pos : u.getMem 4320 = s.getMem 4320
  left : PathWire.words u (s.getReg .x17) = PathWire.words s (s.getReg .x17)
  right : PathWire.words u (s.getReg .x18) = PathWire.words s (s.getReg .x18)
  target : u.getMem 0x18f0 = s.getMem 0x18f0
  veto : Veto u ↔ Veto s

variable {k : Fin 4} {r : ℕ} {s t u v : MachineState} {g h : Tree} {hash : Hash}

theorem OfferCells.query_eq (f : OfferCells s u) (c : OwnerCells k r s u) :
    query u = query s := by
  have eq : words u = words s := by
    funext i
    match i with
    | 0 => rw [words,words,f.tag]
    | 1 => rw [words,words,f.pos]
    | 2 => rw [words,words,c.left]; exact congrArg Prod.fst f.left
    | 3 => rw [words,words,c.left]; exact congrArg Prod.snd f.left
    | 4 => rw [words,words,c.right]; exact congrArg Prod.fst f.right
    | 5 => rw [words,words,c.right]; exact congrArg Prod.snd f.right
    | _+6 => rfl
  rw [query,query,eq]

theorem OfferCells.selection (f : OfferCells s u) (c : OwnerCells k r s u)
    (first : Done g s t (hash (query s))) (second : Done h u v (hash (query u))) :
    v.getReg .x10 = 1 ↔ t.getReg .x10 = 1 := by
  rw [second.selected_draw,first.selected_draw,f.query_eq c,f.target,f.veto]

#print axioms OfferCells.query_eq
#print axioms OfferCells.selection
end Alias29.U2752.Signer.Scan.Stores.OwnerOffer
