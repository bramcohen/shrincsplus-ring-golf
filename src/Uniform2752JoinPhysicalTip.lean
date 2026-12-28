import Uniform2752JoinPhysicalStore

/-! Empty lists and arbitrary tip records have no downward links.
Only pointers from internal frames are used by a selected trail. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open Uniform2752.JoinProducer (Tree)
open JoinSweep (Issued AllSaved Covered Plan)
open Stores.UpperOffer (Entry)
open LowerFrames (seekPC)
open TopSeek (loc)
open LowerSeek (matchedIndex)
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000


open JoinSweep (start start_align buffer room)
open LowerFrames (capacity)
open TopBatch (w small)
variable {l : Layer} {s t : MachineState} {j : Nat} {x y : Word} {n r : Nat → Nat}


theorem Graph.empty (l : Layer) (s : MachineState) : Graph l (fun _ => 0) s := by
  refine ⟨fun _ _ _ => Nat.zero_le _,?_⟩
  rintro i lo hi x ⟨k,lt,_⟩
  exact False.elim (Nat.not_lt_zero _ lt)

theorem Graph.tip (g : Graph l n s) (hi : j < LowerFrames.count l)
    (tip : LowerFrames.count l ≤ 2*j+1) (space : n j < 2 * capacity l j)
    (keep : ∀ z : Word, 0xc0000 ≤ z.toNat →
      z.toNat < start l j ∨ start l j + 32*n j + 32 ≤ z.toNat →
      t.getMem z = s.getMem z) :
    Graph l (bump n j) t := by
  refine g.append (x := 0) (y := 0) space ?_ (fun bad => False.elim (by omega))
  intro i low inner x slot
  have size := g.bound i low (by omega)
  obtain ⟨k,lt,_,eq⟩ := slot.addr (by omega) size
  have base : 0xc0000 ≤ start l i := (LowerFrames.list_span (by omega : i ≤ LowerFrames.count l)).1
  have sep := JoinSweep.separation (by omega : i < j) hi
  unfold buffer at sep
  exact keep _ (by omega) (.inl (by omega))

#print axioms Graph.empty
#print axioms Graph.tip
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Physical
