import ReaderOwnerCache2752
import SignLogA5TipAppend2752

/-! See ReaderOwnerCache2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Signer.MenuChain (load)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {h : Height} {L M : Finset (Slot h)} {s t u v w z : MachineState}
  {q : Hash} {p : Place} {tip : Word} {f b n : ℕ}

structure RootQuery (L : Finset (Slot h)) (s z u : MachineState) (f b n : ℕ) : Prop where
  pos : z.getMem 4320 = s.getMem 4320
  live : ∀ i : Fin 2, ∃ o : Fin h.count, ∃ k : Fin 25,
    o.val = (Alias29.U2752.Signer.OwnerMenu.args s f b n).owner.toNat ∧ halfSlot o i k ∈ L ∧
    Stores.Cached.ptr (Alias29.U2752.Signer.OwnerMenu.args s f b n) s i.val = addrOf (halfSlot o i k) ∧
    load z (addrOf (halfSlot o i k)) = load u (addrOf (halfSlot o i k))

theorem RootQuery.move (e : RootQuery L s z u f b n) (sub : L ⊆ M)
    (keep : ∀ x ∈ L, Unchanged u v x) : RootQuery M s z v f b n := by
  refine ⟨e.pos,?_⟩
  intro i
  obtain ⟨o,k,own,hx,ptr,eq⟩ := e.live i
  exact ⟨o,k,own,sub hx,ptr,eq.trans (keep _ hx).root.symm⟩

structure RootAt (q : Hash) (L : Finset (Slot h)) (s w u : MachineState)
    (tip : Word) (f b n : ℕ) : Prop where
  history : ∃ z v, Alias29.U2752.Signer.OwnerMenu.Back q s z v tip f b n ∧ Alias29.U2752.Signer.OwnerTip.Done v w tip f b n ∧
    Alias29.U2752.Signer.OwnerMenu.Result q s z w tip f b n ∧ RootQuery L s z u f b n

theorem RootAt.move (e : RootAt q L s w u tip f b n) (sub : L ⊆ M)
    (keep : ∀ x ∈ L, Unchanged u v x) : RootAt q M s w v tip f b n := by
  obtain ⟨z,y,back,dn,res,r⟩ := e.history
  exact ⟨⟨z,y,back,dn,res,r.move sub keep⟩⟩

structure Birth (q : Hash) (p : Place) (L M : Finset (Slot h)) (s u : MachineState)
    (tip : Word) (f b n : ℕ) : Prop extends Growth q p L M s u where
  root : RootAt q M s u u tip f b n

#print axioms RootQuery.move
#print axioms RootAt.move
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Append
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan.Stores.Owner (Height)
open Uniform2752.Digest (Place)
set_option autoImplicit false

structure BornExtendedFor {h : Height} (q z : Hash) (p : Place) (L M : Finset (Cache.Slot h))
    (s t u v : MachineState) (tip : Word) (f b n : ℕ) : Prop
    extends toExtended : ExtendedFor q z M s t u v tip f b n where
  birth : Cache.Birth q p L M s u tip f b n

abbrev BornExtended {h : Height} (q : Hash) := BornExtendedFor (h := h) q q
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Append
