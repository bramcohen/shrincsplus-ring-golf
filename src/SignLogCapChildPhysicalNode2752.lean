import SignLogCapChildPacketSite2752

/-! See docs/reduction/SignLogCapChildPhysicalTree2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Wire (mkQuery query_word unpackWord)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
  (joinHeader joinWords joinValue tipWords tipValue halfValue payloadNat)
open Uniform2752.GiveUp.LogRows.Orders (TreeModel RootModel lowBits lowBits_val wire wire_injective width oldWidth)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Alias29.Shortage (Ans)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
variable {h : Height} {g : Hash} {t : MachineState} {i j k : Nat}

structure Node (h : Height) (g : Hash) (t : MachineState) (i : Nat) where
  model : TreeModel Query RowLabel
  inside : Scoped h g t i model.region

def leafNode (a : TipUnique h g t) (lo : h.count ≤ i) (hi : i < 2*h.count) :
    Node h g t i where
  model := TreeModel.singleTip ((childLayout h).cap i) (tipEmbed a lo hi) decodeLabel decode_low
  inside := by
    intro q eq
    change q ∈ Set.range (tipEmbed a lo hi) at eq
    obtain ⟨k,rfl⟩ := eq
    exact ⟨i,.here,.inr ⟨lo,hi,k.val,rfl⟩⟩

variable {A B : Set Query}

theorem children (a : Scoped h g t (2*i) A) (b : Scoped h g t (2*i+1) B) :
    ∀ q ∈ A ∪ B, ∃ j, Below i j ∧ 2*i ≤ j ∧ AtSite h g t j q := by
  intro q mem
  rcases mem with l|r
  · obtain ⟨j,path,site⟩ := a q l
    exact ⟨j,path.parent le_rfl (by omega),path.bound,site⟩
  · obtain ⟨j,path,site⟩ := b q r
    exact ⟨j,path.parent (by omega) le_rfl,(Nat.le_succ _).trans path.bound,site⟩

theorem skipParent (pos : Position t) (lo : 2 ≤ i) (hi : i < h.count)
    (a : Scoped h g t (2*i) A) (b : Scoped h g t (2*i+1) B) :
    Disjoint (A ∪ B) (Set.range (joinEmbed h t i)) := by
  apply Set.disjoint_left.mpr
  intro q mem e
  obtain ⟨x,rfl⟩ := e
  obtain ⟨j,_,low,site⟩ := children a b _ mem
  have eq := AtSite.unique (j := i) pos site (.inl ⟨lo,hi,x,rfl⟩)
  omega

theorem includeParent (lo : 2 ≤ i) (hi : i < h.count)
    (a : Scoped h g t (2*i) A) (b : Scoped h g t (2*i+1) B) :
    Scoped h g t i ((A ∪ B) ∪ Set.range (joinEmbed h t i)) := by
  intro q mem
  rcases mem with below|own
  · obtain ⟨j,path,_,site⟩ := children a b _ below
    exact ⟨j,path,site⟩
  · obtain ⟨x,rfl⟩ := own
    exact ⟨i,.here,.inl ⟨lo,hi,x,rfl⟩⟩

end
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
