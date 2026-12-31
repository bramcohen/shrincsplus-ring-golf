import SignLogCapChildTipHeader2752
import SignLogCapChildPhysicalPath2752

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

def AtSite (h : Height) (g : Hash) (t : MachineState) (j : Nat) (q : Query) : Prop :=
  (2 ≤ j ∧ j < h.count ∧ ∃ x, joinQuery h t j x = q) ∨
  (h.count ≤ j ∧ j < 2*h.count ∧ ∃ k, tipQuery h g t j k = q)

theorem unlike (lo : 2 ≤ i) (hi : i < h.count) (x : RowLabel × RowLabel) :
    joinQuery h t i x ≠ tipQuery h g t j k := by
  intro eq
  have tag := tipTag h g t j k
  rw [← eq,readHeader] at tag
  have := (headerFields lo hi).1
  omega

theorem AtSite.unique {q : Query} (pos : Position t)
    (a : AtSite h g t i q) (b : AtSite h g t j q) : i = j := by
  rcases a with ⟨li,hi,x,rfl⟩ | ⟨li,hi,n,rfl⟩ <;>
    rcases b with ⟨lj,hj,y,e⟩ | ⟨lj,hj,m,e⟩
  · exact joinIndex li hi lj hj e.symm
  · exact absurd e.symm (unlike li hi x)
  · exact absurd e (unlike lj hj y)
  · have s := tipOwner pos hj g m
    rw [e,tipOwner pos hi] at s
    omega

def Scoped (h : Height) (g : Hash) (t : MachineState) (i : Nat) (R : Set Query) : Prop :=
  ∀ q ∈ R, ∃ j, Below i j ∧ AtSite h g t j q

theorem siblings {A B : Set Query} (pos : Position t) (lo : 1 ≤ i)
    (a : Scoped h g t (2*i) A) (b : Scoped h g t (2*i+1) B) : Disjoint A B := by
  apply Set.disjoint_left.mpr
  intro q qa qb
  obtain ⟨j,l,u⟩ := a q qa
  obtain ⟨k,r,v⟩ := b q qb
  have e := AtSite.unique pos u v
  subst k
  exact separate lo l r

end
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed
