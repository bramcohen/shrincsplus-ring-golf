import SignLogCapChildTreeStep2752

/-! See docs/reduction/SignLogCapChildFixedTree2752.md. -/
noncomputable section
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.FixedTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.GiveUp.LogRows.Orders (TreeModel)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel
open Alias29.Shortage (Ans)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (joinHeader joinValue tipValue)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

variable {h : Height} {i j k x : Nat} {Q : Type}

variable {load : Inputs} {e : Atom ↪ Q} {g : Hash} {entry : MachineState} {z : Q → Ans}

def tipTree (h : Height) (load : Inputs) (e : Atom ↪ Q) (x : Nat) (hx : x < 64) :=
  ((tip (halves h) (tips h)).build ((tipAt load x hx).run.trans e)).tree

def Tips [DecidableEq Q] (h : Height) (load : Inputs) (e : Atom ↪ Q)
    (g : Hash) (entry : MachineState) (z : Q → Ans) :=
  ∀ x, x < h.count → ∀ hx : x < 64, ∀ xs : List RowLabel,
    (tipTree h load e x hx).evalPhys z = some xs → ∀ n (live : n < xs.length),
      tipValue g entry x (selectByte entry n 0) (selectByte entry n 1) = xs[n]

theorem leafIndex (lo : h.count ≤ j) (hi : j < 2*h.count) :
    Index h j 0 (j-h.count) := by
  have width : 2 ≤ h.count := by cases h <;> decide
  have d : j.log2 = h.value.toNat := by
    rw [Nat.log2_eq_iff (by omega)]
    exact ⟨lo,by rw [pow_succ,Nat.mul_comm]; exact hi⟩
  refine ⟨by omega,hi,by omega,?_⟩
  rw [d]
  unfold Height.count at lo ⊢
  omega

theorem leaf (lo : h.count ≤ j) (hi : j < 2*h.count) (hx : j-h.count < 64) :
    heap h load e j = tipTree h load e (j-h.count) hx := by
  have r := leafIndex lo hi
  rw [r.lookup,Index.node,Index.port,expandTip load hx]
  rfl

theorem rows [DecidableEq Q] (joins : Merges h e g (entry.getMem 4320) z)
    (tipsOK : Tips h load e g entry z) :
    RowModel h g entry (entry.getMem 4320) (heap h load e) z := by
  refine ⟨fun _ lo hi => inner joins lo hi,?_,?_⟩
  · intro j lo hi
    rw [(leafIndex lo hi).lookup,tipCap lo hi,Index.node,make_zero]
  · intro j lo hi
    have width : h.count ≤ 64 := by cases h <;> decide
    have hx : j-h.count < 64 := by omega
    rw [leaf lo hi hx]
    exact tipsOK _ (by omega) hx

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.FixedTree
end
