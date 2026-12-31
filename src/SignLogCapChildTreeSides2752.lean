import SignLogCapChildTreeKit2752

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

variable {load : Inputs} {e : Atom ↪ Q}

theorem leftAt (load : Inputs) (lim : k ≤ 5) (hi : siteBlock k 2 ≤ 256)
    (small : siteBlock k 1 ≤ 256) :
    lhs (numberAt load k lim hi) = (subtreeAt load k 0 lim small).run := rfl

theorem rightAt (load : Inputs) (lim : k ≤ 5) (hi : siteBlock k 2 ≤ 256) :
    rhs (numberAt load k lim hi) = (subtreeAt load k 1 lim hi).run := by
  have start : siteBlock k 1 = siteBlock k 0 + 2^(k+2) := by simp [siteBlock]
  exact shiftStart start (subtreeAt load k 1 lim hi)

theorem sizes (h : Height) : h.count = 16 ∨ h.count = 32 ∨ h.count = 64 := by
  cases h <;> decide

def fixed (h : Height) (load : Inputs) (e : Atom ↪ Q) :=
  model h.count ((number (sizes h) load).trans e)

theorem firstIndex (h : Height) : Index h 2 (h.value.toNat-1) 0 :=
  ⟨by decide,by cases h <;> decide,by cases h <;> decide,by decide⟩

theorem secondIndex (h : Height) : Index h 3 (h.value.toNat-1) 1 :=
  ⟨by decide,by cases h <;> decide,by cases h <;> decide,by decide⟩


def view {s : Shape} (K : Kit RowLabel s labelDec) (p : K.Port ↪ Q) := (K.build p).tree

theorem viewEq {s : Shape} {a b : Kit RowLabel s labelDec} (eq : a = b)
    (p : a.Port ↪ Q) (q : b.Port ↪ Q) (same : HEq p q) :
    view a p = view b q := sameBuild eq p q same

theorem made (h : Height) (k : Nat) (e : Subtree k ↪ Q) :
    (make h k e).tree = view (repack h k) e := rfl

theorem modelLeft (u : Nat) (e : Ports u ↪ Q) :
    (model u e).left = view (ownerKit u) (lhs e) := rfl

theorem modelRight (u : Nat) (e : Ports u ↪ Q) :
    (model u e).right = view (ownerKit u) (rhs e) := rfl

theorem injectLeft {P : Type} (a : (P ⊕ P) ↪ Atom) (e : Atom ↪ Q) :
    (lhs a).trans e = lhs (a.trans e) := rfl

theorem injectRight {P : Type} (a : (P ⊕ P) ↪ Atom) (e : Atom ↪ Q) :
    (rhs a).trans e = rhs (a.trans e) := rfl

theorem numFour (load : Inputs) :
    number (sizes .four) load = numberAt load 3 (by decide) (by decide) := by
  rfl

theorem numFive (load : Inputs) :
    number (sizes .five) load = numberAt load 4 (by decide) (by decide) := by
  rfl

theorem numSix (load : Inputs) :
    number (sizes .six) load = numberAt load 5 (by decide) (by decide) := by
  rfl

theorem leftSide (h : Height) (load : Inputs) (e : Atom ↪ Q) :
    heap h load e 2 = (fixed h load e).left := by
  have r := firstIndex h
  rw [r.lookup,Index.node,Index.port,← leftAt load r.bound.1 (by unfold siteBlock; cases h <;> decide) r.bound.2,injectLeft,made,fixed,modelLeft]
  cases h with
  | four =>
    rw [numFour]
    exact viewEq fullFour _ _ (by rfl)
  | five =>
    rw [numFive]
    exact viewEq fullFive _ _ (by rfl)
  | six =>
    rw [numSix]
    exact viewEq fullSix _ _ (by rfl)

theorem rightSide (h : Height) (load : Inputs) (e : Atom ↪ Q) :
    heap h load e 3 = (fixed h load e).right := by
  have r := secondIndex h
  rw [r.lookup,Index.node,Index.port,← rightAt load r.bound.1 r.bound.2,injectRight,made,fixed,modelRight]
  cases h with
  | four =>
    rw [numFour]
    exact viewEq fullFour _ _ (by rfl)
  | five =>
    rw [numFive]
    exact viewEq fullFive _ _ (by rfl)
  | six =>
    rw [numSix]
    exact viewEq fullSix _ _ (by rfl)

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.FixedTree
end
