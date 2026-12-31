import SignLogCapTwoBanks2752

/-! See docs/reduction/SignLogCapBankFreeze2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree)
open Signer.Scan.PathWire (owner profile)
open Signer.Scan.OwnerPath (top)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
open Append (Chain pointer)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

variable {P A : Word → Prop} {s t : MachineState} {q d x : Word} {ws : List Word}
    {j : Nat} {xs : List RowLabel}

theorem preserveChain (chain : Chain s q ws d) (first : pointer t q = pointer s q)
    (links : ∀ w ∈ ws, pointer t (w+28) = pointer s (w+28)) : Chain t q ws d := by
  induction chain with
  | nil valid zero => exact .nil valid (first.trans zero)
  | cons valid read node _ ih =>
    exact .cons valid (first.trans read) node
      (ih (links _ (List.mem_cons_self ..)) (fun w hw => links w (List.mem_cons_of_mem _ hw)))

theorem preserveLabels (rel : List.Forall₂ (Record s) ws xs)
    (frame : TreeFrame A s t) (old : ∀ w ∈ ws, A w) :
    List.Forall₂ (Record t) ws xs := by
  induction rel with
  | nil => exact .nil
  | cons data _ ih =>
    have a := old _ (List.mem_cons_self ..)
    refine .cons ?_ (ih fun w hw => old w (List.mem_cons_of_mem _ hw))
    unfold Record
    rw [frame.first _ a,frame.second _ a]
    exact data

theorem Allocated.weaken (a : Allocated A s j x) (sub : ∀ w, A w → P w) :
    Allocated P s j x := by
  induction j generalizing x with
  | zero => exact sub x a
  | succ j ih =>
    rw [Allocated] at a ⊢
    exact ⟨sub x a.1,ih a.2.1,ih a.2.2⟩

variable {l : Tree} {p : Place} {b : Bool} {base : Word} {ps : Fin 128 → List Word}
    {ends : Fin 128 → Word}

theorem Planted.freeze (bank : Planted P l p s b xs base ps ends)
    (frame : TreeFrame A s t) (sub : ∀ w, A w → P w)
    (trees : ∀ i, ∀ w ∈ ps i, Allocated A s (top (Signer.Scan.PathWire.owner (profile p))) w)
    (ptr : pointer t ((Site.owner l).childFrame b+8) = pointer s ((Site.owner l).childFrame b+8))
    (heads : ∀ i, pointer t (head base i) = pointer s (head base i))
    (links : ∀ i, ∀ w ∈ ps i, pointer t (w+28) = pointer s (w+28)) :
    Planted P l p t b xs base ps ends := by
  refine ⟨ptr.trans bank.ptr,⟨⟨?_,bank.bank.dir.apart⟩,bank.bank.high,bank.bank.room⟩,?_,bank.cells⟩
  · intro i
    have data := bank.bank.dir.contents i
    exact ⟨preserveChain data.chain (heads i) (links i),
      preserveLabels data.labels frame (fun w hw => (trees i w hw).root)⟩
  · intro i w hw
    obtain ⟨tree,area⟩ := frame.move (bank.trees i w hw).1 (trees i w hw)
    exact ⟨tree,area.weaken sub⟩

end Alias29.U2752.LogHeads.Bucket.Site
