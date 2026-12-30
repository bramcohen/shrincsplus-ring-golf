import ReaderMenuFields2752

/-! See ReaderMenuLabels2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Reveal.Opening (Row)
open Signer.MenuChain (load)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

def bitIndex (b : Bool) : Fin 2 := ⟨b.toNat,by cases b <;> decide⟩

def HalfCells {h : Height} (L : Finset (Slot h)) (o : ℕ) (P : Bool → Word) :=
  ∀ b, ∃ u : Fin h.count, ∃ k : Fin 25, u.val = o ∧ halfSlot u (bitIndex b) k ∈ L ∧
    P b = addrOf (halfSlot u (bitIndex b) k)

def belowHalf (s : MachineState) (P : Bool → Word) (b : Bool) :=
  Row.quarter.child s (P b)

structure Levels (q : Hash) (H : Word) (o : ℕ) (a s : MachineState) (P : Bool → Word) : Prop where
  upper : ∀ b : Bool, Loaded q H (Alias29.U2752.Signer.MenuMiss.parent o b.toNat) (Alias29.U2752.Signer.MenuMiss.degree a 0) 0 s (P b)
    (load s (belowHalf s P b false)) (load s (belowHalf s P b true))
  lower : ∀ b c : Bool, ∃ n : Fin 5,
    let ptr := belowHalf s P b c
    let R := Alias29.U2752.Signer.MenuMiss.row o b.toNat c.toNat
    Loaded q H (Alias29.U2752.Signer.MenuMiss.serial o b.toNat c.toNat) (Alias29.U2752.Signer.MenuMiss.degree a 1) n.val s ptr
      (load a R) (load a (R+32)) ∧ (s.getWord32 (ptr+48)).toNat = n.val

variable {h : Height} {L : Finset (Slot h)} {q : Hash} {p : Place} {H : Word}
  {a s : MachineState} {o : ℕ} {P : Bool → Word}

theorem History.levels (hist : History q p a L s) (tag : Chain.Header p H)
    (cells : HalfCells L o P) : Levels q H o a s P := by
  constructor
  · intro b
    obtain ⟨u,k,owner,mem,eq⟩ := cells b
    obtain ⟨l,r,_,_,upper,left,right⟩ := hist.halfRead tag mem
    unfold belowHalf
    rw [← owner,eq,left,right]
    exact upper
  · intro b c
    obtain ⟨u,k,owner,mem,eq⟩ := cells b
    obtain ⟨l,r,hl,hr,_,left,right⟩ := hist.halfRead tag mem
    dsimp only [belowHalf]
    rw [← owner,eq]
    cases c
    · rw [left]
      exact ⟨l,hist.quarterRead tag hl⟩
    · rw [right]
      exact ⟨r,hist.quarterRead tag hr⟩

#print axioms bitIndex
#print axioms HalfCells
#print axioms belowHalf
#print axioms History.levels
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
