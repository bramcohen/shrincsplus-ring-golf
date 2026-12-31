import SignLogOwnerHeads2752
import SignLogCode2752

/-! Revised row constants for the three owner heights in the capped signer.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

def caps (h : Height) : List Nat := [0,12250,2640,1250] ++ (capacity h).drop 4

def rows (h : Height) : List Row :=
  match h.rows with
  | a::b::c::d::rest =>
      a :: ⟨b.setup.take 1 ++ [0x00060837,0xb4080813,0x0000c8b7,0xf6888893] ++
        b.setup.drop 5,false⟩ ::
      ⟨c.setup.take 1 ++ [0x00015837,0xa0080813,0x000038b7,0x94088893] ++
        c.setup.drop 5,false⟩ ::
      ⟨d.setup.take 1 ++ [0x0000a837,0xc4080813,0x000018b7,0x38888893] ++
        d.setup.drop 5,false⟩ :: rest
  | _ => []

def prologue : Code := setup.take 3 ++ [0x00119437,0xc3040413] ++ setup.drop 5

def call : Height → BitVec 32
  | .four => 0xc60fc0ef
  | .five => 0xc7dfb0ef
  | .six => 0xc18fb0ef

def finish (h : Height) : Code := h.finish.take 2 ++ [call h] ++ h.finish.drop 3

def strip (h : Height) : Code := prologue ++ (rowsCode (rows h) 1 ++ finish h)

theorem image_at (h : Height) : CodeAt SignerLog.image h.entry (strip h) := by
  cases h <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem heads_at : CodeAt SignerLog.image 0x3be8 LogHeads.code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem valid (h : Height) : rowsValid (rows h) 1 := by
  cases h <;> repeat' first | refine And.intro (by decide) ⟨⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩,?_⟩ | exact True.intro

theorem layout (h : Height) : Schedule (rows h) (caps h) 1 := by
  cases h <;> repeat' first | refine And.intro rfl ⟨rfl,rfl,?_⟩ | exact True.intro

theorem fields (h : Height) : SetupFields (rows h) (moduli h) := by
  cases h <;> repeat' first | refine And.intro (And.intro rfl ?_) ?_ | exact True.intro
  all_goals intro e; first | rfl | contradiction

theorem unchanged_cost (h : Height) : rowsCost (rows h) 1 = rowsCost h.rows 1 := by
  cases h <;> rfl

#print axioms image_at
#print axioms heads_at
#print axioms valid
#print axioms layout
#print axioms fields
#print axioms unchanged_cost
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
