import Uniform2754ChainLateProofGraph
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.H2
set_option maxHeartbeats 14000000
set_option maxRecDepth 24000
set_option Elab.async false
def data : ℕ → List Node
  | 0 => [⟨2,4,0x0,0x1⟩,
    ⟨3,4,0x0,0x1⟩,
    ⟨2,3,0x2000,0x10000000000000000000000000000⟩,
    ⟨0,2,0x4000,0x100000000000000000000000000010000000000000000000000000000⟩,
    ⟨1,3,0x2001,0x20000000000000000000000000000⟩,
    ⟨0,1,0x8000,0x200000000000000000000000000000000000000000000000000000000⟩,
    ⟨-1,0,0xa003,0x3000000000000000000000000000100000000000000000000000000000000000000000000000000000000⟩]
  | _ => []
def table (j : ℕ) := (data (j/16))[j%16]?.getD (⟨0,0,0,0⟩ : Node)
theorem checked : ∀ i : Fin 7, check 2 table i.val = true := by decide +kernel
theorem result : packed 2 (-1) 0 31 = 0x3000000000000000000000000000100000000000000000000000000000000000000000000000000000000 := by
  exact (sound (by decide) checked 6 (by decide)).symm
#print axioms result
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.H2
