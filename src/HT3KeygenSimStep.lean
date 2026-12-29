import HT3KeygenSimLeaf
import HT3LeafSimBody

/-! Discharge the single-leaf premise of the branchwise keygen walk. -/

namespace Alias29.U2752.Keygen.LeafSim

theorem leafStep : LeafStep := by
  intro s g j X entry hj table
  refine (leaf entry hj table).conseq le_rfl ?_
  rintro t lf c ⟨v,out,kept,frame,values,price⟩ _
  refine ⟨⟨?_,kept.trans out.regs (by decide) (by decide),frame,
    out.dst,out.leaf,out.withinGroup,values⟩,price⟩
  rw [out.pc,kept .x1 (by decide)]

#print axioms leafStep
end Alias29.U2752.Keygen.LeafSim
