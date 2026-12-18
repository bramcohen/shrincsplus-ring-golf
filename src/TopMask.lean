import LaneKey
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
attribute [local instance] records population
open _root_.Short2755.Primary.Trio.Joint (offset)
attribute [local irreducible] edge
variable (x : Phys)

theorem noTop (v : Path) (s : ℕ) (hs : s<2) (h : triggered x v s) : False := by
  by_cases a : active x v 0
  · by_cases k : s=0
    · exact h.2 (k.symm ▸ a)
    have b := (recentQuiet _ _ 0 s (by omega) (by omega) (startUsed _ _ 0 (by decide) a) h (by omega)).1
    omega
  rw [active,if_pos (by decide : 0<14),sameParent,show offset 0=0 from rfl,sameZero] at a
  rcases h.1 with ⟨n,m,u⟩ | c
  · have l : offset (s+1) ≤ 7 := by interval_cases s <;> decide
    exact quietTop v (liftPath x) (m.2.1.trans_le l) a u
  · omega

theorem emptyTop {q : ℕ} (v : Fin q → Path) (s : ℕ) (hs : s<2) : R x v s=∅ := by
  apply eq_empty_of_forall_notMem
  intro j h
  obtain ⟨m,a⟩ := mem_sdiff.mp h
  exact noTop x (v j) s hs ⟨(mem_filter.mp m).2,fun z => a (mem_filter.mpr ⟨mem_univ _,z⟩)⟩

#print axioms emptyTop
end
end Short2755.Primary.Trio.Track.Block
