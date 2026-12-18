import Alias29ColumnChosen
namespace Alias29.Shortage
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 7500
namespace Replay
variable {I J : Type} [DecidableEq I]

theorem perm (side : Top.Side I) (xs : List I) (nd : xs.Nodup)
    (full : (side.forced xs.length).Nodup)
    (sub : ∀ i ∈ xs, i ∈ side.forced xs.length)
    (inc : ∀ i ∈ side.candidates xs.length, i ∈ side.forced xs.length) :
    (Top.complete side xs).Perm (side.forced xs.length) := by
  apply List.perm_ext_iff_of_nodup (addUnique xs (side.forced xs.length ++ side.candidates xs.length) nd) full |>.mpr
  intro i
  rw [Top.add_mem,List.mem_append]
  exact ⟨fun h => h.elim (sub i) (fun u => u.elim id (inc i)),fun h => .inr (.inl h)⟩

theorem filtered (side : Top.Side I) (eq : I → I → Bool) (xs : List I)
    (p : (Top.complete side xs).Perm (side.forced xs.length)) :
    Top.batch side eq xs = (side.candidates xs.length).filter fun i =>
      ((side.forced xs.length).filter (eq i)).length == 1 := by
  unfold Top.batch
  dsimp only
  apply congrArg (fun f => List.filter f (side.candidates xs.length))
  funext i
  rw [(p.filter (eq i)).length_eq]

theorem right (side : Top.Side Top.Right) (xs : List Top.Right)
    (unique : ∀ r ∈ side.candidates xs.length, xs.count r ≤ 1) :
    Top.batch side (· == ·) xs = side.candidates xs.length := by
  apply List.filter_eq_self.mpr
  intro r hr
  exact (List.mem_filter.mp (rightKeep side xs r hr (unique r hr))).2
#print axioms right
#print axioms perm
end Replay
end
end Alias29.Shortage
