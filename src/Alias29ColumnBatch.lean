import Alias29ColumnReplay
namespace Alias29.Shortage.Replay
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 10000

theorem decode_iff (x y : Ans) :
    decode x = decode y ↔ merkleNodeOf x = merkleNodeOf y := by
  constructor
  · intro e
    exact same_right (congrArg (fun a => (⟨number a,(components a).1⟩ : Top.Right)) e)
  · intro e
    have eq : number (decode x) = number (decode y) := by rw [Short2755.Primary.RootGame.Alias29.Column.num,Short2755.Primary.RootGame.Alias29.Column.num,e]
    apply Prod.ext
    · apply Fin.ext
      rw [←(components _).2.1,←(components (decode y)).2.1,eq]
    · apply Fin.ext
      rw [←(components _).2.2,←(components (decode y)).2.2,eq]

theorem mapCount {I X : Type} [DecidableEq X] (f : I → X)
    (b : I → I → Bool) (e : ∀ i j, b i j = decide (f i = f j)) (book : List I) (i : I) :
    (book.filter (b i)).length = (book.map f).count (f i) := by
  rw [List.count_eq_countP,List.countP_eq_length_filter,List.filter_map,List.length_map]
  have eq : b i = ((fun x => x == f i) ∘ f) := by
    funext j
    rw [e,Bool.eq_iff_iff]
    simp only [Function.comp_apply,decide_eq_true_eq,beq_iff_eq]
    exact eq_comm
  rw [eq]

def val (z : Sites → Ans) (i : Sites) := merkleNodeOf (z i)
theorem fromReplay (side : Top.Side Sites) (z : Sites → Ans) (xs : List Sites)
    (p : (Top.complete side xs).Perm (side.forced xs.length)) :
    (Top.batch side (view (map decode z)).equal xs).map (val z) =
      lon ((side.forced xs.length).map (val z)) ((side.candidates xs.length).map (val z)) := by
  have e (i j : Sites) : (view (map decode z)).equal i j = decide (val z i = val z j) := by
    change decide (decode (z i) = decode (z j)) = _
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    exact decode_iff _ _
  rw [filtered _ _ _ p,lon,List.filter_map]
  simp only [Function.comp,mapCount (val z) _ e]
  rfl
#print axioms fromReplay
end
end Alias29.Shortage.Replay
