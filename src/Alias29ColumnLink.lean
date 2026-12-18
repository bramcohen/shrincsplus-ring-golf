import Alias29ColumnOffered
import Alias29ColumnFailure
namespace Alias29.Shortage
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Short2755.Primary.RootGame.Alias29.Column
noncomputable section
open scoped Classical
set_option maxHeartbeats 550000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000
variable {J : Type} [DecidableEq J]

theorem noNewDuplicate (old more : List Top.Right) (r : Top.Right) (ok : old.count r ≤ 1) :
    (Top.add old more).count r ≤ 1 := by
  induction more generalizing old with
  | nil => exact ok
  | cons y ys ih =>
    change (Top.add (if y ∈ old then old else old ++ [y]) ys).count r ≤ 1
    apply ih
    split
    · exact ok
    next ne =>
      by_cases e : y = r
      · subst y
        simp [List.count_eq_zero_of_not_mem ne]
      simp [e,ok]

theorem rightKeep (side : Top.Side Top.Right) (seen : List Top.Right) (r : Top.Right)
    (mem : r ∈ side.candidates seen.length) (ok : seen.count r ≤ 1) :
    r ∈ Top.batch side (· == ·) seen := by
  have p := List.count_pos_iff.mpr (Top.lookup_exists side seen mem)
  have l : (Top.complete side seen).count r ≤ 1 := noNewDuplicate _ _ _ ok
  have c : (Top.complete side seen).count r = 1 := by omega
  rw [List.count_eq_countP,List.countP_eq_length_filter] at c
  refine List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr ?_⟩
  change ((Top.complete side seen).filter (fun x => r == x)).length = 1
  rw [show (fun a => r == a) = (fun a => a == r) from by funext a; exact BEq.comm]
  exact c

/-- Supply already screened right candidates, since right labels are fixed.
A warm twin is harmless if it is absent from those candidates. -/
def Sources (p : Top.Plan J) (z : J → Ans) : ∀ s, Orc Node Ans s → Prop
  | tip _, _ => True
  | join b _ l r, o =>
    b = 19 ∧ ∀ xs ys, Top.fill (view (map decode z)) p.fuel p.left.warm p.right.warm [] [] =
        .fallback xs ys →
      Nonempty (Access l o.1 p.left xs z) ∧
      ∀ v ∈ luv merkleNodeOf rsd r o.2, ∃ y ∈ p.right.candidates ys.length,
        y.val = v.toNat ∧ ys.count y ≤ 1

theorem presented (p : Top.Plan J) (z : J → Ans) (s : Shp) (o : Orc Node Ans s)
    (h : Sources p z s o) (pair : Node × Node) (m : pair ∈ offered s o) :
    Presented p (view (map decode z)) pair.1 pair.2 := by
  cases s with
  | tip _ => simp [offered] at m
  | join b n l r =>
    rw [Sources] at h
    obtain ⟨rfl,h⟩ := h
    rw [offered,mem_prs] at m
    refine ⟨?_⟩
    intro xs ys e
    obtain ⟨⟨a⟩,right⟩ := h xs ys e
    obtain ⟨i,hi,v⟩ := a.read _ m.1
    obtain ⟨j,hj,w,c⟩ := right _ m.2.1
    have eq : rsd 19 pair.1 = rsd 19 pair.2 := of_decide_eq_true m.2.2
    exact ⟨i,hi,j,rightKeep _ _ _ hj c,v,w,congrArg Fin.val eq⟩
#print axioms presented
end
end Alias29.Shortage

namespace Short2755.Primary.RootGame.Alias29.External.Experiment
open _root_.Alias29.Shortage ShrincsGolf
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 16000

theorem Search.linked {D : Finset Query} (a : Search D)
    (src : ∀ z v y, Sources (a.plan z) v (tr 3) (a.tape z v y)) : a.Linked :=
  fun z v y => presented (a.plan z) v (tr 3) (a.tape z v y) (src z v y)
#print axioms Search.linked
end
end Short2755.Primary.RootGame.Alias29.External.Experiment
