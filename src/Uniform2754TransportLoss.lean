import Uniform2754TransportQueueSiteBaseHistory
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Search Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
set_option exponentiation.threshold 550
variable {K A : Type} [Fintype K] [DecidableEq K] (w : Layout K) (b : Base) (T U : Table)
    (d : Driver K A) {z : A} {n : ℕ} {out : Cursor K A} {choose : A → K → Half × Half}
    (g : w.Complete b T d z n out choose) (h : w.Complete b U d z n out choose)
    (again : List K) (fs : List (Visit w)) {x : K × Coord → Label}

omit [Fintype K] in
theorem menu_low (k : K) : (w.menus b T d g k).low = (out.queues k).low :=
  congrArg State.low (w.projected b T d g k)

set_option linter.constructorNameAsVariable false in
theorem history_reads (mem : U ∈ w.historyPart b T d g again fs x) :
    w.Reads (w.menus b T d g) (w.summary b T d g again fs) x U := by
  rw [historyPart,part,mem_filter] at mem
  exact w.observed_reads T b _ (w.projected_win b T d g) (w.history b T d g again fs)
    (fallback T b) (x:=x) (U:=U) mem.2

set_option linter.constructorNameAsVariable false in
theorem history_losses (reads : w.Reads (w.menus b T d g) (w.summary b T d g again fs) x U) (k : K) :
    SameLoss (w.menus b T d g k) (w.menus b U d h k) := by
  have e := (w.menu_low b U d h k).trans (w.menu_low b T d g k).symm
  have sel : (w.menus b U d h k).chosen = (w.menus b T d g k).chosen := rfl
  constructor
  · intro l c j
    funext i
    simp only [losses,Accepted.q,Chain.site,e,sel, List.mem_toFinset]
    split
    · rename_i hi
      have r := w.transformed_q _ _ x U reads k l c i hi.1 j
      rw [quarter_val _ _ _ _ _ _ hi.1,Site.rename,if_neg hi.2] at r
      exact congrArg some r.symm
    · rfl
  · intro l j
    funext i
    simp only [losses,Accepted.h,Chain.site,e,sel,List.mem_toFinset]
    split
    · rename_i hi
      have r := w.transformed_h _ _ x U reads k l i hi.1 ⟨j.val+1,by omega⟩
      simp only [halfAt,Nat.zero_lt_succ,dif_pos,Nat.add_sub_cancel,Fin.eta] at r
      rw [half_val _ _ _ _ _ hi.1,Site.rename,if_neg hi.2] at r
      exact congrArg some r.symm
    · rfl

set_option linter.constructorNameAsVariable false in
theorem history_excluded (mem : U ∈ w.historyPart b T d g again fs x) :
    (w.build (w.menus b T d g) (w.summary b T d g again fs)).excluded =
    (w.build (w.menus b U d h) (w.summary b U d h again fs)).excluded := by
  apply fixed (w.menus b T d g) (a':=w.menus b U d h)
  apply w.history_losses b T U d g h again fs (x:=x)
  apply w.history_reads b T U d g again fs (x:=x)
  rw [historyPart,part,mem_filter] at mem ⊢
  exact mem

theorem history_selected (reads : w.Reads (w.menus b T d g) (w.summary b T d g again fs) x U) :
    original (w.build (w.menus b U d h) (w.summary b U d h again fs)) = x := by
  let a := w.menus b T d g
  funext j
  rcases j with ⟨k,⟨l,c,i⟩ | ⟨l,i⟩⟩
  · have hi := (a k).quarter_mem ((a k).half_mem (a k).win l) c
    have r := w.transformed_q _ _ x U reads k l c _ hi i
    rw [quarter_val _ _ _ _ _ _ hi,Site.rename,if_pos rfl] at r
    exact r
  · have hi := (a k).half_mem (a k).win l
    have r := w.transformed_h _ _ x U reads k l _ hi ⟨i.val+1,by omega⟩
    simp only [halfAt,Nat.zero_lt_succ,dif_pos,Nat.add_sub_cancel,Fin.eta] at r
    rw [half_val _ _ _ _ _ hi,Site.rename,if_pos rfl] at r
    exact r

#print axioms history_selected
#print axioms history_excluded
end
end Uniform2754.Menu.Transport.QueueSite.Layout
