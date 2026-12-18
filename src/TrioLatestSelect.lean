import TrioLatestAtom
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio.Joint (wire Wire)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 9000

namespace Window.Latest
variable {q : ℕ} (D : Finset (Fin q)) (B : Fin q → Path)
def agree (t : ℕ) := ∃ a, ∀ i : D, coord (wire (B i)) t = a
def legal (k : ℕ × ℕ × ℕ) := 7 ≤ k.1 ∧ k.1+11 ≤ k.2.1 ∧ k.2.1+11 ≤ k.2.2 ∧ k.2.2≤43 ∧
  agree D B k.1 ∧ agree D B k.2.1 ∧ agree D B k.2.2

theorem existsLegal (h : marked D B) : ∃ k, legal D B k := by
  obtain ⟨g,j,m⟩ := h
  have a (i : D) : triple g.val (wire (B i))=j.1 := by
    have h := (mem_filter.mp (m i.property)).2
    unfold indicatorOf at h
    split at h
    · rename_i e
      exact congrArg Prod.fst e
    simp at h
  refine ⟨(checkpoints g.val,midPoint g.val,latePoint g.val),?_,?_,?_,g.property,?_,?_,?_⟩
  · exact Nat.le_add_right _ _
  · exact Nat.le_add_right _ _
  · exact Nat.le_add_right _ _
  · exact ⟨j.1.1,fun i => congrArg Prod.fst (a i)⟩
  · exact ⟨j.1.2.1,fun i => congrArg (fun z => z.2.1) (a i)⟩
  · exact ⟨j.1.2.2,fun i => congrArg (fun z => z.2.2) (a i)⟩

theorem finalThree (h : marked D B) :
    ∃ a b c, legal D B (a,b,c) ∧
      (a+11<b → ¬agree D B (a+1)) ∧ (b+11<c → ¬agree D B (b+1)) ∧
      (c<43 → ¬agree D B (c+1)) := by
  let S := ((range 44) ×ˢ (range 44) ×ˢ (range 44)).filter (legal D B)
  have mem (k) (hk : legal D B k) : k ∈ S := by
    apply mem_filter.mpr
    refine ⟨?_,hk⟩
    simp only [mem_product,mem_range]
    unfold legal at hk
    omega
  obtain ⟨k,hk⟩ := existsLegal D B h
  obtain ⟨⟨a,b,c⟩,hs,top⟩ := exists_max_image S (fun z => z.1+z.2.1+z.2.2) ⟨k,mem k hk⟩
  have e := (mem_filter.mp hs).2
  refine ⟨a,b,c,e,?_,?_,?_⟩
  all_goals
    simp only [legal] at e
    intro l bad
  · have z := top _ (mem (a+1,b,c) ⟨by dsimp;omega,by dsimp;omega,e.2.2.1,e.2.2.2.1,bad,e.2.2.2.2.2⟩)
    dsimp at z
    omega
  · have z := top _ (mem (a,b+1,c) ⟨e.1,by dsimp;omega,by dsimp;omega,e.2.2.2.1,e.2.2.2.2.1,bad,e.2.2.2.2.2.2⟩)
    dsimp at z
    omega
  · have z := top _ (mem (a,b,c+1) ⟨e.1,e.2.1,by dsimp;omega,by dsimp;omega,e.2.2.2.2.1,e.2.2.2.2.2.1,bad⟩)
    dsimp at z
    omega

theorem patternExists (hD : D.card=4) (t n : ℕ) (ht : t<44) (e : agree D B t)
    (h : n>0 → ¬agree D B (t+1)) :
    ∃ w : Row D n, n>0 → ∀ i : D, outgoing (wire (B i)) t = w.val i := by
  by_cases z : n=0
  · exact ⟨⟨fun _ => 0,by simp [patterns,z]⟩,fun p => by omega⟩
  let w (i : D) := outgoing (wire (B i)) t
  have ne (v : Fin 2) : w ≠ (fun _ => v) := by
    intro eq
    obtain ⟨j,hj⟩ := card_pos.mp (show 0<D.card by omega)
    obtain ⟨a,ha⟩ := e
    apply h (by omega)
    refine ⟨coord (wire (B j)) (t+1),fun i => advance _ _ _ ht ((ha i).trans (ha ⟨j,hj⟩).symm) ?_⟩
    exact (congrFun eq i).trans (congrFun eq ⟨j,hj⟩).symm
  exact ⟨⟨w,by simp [patterns,z,ne]⟩,fun _ _ => rfl⟩

theorem obtainTicket (hD : D.card=4) (h : marked D B) :
    ∃ g : Valid, ∃ j : Ticket D g.val, accepts D g.val j B := by
  obtain ⟨a,b,c,l,f,g,h⟩ := finalThree D B h
  simp only [legal] at l
  obtain ⟨l1,l2,l3,l4,p,q',r⟩ := l
  let k : Gaps := (⟨a-7,by omega⟩,⟨b-a-11,by omega⟩,⟨c-b-11,by omega⟩)
  have x : checkpoints k=a := by simp [checkpoints,k];omega
  have y : midPoint k=b := by rw [midPoint,x];simp [k];omega
  have z : latePoint k=c := by rw [latePoint,y];simp [k];omega
  have v : validGap k := by rw [validGap,z];omega
  obtain ⟨u,hu⟩ := patternExists D B hD a k.2.1.val (by omega) p (fun t => f (by dsimp [k] at t;omega))
  obtain ⟨w,hw⟩ := patternExists D B hD b k.2.2.val (by omega) q' (fun t => g (by dsimp [k] at t;omega))
  obtain ⟨s,hs⟩ := patternExists D B hD c (slack k) (by omega) r (fun t => h (by rw [slack,z] at t;omega))
  obtain ⟨x',a'⟩ := p
  obtain ⟨y',b'⟩ := q'
  obtain ⟨z',c'⟩ := r
  refine ⟨⟨k,v⟩,((x',y',z'),u,w,s),fun i => ?_⟩
  simp only [pass,fitsTicket,triple,x,y,z,a' i,b' i,c' i]
  exact ⟨True.intro,fun t => hu t i,fun t => hw t i,fun t => hs t i⟩

#print axioms obtainTicket
end Window.Latest
end
end Short2755.Primary.TrioCross
