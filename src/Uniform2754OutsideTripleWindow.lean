import Uniform2754OutsideTripleRepairPivot
import Uniform2754OutsideTripleReturnSparse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window
open Finset Contacts Batch Function
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

def outside (k : Fin 3) (s : ℕ) (x y : Ticket) :=
  (draw k x).1.1 = (draw k y).1.1 ∧ (draw k x).2 = (draw k y).2 ∧
    (∀ i : Fin 44, (i.val < s ∨ s+22 ≤ i.val) →
      (draw k x).1.2 i = (draw k y).1.2 i)

def same (k : Fin 3) (s : ℕ) (x y : Ticket) :=
  outside k s x y ∧ (Event.path k x).site (s+22) = (Event.path k y).site (s+22)

variable {k : Fin 3} {s : ℕ} {x y z : Ticket}

theorem start (h : outside k s x y) (hs : s+22 ≤ 44) :
    (Event.path k x).site s = (Event.path k y).site s := by
  have bits : read (Event.path k x) 0 s = read (Event.path k y) 0 s := by
    funext i
    unfold read
    rw [zero_add]
    exact h.2.2 ⟨i.val,by omega⟩ (Or.inl i.isLt)
  have init : (Event.path k x).site 0 = (Event.path k y).site 0 :=
    by
      have e := congrArg Fin.val h.1
      exact Fin.ext e
  apply Fin.ext
  have a := position (Event.path k x) 0 s
  have b := position (Event.path k y) 0 s
  rw [zero_add,bits,init] at a
  rw [zero_add] at b
  exact a.trans b.symm

private theorem halfEq {a : ℕ} {p q : Path} (u : p.site a = q.site a)
    (v : p.site (a+11) = q.site (a+11)) :
    read p a 11 = read q a 11 := by
  have e := congrArg Fin.val v
  rw [position,position,u] at e
  apply faithful
  have l := small 11 (read p a 11)
  have r := small 11 (read q a 11)
  norm_num at l r e
  omega

theorem unique (h : same k s x z) (g : same k s y z) (hs : s+22 ≤ 44)
    (mid : (Event.path k x).site (s+11) = (Event.path k y).site (s+11)) : x=y := by
  have a := halfEq ((start h.1 hs).trans (start g.1 hs).symm) mid
  have b := halfEq mid (show (Event.path k x).site (s+11+11) = (Event.path k y).site (s+11+11)
    from h.2.trans g.2.symm)
  apply (draw k).injective
  refine Prod.ext (Prod.ext (h.1.1.trans g.1.1.symm) ?_) (h.1.2.1.trans g.1.2.1.symm)
  funext i
  by_cases o : i.val < s ∨ s+22 ≤ i.val
  · exact (h.1.2.2 i o).trans (g.1.2.2 i o).symm
  change (Event.path k x).dir i.val = (Event.path k y).dir i.val
  by_cases l : i.val < s+11
  · have d := congrFun a ⟨i.val-s,by omega⟩
    simpa only [read,show s+(i.val-s) = i.val by omega] using d
  have d := congrFun b ⟨i.val-(s+11),by omega⟩
  simpa only [read,show s+11+(i.val-(s+11)) = i.val by omega] using d

#print axioms unique
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window
