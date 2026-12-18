import Uniform2754TransportBottomDriverInstalled
namespace Uniform2754.Compiler
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport (Table original admitted box)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000

variable {K A B : Type} (w : Layout K) (a c : K → Accepted)
    (u : Setup K A) (v : Setup K B) (m : MatchSlots a c)

include m
theorem examined_same (o : Output K) : examined a o ↔ examined c o := by
  cases o <;> simp only [examined,m.low]

theorem chosen_same : chosen a = chosen c := by
  funext j
  rcases j with ⟨k,⟨l,r,d⟩|⟨l,d⟩⟩ <;> simp only [chosen,m.sel]

theorem mid_keys (y : K × Coord → Label) (o : Output K) (seen : examined a o) (mid : middle o) :
    (w.build a u).keys y (w.read o) = (w.build c v).keys y (w.read o) := by
  change Menu.Transport.packet _ (w.operand a u y) _ = Menu.Transport.packet _ (w.operand c v y) _
  cases o with
  | nonce => contradiction
  | q k l r d i => simp only [Layout.read,Menu.Transport.packet,q_input,slot_q a c y m k l r _ i seen]
  | h k l d i => simp only [Layout.read,Menu.Transport.packet,h_input,slot_h a c y m k l d i seen]
  | pair k l p =>
    have left : p.1 ∈ side ((a k).low l) false := (a k).quarter_mem seen false
    have right : p.2 ∈ side ((a k).low l) true := (a k).quarter_mem seen true
    simp only [Layout.read,Menu.Transport.packet,c_input,slot_q a c y m k l false 0 p.1 left,
      slot_q a c y m k l true 0 p.2 right]

theorem same_loss (o : Output K) (seen : examined a o) (mid : middle o)
    (lost : ¬∃ j, chosen a j = o) : saved a o = saved c o := by
  cases o with
  | nonce => contradiction
  | q k l r d i =>
    have ne : i ≠ pick (pick (a k).chosen l) r := by
      intro e
      exact lost ⟨(k,.inl (l,r,⟨d.val,by omega⟩)),by simp [chosen,d.isLt,e]⟩
    have e := congrFun ((m.loss k).q l r ⟨d.val,by omega⟩) i
    change i ∈ side ((a k).low l) r at seen
    simp only [losses,Accepted.q,Menu.Transport.Chain.site,m.low,m.sel,List.mem_toFinset,
      seen,ne,ne_eq,not_false_eq_true,and_self,if_true,Option.some.injEq] at e
    exact e
  | h k l d i =>
    by_cases z : d.val = 0
    · simp only [saved,z]
      exact m.leaf k l i seen
    let n : Fin 7 := ⟨d.val-1,by omega⟩
    have plus : n.val+1 = d.val := by simp [n]; omega
    have ne : i ≠ pick (a k).chosen l := by
      intro e
      apply lost
      refine ⟨(k,.inr (l,n)),?_⟩
      simp [chosen,plus,d.isLt,e]
    have e := congrFun ((m.loss k).h l n) i
    change i ∈ ((a k).low l).examined at seen
    simp only [losses,Accepted.h,Menu.Transport.Chain.site,m.low,m.sel,List.mem_toFinset,
      seen,ne,ne_eq,not_false_eq_true,and_self,if_true,Option.some.injEq,plus] at e
    exact e
  | pair k l i =>
    have ne : i ≠ pick (a k).chosen l := by
      intro e
      exact lost ⟨(k,.inr (l,6)),by simp [chosen,e]⟩
    have e := congrFun ((m.loss k).h l 6) i
    change i ∈ ((a k).low l).examined at seen
    simp only [losses,Accepted.h,Menu.Transport.Chain.site,m.low,m.sel,List.mem_toFinset,
      seen,ne,ne_eq,not_false_eq_true,and_self,if_true,Option.some.injEq] at e
    exact e

theorem supply_same (y : View (K × Coord)) (o : Output K) (seen : examined a o) (mid : middle o) :
    supplied a y o = supplied c y o := by
  unfold supplied
  rw [← chosen_same a c m]
  split
  · rfl
  exact same_loss a c m o seen mid (by assumption)

#print axioms mid_keys
#print axioms supply_same
end
end Uniform2754.Compiler
