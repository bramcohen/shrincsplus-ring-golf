import Uniform2754TransportTapePart
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Search Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 550
variable {K : Type} (a c : K → Accepted) (y : K × Coord → Label)
structure MatchSlots (a c : K → Accepted) : Prop where
  low : ∀ k, (c k).low = (a k).low
  sel : ∀ k, (c k).chosen = (a k).chosen
  loss : ∀ k, SameLoss (a k) (c k)
  leaf : ∀ k b p, p ∈ ((a k).low b).examined →
    ((a k).halves b).atDegree 0 p = ((c k).halves b).atDegree 0 p

variable (m : MatchSlots a c)
include m
theorem slot_q (k : K) (b l : Bool) (d : Fin 8) (i : Quarter)
    (hi : i ∈ side ((a k).low b) l) :
    value y (quarter a k b l d) (tok i) = value y (quarter c k b l d) (tok i) := by
  have hj : i ∈ side ((c k).low b) l := by rw [m.low]; exact hi
  rw [quarter_val _ _ _ _ _ _ hi,quarter_val _ _ _ _ _ _ hj,m.sel]
  have e := congrFun ((m.loss k).q b l d) i
  by_cases h : i = pick (pick (a k).chosen b) l
  · simp [Site.rename,h]
  · simp only [losses,Accepted.q,Chain.site,m.low,m.sel,List.mem_toFinset,hi,h,
      ne_eq,not_false_eq_true,and_self,if_true,Option.some.injEq] at e
    simp [Site.rename,h,e]

theorem slot_h (k : K) (b : Bool) (d : Fin 7) (i : Half)
    (hi : i ∈ ((a k).low b).examined) :
    value y (half a k b d) i = value y (half c k b d) i := by
  have hj : i ∈ ((c k).low b).examined := by rw [m.low]; exact hi
  rw [half_val _ _ _ _ _ hi,half_val _ _ _ _ _ hj,m.sel]
  have e := congrFun ((m.loss k).h b d) i
  by_cases h : i = pick (a k).chosen b
  · simp [Site.rename,h]
  · simp only [losses,Accepted.h,Chain.site,m.low,m.sel,List.mem_toFinset,hi,h,
      ne_eq,not_false_eq_true,and_self,if_true,Option.some.injEq] at e
    simp [Site.rename,h,e]

variable (w : Layout K) (s t : Setup K Tape)

theorem slot_addr : w.addr a = w.addr c := by
  funext j
  rcases j with ⟨k,⟨l,r,d⟩ | ⟨l,d⟩⟩ <;> simp only [addr,chosen,m.sel]

omit m in
theorem slot_batch (v : K → Winner) (e : MatchSlots (accepted v) c)
    (base : s.base y = t.base y) (k : K) {r : Read Half} (hr : r ∈ w.batch v k) :
    (w.build (accepted v) s).keys y r = (w.build c t).keys y r := by
  let f := accepted v
  change packet (s.base y) (w.operand f s y) r = packet (t.base y) (w.operand c t y) r
  rw [base]
  obtain ⟨p,hp,hr⟩ := List.mem_flatMap.mp hr
  cases p with
  | extend b l i =>
    have hi : i ∈ side ((f k).low b) l := ((v k).valid.ext b l i).mp hp
    rcases List.mem_cons.mp hr with rfl | hd
    · rfl
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hd
    simp only [read,packet,q_input,slot_q f c y e k b l _ i hi]
  | consume b i =>
    have hi : i ∈ ((f k).low b).examined := ((v k).valid.mid b i).mp hp
    rcases List.mem_cons.mp hr with rfl | hd
    · have l : i.1 ∈ side ((f k).low b) false := (f k).quarter_mem hi false
      have r : i.2 ∈ side ((f k).low b) true := (f k).quarter_mem hi true
      simp only [read,packet,c_input,slot_q f c y e k b false 0 i.1 l,slot_q f c y e k b true 0 i.2 r]
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hd
    simp only [read,packet,h_input,slot_h f c y e k b d i hi]
  | offer i =>
    rw [List.mem_singleton.mp hr]
    have hi : i ∈ (f k).top.examined := ((v k).valid.offers i).mp hp
    have l : i.1 ∈ ((f k).low false).examined := (f k).half_mem hi false
    have r : i.2 ∈ ((f k).low true).examined := (f k).half_mem hi true
    simp only [packet,operand,root_input,f,e.leaf k false _ l,e.leaf k true _ r]

#print axioms slot_batch
end
end Uniform2754.Menu.Transport.QueueSite.Layout
