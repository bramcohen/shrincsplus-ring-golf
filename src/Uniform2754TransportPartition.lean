import Uniform2754TransportTapePart
import Uniform2754TransportQueueSiteInputs
import Uniform2754TransportEnvironment
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Search Finset
open scoped Classical
noncomputable section
set_option exponentiation.threshold 550
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
section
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

section
variable {K A : Type} [Fintype K] [DecidableEq K] (w : Layout K) (b : Base) (T U : Table)
    (d : Driver K A) {z : A} {n : ℕ} {out : Cursor K A} {choose : A → K → Half × Half}
    (g : w.Complete b T d z n out choose) (h : w.Complete b U d z n out choose)
    (again : List K) (fs : List (Visit w)) {x : K × Coord → Label}
theorem history_match (reads : w.Reads (w.menus b T d g) (w.summary b T d g again fs) x U) :
    MatchSlots (w.menus b T d g) (w.menus b U d h) := by
  refine ⟨fun k => (w.menu_low b U d h k).trans (w.menu_low b T d g k).symm,
    fun _ => rfl,w.history_losses b T U d g h again fs reads,?_⟩
  intro k l p hp
  exact (w.transformed_h _ _ x U reads k l p hp 0).symm

set_option linter.constructorNameAsVariable false in
theorem history_keys (hx : x ∈ box (w.build (w.menus b T d g) (w.summary b T d g again fs)).excluded)
    (obs : w.observes (w.menus b T d g) (w.summary b T d g again fs) x U)
    (m : MatchSlots (w.menus b T d g) (w.menus b U d h)) :
    w.TapeKeys (w.menus b T d g) (w.menus b U d h) (w.summary b T d g again fs)
      (w.summary b U d h again fs) (w.transcript b T (out:=out) again fs) := by
  let s := w.history b T d g again fs
  let win := w.projected_win b T d g
  intro y r hr
  rcases List.mem_append.mp (s.order.mem_iff.mp hr) with hi | hi
  · obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp hi
    exact slot_batch (w.menus b U d h) y w (w.summary b T d g again fs) (w.summary b U d h again fs) (w.winners T b _ win) m rfl k hk
  · obtain ⟨v,hv,hv'⟩ := List.mem_flatMap.mp hi
    have hm : v ∈ s.loss := hv
    change v ∈ fs.map _ at hv
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hv
    rw [f.exact_reads] at hv'
    have phys := Inputs.physical T U b w _ win s f hm (x:=x) hx obs r hv'
    obtain ⟨e,_,he⟩ := List.mem_flatMap.mp (List.mem_of_mem_take hv')
    rw [w.ext_key _ _ T b f.loc f.separate (fun _ => rfl) rfl y e he,
      w.ext_key _ _ U b f.loc f.separate (fun _ => rfl) rfl y e he]
    exact congrArg Fin.val phys.1.symm

#print axioms history_keys
end

section
variable {K A : Type} [Fintype K] [DecidableEq K] (w : Layout K) (b : Base) (T U : Table)
    (d : Driver K A) {z : A} {n : ℕ} {out : Cursor K A} {choose : A → K → Half × Half}
    (g : w.Complete b T d z n out choose) (h : w.Complete b U d z n out choose)
    (again : List K) (fs : List (Visit w)) {x : K × Coord → Label}
set_option linter.constructorNameAsVariable false in
theorem history_center (hx : x ∈ box (w.build (w.menus b T d g) (w.summary b T d g again fs)).excluded)
    (mem : U ∈ w.historyPart b T d g again fs x) :
    ∃ hc : w.Complete b U d z n out choose,
      (∀ y, w.historyPart b T d g again fs y = w.historyPart b U d hc again fs y) ∧
      w.historyEvent b T d g again fs = w.historyEvent b U d hc again fs := by
  have hh := (w.history_law b T d g again fs (x:=x) hx).2 U
  simp only [historyPart,part,mem_filter] at hh mem
  obtain ⟨hc,_,tape⟩ := hh mem
  refine ⟨hc,?_⟩
  let a := w.menus b T d g
  let c := w.menus b U d hc
  let s := w.summary b T d g again fs
  let t := w.summary b U d hc again fs
  let rs := w.transcript b T (out:=out) again fs
  have obs : w.observes a s x U := by
    exact mem.2
  have reads : w.Reads a s x U := by
    apply w.history_reads b T U d g again fs (x:=x)
    rw [historyPart,part,mem_filter]
    exact mem
  have m := w.history_match b T U d g hc again fs reads
  have ps : Plays s rs := ⟨rfl,rfl,rfl⟩
  have pt : Plays t rs := by
    change Plays t (w.transcript b T (out:=out) again fs)
    rw [←tape]
    exact ⟨rfl,rfl,rfl⟩
  have cover (j) : w.addr a j ∈ rs := by
    let q := w.history b T d g again fs
    exact q.order.mem_iff.mpr (w.covers_script _ _ _ _ (chosen_examined a j))
  have key := w.history_keys b T U d g hc again fs hx obs m
  have sel := w.history_selected b T U d g hc again fs reads
  have parts := w.tape_part a c s t rs ps pt key (slot_addr a c m w) cover hx sel U obs rfl
  refine ⟨parts,?_⟩
  change (box (w.build a s).excluded).biUnion (w.part a s) =
    (box (w.build c t).excluded).biUnion (w.part c t)
  have exc : (w.build a s).excluded = (w.build c t).excluded := fixed a m.loss
  rw [exc,funext parts]

#print axioms history_center
end

variable {K A : Type} [Fintype K] [DecidableEq K] (w : Layout K) (b : Base) (T U : Table)
    (d : Driver K A) {z : A} {n : ℕ} {out : Cursor K A} {choose : A → K → Half × Half}
    (g : w.Complete b T d z n out choose) (h : w.Complete b U d z n out choose)
    (again : List K) (fs : List (Visit w)) {x : K × Coord → Label}

set_option linter.constructorNameAsVariable false in
theorem self_member :
    T ∈ w.historyEvent b T d g again fs := by
  rw [historyEvent,event,mem_biUnion]
  refine ⟨_,admitted _,?_⟩
  simp only [part,mem_filter,mem_univ,true_and]
  exact w.observed_start T b _ (w.projected_win b T d g) (w.history b T d g again fs) (fallback T b)

set_option linter.constructorNameAsVariable false in
theorem member_center (mem : U ∈ w.historyEvent b T d g again fs) :
    ∃ hc : w.Complete b U d z n out choose,
      w.historyEvent b T d g again fs = w.historyEvent b U d hc again fs ∧
      (∀ y, w.historyPart b T d g again fs y = w.historyPart b U d hc again fs y) ∧
      (w.build (w.menus b T d g) (w.summary b T d g again fs)).excluded =
      (w.build (w.menus b U d hc) (w.summary b U d hc again fs)).excluded := by
  rw [historyEvent,event,mem_biUnion] at mem
  obtain ⟨y,hy,hu⟩ := mem
  have e := w.history_center b T U d g again fs (x:=y) hy
  rw [historyPart,part,mem_filter] at e
  rw [part,mem_filter] at hu
  obtain ⟨hc,hp,he⟩ := e hu
  refine ⟨hc,he,hp,?_⟩
  apply w.history_excluded b T U d g hc again fs (x:=y)
  rw [historyPart,part,mem_filter]
  exact hu

set_option linter.constructorNameAsVariable false in
theorem event_identical {V : Table} {other : Cursor K A}
    (hv : w.Complete b V d z n other choose)
    (u1 : U ∈ w.historyEvent b T d g again fs)
    (u2 : U ∈ w.historyEvent b V d hv again fs) :
    out = other ∧ w.historyEvent b T d g again fs = w.historyEvent b V d hv again fs ∧
    (∀ y, w.historyPart b T d g again fs y = w.historyPart b V d hv again fs y) ∧
    (w.build (w.menus b T d g) (w.summary b T d g again fs)).excluded =
      (w.build (w.menus b V d hv) (w.summary b V d hv again fs)).excluded := by
  obtain ⟨p,e,f,k⟩ := w.member_center b T U d g again fs u1
  obtain ⟨q,e',f',k'⟩ := w.member_center b V U d hv again fs u2
  have eq := Option.some.inj (p.run.symm.trans q.run)
  subst other
  exact ⟨rfl,e.trans e'.symm,fun y => (f y).trans (f' y).symm,k.trans k'.symm⟩

#print axioms self_member
#print axioms member_center
#print axioms event_identical
end
end Uniform2754.Menu.Transport.QueueSite.Layout
