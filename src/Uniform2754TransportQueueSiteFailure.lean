import Uniform2754TransportQueueSiteFallback
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Search Uniform2754.Calls
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 550

variable {K S : Type} (w : Layout K) (a : K → Accepted) (u : Setup K S)
  (T U : Table) (base : Base) (j : Location) (s : State)

def Full (j : Location) (s : State) := everywhere.issued j s

structure Transfer (T U : Table) (base : Base) (j : Location) (s : State) : Prop where
  step : ∀ r ∈ Full j s,
    let cell := (⟨packet base (fallback T base) r,
      by cases r <;> first | exact Wire.Ring.bound _ | exact Wire.Root.bound _⟩ : Cell)
    publicValue r (label (U cell)) = publicValue r (label (T cell))

theorem ext_slot (e : Event) {r} (h : r ∈ everywhere.expand j e) :
    addrSlot r = loc j := by
  cases e with
  | extend b c i =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact slot_read (.nonce j b c i)
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hm
    exact slot_read (.q j b c d i)
  | consume b p =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact slot_read (.pair j b p)
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hm
    exact slot_read (.h j b d p)
  | offer p =>
    rw [List.mem_singleton.mp h]
    rfl

theorem ext_key (out : w.outside j) (ub : ∀ x, u.base x = base)
    (uf : u.fallback = fallback T base) (x : K × Coord → Label)
    (e : Event) {r} (h : r ∈ everywhere.expand j e) :
    (w.build a u).keys x r = packet base (fallback T base) r := by
  change packet (u.base x) (w.operand a u x) r = _
  rw [ub]
  have op (p : Port Location) (eq : source p = j) :
      w.operand a u x (everywhere.field p) = fallback T base (everywhere.field p) :=
    (w.outside_operand a u T base uf x p (eq.symm ▸ out)).trans (fallback_port T base p).symm
  cases e with
  | extend b c i =>
    rcases List.mem_cons.mp h with rfl | hm
    · rfl
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hm
    have he := op (.q j b c d) rfl
    simp only [field] at he
    simp only [read,packet,he]
  | consume b p =>
    rcases List.mem_cons.mp h with rfl | hm
    · have he (c) := op (.pair j b c) rfl
      simp only [field] at he
      simp only [read,packet,he]
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hm
    have he := op (.h j b d) rfl
    simp only [field] at he
    simp only [read,packet,he]
  | offer p =>
    rw [List.mem_singleton.mp h]
    have he (b) := op (.top j b) rfl
    simp only [field] at he
    simp only [packet,he]

theorem transfer [Fintype K] [DecidableEq K] (out : w.outside j)
    (ub : ∀ x, u.base x = base) (uf : u.fallback = fallback T base)
    (sub : Full j s ⊆ w.requests a u (original (w.build a u)))
    {x : K × Coord → Label} (hx : x ∈ box (w.build a u).excluded)
    (orig : w.observes a u (original (w.build a u)) T) (obs : w.observes a u x U) :
    Transfer T U base j s := by
  constructor
  intro r hr cell
  have hr' := sub hr
  obtain ⟨e,_,hm⟩ := List.mem_flatMap.mp hr
  have e1 := w.outside_read a u T out (ext_slot j e hm) hr' hx orig obs
  have eq (z) : (w.build a u).cell z r = cell := Fin.ext (w.ext_key a u T base j out ub uf z e hm)
  unfold reducedAt at e1
  rw [eq,eq] at e1
  exact e1

namespace Transfer
variable {T U base j s} (h : Transfer T U base j s)
include h

theorem q {b c i} (hi : Event.extend b c i ∈ s.history) (d : ℕ) (hd : d ≤ 7) :
    (everywhere.qchain U base j b c).atDegree d i =
    (everywhere.qchain T base j b c).atDegree d i := by
  induction hd using Nat.decreasingInduction with
  | self =>
    exact h.step _ (List.mem_flatMap.mpr ⟨.extend b c i,hi,List.mem_cons_self⟩)
  | of_succ d hd ih =>
    rw [Chain.chain _ _ hd,Chain.chain _ _ hd,ih]
    let l : Fin 7 := ⟨d,hd⟩
    have e := h.step (everywhere.read (.q j b c l i))
      (List.mem_flatMap.mpr ⟨.extend b c i,hi,List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨l,by simp [down],rfl⟩)⟩)
    have eq := fallback_port T base (.q j b c l)
    simp only [field] at eq
    simp only [read,packet,eq] at e
    simp only [qchain,steps,dif_pos hd]
    exact e

theorem mid (v : s.Valid) {b p} (hp : Event.consume b p ∈ s.history)
    (d : ℕ) (hd : d ≤ 7) :
    (everywhere.hchain U base j b).atDegree d p =
    (everywhere.hchain T base j b).atDegree d p := by
  induction hd using Nat.decreasingInduction with
  | self =>
    have e := h.step (everywhere.read (.pair j b p))
      (List.mem_flatMap.mpr ⟨.consume b p,hp,List.mem_cons_self⟩)
    have eq (c) := fallback_port T base (.pair j b c)
    simp only [field] at eq
    simp only [read,packet,eq] at e
    have he (c) := h.q ((v.ext b c _).mpr (member (v.child b) ((v.mid b p).mp hp) c)) 0 (by decide)
    have hl := he false
    have hr := he true
    simp only [pick,ite_false,ite_true,Bool.false_eq_true] at hl hr
    simp only [Chain.atDegree,Nat.sub_self,Chain.applySteps,hchain] at *
    rw [hl,hr]
    exact e
  | of_succ d hd ih =>
    rw [Chain.chain _ _ hd,Chain.chain _ _ hd,ih]
    let l : Fin 7 := ⟨d,hd⟩
    have e := h.step (everywhere.read (.h j b l p))
      (List.mem_flatMap.mpr ⟨.consume b p,hp,List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨l,by simp [down],rfl⟩)⟩)
    have eq := fallback_port T base (.h j b l)
    simp only [field] at eq
    simp only [read,packet,eq] at e
    simp only [hchain,steps,dif_pos hd]
    exact e

def offerValue (T : Table) (base : Base) (j : Location) (p : Half × Half) :=
  let r := Wire.Root.mk j.1 j.2
    (encode ((everywhere.hchain T base j false).atDegree 0 p.1))
    (encode ((everywhere.hchain T base j true).atDegree 0 p.2))
  truncate (label (T ⟨r.packet,r.bound⟩))

theorem offer (v : s.Valid) {p} (hp : Event.offer p ∈ s.history) :
    offerValue U base j p = offerValue T base j p := by
  have e := h.step (.owner j.1 j.2 p.1 p.2)
    (List.mem_flatMap.mpr ⟨.offer p,hp,List.mem_singleton.mpr rfl⟩)
  have eq (b) : fallback T base (.top j.1 j.2 b) = operands T base (.top j b) :=
    fallback_port T base (.top j b)
  simp only [packet,eq] at e
  have he (b) := h.mid v ((v.mid b _).mpr (by
    rw [←v.linked b]
    exact member v.root ((v.offers p).mp hp) b)) 0 (by decide)
  have hl := he false
  have hr := he true
  simp only [pick,ite_false,ite_true,Bool.false_eq_true] at hl hr
  unfold offerValue
  rw [hl,hr]
  exact e

theorem clean_iff (z : State) (v : z.Valid) (sub : z.history ⊆ s.history) :
    (everywhere.chains T base j).Clean z ↔ (everywhere.chains U base j).Clean z := by
  have qeq (b c) : ((everywhere.chains T base j).q b c).scan [] (side (z.low b) c) = true ↔
      ((everywhere.chains U base j).q b c).scan [] (side (z.low b) c) = true := by
    rw [Chain.scan_iff _ _ _ (by simp), Chain.scan_iff _ _ _ (by simp)]
    have e : (side (z.low b) c).map ((everywhere.qchain U base j b c).atDegree 0) =
        (side (z.low b) c).map ((everywhere.qchain T base j b c).atDegree 0) :=
      List.map_congr_left (fun i hi => h.q (sub ((v.ext b c i).mpr hi)) 0 (by decide))
    simp only [chains,e]
  have heq (b) : ((everywhere.chains T base j).h b).scan [] (z.low b).examined = true ↔
      ((everywhere.chains U base j).h b).scan [] (z.low b).examined = true := by
    rw [Chain.scan_iff _ _ _ (by simp), Chain.scan_iff _ _ _ (by simp)]
    have e : (z.low b).examined.map ((everywhere.hchain U base j b).atDegree 0) =
        (z.low b).examined.map ((everywhere.hchain T base j b).atDegree 0) := by
      apply List.map_congr_left
      intro p hp
      have e1 := h.step
      have tr : Transfer T U base j z := by
        refine ⟨fun r hr => e1 _ ?_⟩
        obtain ⟨ev,hev,hh⟩ := List.mem_flatMap.mp hr
        exact List.mem_flatMap.mpr ⟨ev,sub hev,hh⟩
      exact tr.mid v ((v.mid b p).mpr hp) 0 (by decide)
    simp only [chains,e]
  exact ⟨fun g => ⟨fun b c => (qeq b c).mp (g.q b c),fun b => (heq b).mp (g.h b)⟩,
    fun g => ⟨fun b c => (qeq b c).mpr (g.q b c),fun b => (heq b).mpr (g.h b)⟩⟩

/-- Equality of duplicate decisions is sufficient, including the terminal failure. -/
theorem replay (stop other : State → Bool)
    (early : ∀ z : State, z.Valid → z.history ⊆ s.history → stop z = other z)
    (n : ℕ) (z : State) (v : z.Valid)
    (e : (everywhere.chains T base j).walk stop n z = s) :
    (everywhere.chains U base j).walk other n z = s := by
  induction n generalizing z with
  | zero => exact e
  | succ n ih =>
    have old := (everywhere.chains T base j).contains stop (n+1) z
    rw [e] at old
    rw [Chains.walk,early z v old] at e
    rw [Chains.walk]
    split at e
    · rename_i hs
      rw [if_pos hs]
      exact e
    · rename_i hs
      rw [if_neg hs]
      cases hn : z.next with
      | none => simpa only [hn] using e
      | some r =>
        simp only [hn] at e
        have vr := z.next_valid v hn
        have sub : (z.apply r).history ⊆ s.history := by
          rw [←e]
          split
          · exact Chains.contains _ _ _ _
          · exact List.Subset.refl _
        simp only [h.clean_iff _ vr sub] at e
        split at e
        · rename_i ok
          simp only [if_pos ok]
          exact ih _ vr e
        · rename_i no
          simp only [if_neg no]
          exact e
#print axioms replay
#print axioms offer
end Transfer
end
end Uniform2754.Menu.Transport.QueueSite.Layout
