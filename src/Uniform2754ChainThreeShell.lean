import Uniform2754ChainThreeCarrier
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 28000
set_option Elab.async false

open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Grant

variable {k : Fin 3} {n : ℕ} {j : Fin 44} {s : Fin 3}

def mix (j : Fin 44) (s : Fin 3) (p q : Tape k) : Tape k :=
  ((p.1.1,fun i => if i.val < j.val+1+Ordinary2754.Triple.near s then p.1.2 i else q.1.2 i),
    (fun b => if b.val < j.val/4 then p.2.1 b else q.2.1 b),q.2.2)

theorem mixTwice (j : Fin 44) (s : Fin 3) (p q : Tape k) :
    mix j s (mix j s p q) (mix j s q p) = p := by
  refine Prod.ext (Prod.ext rfl ?_) (Prod.ext ?_ rfl)
  · funext i; unfold mix; dsimp only; split <;> simp_all
  · funext i; unfold mix; dsimp only; split <;> simp_all

def redraw (j : Fin 44) (s : Fin 3) (x : Ticket) (z : Tape k) :=
  (draw k).symm (mix j s (draw k x) z)

theorem redrawSite (hj : j.val ≤ 27) (x : Ticket) (z : Tape k)
    (t : ℕ) (ht : t ≤ j.val+1+Ordinary2754.Triple.near s) :
    (Event.path k (redraw j s x z)).site t = (Event.path k x).site t := by
  have h : Ordinary2754.Triple.near s ≤ 1 := by unfold Ordinary2754.Triple.near;split <;> decide
  rw [←drawSite k _ t (by omega),redraw,Equiv.apply_symm_apply,←drawSite k x t (by omega)]
  induction t with
  | zero => rfl
  | succ t ih =>
    have dir : (routeOf k (mix j s (draw k x) z).1).dir t =
        (routeOf k (draw k x).1).dir t := by
      simp only [routeOf,mix,dif_pos (show t<44 by omega),if_pos (show t<j.val+1+Ordinary2754.Triple.near s by omega)]
    rw [Path.follows,Path.follows,ih (by omega),dir]

theorem redrawRank (x : Ticket) (z : Tape k) (t : ℕ) (ht : t/4 < j.val/4) :
    Event.digits (redraw j s x z) t = Event.digits x t := by
  let i : Fin 11 := ⟨t/4,by omega⟩
  change Paths.ordinary (draw k (redraw j s x z)).2.1 t = Paths.ordinary (draw k x).2.1 t
  rw [redraw,Equiv.apply_symm_apply,Paths.ordinaryAt _ _ i rfl,Paths.ordinaryAt _ _ i rfl]
  simp only [mix,if_pos (show i.val < j.val/4 from ht)]

theorem redrawInitial (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (a : Bucket n) (r : Ticket) (z : Tape k) (pin : pins j.val k a r (s,g)) :
    initial j s g k (Function.update a (g 2) (redraw j s (a (g 2)) z)) r := by
  let b := Function.update a (g 2) (redraw j s (a (g 2)) z)
  let v := fun l t => if t ≤ j.val then Event.digits (b l) t else Event.digits (a l) t
  have same (l : Fin n) (t : ℕ) (ht : t ≤ j.val+1) :
      (Event.tapes k b).pos l t = (Event.tapes k a).pos l t := by
    change (Event.path k (b l)).site t = (Event.path k (a l)).site t
    by_cases eq : l=g 2
    · subst l
      rw [show b (g 2) = redraw j s (a (g 2)) z from Function.update_self ..]
      exact redrawSite hj _ _ _ (by omega)
    rw [show b l = a l from Function.update_of_ne eq ..]
  have dir (l : Fin n) (t : ℕ) (ht : t ≤ j.val) :
      (Event.tapes k b).dir l t = (Event.tapes k a).dir l t := by
    have h := same l (t+1) (by omega)
    rw [Tapes.follows,Tapes.follows,same l t (by omega)] at h
    exact stepChoice h
  have rank : ∀ l t, l ∉ Set.range g ∨ t/4 ≠ j.val/4 → Event.digits (a l) t = v l t := by
    intro l t hyp
    unfold v
    split
    · by_cases eq : l=g 2
      · subst l
        have nh := hyp.resolve_left (not_not.mpr (show g 2 ∈ Set.range g from ⟨2,rfl⟩))
        rw [show b (g 2) = redraw j s (a (g 2)) z from Function.update_self ..]
        exact (redrawRank _ _ t (by omega)).symm
      rw [show b l = a l from Function.update_of_ne eq ..]
    rfl
  have fst := firstFree pin v rank
  have d (t : ℕ) (ht : t ≤ j.val) :
      Direct (Event.tapes k b) (Event.path k r) (Event.digits ∘ b) (Event.digits r) t ↔
      Direct (Event.tapes k a) (Event.path k r) v (Event.digits r) t := by
    simp only [Direct,Visited,GoodSend,fun l => same l (t+1) (by omega),
      fun l => same l t (by omega),fun l => dir l t ht,Function.comp_apply,v,if_pos ht]
  have im (t : ℕ) (ht : t ≤ j.val) :
      Immediate (Event.tapes k b) (Event.path k r) t ↔
      Immediate (Event.tapes k a) (Event.path k r) t := by
    simp only [Immediate,fun l => same l (t+1) (by omega)]
  refine ⟨⟨fst.1,mt (d _ le_rfl).mp fst.2.1,mt (im _ le_rfl).mp fst.2.2.1,?_⟩,?_,?_,?_⟩
  · intro t ht
    exact (fst.2.2.2 t ht).imp (d t ht.le).mpr (im t ht.le).mpr
  · simpa only [FrameOf.marker,Event.tapes,Function.update_of_ne
      (show g 0 ≠ g 2 from g.injective.ne (by decide))] using pin.2.1
  · simpa only [FrameOf.marker,Event.tapes,Function.update_of_ne
      (show g 1 ≠ g 2 from g.injective.ne (by decide))] using pin.2.2.1
  simpa only [FrameOf.marker,Event.tapes,Function.update_self,redrawSite hj _ _ _ le_rfl]
    using pin.2.2.2

#print axioms redrawInitial

theorem mixRoute (hj : j.val ≤ 27) (visit : Bool) (x y : Ticket) (u : Tape k) :
    mix j s (route (cut j s hj) k visit (x,y)).1 u = mix j s (draw k x) u := by
  let t := cut j s hj
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ rfl)
  · change (branch t visit (draw k x,draw k y)).1.1.1 = _
    unfold branch
    split <;> rfl
  · funext i
    by_cases h : i.val < j.val+1+Ordinary2754.Triple.near s
    · simp only [mix,if_pos h]
      have l : i < t := h
      change (flip t (branch t visit (draw k x,draw k y)).1).1.2 i = _
      simp only [flip,if_neg (ne_of_lt l),branch]
      split <;> simp [splice,not_lt.mpr l.le]
    simp only [mix,if_neg h]
  funext b
  by_cases h : b.val < j.val/4
  · simp only [mix,if_pos h]
    exact rank _ _ x y b (by change 4*b.val ≤ j.val+1+Ordinary2754.Triple.near s; omega)
  simp only [mix,if_neg h]

def swapPrefix (j : Fin 44) (s : Fin 3) (l : Fin n) (p : Bucket n × Tape k) :=
  (Function.update p.1 l ((draw k).symm (mix j s p.2 (draw k (p.1 l)))),
    mix j s (draw k (p.1 l)) p.2)

theorem swapPrefixInv (j : Fin 44) (s : Fin 3) (l : Fin n) :
    Function.Involutive (swapPrefix (k:=k) j s l) := by
  rintro ⟨a,z⟩
  simp only [swapPrefix,Function.update_self,Equiv.apply_symm_apply,mixTwice,
    Equiv.symm_apply_apply,Function.update_idem,Function.update_eq_self]

theorem initialRoute (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (a : Bucket n)
    (r x y : Ticket) (pin : pins j.val k (Function.update a (g 2) x) r (s,g)) :
    initial j s g k (swapPrefix j s (g 2) (a,routed j s hj k r x y)).1 r := by
  have h := redrawInitial hj g _ r (draw k (a (g 2))) pin
  simp only [redraw,Function.update_self,Function.update_idem] at h
  simp only [swapPrefix,routed,mixRoute]
  exact h

#print axioms initialRoute
#print axioms swapPrefixInv

end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
