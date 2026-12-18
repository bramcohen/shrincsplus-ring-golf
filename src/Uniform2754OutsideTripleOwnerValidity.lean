import Uniform2754OutsideTripleOwnerWeight
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Owner
open Finset Contacts Batch Tensor Function
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 23000
variable {k : Fin 3} {m n j : ℕ} {x y r : Ticket}

theorem bits (h : fixed k m x y) (low : m ≤ 44) (t : ℕ) (ht : m ≤ t) (up : t<46) :
    (Event.path k x).dir t = (Event.path k y).dir t := by
  by_cases early : t<44
  · exact h.2.1 ⟨t,early⟩ ht
  have eq : tag k x = tag k y := Prod.ext (later h _ low le_rfl) (congrArg (fun z => z.2.1) h.1)
  have same : Event.terminal k x = Event.terminal k y := by rw [←readTag,←readTag,eq]
  rcases (show t=44 ∨ t=45 by omega) with e|e
  · subst t; exact congrArg End.u same
  subst t; exact congrArg End.v same

theorem position46 (h : fixed k m x y) (low : m ≤ 44) (t : ℕ) (ht : m ≤ t) (up : t≤46) :
    (Event.path k x).site t = (Event.path k y).site t := by
  induction t,ht using Nat.le_induction with
  | base => exact h.2.2
  | succ t ht ih =>
    rw [Path.follows,Path.follows,ih (by omega),bits h low t ht (by omega)]

theorem sameValid {a d : Bucket n} (fix : ∀ i, fixed k m (a i) (d i)) (le : m ≤ j) (hi : j<44) :
    Event.valid k a r j ↔ Event.valid k d r j := by
  have site (i) (t : ℕ) (l : m≤t) (u : t≤46) :
      (Event.tapes k a).pos i t = (Event.tapes k d).pos i t :=
    position46 (fix i) (by omega) t l u
  have turn (i) (t : ℕ) (l : m≤t) (u : t<46) :
      (Event.tapes k a).dir i t = (Event.tapes k d).dir i t :=
    bits (fix i) (by omega) t l u
  have join (b t : ℕ) (l : m ≤ t) (u : t+b≤46) (z : Site) :
      Joined (Event.tapes k a) b t z ↔ Joined (Event.tapes k d) b t z := by
    induction b generalizing t z with
    | zero =>
      rw [Contacts.Joined,Contacts.Joined]
      apply exists_congr
      intro i
      rw [site i t l (by omega)]
    | succ b ih =>
      rw [Contacts.Joined,Contacts.Joined]
      refine forall_congr' fun f => or_congr (ih (t+1) (by omega) (by omega) _) ?_
      apply exists_congr
      intro i
      rw [site i t l (by omega),turn i t l (by omega)]
  refine or_congr (join (45-j) (j+1) (by omega) (by omega) _) ?_
  apply exists_congr
  intro i
  simp only [comp_apply,site i j le (by omega),turn i j le (by omega),Bridge.digits (fix i).1]

def suffix (k : Fin 3) (m : ℕ) (r : Ticket) (a : Bucket n) :=
  Masks.ind (∀ t, m ≤ t → t<44 → Event.valid k a r t)

theorem suffixStable (a : Bucket n) (i : Fin n) (x y : Ticket) (h : fixed k m x y) :
    suffix k m r (update a i x) = suffix k m r (update a i y) := by
  have all (l) : fixed k m (update a i x l) (update a i y l) := by
    by_cases e : l=i
    · subst l; simpa only [update_self] using h
    rw [update_of_ne e,update_of_ne e]
    exact ⟨rfl,fun _ _ => rfl,rfl⟩
  unfold suffix
  apply congrArg Masks.ind
  apply propext
  exact forall_congr' fun _ => imp_congr_right fun le => imp_congr_right fun hi =>
    sameValid all le hi

theorem kept {a : Bucket n} (h : deepAt j k n a r) : suffix k m r a = 1 :=
  if_pos fun t _ hi => h.1.1 t hi

#print axioms suffixStable
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Owner
