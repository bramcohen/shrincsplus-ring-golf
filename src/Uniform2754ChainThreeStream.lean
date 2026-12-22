import Uniform2754ChainThreeFold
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


local notation "edge" => _root_.Short2755.Primary.RootGame.Alias29.step

theorem common (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (a : Bucket n)
    (r : Ticket) (z y : Tape k) (p : initial j s g k a r) :
    let t := cut j s hj
    let x := oldSlot j s hj r (a (g 2)) z y
    let d := Ordinary2754.Triple.near s
    ((Event.path k x).site (t.val+1) = center j s r z (d+1) ↔ inward j s hj r z) ∧
    (edge ((Event.path k x).site t.val) (!Event.turn x t.val) =
      edge (center j s r z d) (!centerBit j s r z d) ↔ ¬inward j s hj r z) := by
  let d := Ordinary2754.Triple.near s
  let t := cut j s hj
  let f := firstFrame k r j.val
  have ha : f.atSite d ((Event.path k (a (g 2))).site t.val) (1024 + size d) := p.2.2.2.2.2
  have en := childMatch f d _ _ ha (atNear j s r z d le_rfl)
  have eq : centerBit j s r z d = z.1.2 t := by
    have h : j.val+1+d < 44 := t.isLt
    rw [centerBit,if_neg (lt_irrefl d),dif_pos h]
    rfl
  dsimp only
  rw [Path.follows,center,oldStart hj r _ z y _ le_rfl]
  change (edge _ (Event.turn (oldSlot j s hj r (a (g 2)) z y) t.val) = _ ↔ _) ∧ _
  rw [oldTurn hj _ _ _ _ t le_rfl,if_pos rfl,eq,Bool.not_not]
  unfold inward
  change (edge _ (!(z.1.2 t)) = edge _ (z.1.2 t) ↔ (!(z.1.2 t)) = f.turnBit true) ∧
    (edge _ (z.1.2 t) = edge _ (!(z.1.2 t)) ↔ ¬(!(z.1.2 t)) = f.turnBit true)
  constructor
  · simpa only [Bool.not_not] using en (!(z.1.2 t))
  rw [en]
  cases z.1.2 t <;> cases f.turnBit true <;> decide

#print axioms common

def fromChild (t : Fin 44) (u : Site) (y : Tape k) : ℕ → Site
  | 0 => u
  | d+1 => edge (fromChild t u y d) (if h : t.val+1+d < 44 then y.1.2 ⟨_,h⟩ else false)

def outward (t : Fin 44) (x : Ticket) (r : Ticket) (j : Fin 44) (y : Tape k) :=
  fromChild t (edge ((Event.path k x).site t.val) ((firstFrame k r j.val).turnBit false)) y

/-- Positions relative to the first child after the shared endpoint. -/
def continuation (j : Fin 44) (s : Fin 3) (hj : j.val ≤ 27) (r x : Ticket) (z y : Tape k)
    (d : ℕ) :=
  if inward j s hj r z then center j s r z (Ordinary2754.Triple.near s+1+d)
  else outward (cut j s hj) x r j y d

theorem nextSite (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (a : Bucket n)
    (r : Ticket) (z y : Tape k) (p : initial j s g k a r) (d : ℕ)
    (hd : (cut j s hj).val+1+d ≤ 44) :
    (Event.path k (oldSlot j s hj r (a (g 2)) z y)).site ((cut j s hj).val+1+d) =
      continuation j s hj r (a (g 2)) z y d := by
  let t := cut j s hj
  let f := firstFrame k r j.val
  induction d with
  | zero =>
    unfold continuation
    split
    next yes => exact (common hj g a r z y p).1.mpr yes
    next no =>
      have e : (!z.1.2 t) = f.turnBit false := by
        change (!z.1.2 t) ≠ f.turnBit true at no
        cases h : z.1.2 t <;> cases u : f.reverse <;> simp [FrameOf.turnBit,h,u] at no ⊢
      rw [Nat.add_zero,Path.follows,oldStart hj r _ z y _ le_rfl]
      have turn := oldTurn (s:=s) hj r (a (g 2)) z y t le_rfl
      rw [if_pos rfl,e] at turn
      exact congrArg (edge _) turn
  | succ d ih =>
    have h : t.val+1+d < 44 := hd
    let i : Fin 44 := ⟨_,h⟩
    have hi : t < i := by change t.val < t.val+1+d; omega
    have e := oldTurn (s:=s) hj r (a (g 2)) z y i hi.le
    rw [if_neg (ne_of_gt hi)] at e
    rw [← Nat.add_assoc _ d 1,Path.follows,ih (by omega)]
    change edge _ (Event.turn _ i.val) = _
    rw [e]
    unfold continuation resume
    split
    next yes =>
      let m := Ordinary2754.Triple.near s
      have h' : j.val+1+(m+1+d) < 44 := by unfold t cut at h; dsimp at h; unfold m; omega
      rw [←Nat.add_assoc _ d 1,center,centerBit,if_neg (by omega),dif_pos h']
      congr 2
      apply congrArg (z.1.2)
      apply Fin.ext
      dsimp [i,t,cut,m]; omega
    next no =>
      unfold outward
      conv => rhs; rw [fromChild]
      rw [dif_pos h]

#print axioms nextSite

def attached (u : Site) (z : Tape k) : Contacts.End :=
  let c := z.2.2.1
  ⟨u,c.1,c.2.1,PhysicalRanks.word c.2.2.1⟩

theorem endSlot (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (a : Bucket n)
    (r : Ticket) (z y : Tape k) (p : initial j s g k a r) :
    Event.terminal k (oldSlot j s hj r (a (g 2)) z y) =
    attached (continuation j s hj r (a (g 2)) z y (43-(cut j s hj).val))
      (resume j s hj r z y) := by
  let t := cut j s hj
  let x := oldSlot j s hj r (a (g 2)) z y
  have eq : t.val+1+(43-t.val) = 44 := by have := t.isLt; omega
  have path := nextSite hj g a r z y p (43-t.val) eq.le
  rw [eq] at path
  change attached ((Event.path k x).site 44) (draw k x) = _
  rw [path]
  unfold attached
  rw [show (draw k x).2.2.1 = _ from oldColumn (s:=s) hj r (a (g 2)) z y]

theorem activeDigit (hj : j.val ≤ 27) (r x : Ticket) (z y : Tape k) (d : ℕ)
    (lo : j.val ≤ d) (hi : d < 44) :
    Event.digits (oldSlot j s hj r x z y) d =
      if (cut j s hj).val < 4*(d/4) then Paths.ordinary (resume j s hj r z y).2.1 d
      else Paths.ordinary z.2.1 d := by
  change Paths.ordinary (draw k (oldSlot j s hj r x z y)).2.1 d = _
  let i : Fin 11 := ⟨d/4,by omega⟩
  simp only [Paths.ordinaryAt _ d i rfl,oldWord hj r x z y i (show j.val/4 ≤ d/4 by omega)]
  dsimp only [i]
  split <;> rfl

#print axioms endSlot
#print axioms activeDigit

/-- Only the observations read by Joined, GoodSend and Guard. -/
structure Stream where
  pos : ℕ → Site
  dir : ℕ → Bool
  rank : ℕ → ℕ
  last : Contacts.End

def actualStream (k : Fin 3) (x : Ticket) : Stream :=
  ⟨(Event.path k x).site,Event.turn x,Event.digits x,Event.terminal k x⟩

def Stream.agrees (v : Stream) (k : Fin 3) (j : Fin 44) (x : Ticket) :=
  (∀ d, j.val < d → d ≤ 46 → (Event.path k x).site d = v.pos d) ∧
  (∀ d, j.val < d → d < 46 → Event.turn x d = v.dir d) ∧
  (∀ d, j.val < d → d < 44 → Event.digits x d = v.rank d) ∧
  Event.terminal k x = v.last

def link (v : Fin n → Stream) : ℕ → ℕ → Site → Prop
  | 0,d,u => ∃ i,(v i).pos d = u
  | m+1,d,u => ∀ b, link v m (d+1) (edge u b) ∨ ∃ i,
      edge ((v i).pos d) (!(v i).dir d) = edge u b

def tailEvent (j : Fin 44) (k : Fin 3) (r : Ticket) (v : Fin n → Stream) :=
  (∀ d, j.val < d → d < 44 →
    let u := Sibling (Event.path k r) d
    link v (45-d) (d+1) u ∨ ∃ i, edge ((v i).pos d) (!(v i).dir d) = u ∧
      Event.digits r d ≤ (v i).rank d) ∧ Guard (fun i => (v i).last) (Event.terminal k r)

theorem linkEq {v : Fin n → Stream} {a : Bucket n}
    (h : ∀ i, (v i).agrees k j (a i)) (m d : ℕ) (u : Site)
    (lo : j.val < d) (hi : m+d ≤ 46) :
    Joined (Event.tapes k a) m d u ↔ link v m d u := by
  induction m generalizing d u with
  | zero =>
    simp only [Contacts.Joined,Visited,Event.tapes,link,fun i => (h i).1 d lo (by omega)]
  | succ m ih =>
    simp only [Contacts.Joined,link,fun w => ih (d+1) w (by omega) (by omega)]
    simp only [Sent,Event.tapes,fun i => (h i).1 d lo (by omega),
      fun i => (h i).2.1 d lo (by omega)]

theorem tailEq {v : Fin n → Stream} {a : Bucket n}
    (r : Ticket) (h : ∀ i, (v i).agrees k j (a i)) :
    Reentry.Uniform2754.HighSource.suffix k n r j.val a ↔ tailEvent j k r v := by
  unfold Reentry.Uniform2754.HighSource.suffix tailEvent
  apply and_congr
  · refine forall_congr' fun d => imp_congr_right fun lo => imp_congr_right fun hi => ?_
    rw [Event.valid,Contacts.Valid,linkEq h (45-d) (d+1) _ (by omega) (by omega)]
    simp only [Contacts.GoodSend,
      Event.tapes,Function.comp_apply,fun i => (h i).1 d lo (by omega),
      fun i => (h i).2.1 d lo (by omega),fun i => (h i).2.2.1 d lo hi]
  have e : Event.terminal k ∘ a = fun i => (v i).last := funext fun i => (h i).2.2.2
  rw [e]

#print axioms linkEq
#print axioms tailEq

def extendSite (v : Contacts.End) (d : ℕ) :=
  if d = 45 then edge v.x v.u else edge (edge v.x v.u) v.v

/-- Keep the real prefix, reuse the rank word across the cut, then read
positions and terminal data from the selected continuation. -/
def shifted (j : Fin 44) (s : Fin 3) (hj : j.val ≤ 27) (r x : Ticket) (z y : Tape k) :
    Stream :=
  let t := cut j s hj
  let w := resume j s hj r z y
  let c := continuation j s hj r x z y
  let v := attached (c (43-t.val)) w
  ⟨fun d => if d ≤ t.val then (Event.path k x).site d
    else if d ≤ 44 then c (d-(t.val+1)) else extendSite v d,
   fun d => if d < t.val then Event.turn x d else if h : d < 44 then
      if d = t.val then !(z.1.2 ⟨d,h⟩) else w.1.2 ⟨d,h⟩
    else if d = 44 then v.u else v.v,
   fun d => if t.val < 4*(d/4) then Paths.ordinary w.2.1 d else Paths.ordinary z.2.1 d,
   v⟩

theorem shiftedOk (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (a : Bucket n)
    (r : Ticket) (z y : Tape k) (p : initial j s g k a r) :
    (shifted j s hj r (a (g 2)) z y).agrees k j
      (oldSlot j s hj r (a (g 2)) z y) := by
  let t := cut j s hj
  let x := a (g 2)
  let o := oldSlot j s hj r x z y
  have en := endSlot hj g a r z y p
  refine ⟨?_,?_,fun d lo hi => activeDigit hj r x z y d lo.le hi,en⟩
  · intro d lo hi
    simp only [shifted]
    split
    next h => exact oldStart hj r x z y d h
    next h =>
      split
      next l =>
        have e : t.val+1+(d-(t.val+1)) = d := by unfold t;omega
        have q := nextSite hj g a r z y p (d-(t.val+1)) (e.le.trans l)
        rw [e] at q
        exact q
      next l =>
        rw [←en]
        rcases (show d=45 ∨ d=46 by omega) with rfl|rfl <;> rfl
  intro d lo hi
  simp only [shifted]
  split
  next h =>
    let i : Fin 44 := ⟨d,by omega⟩
    have l : i < cut j s hj := h
    change (draw k o).1.2 i = (draw k x).1.2 i
    unfold o oldSlot
    simp only [Equiv.apply_symm_apply,splice,flip,mix,if_neg (not_lt.mpr l.le),
      if_neg (ne_of_lt l),if_pos (show i.val < j.val+1+Ordinary2754.Triple.near s from h)]
  next h =>
    split
    next h' =>
      have l := oldTurn (s:=s) hj r x z y ⟨d,h'⟩ (not_lt.mp h)
      simpa only [Fin.ext_iff] using l
    next h' =>
      rw [←en]
      rcases (show d=44 ∨ d=45 by omega) with rfl|rfl <;> rfl

#print axioms shiftedOk

def renewed (j : Fin 44) (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (a : Bucket n) (r : Ticket) (z y : Tape k) :=
  Function.update (actualStream k ∘ a) (g 2) (shifted j s hj r (a (g 2)) z y)

theorem substituted (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (a : Bucket n)
    (r : Ticket) (z y : Tape k) (p : initial j s g k a r) :
    Reentry.Uniform2754.HighSource.suffix k n r j.val
      (Function.update a (g 2) (oldSlot j s hj r (a (g 2)) z y)) ↔
      tailEvent j k r (renewed j s hj g a r z y) := by
  apply tailEq
  intro i
  by_cases h : i = g 2
  · subst i
    rw [renewed,Function.update_self,Function.update_self]
    exact shiftedOk hj g a r z y p
  rw [renewed,Function.update_of_ne h,Function.update_of_ne h]
  exact ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,rfl⟩

theorem dormantUnused (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (a : Bucket n)
    (r : Ticket) (z y : Tape k) (yes : inward j s hj r z) :
    renewed j s hj g a r z y = renewed j s hj g a r z z := by
  simp only [renewed,shifted,resume,continuation,if_pos yes]

/-- Only the outward branch needs an average over a dormant tape. -/
def serviceFee (j : Fin 44) (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (a : Bucket n) (r : Ticket) (z : Tape k) :=
  let x := (relativeDraw j hj s k).symm (r,z)
  let due := fun y => Masks.ind (tailEvent j k x.1 (renewed j s hj g a x.1 x.2 y))
  weighted j g a x.1 z * (if inward j s hj x.1 x.2 then due x.2 else avg due)

theorem serviceEq (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (a : Bucket n)
    (r : Ticket) (z : Tape k) (p : initial j s g k a r) :
    conditionalFee j hj s g a r z = serviceFee j s hj g a r z := by
  let x := (relativeDraw j hj s k).symm (r,z)
  have q : initial j s g k a x.1 := (priorDraw hj g a r z).mpr p
  simp only [conditionalFee,serviceFee]
  apply congrArg (weighted j g a x.1 z * ·)
  split
  next yes =>
    let : Nonempty (Tape k) := ⟨z⟩
    rw [← avgConst (A:=Tape k) (Masks.ind (tailEvent j k x.1 (renewed j s hj g a x.1 x.2 x.2)))]
    apply congrArg avg
    funext y
    rw [substituted hj g a x.1 x.2 y q,dormantUnused hj g a x.1 x.2 y yes]
  apply congrArg avg
  funext y
  rw [substituted hj g a x.1 x.2 y q]

#print axioms substituted
#print axioms dormantUnused
#print axioms serviceEq

theorem estimateEq (i : Fin 25) (hj : j.val ≤ 27) (s : Fin 3) :
    estimate i j k hj s =
      Load.unitCap k * avg (fun r => avg (fun a =>
        Masks.ind (initial j s (roles i) k a r) *
          avg (serviceFee (k:=k) j s hj (roles i) a r))) := by
  unfold estimate
  apply congrArg (Load.unitCap k * ·)
  apply congrArg avg
  funext r
  apply congrArg avg
  funext a
  by_cases h : initial j s (roles i) k a r
  · rw [show conditionalFee (k:=k) j hj s (roles i) a r =
      serviceFee j s hj (roles i) a r from funext fun z => serviceEq hj _ a r z h]
  simp [Masks.ind,h]

#print axioms estimateEq

end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
