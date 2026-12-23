import Uniform2754ChainThreeLaunch
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 28000
set_option Elab.async false

open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
namespace Grant

variable {k : Fin 3} {n : ℕ} {j : Fin 44} {s : Fin 3}


/-- Resample the endpoint after its prescribed site. Its send rank in the
current word is free because it is too far away to supply a prefix send. -/
theorem shortInitial (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (a : Bucket n) (r : Ticket) (y : Tape k) (pin : initial j s g k a r) :
    initial j s g k (Function.update a (g 2) (redraw j s (a (g 2)) y)) r := by
  let b := Function.update a (g 2) (redraw j s (a (g 2)) y)
  have same (l : Fin n) (d : ℕ) (hi : d ≤ j.val+1) :
      (Event.tapes k b).pos l d = (Event.tapes k a).pos l d := by
    change (Event.path k (b l)).site d = (Event.path k (a l)).site d
    by_cases e : l = g 2
    · subst l
      rw [show b (g 2) = _ from Function.update_self ..]
      exact redrawSite hj _ _ d (by omega)
    rw [show b l = a l from Function.update_of_ne e ..]
  have dir (l : Fin n) (d : ℕ) (hi : d ≤ j.val) :
      (Event.tapes k b).dir l d = (Event.tapes k a).dir l d := by
    have e := same l (d+1) (by omega)
    rw [Tapes.follows,Tapes.follows,same l d (by omega)] at e
    exact stepChoice e
  have rank (l : Fin n) (d : ℕ) (hi : d ≤ j.val)
      (hit : _root_.Short2755.Primary.RootGame.Alias29.step
        ((Event.tapes k a).pos l d) (!(Event.tapes k a).dir l d) = Sibling (Event.path k r) d) :
      Event.digits (b l) d = Event.digits (a l) d := by
    by_cases e : l = g 2
    · subst l
      by_cases h : d/4 < j.val/4
      · rw [show b (g 2) = _ from Function.update_self ..]
        exact redrawRank _ _ d h
      let q := Ordinary2754.Triple.near s
      have small : q ≤ 1 := by unfold q Ordinary2754.Triple.near;split <;> decide
      let c := Event.path k (a (g 2))
      have pp : Pair (c.site d) (Sibling (Event.path k r) d) := by
        rw [←hit]
        change Pair (c.site d) (_root_.Short2755.Primary.RootGame.Alias29.step
          (c.site d) (!(c.dir d)))
        cases !(c.dir d) <;> simp [Pair]
      have near : Return.closeTo (c.site (d+1)) ((Event.path k r).site (d+1)) 2 := by
        rw [Path.follows,Path.follows]
        exact Return.nearOther (Return.nearChild (Return.samePoint _) _ _) pp _
      have z := Return.nearPath near (j.val+1+q-(d+1))
      rw [Nat.add_sub_of_le (by omega : d+1 ≤ j.val+1+q)] at z
      have lim := size_mono (by omega : j.val+1+q-(d+1) ≤ 8)
      change size (j.val+1+q-(d+1)) ≤ 256 at lim
      have m : Partial.markAt c (Event.path k r) j.val q (size q) := pin.2.2.2
      exact (OrbitLimits.Suffix.AnyCut.Forest.Physical.away m (by omega) (by omega) z).elim
    rw [show b l = a l from Function.update_of_ne e ..]
  have direct (d : ℕ) (hi : d ≤ j.val) :
      Direct (Event.tapes k b) (Event.path k r) (Event.digits ∘ b) (Event.digits r) d ↔
      Direct (Event.tapes k a) (Event.path k r) (Event.digits ∘ a) (Event.digits r) d := by
    simp only [Direct,Visited,GoodSend,fun l => same l (d+1) (by omega),
      fun l => same l d (by omega),fun l => dir l d hi,Function.comp_apply]
    apply or_congr_right
    apply exists_congr
    intro i
    exact and_congr_right fun send => by rw [rank i d hi send]
  have im (t : ℕ) (ht : t ≤ j.val) :
      Immediate (Event.tapes k b) (Event.path k r) t ↔
      Immediate (Event.tapes k a) (Event.path k r) t := by
    simp only [Immediate,fun l => same l (t+1) (by omega)]
  have fst := pin.1
  refine ⟨⟨fst.1,mt (direct _ le_rfl).mp fst.2.1,mt (im _ le_rfl).mp fst.2.2.1,?_⟩,?_,?_,?_⟩
  · intro t ht
    exact (fst.2.2.2 t ht).imp (direct t ht.le).mpr (im t ht.le).mpr
  · simpa only [FrameOf.marker,Event.tapes,Function.update_of_ne
      (show g 0 ≠ g 2 from g.injective.ne (by decide))] using pin.2.1
  · simpa only [FrameOf.marker,Event.tapes,Function.update_of_ne
      (show g 1 ≠ g 2 from g.injective.ne (by decide))] using pin.2.2.1
  simpa only [FrameOf.marker,Event.tapes,Function.update_self,redrawSite hj _ _ _ le_rfl]
    using pin.2.2.2

#print axioms shortInitial

def setTurn (t : Fin 44) (v : Bool) (y : Tape k) : Tape k :=
  ((y.1.1,fun i => if i=t then v else y.1.2 i),y.2)

def routedSpare (j : Fin 44) (s : Fin 3) (hj : j.val ≤ 27)
    (r x : Ticket) (y : Tape k) :=
  redraw j s x (setTurn (cut j s hj) ((firstFrame k r j.val).turnBit false) y)

theorem sameSpare (hj : j.val ≤ 27) (r x : Ticket) (y : Tape k) :
    (dormant j s hj r x y).agrees k j (routedSpare j s hj r x y) := by
  let u := dormant j s hj r x y
  let t := cut j s hj
  let o := routedSpare j s hj r x y
  let p := launch j x u y
  have e : (draw k o).1 = (draw k p).1 := by
    unfold o routedSpare redraw p launch
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    refine Prod.ext rfl ?_
    funext i
    change (if i.val < t.val then Event.turn x i.val else
      if i = t then (firstFrame k r j.val).turnBit false else y.1.2 i) =
      if i.val ≤ j.val then Event.turn x i.val else u.dir i.val
    have l : j.val < t.val := by unfold t cut;dsimp;omega
    by_cases lo : i.val ≤ j.val
    · rw [if_pos (lt_of_le_of_lt lo l),if_pos lo]
    rw [if_neg lo]
    change _ = if i.val ≤ t.val then
      (if i.val < t.val then Event.turn x i.val else (firstFrame k r j.val).turnBit false)
      else if h : i.val < 44 then y.1.2 ⟨i.val,h⟩ else _
    rcases lt_trichotomy i.val t.val with b|b|b
    · rw [if_pos b,if_pos b.le,if_pos b]
    · have a : i=t := Fin.ext b
      subst i
      simp
    rw [if_neg (not_lt.mpr b.le),if_neg (ne_of_gt (show t < i from b)),
      if_neg (not_le.mpr b),dif_pos i.isLt]
  have col : (draw k o).2.2.1 = (draw k p).2.2.1 := by
    unfold o routedSpare redraw p launch
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    rfl
  have full : Event.terminal k o = Event.terminal k p := by
    change attached ((Event.path k o).site 44) (draw k o) =
      attached ((Event.path k p).site 44) (draw k p)
    rw [←drawSite k o _ le_rfl,←drawSite k p _ le_rfl,e]
    simp only [attached,col]
  have h := dormantOk hj s r x y
  have late : Event.terminal k o = u.last := full.trans h.2.2.2
  refine ⟨?_,?_,?_,late⟩
  · intro d lo hi
    refine Eq.trans ?_ (h.1 d lo hi)
    change (Event.path k o).site d = (Event.path k p).site d
    by_cases early : d ≤ 44
    · rw [←drawSite k o d early,←drawSite k p d early,e]
    have ex := congrArg (fun a => extendSite a d) full
    rcases (show d=45 ∨ d=46 by omega) with rfl|rfl <;> exact ex
  · intro d lo hi
    refine Eq.trans ?_ (h.2.1 d lo hi)
    by_cases early : d < 44
    · exact congrArg (fun a => a.2 ⟨d,early⟩) e
    rcases (show d=44 ∨ d=45 by omega) with rfl|rfl
    · exact congrArg Contacts.End.u full
    exact congrArg Contacts.End.v full
  intro d lo hi
  change Paths.ordinary (draw k o).2.1 d = Paths.ordinary y.2.1 d
  unfold o routedSpare redraw
  simp only [Equiv.apply_symm_apply,Paths.ordinary,mix,setTurn,dif_pos (show d/4 < 11 by omega),
    if_neg (show ¬d/4 < j.val/4 by omega)]

#print axioms sameSpare

def pushed (j : Fin 44) (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (a : Bucket n) (r : Ticket) (y : Tape k) :=
  Function.update a (g 2) (routedSpare j s hj r (a (g 2)) y)

def added (j : Fin 44) (s : Fin 3) (hj : j.val ≤ 27) (a : Bucket n)
    (r : Ticket) (z : Tape k) : Bucket (n+1) :=
  Fin.cons (launch j r (carrier j s hj r z) z) a

theorem pushedEq (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (a : Bucket n)
    (r : Ticket) (z y : Tape k) :
    Reentry.Uniform2754.HighSource.suffix k (n+1) r j.val (augmented j s hj g a r z y) ↔
      Reentry.Uniform2754.HighSource.suffix k (n+1) r j.val (added j s hj (pushed j s hj g a r y) r z) := by
  refine (projected hj g a r z y).trans (tailEq r ?_).symm
  intro i
  refine Fin.cases ?_ (fun l => ?_) i
  · exact carrierOk hj s r z
  by_cases e : l = g 2
  · subst l
    simp only [double,added,pushed,Fin.cons_succ,Function.update_self]
    exact sameSpare hj r (a (g 2)) y
  simp only [double,added,pushed,Fin.cons_succ,Function.update_of_ne e]
  exact ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,rfl⟩

theorem pushedPin (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (a : Bucket n)
    (r : Ticket) (y : Tape k) (p : initial j s g k a r) :
    initial j s g k (pushed j s hj g a r y) r := by
  exact shortInitial hj g a r _ p

theorem pushedStop (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (a : Bucket n)
    (r : Ticket) (z y : Tape k) :
    stopped j s g (pushed j s hj g a r y) r z = stopped j s g a r z := by
  simp only [stopped,pushed,replaceTest,meterUpdate]

def addedFee (j : Fin 44) (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (a : Bucket n) (r : Ticket) (z : Tape k) :=
  Masks.ind (initial j s g k a r) * (stopped j s g a r z *
    Masks.ind (Reentry.Uniform2754.HighSource.suffix k (n+1) r j.val (added j s hj a r z)))

theorem stoppedNN (g : Fin 3 ↪ Fin n) (a : Bucket n) (r : Ticket) (z : Tape k) :
    0 ≤ stopped j s g a r z := by
  unfold stopped
  exact sum_nonneg fun e _ => by split;exact meterNN ..;exact le_rfl

theorem projectedAdd (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (a : Bucket n)
    (r : Ticket) (z : Tape k) :
    projectedFee j s hj g a r z ≤
      avg (fun y : Tape k => addedFee j s hj g (pushed j s hj g a r y) r z) := by
  rw [projectedFee,← avgTimes,← avgTimes]
  apply avgMono
  intro y
  simp only [addedFee,pushedStop,pushedEq hj]
  apply mul_le_mul_of_nonneg_right
  · unfold Masks.ind
    split
    next h => rw [if_pos (pushedPin hj g a r y h)]
    split <;> norm_num
  exact mul_nonneg (stoppedNN ..) (by unfold Masks.ind;split <;> norm_num)

#print axioms pushedEq
#print axioms projectedAdd

theorem setTurnEq (t : Fin 44) (v : Bool) (y : Tape k) :
    setTurn t v y = if y.1.2 t = v then y else flip t y := by
  split
  next h =>
    refine Prod.ext (Prod.ext rfl ?_) rfl
    funext i
    by_cases e : i=t <;> simp [setTurn,e,h]
  next h =>
    refine Prod.ext (Prod.ext rfl ?_) rfl
    funext i
    have nh : v = !y.1.2 t := by cases v <;> cases e : y.1.2 t <;> simp_all
    by_cases e : i=t <;> simp [setTurn,flip,e,nh]

theorem setTurnAvg (t : Fin 44) (v : Bool) (F : Tape k → ℚ) :
    avg (fun y => F (setTurn t v y)) =
      avg (fun y => 2 * Masks.ind (y.1.2 t = v) * F y) := by
  let A := fun y => F (setTurn t v y)
  let B := fun y : Tape k => 2 * Masks.ind (y.1.2 t = v) * F y
  have eq (y : Tape k) : A y + A (flip t y) = B y + B (flip t y) := by
    simp only [A,B,setTurnEq,flipInv (k:=k) t y,Masks.ind]
    have bit : (flip t y).1.2 t = !y.1.2 t := by simp [flip]
    rw [bit]
    cases y.1.2 t <;> cases v <;> simp <;> ring
  have same (G : Tape k → ℚ) : avg G = avg (fun y => G (flip t y)) :=
    avgCongr (flipInv t).toPerm G
  have b := congrArg avg (funext eq)
  rw [avgPlus,avgPlus,←same A,←same B] at b
  change avg A = avg B
  linarith

def tradeTail (j : Fin 44) (s : Fin 3) (l : Fin n) (p : Bucket n × Tape k) :=
  (Function.update p.1 l (redraw j s (p.1 l) p.2),mix j s p.2 (draw k (p.1 l)))

theorem tradeTailInv (j : Fin 44) (s : Fin 3) (l : Fin n) :
    Function.Involutive (tradeTail (k:=k) j s l) := by
  rintro ⟨a,z⟩
  simp only [tradeTail,redraw,Function.update_self,Equiv.apply_symm_apply,mixTwice,
    Equiv.symm_apply_apply,Function.update_idem,Function.update_eq_self]

theorem spareAvg (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (r : Ticket)
    (F : Bucket n → ℚ) :
    avg (fun a => avg (fun y : Tape k => F (pushed j s hj g a r y))) =
      avg (fun a => 2 * Masks.ind (Event.turn (a (g 2)) (cut j s hj).val =
        (firstFrame k r j.val).turnBit false) * F a) := by
  let t := cut j s hj
  let v := (firstFrame k r j.val).turnBit false
  let G := fun p : Bucket n × Tape k => 2 * Masks.ind (Event.turn (p.1 (g 2)) t.val = v) * F p.1
  have h := avgCongr (tradeTailInv j s (g 2)).toPerm G
  rw [avgProd G,avgProd] at h
  have eq (a : Bucket n) : avg (fun y : Tape k => G (a,y)) = 2 *
      Masks.ind (Event.turn (a (g 2)) t.val = v) * F a := by
    let : Nonempty (Tape k) := ⟨draw k r⟩
    exact avgConst (A:=Tape k) (2 * Masks.ind (Event.turn (a (g 2)) t.val = v) * F a)
  simp only [eq] at h
  refine Eq.trans ?_ h.symm
  apply congrArg avg
  funext a
  refine (setTurnAvg t v (fun y : Tape k => F (Function.update a (g 2)
    (redraw j s (a (g 2)) y)))).trans ?_
  apply congrArg avg
  funext y
  change _ = G (tradeTail j s (g 2) (a,y))
  have bit : Event.turn (redraw j s (a (g 2)) y) t.val = y.1.2 t := by
    change (draw k (redraw j s (a (g 2)) y)).1.2 t = _
    simp only [redraw,Equiv.apply_symm_apply,mix,
      if_neg (show ¬t.val < j.val+1+Ordinary2754.Triple.near s from lt_irrefl _)]
  simp only [G,tradeTail,Function.update_self,bit]

#print axioms spareAvg

def forcedFee (j : Fin 44) (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (a : Bucket n) (r : Ticket) (z : Tape k) :=
  2 * Masks.ind (Event.turn (a (g 2)) (cut j s hj).val =
    (firstFrame k r j.val).turnBit false) * addedFee j s hj g a r z

theorem forcedBound (i : Fin 25) (hj : j.val ≤ 27) (s : Fin 3) :
    projectedPrice i j k hj s ≤ Load.unitCap k *
      avg (fun r => avg (fun z : Tape k => avg (fun a => forcedFee j s hj (roles i) a r z))) := by
  let g := roles i
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  rw [Paired.swapAvg]
  apply avgMono
  intro r
  rw [Paired.swapAvg]
  refine avgMono fun z => ?_
  exact (avgMono fun a => projectedAdd (s:=s) hj g a r z).trans_eq
    (spareAvg hj g r (fun a => addedFee j s hj g a r z))

#print axioms forcedBound

end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
