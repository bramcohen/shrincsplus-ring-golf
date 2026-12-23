import Uniform2754ChainThreeSplit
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


open Late.Ordered

/-- Write only the unused suffix of a physical ticket, preserving the
original owner and all directions before the first failure's child. -/
def launch (j : Fin 44) (x : Ticket) (u : Stream) (z : Tape k) : Ticket :=
  (draw k).symm ((Event.owner k x,fun i =>
    if i.val ≤ j.val then Event.turn x i.val else u.dir i.val),z.2)

theorem launchPast (j : Fin 44) (x : Ticket) (u : Stream) (z : Tape k)
    (d : ℕ) (hi : d ≤ j.val+1) :
    (Event.path k (launch j x u z)).site d = (Event.path k x).site d := by
  have l : d ≤ 44 := by omega
  rw [←drawSite k _ d l,←drawSite k x d l,launch,Equiv.apply_symm_apply]
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Path.follows,Path.follows,ih (by omega) (by omega)]
    simp only [routeOf,dif_pos (show d<44 by omega),if_pos (show d≤j.val by omega)]
    rfl

theorem launchDir (j : Fin 44) (x : Ticket) (u : Stream) (z : Tape k) (d : ℕ)
    (lo : j.val < d) (hi : d < 44) :
    Event.turn (launch j x u z) d = u.dir d := by
  change (draw k (launch j x u z)).1.2 ⟨d,hi⟩ = _
  simp only [launch,Equiv.apply_symm_apply,if_neg (not_le.mpr lo)]

theorem launchColumn (j : Fin 44) (x : Ticket) (u : Stream) (z : Tape k) :
    (draw k (launch j x u z)).2 = z.2 := by
  rw [launch,Equiv.apply_symm_apply]

theorem launchOk (j t : Fin 44) (x : Ticket) (a c : ℕ → Site) (b : ℕ → Bool) (z : Tape k)
    (start : j.val < t.val)
    (root : (Event.path k x).site (j.val+1) = a (j.val+1))
    (step : ∀ d, j.val < d → d < t.val → a (d+1) = move (a d) (b d))
    (child : c 0 = move (a t.val) (b t.val))
    (advance : ∀ d, ∀ h : t.val+1+d < 44,
      c (d+1) = move (c d) (z.1.2 ⟨_,h⟩)) :
    let u := released t a b c z
    u.agrees k j (launch j x u z) := by
  let u := released t a b c z
  let w := launch j x u z
  let v := attached (c (43-t.val)) z
  have pre (d : ℕ) (lo : j.val+1 ≤ d) (hi : d ≤ t.val) :
      (Event.path k w).site d = a d := by
    induction d,lo using Nat.le_induction with
    | base => exact (launchPast j x u z _ le_rfl).trans root
    | succ d lo ih =>
      rw [Path.follows,ih (by omega),step d lo hi]
      have turn := launchDir j x u z d lo (by omega)
      rw [show (Event.path k w).dir d = u.dir d from turn]
      simp only [u,released,if_pos (show d≤t.val by omega)]
  have post (d : ℕ) (hi : t.val+1+d ≤ 44) :
      (Event.path k w).site (t.val+1+d) = c d := by
    induction d with
    | zero =>
      rw [Nat.add_zero,Path.follows,pre _ start le_rfl,child]
      have turn := launchDir j x u z t.val start t.isLt
      rw [show (Event.path k w).dir t.val = u.dir t.val from turn]
      simp only [u,released,if_pos le_rfl]
    | succ d ih =>
      have h : t.val+1+d < 44 := hi
      rw [←Nat.add_assoc _ d 1,Path.follows,ih h.le,advance d h]
      have turn := launchDir j x u z _ (by omega) h
      rw [show (Event.path k w).dir (t.val+1+d) = _ from turn]
      simp only [u,released,if_neg (show ¬t.val+1+d≤t.val by omega),dif_pos h]
  have endEq : Event.terminal k w = v := by
    have eq : t.val+1+(43-t.val) = 44 := by omega
    have pos := post (43-t.val) eq.le
    rw [eq] at pos
    change attached ((Event.path k w).site 44) (draw k w) = _
    rw [pos]
    simp only [v,attached,w,launchColumn]
  refine ⟨?_,?_,?_,endEq⟩
  · intro d lo hi
    change (Event.path k w).site d = u.pos d
    simp only [u,released]
    split
    next l => exact pre d lo l
    next l =>
      split
      next small =>
        have e : t.val+1+(d-(t.val+1)) = d := by omega
        have eq := post (d-(t.val+1)) (e.le.trans small)
        rw [e] at eq
        exact eq
      next large =>
        change (Event.path k w).site d = extendSite v d
        rw [←endEq]
        rcases (show d=45 ∨ d=46 by omega) with rfl|rfl <;> rfl
  · intro d lo hi
    by_cases early : d < 44
    · exact launchDir j x u z d lo early
    change Event.turn w d = u.dir d
    simp only [u,released,if_neg (show ¬d≤t.val by omega),dif_neg early]
    change Event.turn w d = if d=44 then v.u else v.v
    rw [←endEq]
    rcases (show d=44 ∨ d=45 by omega) with rfl|rfl <;> rfl
  intro d _ _
  change Paths.ordinary (draw k w).2.1 d = Paths.ordinary z.2.1 d
  rw [show (draw k w).2 = _ from launchColumn j x u z]

#print axioms launchOk

theorem carrierOk (hj : j.val ≤ 27) (s : Fin 3) (r : Ticket) (z : Tape k) :
    (carrier j s hj r z).agrees k j (launch j r (carrier j s hj r z) z) := by
  let q := Ordinary2754.Triple.near s
  let t := cut j s hj
  have after : j.val < t.val := by unfold t cut;dsimp;omega
  unfold carrier
  apply launchOk _ _ _ _ _ _ _ after
  · rw [Nat.sub_self];rfl
  · intro d lo _
    rw [show d+1-(j.val+1) = d-(j.val+1)+1 by omega,center]
  · have eq : (cut j s hj).val-(j.val+1) = q := by unfold cut q;dsimp;omega
    rw [eq,Nat.add_zero,center]
  intro d h
  have e : j.val+1+(q+1+d) = (cut j s hj).val+1+d := by unfold cut q;dsimp;omega
  rw [←Nat.add_assoc _ d 1,center,centerBit,if_neg (by omega),
    dif_pos (show j.val+1+(q+1+d) < 44 by omega)]
  exact congrArg (fun i => move _ (z.1.2 i)) (Fin.ext e)

theorem dormantOk (hj : j.val ≤ 27) (s : Fin 3) (r x : Ticket) (y : Tape k) :
    (dormant j s hj r x y).agrees k j (launch j x (dormant j s hj r x y) y) := by
  have after : j.val < (cut j s hj).val := by unfold cut;dsimp;omega
  unfold dormant
  apply launchOk _ _ _ _ _ _ _ after
  · rfl
  · intro d _ hi
    rw [if_pos hi];rfl
  · rw [if_neg (lt_irrefl _)];rfl
  intro d h
  unfold outward
  rw [fromChild,dif_pos h]

#print axioms carrierOk
#print axioms dormantOk

def augmented (j : Fin 44) (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (a : Bucket n) (r : Ticket) (z y : Tape k) : Bucket (n+1) :=
  Fin.cons (launch j r (carrier j s hj r z) z)
    (Function.update a (g 2) (launch j (a (g 2)) (dormant j s hj r (a (g 2)) y) y))

theorem projected (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (a : Bucket n) (r : Ticket) (z y : Tape k) :
    Reentry.Uniform2754.HighSource.suffix k (n+1) r j.val (augmented j s hj g a r z y) ↔
      tailEvent j k r (double j s hj g a r z y) := by
  apply tailEq
  intro i
  refine Fin.cases ?_ (fun l => ?_) i
  · exact carrierOk hj s r z
  by_cases e : l = g 2
  · subst l
    simp only [double,augmented,Fin.cons_succ,Function.update_self]
    exact dormantOk hj s r (a (g 2)) y
  simp only [double,augmented,Fin.cons_succ,Function.update_of_ne e]
  exact ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,rfl⟩

def stopped (j : Fin 44) (s : Fin 3) (g : Fin 3 ↪ Fin n)
    (a : Bucket n) (r : Ticket) (z : Tape k) :=
  ∑ e : Fin 4, if passesUntil (remaining j) (test j (s,g) a r z) e.val then
    meter j g k a r e.val else 0

theorem stoppedEq (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (a : Bucket n) (r : Ticket) (z : Tape k) :
    stopped j s g a r z = weighted j g a r (relativeTape j hj s r z) := by
  simp only [stopped,weighted,relativePass hj]

def projectedFee (j : Fin 44) (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (a : Bucket n) (r : Ticket) (z : Tape k) :=
  Masks.ind (initial j s g k a r) * (stopped j s g a r z *
    avg (fun y => Masks.ind (Reentry.Uniform2754.HighSource.suffix k (n+1) r j.val
      (augmented j s hj g a r z y))))

theorem projectedAvg (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (a : Bucket n) :
    avg (fun r => Masks.ind (initial j s g k a r) *
      avg (pairFee (k:=k) j s hj g a r)) =
      avg (fun r => avg (projectedFee (k:=k) j s hj g a r)) := by
  let G := fun p : Ticket × Tape k => projectedFee j s hj g a p.1 p.2
  have eq := avgCongr (relativeDraw j hj s k) G
  rw [avgProd G,avgProd (fun p => G ((relativeDraw j hj s k).symm p))] at eq
  refine Eq.trans ?_ eq.symm
  apply congrArg avg
  funext r
  rw [←avgTimes]
  apply congrArg avg
  funext z
  simp only [G,projectedFee,pairFee,priorDraw,stoppedEq hj,reinstated,projected hj]

theorem projectedBound (i : Fin 25) (hj : j.val ≤ 27) (s : Fin 3) :
    estimate i j k hj s ≤ Load.unitCap k *
      avg (fun a => avg (fun r => avg (projectedFee (k:=k) j s hj (roles i) a r))) := by
  refine (twoPaths i hj s).trans_eq ?_
  unfold pairEstimate
  simp_rw [← projectedAvg]
  exact congrArg (Load.unitCap k * ·) (Paired.swapAvg _)

#print axioms projected
#print axioms projectedAvg
#print axioms projectedBound

/-- The aligned date after all remaining tests of the current word. -/
def alignedStart (j : Fin 44) := j.val + 1 + remaining j

theorem alignedBounds (hj : j.val ≤ 27) :
    j.val < alignedStart j ∧ alignedStart j ≤ 28 ∧ (alignedStart j)%4 = 0 ∧
      (∀ d, j.val < d → d < alignedStart j → d/4 = j.val/4) := by
  unfold alignedStart remaining
  refine ⟨by omega,by omega,by omega,fun d lo hi => ?_⟩
  omega

theorem launchRank (j : Fin 44) (x : Ticket) (u : Stream) (z : Tape k) :
    Event.digits (launch j x u z) = Paths.ordinary z.2.1 := by
  change Paths.ordinary (draw k (launch j x u z)).2.1 = _
  rw [launchColumn]

def projectedPrice (i : Fin 25) (j : Fin 44) (k : Fin 3) (hj : j.val ≤ 27) (s : Fin 3) :=
  Load.unitCap k *
    avg (fun a => avg (fun r => avg (projectedFee (k:=k) j s hj (roles i) a r)))

def projectedCell (i : Fin 25) (j : Fin 44) (k : Fin 3) (hj : j.val ≤ 27) :=
  weight i k * ((i.val+4).descFactorial 3 * ∑ s, projectedPrice i j k hj s)

theorem projectedLe (i : Fin 25) (j : Fin 44) (k : Fin 3) (hj : j.val ≤ 27) :
    totalEstimate i j k hj ≤ projectedCell i j k hj := by
  apply mul_le_mul_of_nonneg_left
  · exact mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => projectedBound i hj s) (by positivity)
  unfold weight Load.commonPrice Load.common
  positivity

def projectedExcess (i : Fin 25) (j : Fin 44) (k : Fin 3) :=
  if h : active j k then max 0 (projectedCell i j k h.1.2 - tripleCell i j k) else 0

theorem byProjection
    (bound : ∀ i, (∑ j, ∑ k, projectedExcess i j k) ≤
      (reserveTicks i : ℚ)/2^32 + ∑ k, debit i k) :
    totalCost tripleRows ≤ (Prices.targets exactRows).three := by
  apply byEstimates
  intro i
  refine le_trans (sum_le_sum fun j _ => sum_le_sum fun k _ => ?_) (bound i)
  unfold difference projectedExcess
  split
  next h => exact max_le_max le_rfl (sub_le_sub (projectedLe i j k h.1.2) le_rfl)
  exact le_rfl

#print axioms launchRank
#print axioms alignedBounds
#print axioms byProjection

end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
