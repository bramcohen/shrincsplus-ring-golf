import Uniform2754ChainThreeStep
import Uniform2754ChainThreeChannel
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

def original (j : Fin 44) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (s : Fin 3)
    (a : Bucket n) (r : Ticket) (p : Tape k × Tape k) :=
  let w := swapPrefix j s (g 2) (a,p.1)
  recover j hj g s w.1 r (w.2,p.2)

def condition (j : Fin 44) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (s : Fin 3)
    (a : Bucket n) (r : Ticket) (p : Tape k × Tape k) :=
  Reentry.Uniform2754.HighSource.suffix k n r j.val (original j hj g s a r p)

def folded (j : Fin 44) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) : GrantFee n k :=
  fun s a r p => Masks.ind (initial j s g k a r) *
    (weighted j g a r (relativeTape j hj s r p.1) * Masks.ind (condition j hj g s a r p))

theorem swappedFee (i : Fin 25) (hj : j.val ≤ 27) (a : Bucket (i.val+4))
    (r : Ticket) (p : Tape k × Tape k) :
    let w := swapPrefix j s (roles i 2) (a,p.1)
    routeFee i j k hj s w.1 r (w.2,p.2) ≤ folded j hj (roles i) s a r p := by
  let g := roles i
  let w := swapPrefix j s (g 2) (a,p.1)
  obtain ⟨e,he,_⟩ := uniqueMiss j (test j (s,g) a r p.1)
  have ok : passesUntil (remaining j) (test j (s,g) w.1 r w.2) e.val := by
    rw [show test j (s,g) w.1 r w.2 = _ from swapTest g a r p.1]
    exact he
  have orig : initial j s g k a r ∧ condition j hj g s a r p ∨
      ¬pins j.val k (recover j hj g s w.1 r (w.2,p.2)) r (s,g) := by
    by_cases q : pins j.val k (recover j hj g s w.1 r (w.2,p.2)) r (s,g)
    · have h := kept hj g w.1 r (w.2,p.2) q
      change initial j s g k (swapPrefix j s (g 2) (swapPrefix j s (g 2) (a,p.1))).1 r at h
      rw [swapPrefixInv j s (g 2) (a,p.1)] at h
      exact Or.inl ⟨h,fun t _ ht => q.1.1.1.1 t ht,q.1.1.1.2⟩
    exact Or.inr q
  change routeFee i j k hj s w.1 r (w.2,p.2) ≤ _
  rw [takeCase i hj _ _ _ e ok,folded,oneCase _ _ _ _ e ((relativePass hj g a r p.1 e.val).mp he)]
  have eq : meter j g k w.1 r e.val = meter j g k a r e.val := meterUpdate ..
  rw [eq]
  rcases orig with ⟨ha,hb⟩|no
  · rw [Masks.ind, Masks.ind, if_pos ha, Masks.ind, if_pos hb, one_mul, mul_one]
    split
    · simp
    simpa using (meterNN (j:=j) (k:=k) g a r e.val)
  rw [Masks.ind,if_neg no,zero_mul]
  exact mul_nonneg (by unfold Masks.ind; split <;> norm_num)
    (mul_nonneg (meterNN ..) (by unfold Masks.ind;split <;> norm_num))

theorem foldBound (i : Fin 25) (hj : j.val ≤ 27) :
    bill k (routeFee i j k hj s) ≤ bill k (folded j hj (roles i) s) := by
  rw [←freshBill (j:=j) (s:=s) (roles i) (routeFee i j k hj s)]
  apply avgMono
  intro a
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  apply avgMono
  intro r
  exact avgMono (swappedFee i hj a r)

#print axioms foldBound

def frameDraw (p : Ticket × Tape k) := (p.1,orientTape p.1 p.2)

theorem frameInv : Function.Involutive (frameDraw (k:=k)) := by
  rintro ⟨r,z⟩
  exact Prod.ext rfl (orientTwice r z)

def relativeDraw (j : Fin 44) (hj : j.val ≤ 27) (s : Fin 3) (k : Fin 3) :
    Ticket × Tape k ≃ Ticket × Tape k :=
  (frameInv (k:=k)).toPerm.trans (exchangeInv j hj s).toPerm

theorem reinstated (hj : j.val ≤ 27) (r : Ticket) (z : Tape k) :
    let p := (relativeDraw j hj s k).symm (r,z)
    relativeTape j hj s p.1 p.2 = z := by
  exact congrArg Prod.snd ((relativeDraw j hj s k).apply_symm_apply (r,z))

theorem priorDraw (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (a : Bucket n)
    (r : Ticket) (z : Tape k) :
    initial j s g k a ((relativeDraw j hj s k).symm (r,z)).1 ↔ initial j s g k a r := by
  change initial j s g k a (exchangeBit j hj s (r,z)).1 ↔ _
  unfold exchangeBit
  split
  · exact initialSwitch j hj s g a r
  exact Iff.rfl

def paired (j : Fin 44) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) : GrantFee n k :=
  fun s a r p =>
    let x := (relativeDraw j hj s k).symm (r,p.1)
    Masks.ind (initial j s g k a r) *
      (weighted j g a x.1 p.1 * Masks.ind (condition j hj g s a x.1 (x.2,p.2)))

theorem pairedEq (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) :
    bill k (folded j hj g s) = bill k (paired j hj g s) := by
  unfold bill
  apply congrArg avg
  funext a
  apply congrArg (Load.unitCap k * ·)
  let G := fun w : Ticket × Tape k => avg (fun y => folded j hj g s a w.1 (w.2,y))
  have h := avgCongr (relativeDraw j hj s k) G
  rw [avgProd G,avgProd (fun p => G ((relativeDraw j hj s k).symm p))] at h
  have left : avg (fun r => avg (folded (k:=k) j hj g s a r)) = avg (fun r => avg (fun z => G (r,z))) := by
    apply congrArg avg
    funext r
    exact avgProd _
  rw [left,h]
  apply congrArg avg
  funext r
  rw [avgProd (paired j hj g s a r)]
  apply congrArg avg
  funext z
  apply congrArg avg
  funext y
  simp only [folded,paired,reinstated,priorDraw]

#print axioms pairedEq

def inward (j : Fin 44) (s : Fin 3) (hj : j.val ≤ 27) (r : Ticket) (z : Tape k) :=
  (!z.1.2 (cut j s hj)) = (firstFrame k r j.val).turnBit true

def resume (j : Fin 44) (s : Fin 3) (hj : j.val ≤ 27) (r : Ticket) (z y : Tape k) :=
  if inward j s hj r z then z else y

def oldSlot (j : Fin 44) (s : Fin 3) (hj : j.val ≤ 27) (r x : Ticket) (z y : Tape k) :=
  let t := cut j s hj
  (draw k).symm (splice t (flip t (mix j s (draw k x) z)) (resume j s hj r z y))

theorem recoverEq (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (a : Bucket n)
    (r : Ticket) (z y : Tape k) :
    original j hj g s a r (z,y) = Function.update a (g 2)
      (oldSlot j s hj r (a (g 2)) z y) := by
  let t := cut j s hj
  let v := (firstFrame k r j.val).turnBit true
  let X := flip t (mix j s (draw k (a (g 2))) z)
  simp only [original,swapPrefix,recover,Function.update_idem]
  change Function.update a (g 2) ((draw k).symm (branch t v (X,y)).1) = _
  have b : X.1.2 t = !(z.1.2 t) := by
    simp only [X,flip,if_true,mix,if_neg (show ¬t.val < j.val+1+Ordinary2754.Triple.near s from lt_irrefl _)]
  change Function.update a (g 2) ((draw k).symm (branch t v (X,y)).1) =
    Function.update a (g 2) ((draw k).symm (splice t X (resume j s hj r z y)))
  by_cases h : (!(z.1.2 t)) = v
  · have eq : splice t X z = X := by
      refine Prod.ext (Prod.ext rfl ?_) (Prod.ext ?_ rfl)
      · funext i
        simp only [splice]
        split
        next u =>
          simp only [X,flip,mix,if_neg (ne_of_gt u),
            if_neg (show ¬i.val < j.val+1+Ordinary2754.Triple.near s from not_lt.mpr u.le)]
        rfl
      funext i
      simp only [splice]
      split
      next u =>
        have h : j.val ≤ t.val := by unfold t cut;dsimp;omega
        simp only [X,flip,mix,if_neg (show ¬i.val<j.val/4 by omega)]
      rfl
    have hh : inward j s hj r z := h
    simp only [branch,b,if_pos h,resume,if_pos hh,eq]
  have hh : ¬ inward j s hj r z := h
  simp only [branch,b,if_neg h,resume,if_neg hh]

theorem oldStart (hj : j.val ≤ 27) (r x : Ticket) (z y : Tape k) (d : ℕ)
    (le : d ≤ (cut j s hj).val) :
    (Event.path k (oldSlot j s hj r x z y)).site d = (Event.path k x).site d := by
  have low : (cut j s hj).val ≤ 44 := (cut j s hj).isLt.le
  rw [←drawSite k _ d (by omega),oldSlot,Equiv.apply_symm_apply,←drawSite k x d (by omega)]
  induction d with
  | zero => rfl
  | succ d ih =>
    have small : (⟨d,by omega⟩ : Fin 44) < cut j s hj := le
    rw [Path.follows,Path.follows,ih (by omega)]
    simp only [routeOf,dif_pos (show d<44 by omega),splice,flip,mix,
      if_neg (not_lt.mpr small.le),if_neg (ne_of_lt small),if_pos (show d < j.val+1+Ordinary2754.Triple.near s from le)]

#print axioms recoverEq
#print axioms oldStart

theorem oldTurn (hj : j.val ≤ 27) (r x : Ticket) (z y : Tape k) (d : Fin 44)
    (lo : cut j s hj ≤ d) :
    Event.turn (oldSlot j s hj r x z y) d.val =
      if d = cut j s hj then !(z.1.2 d) else (resume j s hj r z y).1.2 d := by
  change (draw k (oldSlot j s hj r x z y)).1.2 d = _
  rw [oldSlot,Equiv.apply_symm_apply]
  rcases lo.eq_or_lt with h|h
  · subst d
    simp only [splice,lt_self_iff_false,if_false,flip,if_true,mix,
      if_neg (show ¬(cut j s hj).val < j.val+1+Ordinary2754.Triple.near s from lt_irrefl _)]
  simp only [splice,if_pos h,if_neg (ne_of_gt h)]

theorem oldWord (hj : j.val ≤ 27) (r x : Ticket) (z y : Tape k) (d : Fin 11)
    (lo : j.val/4 ≤ d.val) :
    (draw k (oldSlot j s hj r x z y)).2.1 d =
      if (cut j s hj).val < 4*d.val then (resume j s hj r z y).2.1 d else z.2.1 d := by
  rw [oldSlot,Equiv.apply_symm_apply]
  simp only [splice,flip,mix,if_neg (not_lt.mpr lo)]

theorem oldColumn (hj : j.val ≤ 27) (r x : Ticket) (z y : Tape k) :
    (draw k (oldSlot j s hj r x z y)).2.2.1 = (resume j s hj r z y).2.2.1 := by
  rw [oldSlot,Equiv.apply_symm_apply]
  rfl

#print axioms oldTurn
#print axioms oldWord
#print axioms oldColumn

/-- The prefix depends on the original target and bucket. The condition
after the cut uses the paired target and the two independent continuations. -/
def conditionalFee (j : Fin 44) (hj : j.val ≤ 27) (s : Fin 3) (g : Fin 3 ↪ Fin n)
    (a : Bucket n) (r : Ticket) (z : Tape k) :=
  let x := (relativeDraw j hj s k).symm (r,z)
  weighted j g a x.1 z * avg (fun y => Masks.ind (
    Reentry.Uniform2754.HighSource.suffix k n x.1 j.val (Function.update a (g 2)
      (oldSlot j s hj x.1 (a (g 2)) x.2 y))))

theorem conditionalEq (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (a : Bucket n) (r : Ticket) :
    avg (paired (k:=k) j hj g s a r) =
      Masks.ind (initial j s g k a r) * avg (conditionalFee (k:=k) j hj s g a r) := by
  rw [avgProd,←avgTimes]
  apply congrArg avg
  funext z
  simp only [paired,condition,recoverEq,conditionalFee,avgTimes]

def estimate (i : Fin 25) (j : Fin 44) (k : Fin 3) (hj : j.val ≤ 27) (s : Fin 3) :=
  Load.unitCap k * avg (fun r => avg (fun a =>
    Masks.ind (initial j s (roles i) k a r) *
      avg (conditionalFee (k:=k) j hj s (roles i) a r)))

theorem estimateBound (i : Fin 25) (k : Fin 3) (hj : j.val ≤ 27) :
    bill k (routeFee i j k hj s) ≤ estimate i j k hj s := by
  refine (foldBound i hj).trans_eq ?_
  rw [pairedEq,bill,avgTimes]
  simp_rw [conditionalEq]
  exact congrArg (Load.unitCap k * ·) (Paired.swapAvg _)

def totalEstimate (i : Fin 25) (j : Fin 44) (k : Fin 3) (hj : j.val ≤ 27) :=
  weight i k * ((i.val+4).descFactorial 3 * ∑ s, estimate i j k hj s)

theorem estimateCell (i : Fin 25) (k : Fin 3) (hj : j.val ≤ 27) :
    weight i k * source i j k hj ≤ totalEstimate i j k hj := by
  refine mul_le_mul_of_nonneg_left ?_ ?_
  · exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => estimateBound i k hj) (by positivity)
  unfold weight Load.commonPrice Load.common
  positivity

def difference (i : Fin 25) (j : Fin 44) (k : Fin 3) :=
  if h : active j k then max 0 (totalEstimate i j k h.1.2 - tripleCell i j k) else 0

theorem byEstimates
    (bound : ∀ i, (∑ j, ∑ k, difference i j k) ≤
      (reserveTicks i : ℚ)/2^32 + ∑ k, debit i k) :
    totalCost tripleRows ≤ (Prices.targets exactRows).three := by
  apply assemble
  intro i
  refine le_trans (sum_le_sum fun j _ => sum_le_sum fun k _ => ?_) (bound i)
  unfold difference excess
  split
  next h => exact max_le_max le_rfl (sub_le_sub (estimateCell i k h.1.2) le_rfl)
  exact le_rfl

#print axioms conditionalEq
#print axioms byEstimates

end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
