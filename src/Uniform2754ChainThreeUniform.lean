import Uniform2754ChainThreeDormant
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


abbrev Head (k : Fin 3) (t : Fin 44) := Fin (Event.width k) × (Fin t.val → Bool)

def getHead (t : Fin 44) (z : Tape k) : Head k t :=
  (z.1.1,fun i => z.1.2 ⟨i.val,lt_trans i.isLt t.isLt⟩)

def putHead (t : Fin 44) (u : Head k t) (z : Tape k) : Tape k :=
  ((u.1,fun i => if h : i.val < t.val then u.2 ⟨i.val,h⟩ else z.1.2 i),z.2)

def tradeHead (t : Fin 44) (p : Head k t × Tape k) :=
  (getHead t p.2, putHead t p.1 p.2)

theorem tradeHeadInv (t : Fin 44) : Function.Involutive (tradeHead (k:=k) t) := by
  rintro ⟨u,z⟩
  refine Prod.ext (Prod.ext rfl ?_) (Prod.ext (Prod.ext rfl ?_) rfl)
  · funext i
    simp only [tradeHead,getHead,putHead,dif_pos i.isLt]
  funext i
  by_cases h : i.val < t.val
  · simp only [tradeHead,getHead,putHead,dif_pos h]
  simp only [tradeHead,getHead,putHead,dif_neg h]

theorem headCard (k : Fin 3) (t : Fin 44) :
    Fintype.card (Head k t) = Event.width k * 2^t.val := by
  simp [Head]

theorem headAvg (t : Fin 44) (u : Head k t) (F : Tape k → ℚ) :
    avg (fun z => F (putHead t u z)) =
      avg (fun z => (Event.width k : ℚ) * 2^t.val * Masks.ind (getHead t z = u) * F z) := by
  let : Nonempty (Head k t) := ⟨u⟩
  let c := (Event.width k : ℚ) * 2^t.val
  have pos : c ≠ 0 := by have := (Event.limits k).1; unfold c; positivity
  let G := fun p : Head k t × Tape k => c * Masks.ind (getHead t p.2 = u) * F p.2
  have h := avgCongr (tradeHeadInv t).toPerm G
  rw [avgProd G,avgProd (fun p => G ((tradeHeadInv t).toPerm.symm p))] at h
  have left (x : Head k t) : avg (fun z => G (x,z)) =
      avg (fun z => c * Masks.ind (getHead t z = u) * F z) := rfl
  have right (x : Head k t) (z : Tape k) :
      G ((tradeHeadInv t).toPerm.symm (x,z)) = c * Masks.ind (x=u) * F (putHead t x z) := by
    have e : getHead t (putHead t x z) = x := by
      refine Prod.ext rfl ?_
      funext i
      simp only [getHead,putHead,dif_pos i.isLt]
    change c * Masks.ind (getHead t (putHead t x z) = u) * _ = _
    rw [e]
    rfl
  simp only [left,avgConst,right,avgTimes] at h
  refine Eq.trans ?_ h.symm
  conv => rhs; unfold avg
  rw [sum_eq_single u]
  · simp only [Masks.ind,if_true,mul_one,headCard,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact (mul_div_cancel_left₀ _ pos).symm
  · intro b _ ne; simp [Masks.ind,ne]
  simp

#print axioms headAvg

def prescribed (j : Fin 44) (s : Fin 3) (hj : j.val ≤ 27) (k : Fin 3) (r : Ticket) :
    Head k (cut j s hj) :=
  (Event.owner k r,fun i => if i.val ≤ j.val then Event.turn r i.val
    else (firstFrame k r j.val).turnBit false)

def loaded (j : Fin 44) (s : Fin 3) (hj : j.val ≤ 27) (r : Ticket) (z : Tape k) :=
  putHead (cut j s hj) (prescribed j s hj k r) z

theorem loadEq (hj : j.val ≤ 27) (r : Ticket) (z : Tape k) :
    launch j r (carrier j s hj r z) z = (draw k).symm (loaded j s hj r z) := by
  let t := cut j s hj
  let q := Ordinary2754.Triple.near s
  have et : t.val = j.val+1+q := rfl
  apply congrArg (draw k).symm
  refine Prod.ext (Prod.ext rfl ?_) rfl
  funext i
  change (if i.val ≤ j.val then Event.turn r i.val else (carrier j s hj r z).dir i.val) =
    if h : i.val < t.val then (prescribed j s hj k r).2 ⟨i.val,h⟩ else z.1.2 i
  by_cases lo : i.val ≤ j.val
  · simp only [dif_pos (show i.val < t.val by omega),prescribed,if_pos lo]
  rw [if_neg lo]
  simp only [carrier,released]
  rcases lt_trichotomy i.val t.val with h|h|h
  · rw [if_pos (show i.val ≤ (cut j s hj).val from h.le),dif_pos h]
    simp only [prescribed,if_neg lo,centerBit,
      if_pos (show i.val-(j.val+1) < Ordinary2754.Triple.near s by unfold q at et;omega)]
  · rw [if_pos (show i.val ≤ (cut j s hj).val from h.le),dif_neg (not_lt.mpr h.ge)]
    have e : i.val - (j.val+1) = q := by omega
    rw [e,centerBit,if_neg (lt_irrefl q),dif_pos (show j.val+1+q < 44 by omega)]
    exact congrArg z.1.2 (Fin.ext (by dsimp;omega))
  rw [if_neg (show ¬i.val ≤ (cut j s hj).val from not_le.mpr h),
    dif_pos i.isLt,dif_neg (not_lt.mpr h.le)]

theorem putHeadFree (t : Fin 44) (u : Head k t) (z : Tape k) (i : Fin 44) (h : t ≤ i) :
    (putHead t u z).1.2 i = z.1.2 i := by
  simp only [putHead,dif_neg (show ¬i.val < t.val from not_lt.mpr h)]

theorem loadBit (hj : j.val ≤ 27) (r : Ticket) (z : Tape k) (d : ℕ) :
    centerBit j s r (loaded j s hj r z) d = centerBit j s r z d := by
  unfold centerBit
  split
  · rfl
  split
  · apply putHeadFree
    change j.val+1+Ordinary2754.Triple.near s ≤ j.val+1+d
    omega
  rfl

theorem loadCenter (hj : j.val ≤ 27) (r : Ticket) (z : Tape k) (d : ℕ) :
    center j s r (loaded j s hj r z) d = center j s r z d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [center,center,ih,loadBit]

theorem loadStop (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (a : Bucket n)
    (r : Ticket) (z : Tape k) :
    stopped j s g a r (loaded j s hj r z) = stopped j s g a r z := by
  have e : test j (s,g) a r (loaded j s hj r z) = test j (s,g) a r z := by
    funext d
    simp only [test,loadCenter,loadBit]
    rfl
  simp only [stopped,e]

#print axioms loadEq
#print axioms loadStop

def historyFee (j : Fin 44) (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (r : Ticket) (b : Bucket (n+1)) :=
  let a := fun i : Fin n => b i.succ
  let z := draw k (b 0)
  (Event.width k : ℚ) * 2^(cut j s hj).val *
    Masks.ind (getHead (cut j s hj) z = prescribed j s hj k r) *
    (2 * Masks.ind (Event.turn (a (g 2)) (cut j s hj).val =
      (firstFrame k r j.val).turnBit false) *
      (Masks.ind (initial j s g k a r) * stopped j s g a r z))

def physicalFee (j : Fin 44) (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (r : Ticket) (b : Bucket (n+1)) :=
  historyFee j s hj g k r b * Masks.ind (Reentry.Uniform2754.HighSource.suffix k (n+1) r j.val b)

theorem physicalAvg (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (a : Bucket n) (r : Ticket) :
    avg (forcedFee (k:=k) j s hj g a r) =
      avg (fun x => physicalFee j s hj g k r (Fin.cons x a)) := by
  let F := fun z : Tape k => 2 * Masks.ind (Event.turn (a (g 2)) (cut j s hj).val =
    (firstFrame k r j.val).turnBit false) *
      (Masks.ind (initial j s g k a r) * (stopped j s g a r z *
        Masks.ind (Reentry.Uniform2754.HighSource.suffix k (n+1) r j.val
          (Fin.cons ((draw k).symm z) a))))
  have eq (z : Tape k) : forcedFee j s hj g a r z =
      F (putHead (cut j s hj) (prescribed j s hj k r) z) := by
    change forcedFee j s hj g a r z = F (loaded j s hj r z)
    simp only [forcedFee,addedFee,added,loadEq,F,loadStop]
  rw [funext eq]
  rw [headAvg,avgCongr (draw k) (fun x => physicalFee j s hj g k r (Fin.cons x a))]
  apply congrArg avg
  funext z
  simp only [F,physicalFee,historyFee,Fin.cons_succ,Fin.cons_zero,Equiv.apply_symm_apply]
  ring

theorem uniformAvg (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (r : Ticket) :
    avg (fun z : Tape k => avg (fun a => forcedFee j s hj g a r z)) =
      avg (physicalFee j s hj g k r) := by
  rw [Paired.swapAvg,avgCongr (Fin.consEquiv (fun _ : Fin (n+1) => Ticket)).symm
    (physicalFee j s hj g k r),avgProd]
  simp only [physicalAvg,Equiv.symm_symm]
  exact Paired.swapAvg _

def uniformPrice (i : Fin 25) (j : Fin 44) (k : Fin 3) (hj : j.val ≤ 27) (s : Fin 3) :=
  Load.unitCap k * avg (fun r => avg (physicalFee j s hj (roles i) k r))

theorem uniformBound (i : Fin 25) (hj : j.val ≤ 27) (s : Fin 3) :
    projectedPrice i j k hj s ≤ uniformPrice i j k hj s := by
  refine (forcedBound i hj s).trans_eq ?_
  simp only [uniformPrice,uniformAvg]

#print axioms physicalAvg
#print axioms uniformBound

theorem historyNN (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (k : Fin 3)
    (r : Ticket) (b : Bucket (n+1)) :
    0 ≤ historyFee j s hj g k r b := by
  have nn (P : Prop) : 0 ≤ Masks.ind P := by unfold Masks.ind;split <;>norm_num
  unfold historyFee
  dsimp only
  exact mul_nonneg (mul_nonneg (by positivity) (nn _))
    (mul_nonneg (mul_nonneg (by norm_num) (nn _)) (mul_nonneg (nn _) (stoppedNN ..)))

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

theorem rankPast {u v : Ticket} (h : agree (alignedStart j/4) u.2 v.2) (d : ℕ)
    (lo : d < alignedStart j) : Event.digits u d = Event.digits v d := by
  have m : (alignedStart j)%4 = 0 := by unfold alignedStart remaining;omega
  exact digitEq h (by omega)

theorem initialRanks (g : Fin 3 ↪ Fin n) (k : Fin 3)
    (r r' : Ticket) (a b : Bucket n)
    (er : r.1 = r'.1) (ea : ∀ i,(a i).1 = (b i).1)
    (qr : agree (alignedStart j/4) r.2 r'.2)
    (qa : ∀ i,agree (alignedStart j/4) (a i).2 (b i).2) :
    initial j s g k a r ↔ initial j s g k b r' := by
  have tape : Event.tapes k a = Event.tapes k b := by
    unfold Event.tapes
    have p : (fun i => (Event.path k (a i)).site) = fun i => (Event.path k (b i)).site :=
      funext fun i => congrArg Contacts.Path.site (samePath k (ea i))
    have t : (fun i => Event.turn (a i)) = fun i => Event.turn (b i) :=
      funext fun i => congrArg Contacts.Path.dir (samePath k (ea i))
    simp only [p,t]
  have f : firstFrame k r j.val = firstFrame k r' j.val := by
    unfold firstFrame
    rw [samePath k er]
  have d (t : ℕ) (hi : t ≤ j.val) :
      Direct (Event.tapes k b) (Event.path k r') (Event.digits ∘ a) (Event.digits r) t ↔
      Direct (Event.tapes k b) (Event.path k r') (Event.digits ∘ b) (Event.digits r') t := by
    have l : t < alignedStart j := by unfold alignedStart;omega
    simp only [Direct,GoodSend,Function.comp_apply,rankPast qr t l,fun i => rankPast (qa i) t l]
  simp only [initial,f,tape,samePath k er,First,d _ le_rfl]
  apply and_congr_left'
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun t => imp_congr_right fun h => or_congr (d t h.le) Iff.rfl

#print axioms historyNN
#print axioms initialRanks

theorem stoppedRanks (g : Fin 3 ↪ Fin n) (k : Fin 3)
    (r r' x x' : Ticket) (a b : Bucket n)
    (er : r.1 = r'.1) (ex : x.1 = x'.1) (ea : ∀ i,(a i).1 = (b i).1)
    (qr : agree (alignedStart j/4) r.2 r'.2)
    (qx : agree (alignedStart j/4) x.2 x'.2)
    (qa : ∀ i,agree (alignedStart j/4) (a i).2 (b i).2) :
    stopped j s g a r (draw k x) = stopped j s g b r' (draw k x') := by
  have f : firstFrame k r j.val = firstFrame k r' j.val := by
    unfold firstFrame;rw [samePath k er]
  have tr : Event.turn x = Event.turn x' := congrArg Contacts.Path.dir (samePath k ex)
  have cb (d : ℕ) : centerBit j s r (draw k x) d = centerBit j s r' (draw k x') d := by
    unfold centerBit
    rw [f]
    split
    · rfl
    split
    · exact congrFun tr _
    rfl
  have pos (d : ℕ) : center j s r (draw k x) d = center j s r' (draw k x') d := by
    induction d with
    | zero => rw [center,center,samePath k er]
    | succ d ih => rw [center,center,ih,cb]
  have ok (d : ℕ) (u : d ≤ remaining j) :
      test j (s,g) a r (draw k x) d ↔ test j (s,g) b r' (draw k x') d := by
    have h : j.val+d < alignedStart j := by unfold alignedStart;omega
    have z : Paths.ordinary (draw k x).2.1 (j.val+d) = Paths.ordinary (draw k x').2.1 (j.val+d) :=
      rankPast qx _ h
    have dir (i) : Event.turn (a i) = Event.turn (b i) := congrArg Contacts.Path.dir (samePath k (ea i))
    simp only [test,pos,cb,z,samePath k er,rankPast qr _ h,fun i => samePath k (ea i),
      dir,fun i => rankPast (qa i) _ h]
  unfold stopped
  apply sum_congr rfl
  intro e _
  have testEq : passesUntil (remaining j) (test j (s,g) a r (draw k x)) e.val ↔
      passesUntil (remaining j) (test j (s,g) b r' (draw k x')) e.val := by
    unfold passesUntil
    refine and_congr_right fun l => and_congr (imp_congr_right fun _ => not_congr (ok _ l)) ?_
    exact forall_congr' fun d => imp_congr_right fun _ => imp_congr_right fun h =>
      imp_congr_right fun _ => ok d h
  have out (l : Fin n) (i p : ℕ) : outside j e.val g k a r l i p ↔ outside j e.val g k b r' l i p := by
    simp only [outside,samePath k (ea l),samePath k er]
  simp only [testEq,meter,charge,witness,out]

theorem historyRanks (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (k : Fin 3)
    (r r' : Ticket) (a b : Bucket (n+1))
    (er : r.1 = r'.1) (ea : ∀ i,(a i).1 = (b i).1)
    (qr : agree (alignedStart j/4) r.2 r'.2)
    (qa : ∀ i,agree (alignedStart j/4) (a i).2 (b i).2) :
    historyFee j s hj g k r a = historyFee j s hj g k r' b := by
  let A := fun i : Fin n => a i.succ
  let B := fun i : Fin n => b i.succ
  have f : firstFrame k r j.val = firstFrame k r' j.val := by
    unfold firstFrame;rw [samePath k er]
  have core {x y : Ticket} (e : x.1 = y.1) : (draw k x).1 = (draw k y).1 := by
    change (Event.owner k x,fun i : Fin 44 => Event.turn x i.val) =
      (Event.owner k y,fun i : Fin 44 => Event.turn y i.val)
    simp only [Event.owner,Event.turn,e]
  have turn (i) : Event.turn (a i) = Event.turn (b i) := congrArg Contacts.Path.dir (samePath k (ea i))
  have own : Event.owner k r = Event.owner k r' := congrArg Prod.fst (core er)
  have bit : Event.turn r = Event.turn r' := congrArg Contacts.Path.dir (samePath k er)
  have q := initialRanks (s:=s) g k r r' A B er (fun i => ea i.succ) qr (fun i => qa i.succ)
  have w := stoppedRanks (s:=s) g k r r' (a 0) (b 0) A B er (ea 0)
    (fun i => ea i.succ) qr (qa 0) (fun i => qa i.succ)
  unfold A B at q w
  simp only [historyFee,q,w,prescribed,getHead,f,turn,own,bit,core (ea 0)]

#print axioms historyRanks

end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
