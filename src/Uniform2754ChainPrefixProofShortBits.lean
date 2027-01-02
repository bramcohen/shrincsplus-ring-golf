import Uniform2754ChainPrefixProofUnsigned
import Uniform2754ChainRepairGapClipSingle
import Uniform2754ChainRepairGapClipGrow
import Alias29ContactsPairRankReserved
import Alias29ContactsPairRankSlots
import Alias29ContactsPairProjectFast
import Alias29ContactsPairRankMenu
import Alias29ContactsPairRankEval
import Alias29ContactsPairRankLiteEq
import Alias29ContactsPairRankBits
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}




variable {Y : Pay}


open _root_.Alias29.CDF
variable (b : Fin 11) (c u k : ℕ) (p : Bool → ℕ) (m : Mask) (t : Quad) (R : ℕ)
def item (i : Fin 4) (x : Bool) :=
  if i∈m then ∏ o : Bool,
    shortBooth b c u (stencil b.val (fun _ => x)) (some (i,o)) .pending (some (side i)) t R
  else 1

theorem sites (x : Bits 4) :
    (∏ y : ↥m × Bool, shortBooth b c u (stencil b.val x) (some (y.1.val,y.2))
      .pending (some (Paired.hue y)) t R) = ∏ i, item b c u m t R i (x i) := by
  rw [Fintype.prod_prod_type]
  unfold item
  rw [←prod_filter,filter_mem_eq_inter,univ_inter,prod_subtype m (fun j => Iff.rfl)]
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro o _
  simp only [shortBooth,offers,stencil,Paired.hue]

def groupedTerm :=
  fees p m *
    (shortBooth b c u (fun _ => false) none .centered none t R ^ k *
    (∏ a, shortBooth b c u (fun _ => false) none .pending (some a) t R ^
      room (Paired.hue (m:=m)) p a)) *
    ∏ i, ∑ d, item b c u m t R i d

theorem foldFour : (∑ z : Bits 4, shortTerm b c u k p m (stencil b.val z) t R) =
    groupedTerm b c u k p m t R := by
  rw [groupedTerm,Fintype.prod_sum,mul_sum]
  apply sum_congr rfl
  intro z _
  rw [shortTerm,sites,← mul_assoc]
  rfl

def signedTerm (d : Mask) (neg : Bool) :=
  ∑ a : Fin (radix b.val), ∑ x : Masks.Mask,
    sideWeight neg (orientInt (fixedMask c d) x) * ((if m.Nonempty then 1 else 4) *
      groupedTerm b c u k p m (testShort b c a x) R)

theorem unfoldSide (i flag neg : Bool) :
    unsigned b c u k i p flag neg R =
    ∑ d : Mask, if byFlag i d = flag ∧ fits c d then
      signedTerm b c u k p (needMask i d) R d neg else 0 := by
  unfold unsigned
  apply sum_congr rfl
  intro d _
  split
  · rw [signedTerm,sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [←mul_sum,←mul_sum,foldFour]
  rfl

end Mixed.Ending
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}




variable {Y : Pay}


open _root_.Alias29.CDF
variable (b : Fin 11) (c u k : ℕ) (p : Bool → ℕ) (m : Mask) (t : Quad) (R : ℕ)

theorem trimmed (g : Status) (o : Option Bool) (q : Choice) (h : admits c q) :
    shortField b c g o t R q = sliceNum b.val g o false t (2^(3-c)*R) q := by
  unfold admits at h
  by_cases e : o = band g q
  · by_cases w : q.shape = .dark
    · simp [shortField,sliceNum,stayNum,rawNum,mass16,e,w]
    rw [shortField,mass16,if_pos (And.intro e h)]
    by_cases v : (q.shape.atSlot 3).live=true <;>
      simp [sliceNum,stayNum,rawNum,e,w,v] <;> ring
  simp [shortField,sliceNum,mass16,rawNum,e]

def sDigit (i : Fin 4) :=
  ((slotItems i).map (shortField b c .pending (some (side i)) t R)).sum

theorem silent (i : Fin 4) (x y : Bool) (h : ∀ j,t j≤cap b.val+1) (hi : i.val ≤ c) :
    shortField b c .pending (some (side i)) t R (.muted i.val x y) =
    (if x then 64 else 16)*radix b.val := by
  apply Eq.trans (trimmed b c t R _ _ _ _)
  · exact silentPrice _ _ _ _ _ _ _ h
  simp [admits,Choice.shape,Run.first,Run.finalBit,hi]

theorem itemSum (h : ∀ j,t j≤cap b.val+1) (i : Fin 4)
    (hi : i∈m → i.val ≤ c) (hb : 0<b.val) :
    (∑ x, item b c u m t R i x) =
    if i∈m then (if i.val<starts u b.val then 0 else
      128*radix b.val * (16*radix b.val+sDigit b c t R i)) else 2 := by
  by_cases a : i∈m
  · by_cases e : i.val<starts u b.val
    · simp [item,shortBooth,offers,a,e,Fintype.prod_bool]
    have y : 0<4*b.val+i.val := by omega
    let F := shortField b c .pending (some (side i)) t R
    have z (x : Bool) (o : Bool) :
        shortBooth b c u (stencil b.val (fun _ => x)) (some (i,o))
          .pending (some (side i)) t R = ((Choice.reserved i.val o x).map F).sum := by
      simp [shortBooth,offers,Status.live,e,stencil,y,F]
    have r (x : Bool) : ((Choice.reserved i.val true x).map F).sum = 128*radix b.val := by
      simp only [Choice.reserved,if_true,List.map_cons,List.map_nil,List.sum_nil,List.sum_cons,
        F,silent b c t R _ _ _ h (hi a)]
      simp;ring
    simp only [item,a,if_true,Fintype.prod_bool,z,r,←mul_sum,reservedSum,if_neg e,sDigit]
    unfold F
    rw [silent b c t R i false false h (hi a)]
    rfl
  simp [item,a]

end Mixed.Ending
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}




variable {Y : Pay}


open _root_.Alias29.CDF
variable (b : Fin 11) (c u k : ℕ) (p : Bool → ℕ) (m : Mask) (t : Quad) (R : ℕ)

theorem rejected (g : Status) (o : Option Bool) (q : Choice) (h : ¬ admits c q) :
    shortField b c g o t R q = 0 := by
  unfold admits at h
  simp [shortField,mass16,h]

def cutSpan (i j : ℕ) :=
  if j≤c then exitSpan b.val t i j else 0

def cutCenter :=
  cutSpan b c t 0 0 + cutSpan b c t 0 1 + cutSpan b c t 0 2 + cutSpan b c t 0 3 +
    closeSpan b.val t (2^(3-c)*R) 0

theorem shortInit (h : ∀ i,t i≤cap b.val+1) (j : ℕ) (hj : j<4) :
    shortField b c .centered none t R (.plain (.initial j)) = cutSpan b c t 0 j := by
  rw [cutSpan]
  split
  · rw [trimmed _ _ _ _ _ _ _ (by
      right
      refine ⟨Nat.zero_le _,Or.inr ?_⟩
      simp only [Choice.shape,Run.finalBit];omega)]
    exact startPay b.val t _ false j hj h
  apply rejected
  interval_cases j <;> simp [admits,Choice.shape,Run.atSlot,Event.live,Run.finalBit,Run.first] <;> omega

theorem centerAmount (h : ∀ i,t i≤cap b.val+1) :
    shortBooth b c u (fun _ => false) none .centered none t R = cutCenter b c t R := by
  have p : Paired.menu .centered u b.val =
      [.initial 0,.initial 1,.initial 2,.initial 3,.initial 4] := rfl
  have last : admits c (.plain (.initial 4)) := Or.inr ⟨Nat.zero_le _,Or.inl rfl⟩
  simp only [shortBooth,offers,p,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,cutCenter]
  rw [shortInit b c t R h 0 (by decide),shortInit b c t R h 1 (by decide),
      shortInit b c t R h 2 (by decide),shortInit b c t R h 3 (by decide),
      trimmed b c t R .centered none _ last,startKeep b.val t _ false h]
  simp [add_assoc]

end Mixed.Ending
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}




variable {Y : Pay}


open _root_.Alias29.CDF
variable (b : Fin 11) (c u k : ℕ) (p : Bool → ℕ) (m : Mask) (t : Quad) (R : ℕ)

def shortOff (i : Fin 4) :=
  if i.val≤c then feeVisitor b.val t i + (feeSender b.val false t i +
    ((after i).map (fun j => if j=4 then closeSpan b.val t (2^(3-c)*R) (i.val+1)
      else cutSpan b c t (i.val+1) j)).sum) else 0

theorem shortJoin (h : ∀ j,t j≤cap b.val+1) (i : Fin 4) (hi : i.val≤c)
    (j : ℕ) (hj : j ∈ after i) :
    shortField b c .pending (some (side i)) t R (.plain (.joins i.val j)) =
    if j=4 then closeSpan b.val t (2^(3-c)*R) (i.val+1)
      else cutSpan b c t (i.val+1) j := by
  obtain ⟨a,w⟩ := validAfter i j hj
  have pay := joinFee b.val false t (2^(3-c)*R) i j a w h
  unfold slotFee feeJoin at pay
  by_cases e : j=4
  · have ok : admits c (.plain (.joins i.val j)) := by
      right
      refine ⟨hi,Or.inl ?_⟩
      subst j
      fin_cases i <;> rfl
    rw [trimmed b c t R _ _ _ ok]
    simpa only [e,↓reduceIte] using pay
  rw [if_neg e,cutSpan]
  split
  · have ok : admits c (.plain (.joins i.val j)) := by
      right
      refine ⟨hi,Or.inr ?_⟩
      simp only [Choice.shape,Run.finalBit];omega
    rw [trimmed b c t R _ _ _ ok]
    simpa only [if_neg e] using pay
  apply rejected
  have ne : i.val≠3 := by omega
  have ns : ¬ 3 < i.val := by omega
  have nj : ¬ 3 < j := by omega
  simp [admits,Choice.shape,Run.atSlot,Event.live,Run.finalBit,Run.first,ne,Ne.symm ne,ns,nj]
  split_ifs <;> simp [Event.live] <;> omega

theorem shortOffEq (h : ∀ j,t j≤cap b.val+1) (i : Fin 4) :
    sDigit b c t R i = shortOff b c t R i := by
  rw [shortOff]
  split
  next hi =>
    let F := shortField b c .pending (some (side i)) t R
    have visit : F (.plain (.visit i.val)) = feeVisitor b.val t i := by
      unfold F
      rw [trimmed b c t R _ _ _ (by simp [admits,Choice.shape,Run.first,Run.finalBit,hi])]
      exact visitor _ _ _ _ _ h
    have send : F (.plain (.send i.val)) = feeSender b.val false t i := by
      unfold F
      rw [trimmed b c t R _ _ _ (by simp [admits,Choice.shape,Run.first,Run.finalBit,hi])]
      exact sender _ _ _ _ _ h
    rw [sDigit,slotItems,inRuns,afterStreaks]
    simp only [List.map_cons,List.sum_cons,show shortField b c .pending (some (side i)) t R = F from rfl,
      visit,send,List.map_map]
    congr 3
    apply List.map_congr_left
    exact fun j hj => shortJoin b c t R h i hi j hj
  next hi =>
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
    have off : q.shape.first=i.val ∧ q.shape ≠ .dark := by
      have check : ∀ r : Fin 4, ∀ x ∈ slotItems r, x.shape.first=r.val ∧ x.shape≠.dark := by decide
      exact check _ _ hq
    apply rejected
    simp [admits,off.1,off.2,hi]

end Mixed.Ending
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}




variable {Y : Pay}


open _root_.Alias29.CDF
variable (b : Fin 11) (c u k : ℕ) (p : Bool → ℕ) (m : Mask) (t : Quad) (R : ℕ)

def clipped (t : Quad) : Quad := fun i => if i.val ≤ c then t i else cap b.val + 1

theorem clippedTest (a : Fin (radix b.val)) (x : Masks.Mask) :
    clipped b c (testRank b.val a x) = testShort b c a x := by
  funext i
  by_cases hi : i.val ≤ c <;> simp [clipped,testShort,testRank,hi]

def oneRank (d : Mask) (neg : Bool) (s : Quad) (x : Masks.Mask) : ℤ :=
  ((sideWeight neg (orientInt (fixedMask c d) x) * ((if m.Nonempty then 1 else 4) *
    groupedTerm b c u k p m (clipped b c s) R) : ℕ):ℤ)

theorem signedProject (d : Mask) (neg : Bool) (G : ℕ → ℕ → ℕ → ℕ → ℤ)
    (h : ∀ s : Quad, (∀ i,s i ≤ cap b.val+1) →
      oneRank b c u k p m R d neg s (markSlot b.val s) = G (s 0) (s 1) (s 2) (s 3)) :
    (signedTerm b c u k p m R d neg : ℤ) = projectTotal b.val G := by
  rw [←projectBounded b.val _ G h]
  simp only [signedTerm,Nat.cast_sum,oneRank,clippedTest]

end Mixed.Ending
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}




variable {Y : Pay}


open _root_.Alias29.CDF
variable (b : Fin 11) (c u k : ℕ) (p : Bool → ℕ) (m : Mask) (t : Quad) (R : ℕ)

theorem groupValue (i : Fin 4) (a : Bool) (hb : 2≤b.val) :
    ((slotList (starts u b.val) i).map (shortField b c .pending (some a) t R)).sum =
    if a=side i then sDigit b c t R i else 0 := by
  have s : ¬ i.val<starts u b.val := by unfold starts; split_ifs <;> omega
  by_cases y : a=side i
  · simp [slotList,sDigit,s,y]
  simp only [slotList,if_neg s,if_neg y]
  apply List.sum_eq_zero
  intro r hr
  obtain ⟨w,h,rfl⟩ := List.mem_map.mp hr
  simp [shortField,mass16,tagsSlot i w h,y]

def charges (a : Bool) :=
  if a then sDigit b c t R 2 + sDigit b c t R 3
  else sDigit b c t R 0 + sDigit b c t R 1

theorem shortMenu (a : Bool) (hb : 2≤b.val) :
    shortBooth b c u (fun _ => false) none .pending (some a) t R = charges b c t R a := by
  simp only [shortBooth,offers,menuSlots,List.map_cons,List.sum_cons,List.map_append,List.sum_append,
    groupValue b c u t R _ _ hb]
  have dark : shortField b c .pending (some a) t R (.plain .dark)=0 := by
    simp [shortField,mass16,band,Choice.shape]
  rw [dark]
  have y : side 0 = false ∧ side 1 = false ∧ side 2 = true ∧ side 3 = true := by decide
  cases a <;> simp only [charges,y.1,y.2.1,y.2.2.1,y.2.2.2,if_true,Bool.true_eq_false,
    Bool.false_eq_true,if_false,zero_add,add_zero]

end Mixed.Ending
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}




variable {Y : Pay}


open _root_.Alias29.CDF
variable (b : Fin 11) (c u k : ℕ) (p : Bool → ℕ) (m : Mask) (t : Quad) (R : ℕ)

def perBand (a : Bool) :=
  if a then shortOff b c t R 2 + shortOff b c t R 3
  else shortOff b c t R 0 + shortOff b c t R 1

def asked (d : Masks.Mask) (i : Fin 4) :=
  if d i then 128*radix b.val * (16*radix b.val+shortOff b c t R i)
  else 2

def manual (d : Masks.Mask) :=
  (p true).descFactorial (roleCount d true) * (p false).descFactorial (roleCount d false) *
    (cutCenter b c t R ^ k *
      (perBand b c t R true ^ (p true-roleCount d true) *
        perBand b c t R false ^ (p false-roleCount d false))) *
    (asked b c t R d 0*(asked b c t R d 1*(asked b c t R d 2*asked b c t R d 3)))

theorem scope (d : Mask) (i : Bool) (hd : fits c d) : ∀ j ∈ needMask i d, j.val ≤ c := by
  intro j hj
  have h := (mem_filter.mp hj).2
  split at h
  · omega
  have q := hd _ h
  simp only at q
  omega

theorem manualShort (hb : 2 ≤ b.val) (h : ∀ i,t i≤cap b.val+1)
    (hm : ∀ j ∈ m, j.val ≤ c) :
    groupedTerm b c u k p m t R = manual b c k p t R (masksEquiv m) := by
  have y (i : Fin 4) : (∑ x, item b c u m t R i x) = asked b c t R (masksEquiv m) i := by
    rw [itemSum b c u m t R h i (hm i) (by omega)]
    have e : ¬ (i.val < starts u b.val) := by unfold starts;split_ifs <;> omega
    simp [asked,masksEquiv,e,shortOffEq b c t R h]
  have z (a : Bool) : charges b c t R a = perBand b c t R a := by
    simp only [charges,perBand,shortOffEq b c t R h]
  simp only [groupedTerm,fees,room,roleCountEq,y,shortMenu b c u t R _ hb,centerAmount b c u t R h,z,
    Fintype.prod_bool,Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one,manual]
  rfl

end Mixed.Ending
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}




variable {Y : Pay}


open _root_.Alias29.CDF
variable (b : Fin 11) (c u k : ℕ) (p : Bool → ℕ) (m : Mask) (t : Quad) (R : ℕ)

def costAt (d e : Masks.Mask) (neg : Bool) (s : Quad) : ℤ :=
  let sign := sideWeight neg (signProduct e (markSlot b.val s))
  if sign = 0 then 0 else
    (sign * ((if d 0 || d 1 || d 2 || d 3 then 1 else 4) *
      manual b c k p (clipped b c s) R d) : ℕ)

def wholeCost (d e : Masks.Mask) (neg : Bool) :=
  (_root_.Alias29.PairLite.totalCost b.val (fun x y z w =>
    costAt b c k p R d e neg ![x,y,z,w])).toNat

theorem manualPrice (d : Mask) (neg : Bool) (hb : 2≤b.val)
    (hm : ∀ j∈m, j.val ≤ c) :
    signedTerm b c u k p m R d neg =
    wholeCost b c k p R (masksEquiv m) (masksEquiv (fixedMask c d)) neg := by
  rw [wholeCost,RapidRank.totalLite]
  apply (Int.toNat_natCast _).symm.trans
  apply congrArg Int.toNat
  apply signedProject
  intro s h
  have w : (![s 0,s 1,s 2,s 3] : Quad) = s := by funext i;fin_cases i <;> rfl
  have h' (i) : clipped b c s i ≤ cap b.val+1 := by unfold clipped;split;exact h _;exact le_rfl
  have he : m.Nonempty ↔ (masksEquiv m 0 || masksEquiv m 1 || masksEquiv m 2 || masksEquiv m 3)=true := by
    simp [masksEquiv,Finset.Nonempty,Fin.exists_fin_succ,or_assoc]
  simp only [w,oneRank,costAt,signProductEq,manualShort b c u k p m _ R hb h' hm,he]
  by_cases h0 : sideWeight neg (signProduct (masksEquiv (fixedMask c d)) (markSlot b.val s)) = 0 <;> simp [h0]

end Mixed.Ending
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}




variable {Y : Pay}


open _root_.Alias29.CDF
variable (b : Fin 11) (c u k : ℕ) (p : Bool → ℕ) (m : Mask) (t : Quad) (R : ℕ)

def fitWord (c : ℕ) (d : Masks.Mask) : Bool :=
  (!d 0 || decide (0<c)) && (!d 1 || decide (1<c)) &&
  (!d 2 || decide (2<c)) && (!d 3 || decide (3<c))

def clipWord (c : ℕ) (d : Masks.Mask) : Masks.Mask :=
  fun i => decide (c ≤ i.val) || d i

def flagWord (d : Masks.Mask) : Bool := d 0 || d 1 || d 2 || d 3

def wordTerm (d e : Masks.Mask) (flag neg : Bool) :=
  if flagWord d = flag ∧ fitWord c e then wholeCost b c k p R d (clipWord c e) neg else 0

theorem wordExact (d : Mask) (i flag neg : Bool) (hb : 2≤b.val) :
    (if byFlag i d = flag ∧ fits c d then signedTerm b c u k p (needMask i d) R d neg else 0) =
    wordTerm b c k p R (masksEquiv (needMask i d)) (masksEquiv d) flag neg := by
  have fix : clipWord c (masksEquiv d) = masksEquiv (fixedMask c d) := by
    funext j;simp [clipWord,masksEquiv,fixedMask]
  have ff : flagWord (masksEquiv (needMask i d)) = byFlag i d := by
    rw [Bool.eq_iff_iff]
    simp [byFlag,flagWord,masksEquiv,←Finset.nonempty_iff_ne_empty,Finset.Nonempty,
      Fin.exists_fin_succ,or_assoc]
  have hit : fitWord c (masksEquiv d) = true ↔ fits c d := by
    simp [fitWord,masksEquiv,fits,Fin.forall_fin_succ,or_iff_not_imp_left,and_assoc]
  simp only [wordTerm,ff,hit,fix]
  split
  · rename_i h
    exact manualPrice b c u k p _ R d neg hb (scope c d i h.2)
  rfl

def bitsSum (i flag neg : Bool) :=
  trio (fun a x r => wordTerm b c k p R ![i,a,x,r] ![a,x,r,false] flag neg)

theorem sumBits (i flag neg : Bool) (hb : 2≤b.val) (hc : c<4) :
    unsigned b c u k i p flag neg R = bitsSum b c k p R i flag neg := by
  let F (m d : Mask) := wordTerm b c k p R (masksEquiv m) (masksEquiv d) flag neg
  rw [unfoldSide]
  trans ∑ d : Mask, if pending d = false then F (needMask i d) d else 0
  · apply sum_congr rfl
    intro d _
    by_cases e : pending d = false
    · rw [if_pos e]; exact wordExact b c u k p R d i flag neg hb
    have h : ¬ fits c d := by
      intro v
      have h3 : (3 : Fin 4) ∈ d := by simpa [pending] using e
      have := v _ h3
      change 3 < c at this
      omega
    simp [e,h]
  rw [splitPending]
  simp only [F,bitsSum,fromBits,Equiv.apply_symm_apply]

end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
