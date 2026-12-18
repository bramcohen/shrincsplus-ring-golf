import Uniform2754ChainOrderedProofWatch
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired Reentry.Uniform2754.HighSource.Return.OrbitBill
variable {p : Fin 44} {m : Fin 9}

def finishColumn (k : Fin 3) (x : Ticket) (c : Col) :=
  repaint k x (draw k x).2.1 c
def closeTag (k : Fin 3) (x : Ticket) := ((Event.path k x).site 44,(draw k x).2.2.1)
theorem finishDraw (k : Fin 3) (x : Ticket) (c : Col) :
    draw k (finishColumn k x c) = ((draw k x).1,(draw k x).2.1,c,(draw k x).2.2.2) := by
  have eq (u : Vector11) : mix9 u u=u := by funext i;unfold mix9;split <;> rfl
  simp only [finishColumn,repaint,Equiv.apply_symm_apply,eq]

theorem finishPast (k : Fin 3) (x : Ticket) (c : Col) (hj : j<44) :
    SamePast k j x (finishColumn k x c) := by
  refine ⟨?_,paintTurn k x _ c hj,fun i hi => paintSite k x _ c (by omega)⟩
  change (draw k (finishColumn k x c)).1.1=(draw k x).1.1
  rw [finishDraw]

theorem finishDigits (k : Fin 3) (x : Ticket) (c : Col) :
    Event.digits (finishColumn k x c)=Event.digits x := by
  funext i
  change Paths.ordinary (draw k (finishColumn k x c)).2.1 i=Paths.ordinary (draw k x).2.1 i
  rw [finishDraw]

def closeSwap (k : Fin 3) (a : Ticket × Col) := (finishColumn k a.1 a.2,(draw k a.1).2.2.1)
theorem closeInvol (k : Fin 3) : Function.Involutive (closeSwap k) := by
  rintro ⟨x,c⟩
  apply Prod.ext
  · apply (draw k).injective
    simp only [closeSwap,finishDraw]
  simp only [closeSwap,finishDraw]

theorem refreshEnd (k : Fin 3) (F : Ticket → ℚ) :
    avg F=avg (fun x => avg (fun c => F (finishColumn k x c))) := by
  have h := avgCongr (closeInvol k).toPerm (fun v => F v.1)
  change avg (fun v : Ticket × Col => F v.1)=avg (fun v : Ticket × Col => F (finishColumn k v.1 v.2)) at h
  simp only [avgProd (A:=Ticket),avgConst] at h
  exact h

def shortGuard (k : Fin 3) (x : Ticket) (b : Bucket n) :=
  PhysicalRanks.fraction ((Event.path k x).site 44) (fun i => closeTag k (b i))

theorem shortMean (k : Fin 3) (x : Ticket) (b : Bucket n) :
    shortGuard k x b =
      avg (fun c : Col => Masks.ind (Guard (Event.terminal k ∘ b) (Event.terminal k (finishColumn k x c)))) := by
  have eq (i : Fin n) : Event.terminal k (b i) = PhysicalRanks.decode i (closeTag k (b i)) := by
    rw [←sameEnd k (b i),drawSite k _ 44 le_rfl];rfl
  unfold shortGuard PhysicalRanks.fraction Masks.pass
  simp only [Function.comp_def,eq,finishColumn,paintedEnd]
  simp only [avg,PhysicalRanks.uniform,←mul_sum,Col,PhysicalRanks.cardColumn,Nat.cast_ofNat]
  ring

theorem closeExtract (k : Fin 3) (x : Ticket) (b : Bucket n) (c : Col) (hi : m.val < 8)
    (h : completeClass p.val (span p.val) (span_le p.val) m k n b (finishColumn k x c)) :
    evidence k p m x b ∧ Guard (Event.terminal k ∘ b) (Event.terminal k (finishColumn k x c)) := by
  have len := (counted _ _ _ _ _ _ _ _ h).2.1 hi
  refine ⟨oldEvidence (finishPast k x c p.isLt) (finishDigits k x c)
    ⟨h.1.1.2,_,?_,len⟩,h.1.1.1.2⟩
  unfold Reentry.Uniform2754.HighSource.selected
  rw [dif_pos h.1]
  exact (physicalShapes k n p.val (span p.val) (finishColumn k x c) b h.1 (span_le _)).choose_spec.1

def shortBill (k : Fin 3) (p : Fin 44) (m : Fin 9) (x : Ticket) (b : Bucket n) :=
  if evidence k p m x b then shortGuard k x b else 0

theorem closeOuter (k : Fin 3) (n : ℕ) (hi : m.val < 8) :
    Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.piece k n p.val m ≤
      Load.unitCap k * avg (fun x => avg (shortBill (n:=n) k p m x)) := by
  let E := completeClass p.val (span p.val) (span_le p.val) m k n
  let F (x : Ticket) (b : Bucket n) := Masks.ind (E b x)
  have eq : Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.piece k n p.val m =
      Load.unitCap k * avg (fun x => avg (F x)) := by
    rw [Paired.swapAvg F,←avgTimes];rfl
  rw [eq,refreshEnd k]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  apply avgMono
  intro x
  rw [Paired.swapAvg (fun c => F (finishColumn k x c))]
  apply avgMono
  intro b
  unfold shortBill
  split
  · rw [shortMean]
    exact avgMono fun c => indicMono fun q => (closeExtract k x b c hi q).2
  next no =>
    have zero (c : Col) : F (finishColumn k x c) b=0 := if_neg (fun q => no (closeExtract k x b c hi q).1)
    simp only [zero,avgConst,le_refl]
#print axioms closeOuter

def shortBatch (U : Fin n → Finset Ticket) (k : Fin 3) (y : Ticket) :=
  ∑ a ∈ Fintype.piFinset U, shortGuard k y a
variable {y : Ticket}
theorem closeRegions (hn : 0<n) (q : SamePast k p.val x y) (same : Event.digits y=Event.digits x)
    (m : Fin 9) :
    (∑ b : Bucket n, shortBill k p m y b) ≤
      ∑ H ∈ regions k hn p.isLt x, let v := representative k hn p.isLt x H
        ∑ L ∈ batches (p:=p) v m, shortBatch (populationBatch v L) k y := by
  let f := fun (H : Region n) (L : List (Cover.Mark (Fin n))) (b : Bucket n) =>
    if b ∈ Fintype.piFinset (populationBatch (representative k hn p.isLt x H) L)
      then shortGuard k y b else 0
  have nn (H L b) : 0 ≤ f H L b := by unfold f;split;exact PhysicalRanks.fractionPos ..;exact le_rfl
  have eq (H : Region n) (L : List (Cover.Mark (Fin n))) :
      shortBatch (populationBatch (representative k hn p.isLt x H) L) k y =
      ∑ b, f H L b := by
    unfold f
    rw [←sum_filter,filter_mem_eq_inter,univ_inter];rfl
  simp_rw [eq]
  simp_rw [sum_comm (s:=batches _ _) (t:=univ)]
  rw [sum_comm (s:=regions _ _ _ _)]
  apply sum_le_sum
  intro b _
  unfold shortBill
  split
  next e =>
    have old := oldEvidence q same e
    obtain ⟨H,hH,hb⟩ := regionCover k hn p.isLt x b old.1
    refine le_trans ?_ (single_le_sum (f:=fun H => ∑ L ∈ batches (p:=p)
      (representative k hn p.isLt x H) m,f H L b) (fun _ _ => sum_nonneg fun _ _ => nn ..) hH)
    let L := chooseList k p m x b
    have w : L ∈ batches (p:=p) (representative k hn p.isLt x H) m :=
      mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,old,hb⟩)
    refine le_trans ?_ (single_le_sum (f:=fun L => f H L b) (fun _ _ => nn ..) w)
    unfold f
    rw [if_pos]
    unfold L chooseList
    rw [dif_pos old]
    refine Fintype.mem_piFinset.mpr fun i => (takeTicket _ _).mpr ⟨hb i,?_⟩
    intro u hu z
    rw [←z]
    exact (Cover.Band.Trail.after _ old.2.choose_spec.1 _ hu).1.2.2.2
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => nn ..

#print axioms closeRegions
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
