import Uniform2754ChainOrderedProofNative40
import Uniform2754ChainOrderedProofNativeBits
import Uniform2754ChainOrderedProofFold
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Reentry.Uniform2754.HighSource.LateCount.Full.Population k n j x)

open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {d g : ℕ} {S : Finset Ticket}

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Reentry.Paired.Forest (fixedCell)
open Reentry.Paired.Forest.Single.Native


variable {m : Fin 9}

open Reentry.Uniform2754.HighSource.Return.OrbitBill
namespace Eighth
theorem fixedPaint (k : Fin 3) (s r : Vector11) (x : Ticket) (z : Core k) (d : Col) :
    activeTicket k z 9 s (repaint k x r d) =
      repaint k (activeTicket k z 9 s x) r d := by
  simp only [activeTicket,repaint,Equiv.apply_symm_apply]
  have u : (fun i : Fin 11 => if i.val < 9 then s i else mix9 (draw k x).2.1 r i) =
      mix9 (fun i => if i.val < 9 then s i else (draw k x).2.1 i) r := by
    funext i
    by_cases e : i.val<9 <;> simp [mix9,e]
  rw [u]

theorem paintOwners (k : Fin 3) (s r : Ranks (Fin n)) (h : Bucket n) (c : Fin n → Col) :
    activeBucket k 9 s (repaintAll k h r c) = repaintAll k (activeBucket k 9 s h) r c := by
  funext i
  have u := fixedPaint k (fun t => s.1 t i) (fun t => r.1 t i) (h i) (draw k (h i)).1 (c i)
  simpa only [repaintAll,activeBucket,repaint,Equiv.apply_symm_apply,activeTicket] using u


theorem bindEight {y : Ticket} (q : SamePast k p.val x y) (same : Event.digits y=Event.digits x) {A : Fin n → Finset (Core k)} (v : Reentry.Uniform2754.HighSource.LateCount.Full.Population k n p.val x)
    (eq : v.H=onCore k ∘ A) (B : ℕ) (s : Ranks (Fin n))
    (F : Bucket n → ℚ) (h : ∀ a, F a ≤ if Reentry.Uniform2754.HighSource.history v.H a ∧
      evidence k p m y (activeBucket k B s a) then terminalBatch k y a else 0) :
    (∑ y, F y) ≤ ∑ L ∈ batches (p:=p) v m, finalBatch (populationBatch v L) k y := by
  let f := fun (L : List (Cover.Mark (Fin n))) (b : Bucket n) =>
    if b ∈ Fintype.piFinset (populationBatch v L) then terminalBatch k y b else 0
  have nn (L b) : 0 ≤ f L b := by unfold f;split;exact terminalNN ..;exact le_rfl
  have step (L : List (Cover.Mark (Fin n))) :
      finalBatch (populationBatch v L) k y = ∑ b, f L b := by
    unfold f
    rw [←sum_filter,filter_mem_eq_inter,univ_inter];rfl
  simp_rw [step]
  rw [sum_comm (s:=batches _ _)]
  refine sum_le_sum fun b _ => (h b).trans ?_
  split
  next e =>
    have old := oldEvidence q same e.2
    let L := chooseList k p m x (activeBucket k B s b)
    have w : L ∈ batches (p:=p) v m := mem_image_of_mem _
      (mem_filter.mpr ⟨mem_univ _,old,oldBatch v eq B s b e.1⟩)
    refine le_trans ?_ (single_le_sum (f:=fun L => f L b) (fun _ _ => nn ..) w)
    unfold f
    rw [if_pos]
    unfold L chooseList
    rw [dif_pos old]
    exact oldSlots v eq B s b e.1 old.2.choose_spec.1
  exact sum_nonneg fun _ _ => nn ..




variable {A : Fin n → Finset (Core k)} {z : Core k}
def paidEvent (p : Fin 44) (m : Fin 9) (z : Core k) (s : Ranks (Fin n))
    (A : Fin n → Finset (Core k)) :=
    rebid p.val 9 z s A (completeClass p.val (span p.val) (span_le p.val) m)

theorem invoice (hi : p.val <36) (ord : ordered p m) (s : Ranks (Fin n))
    (x : Ticket) (h : Bucket n) :
    avg (fun r : Ranks (Fin n) => avg (fun c => avg (fun d =>
      Masks.ind (paidEvent p m z s A (repaint k x r.2 d) (repaintAll k h r c))))) ≤
      if Reentry.Uniform2754.HighSource.history (onCore k ∘ A) h ∧
        evidence k p m (Close.anchor p.val 9 z s.2 x) (activeBucket k 9 s h)
      then terminalBatch k (Close.anchor p.val 9 z s.2 x) h else 0 := by
  let y := Close.anchor p.val 9 z s.2 x
  have valid (r : Ranks (Fin n)) (c : Fin n → Col) (d : Col)
      (e : paidEvent p m z s A (repaint k x r.2 d) (repaintAll k h r c)) :
      Reentry.Uniform2754.HighSource.history (onCore k ∘ A) h ∧
      evidence k p m y (activeBucket k 9 s h) ∧
      finalEight (Event.path k y) (Event.path k ∘ h) r d c := by
    have q := rebidApply s (completeClass p.val (span p.val) (span_le p.val) m)
      (repaint k x r.2 d) (repaintAll k h r c) e
    have cd : (draw k (repaint k x r.2 d)).1=(draw k x).1 := by
      rw [repaint,Equiv.apply_symm_apply]
    rw [paintOwners,cd,fixedPaint] at q
    have u := extracted hi ord r c d q.2
    rw [activePath] at u
    refine ⟨?_,u⟩
    intro i
    have g := q.1 i
    simp only [Function.comp_apply,onCore,repaintAll,repaint,Equiv.apply_symm_apply] at g
    exact g
  split
  · refine avgMono fun r => avgMono fun c => avgMono fun d => indicMono ?_
    exact fun e => (valid r c d e).2.2
  next no =>
    let : Nonempty (Ranks (Fin n)) := ⟨s⟩
    have zero (r : Ranks (Fin n)) (c : Fin n → Col) (d : Col) :
        Masks.ind (paidEvent p m z s A (repaint k x r.2 d) (repaintAll k h r c))=0 :=
      if_neg (fun e => no ⟨(valid r c d e).1,(valid r c d e).2.1⟩)
    simp only [zero,avgConst,le_refl]


def pinnedFee (p : Fin 44) (m : Fin 9) (s : Ranks (Fin n)) (A : Fin n → Finset (Core k))
    (y : Ticket) (h : Bucket n) :=
    if Reentry.Uniform2754.HighSource.history (onCore k ∘ A) h ∧
      evidence k p m y (activeBucket k 9 s h) then terminalBatch k y h else 0

theorem fixedPrice (s : Ranks (Fin n)) (v : Reentry.Uniform2754.HighSource.LateCount.Full.Population k n 35 x)
    (eq : v.H=onCore k ∘ A) (ord : ordered 35 m) :
    (∑ b,avg (pinnedFee 35 m s A (fixed36 x b)))/2 ≤ priceRegion (p:=35) v m := by
  have h := sum_le_sum (s:=univ) fun b _ =>
    bindEight (p:=35) (m:=m) (preserved36 k x b) (fixedDigits x b) v eq 9 s
      (pinnedFee 35 m s A (fixed36 x b)) (by intro y;rw [eq];exact le_rfl)
  unfold avg
  rw [←sum_div,div_right_comm]
  refine le_trans (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right h (by norm_num : (0:ℚ)≤2)) (Nat.cast_nonneg _)) ?_
  rw [sum_comm,sum_div,sum_div,priceRegion,mul_sum]
  apply sum_le_sum
  intro L hl
  refine le_trans (div_le_div_of_nonneg_right (halfMeasureP v hl ord) (Nat.cast_nonneg _)) ?_
  have q := quoteBound (p:=35) v hl
  simp only [netMass,fastMeasureP,true_and]
  split
  · rw [div_right_comm,←mul_div_assoc]
    exact div_le_div_of_nonneg_right q (by norm_num)
  exact q

theorem stripPrice (s : Ranks (Fin n)) (v : Reentry.Uniform2754.HighSource.LateCount.Full.Population k n p.val x)
    (eq : v.H=onCore k ∘ A) (lo : 32≤p.val) (hi : p.val<36) (ord : ordered p m) (ne : p≠35) :
    avg (fun c => avg (pinnedFee p m s A (rolledTarget p x c))) ≤ priceRegion (p:=p) v m := by
  have h := avgMono fun c => bindEight (p:=p) (m:=m) (y:=rolledTarget p x c)
      (pastWide c (by omega)) (by unfold Event.digits rolledTarget;rw [Wide.ranks]) v eq 9 s
      (pinnedFee p m s A (rolledTarget p x c)) (by intro y;rw [eq];exact le_rfl)
  refine le_trans ?_ (le_trans (div_le_div_of_nonneg_right h (Nat.cast_nonneg (α:=ℚ) (Fintype.card (Bucket n)))) ?_)
  · simp only [avg,←sum_div]
    exact (div_right_comm ..).le
  rw [sumAvg8,sum_div,priceRegion,mul_sum]
  apply sum_le_sum
  intro L hl
  rw [netMass,if_neg (fun e => ne e.1)]
  exact (div_le_div_of_nonneg_right (grantedP v hl lo hi ord) (Nat.cast_nonneg _)).trans
    (quoteBound v hl)

theorem physicalPaid (lo : 32≤p.val) (hi : p.val<36) (ord : ordered p m) (s : Ranks (Fin n))
    {T : Fin n → Finset (Core k)} {M : Fin n → ℚ}
    {g : Fin n → Paired.Status} {d : Fin n → ℤ} {inner : Fin n}
    (packet : LivePacket k A (routeOf k z) p.val M g d inner) (sub : ∀ a,T a⊆A a)
    {q : ℚ} (nn : 0 ≤ q)
    (bound : ∀ x : Ticket, ∀ pre : Paired.Forest.Prefix (p.val+1) (routeOf k z) (Event.path k x),
        basket p m (cohort p m (packet.population p.isLt pre)) ≤
        (∏ a, (Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit (g a):ℚ))*q) :
    ∑ a∈Fintype.piFinset T,fixedCell p.val 9 z s (completeClass p.val (span p.val) (span_le p.val) m) a ≤ (∏ a,M a)*q := by
  refine coveredBill (b:=9) packet s (completeClass p.val (span p.val) (span_le p.val) m) sub q nn ?_
  change avg (fun x => avg (fun h => Masks.ind (paidEvent p m z s A x h))) ≤ _
  rw [refreshMean k]
  let P := pinnedFee p m s A
  let fee := (∏ a, (Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit (g a):ℚ))*q
  let total := probability (Reentry.Uniform2754.HighSource.history (onCore k ∘ A))*fee
  have capped (x : Ticket) (pre : Paired.Forest.Prefix (p.val+1) (routeOf k z) (Event.path k x)) :
      priceRegion (p:=p) (packet.population p.isLt pre) m ≤ total := by
    let v := packet.population p.isLt pre
    have cmp := (sumRoute v ord hi (panelPriceNN v p)).trans_eq (compiledBill _ _ _ _)
    exact mul_le_mul_of_nonneg_left (cmp.trans (bound _ pre)) (nonnegAvg _)
  refine le_trans (b := avg fun x => avg (P (Close.anchor p.val 9 z s.2 x)))
    (avgMono fun x => avgMono fun h => invoice (A:=A) (z:=z) hi ord s x h) ?_
  refine le_trans (b := avg fun _ : Ticket => total) ?_ (by rw [avgConst,mul_assoc])
  by_cases e : p=35
  · subst p
    change (avg fun x => avg (P (Close.anchor 35 9 z s.2 x))) ≤ avg fun _ : Ticket => total
    rw [Close.targetMean 9 s.2 z (fun y => avg (P y))]
    apply avgMono
    intro x
    have pre := activePrefix (z:=z) 35 (by decide) (draw k x).1 9 s.2 x
    exact (fixedPrice (A:=A) s (packet.population (by decide) pre) rfl ord).trans (capped _ pre)
  rw [resampleBits (p.val+1) (36-(p.val+1)) (by omega)]
  apply avgMono
  intro x
  have pre := activePrefix (z:=z) p.val p.isLt (draw k x).1 9 s.2 x
  simp_rw [Close.anchorRepaint (d:=36-(p.val+1)) x p.val 9 s.2 z _ (by omega)]
  exact (stripPrice (A:=A) (p:=p) s (packet.population p.isLt pre) rfl lo hi ord e).trans (capped _ pre)
#print axioms physicalPaid
end Eighth
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
