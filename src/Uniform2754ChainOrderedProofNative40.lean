import Uniform2754ChainOrderedProofNative44
import Uniform2754ChainOrderedProofNativeAir
import Uniform2754ChainOrderedProofCohort40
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

theorem activePath (k : Fin 3) (B : ℕ) (s : Ranks (Fin n)) (h : Bucket n) :
    Event.path k ∘ activeBucket k B s h = Event.path k ∘ h := by
  funext i
  rw [Function.comp_apply,Function.comp_apply,←Reentry.Partial.restore k (activeBucket k B s h i),
    ←Reentry.Partial.restore k (h i)]
  simp only [activeBucket,activeTicket,Equiv.apply_symm_apply]

open Reentry.Uniform2754.HighSource.Return.OrbitBill
namespace Fourth

theorem activeKept (k : Fin 3) (B : ℕ) (s : Ranks (Fin n)) (h : Bucket n) :
    kept k (activeBucket k B s h)=kept k h := by
  funext i
  simp only [kept,activeBucket,activeTicket,Equiv.apply_symm_apply]

theorem fixedPaint (k : Fin 3) (s r : Vector11) (x : Ticket) (z : Core k) (d : Col) :
    activeTicket k z 10 s (repaint k x r d) =
      repaint k (activeTicket k z 10 s x) r d := by
  simp only [activeTicket,repaint,Equiv.apply_symm_apply]
  have u : (fun i : Fin 11 => if i.val < 10 then s i else mix10 (draw k x).2.1 r i) =
      mix10 (fun i => if i.val < 10 then s i else (draw k x).2.1 i) r := by
    funext i
    by_cases e : i.val<10 <;> simp [mix10,e]
  rw [u]

theorem paintOwners (k : Fin 3) (s r : Ranks (Fin n)) (h : Bucket n) :
    activeBucket k 10 s (repaintAll k h r) = repaintAll k (activeBucket k 10 s h) r := by
  funext i
  have u := fixedPaint k (fun t => s.1 t i) (fun t => r.1 t i) (h i) (draw k (h i)).1 (kept k h i)
  simpa only [repaintAll,activeBucket,kept,repaint,Equiv.apply_symm_apply,activeTicket] using u

theorem bindFour {A : Fin n → Finset (Core k)} (v : Reentry.Uniform2754.HighSource.LateCount.Full.Population k n p.val x)
    (eq : v.H=onCore k ∘ A) (B : ℕ) (s : Ranks (Fin n))
    (F : Bucket n → ℚ) (h : ∀ y, F y ≤ if Reentry.Uniform2754.HighSource.history v.H y ∧
      evidence k p m x (activeBucket k B s y) then terminalBatch k x y else 0) :
    (∑ y, F y) ≤ ∑ L ∈ batches (p:=p) v m, Batch40.raw (populationBatch v L) k x := by
  let f := fun (L : List (Cover.Mark (Fin n))) (b : Bucket n) =>
    if b ∈ Fintype.piFinset (populationBatch v L) then terminalBatch k x b else 0
  have nn (L b) : 0 ≤ f L b := by unfold f;split;exact terminalNN ..;exact le_rfl
  have step (L : List (Cover.Mark (Fin n))) :
      Batch40.raw (populationBatch v L) k x = ∑ b, f L b := by
    unfold f
    rw [←sum_filter,filter_mem_eq_inter,univ_inter];rfl
  simp_rw [step]
  rw [sum_comm (s:=batches _ _)]
  refine sum_le_sum fun b _ => (h b).trans ?_
  split
  next e =>
    let L := chooseList k p m x (activeBucket k B s b)
    have w : L ∈ batches (p:=p) v m := mem_image_of_mem _
      (mem_filter.mpr ⟨mem_univ _,e.2,oldBatch v eq B s b e.1⟩)
    refine le_trans ?_ (single_le_sum (f:=fun L => f L b) (fun _ _ => nn ..) w)
    unfold f
    rw [if_pos]
    unfold L chooseList
    rw [dif_pos e.2]
    exact oldSlots v eq B s b e.1 e.2.2.choose_spec.1
  exact sum_nonneg fun _ _ => nn ..


variable {A : Fin n → Finset (Core k)} {z : Core k}
def paidEvent (p : Fin 44) (m : Fin 9) (z : Core k) (s : Ranks (Fin n))
    (A : Fin n → Finset (Core k)) :=
    rebid p.val 10 z s A (completeClass p.val (span p.val) (span_le p.val) m)

theorem invoice (hi : p.val <40) (ord : ordered p m) (s : Ranks (Fin n))
    (x : Ticket) (h : Bucket n) :
    avg (fun r : Ranks (Fin n) => avg (fun d =>
      Masks.ind (paidEvent p m z s A (repaint k x r.2 d) (repaintAll k h r)))) ≤
      if Reentry.Uniform2754.HighSource.history (onCore k ∘ A) h ∧
        evidence k p m (Close.anchor p.val 10 z s.2 x) (activeBucket k 10 s h)
      then terminalBatch k (Close.anchor p.val 10 z s.2 x) h else 0 := by
  let y := Close.anchor p.val 10 z s.2 x
  have valid (r : Ranks (Fin n)) (d : Col)
      (e : paidEvent p m z s A (repaint k x r.2 d) (repaintAll k h r)) :
      Reentry.Uniform2754.HighSource.history (onCore k ∘ A) h ∧
      evidence k p m y (activeBucket k 10 s h) ∧
      finalFour (Event.path k y) (Event.path k ∘ h) r d (kept k h) := by
    have q := rebidApply s (completeClass p.val (span p.val) (span_le p.val) m)
      (repaint k x r.2 d) (repaintAll k h r) e
    have c : (draw k (repaint k x r.2 d)).1=(draw k x).1 := by
      rw [repaint,Equiv.apply_symm_apply]
    rw [paintOwners,c,fixedPaint] at q
    have u := extracted hi ord r d q.2
    rw [activePath,activeKept] at u
    refine ⟨?_,u⟩
    intro i
    have g := q.1 i
    simp only [Function.comp_apply,onCore,repaintAll,repaint,Equiv.apply_symm_apply] at g
    exact g
  split
  · refine avgMono fun r => avgMono fun d => indicMono ?_
    exact fun e => (valid r d e).2.2
  next no =>
    let : Nonempty (Ranks (Fin n)) := ⟨s⟩
    have zero (r : Ranks (Fin n)) (d : Col) :
        Masks.ind (paidEvent p m z s A (repaint k x r.2 d) (repaintAll k h r))=0 :=
      if_neg (fun e => no ⟨(valid r d e).1,(valid r d e).2.1⟩)
    simp only [zero,avgConst,le_refl]

theorem physicalPaid (lo : 36≤p.val) (hi : p.val<40) (ord : ordered p m) (s : Ranks (Fin n))
    {T : Fin n → Finset (Core k)} {M : Fin n → ℚ}
    {g : Fin n → Paired.Status} {d : Fin n → ℤ} {inner : Fin n}
    (packet : LivePacket k A (routeOf k z) p.val M g d inner) (sub : ∀ a,T a⊆A a)
    {q : ℚ} (nn : 0 ≤ q)
    (bound : ∀ x : Ticket, ∀ pre : Paired.Forest.Prefix (p.val+1) (routeOf k z) (Event.path k x),
        basket40 p m (cohort40 p m (packet.population p.isLt pre)) ≤
        (∏ a, (Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit (g a):ℚ))*q) :
    ∑ a∈Fintype.piFinset T,fixedCell p.val 10 z s (completeClass p.val (span p.val) (span_le p.val) m) a ≤ (∏ a,M a)*q := by
  refine coveredBill (b:=10) packet s (completeClass p.val (span p.val) (span_le p.val) m) sub q nn ?_
  change avg (fun x => avg (fun h => Masks.ind (paidEvent p m z s A x h))) ≤ _
  rw [refreshMean k]
  refine le_trans (b := avg fun _ : Ticket => probability
    (Reentry.Uniform2754.HighSource.history (onCore k ∘ A)) *
    ((∏ a, (Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit (g a):ℚ))*q)) ?_
    (by rw [avgConst,mul_assoc])
  apply avgMono
  intro x
  have pre := activePrefix (z:=z) p.val p.isLt (draw k x).1 10 s.2 x
  let v := packet.population p.isLt pre
  have cmp := (reindex v ord lo hi (innerNN v p)).trans_eq (folded _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cmp.trans (bound _ pre)) (nonnegAvg _))
  refine le_trans (div_le_div_of_nonneg_right
    (bindFour (k:=k) (A:=A) (p:=p) (m:=m) v rfl 10 s _ (invoice (A:=A) (z:=z) hi ord s x)) (Nat.cast_nonneg _)) ?_
  rw [sum_div,mul_sum]
  exact sum_le_sum fun _ u => Batch40.pricedNative v u lo hi (onCoreTail v (A:=A) rfl)

#print axioms physicalPaid
end Fourth
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
