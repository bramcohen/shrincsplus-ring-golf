import Uniform2754ChainLateProofRegions
import Uniform2754ChainLateProofFirst
import Uniform2754ChainOrderedProofOwner
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 620000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired
abbrev Col := PhysicalRanks.Column
def mix9 (u v : Vector11) : Vector11 :=
  fun i => if i.val<9 then u i else v i

theorem mixTwice (u v : Vector11) : mix9 (mix9 u v) (mix9 v u)=u := by
  funext i
  unfold mix9
  split <;> rfl

def repaint (k : Fin 3) (x : Ticket) (u : Vector11) (c : Col) : Ticket :=
  let t := draw k x
  (draw k).symm (t.1,mix9 t.2.1 u,c,t.2.2.2)

def tint (k : Fin 3) (x : Ticket) (u : Vector11) := mix9 u (draw k x).2.1

theorem twicePaint (k : Fin 3) (x : Ticket) (u : Vector11) (c : Col) :
    repaint k (repaint k x u c) (tint k x u) (draw k x).2.2.1 = x := by
  simp [repaint,tint,mixTwice]

theorem twiceTint (k : Fin 3) (x : Ticket) (u : Vector11) (c : Col) :
    tint k (repaint k x u c) (tint k x u)=u := by
  simp [repaint,tint,mixTwice]

def repaintAll (k : Fin 3) (b : Bucket n) (r : Paired.Ranks (Fin n)) (c : Fin n → Col) :
    Bucket n := fun i => repaint k (b i) (fun t => r.1 t i) (c i)

abbrev PaintSamples (n : ℕ) := Ticket × Bucket n × Paired.Ranks (Fin n) × (Fin n → Col) × Col

def paintSwap (k : Fin 3) (z : PaintSamples n) : PaintSamples n :=
  let x := z.1
  let b := z.2.1
  let r := z.2.2.1
  let c := z.2.2.2.1
  let d := z.2.2.2.2
  (repaint k x r.2 d,repaintAll k b r c,
    (fun t i => tint k (b i) (fun a => r.1 a i) t,tint k x r.2),
    fun i => (draw k (b i)).2.2.1,(draw k x).2.2.1)

theorem paintTwice (k : Fin 3) : Function.Involutive (paintSwap (n:=n) k) := by
  rintro ⟨x,b,⟨r,u⟩,c,d⟩
  simp only [paintSwap,repaintAll,twicePaint,twiceTint,Prod.mk.injEq,true_and]
  simp [repaint]
  funext i
  exact twicePaint k (b i) (fun t => r t i) (c i)

theorem refreshMean (k : Fin 3) (f : Ticket → Bucket n → ℚ) :
    avg (fun x => avg (f x)) =
    avg (fun x => avg (fun b => avg (fun r : Paired.Ranks (Fin n) =>
      avg (fun c => avg (fun d => f (repaint k x r.2 d) (repaintAll k b r c)))))) := by
  let : Nonempty (Paired.Ranks (Fin n)) :=
    ⟨fun t _ => ⟨0,(Paths.limits t.val).1⟩,fun t => ⟨0,(Paths.limits t.val).1⟩⟩
  have h := avgCongr (paintTwice (n:=n) k).toPerm (fun v => f v.1 v.2.1)
  change avg (fun v : PaintSamples n => f v.1 v.2.1) =
    avg (fun v : PaintSamples n => f (repaint k v.1 v.2.2.1.2 v.2.2.2.2)
      (repaintAll k v.2.1 v.2.2.1 v.2.2.2.1)) at h
  simp only [PaintSamples,avgProd (A:=Ticket),avgProd (A:=Bucket n),
    avgProd (A:=Paired.Ranks (Fin n)),avgProd (A:=Fin n → Col),avgConst (A:=Col),
    avgConst (A:=Fin n → Col),avgConst (A:=Paired.Ranks (Fin n))] at h
  exact h
#print axioms refreshMean
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 620000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired
variable {t : ℕ}

theorem paintedPath (k : Fin 3) (x : Ticket) (u : Vector11) (c : Col) :
    Event.path k (repaint k x u c) = completePath (Event.path k x) c := by
  rw [←Reentry.Partial.restore k (repaint k x u c)]
  simp only [repaint,Equiv.apply_symm_apply]
  have e : (fun i => if i<44 then (routeOf k (draw k x).1).dir i else
      if i=44 then c.1 else if i=45 then c.2.1 else false) =
      (fun i => if i<44 then (Event.path k x).dir i else
      if i=44 then c.1 else if i=45 then c.2.1 else false) := by
    funext i
    split
    · exact sameDir k x i (by assumption)
    rfl
  exact congrArg (travel ((Event.path k x).site 0)) e

theorem paintedEnd (k : Fin 3) (x : Ticket) (u : Vector11) (c : Col) :
    Event.terminal k (repaint k x u c) = PhysicalRanks.realize ((Event.path k x).site 44) c := by
  rw [←sameEnd k (repaint k x u c)]
  simp only [repaint,Equiv.apply_symm_apply,drawSite k x 44 le_rfl]

theorem paintedDigit (k : Fin 3) (x : Ticket) (u : Vector11) (c : Col) (t : ℕ) (hi : t<44) :
    Event.digits (repaint k x u c) t =
      if t<36 then Event.digits x t else Paths.ordinary u t := by
  change Paths.ordinary (draw k (repaint k x u c)).2.1 t =
    if t<36 then Paths.ordinary (draw k x).2.1 t else Paths.ordinary u t
  simp only [repaint,Equiv.apply_symm_apply,Paths.ordinary,dif_pos (show t/4<11 by omega),mix9]
  by_cases h : t<36
  · rw [if_pos (by omega : t/4<9),if_pos h]
  rw [if_neg (by omega : ¬t/4<9),if_neg h]

theorem paintValid (k : Fin 3) (x : Ticket) (b : Bucket n) (r : Paired.Ranks (Fin n))
    (c : Fin n → Col) (d : Col)
    (reg : Event.regular k (repaintAll k b r c) (repaint k x r.2 d)) :
    finalEight (Event.path k x) (Event.path k ∘ b) r d c := by
  let B := repaintAll k b r c
  let X := repaint k x r.2 d
  have tp : Event.tapes k B = paths (fun j => completePath (Event.path k (b j)) (c j)) := by
    have q : (fun j => Event.path k (B j)) = (fun j => completePath (Event.path k (b j)) (c j)) :=
      funext fun j => paintedPath _ _ _ _
    rw [←q];rfl
  constructor
  · intro i
    let t := 36+i.val
    have ti : t<44 := by unfold t;omega
    have z : Contacts.Valid (Event.tapes k B) (Event.path k X) (Event.digits ∘ B) (Event.digits X) t :=
      reg.1 t ti
    rw [tp,show Event.path k X = _ from paintedPath k x r.2 d] at z
    rcases z with q|⟨j,h,u⟩
    · exact Or.inl q
    refine Or.inr (Or.inr ⟨j,h,?_⟩)
    change Event.digits (repaint k x r.2 d) t ≤
      Event.digits (repaint k (b j) (fun l => r.1 l j) (c j)) t at u
    rw [paintedDigit _ _ _ _ _ ti,paintedDigit _ _ _ _ _ ti,if_neg (by unfold t;omega : ¬t<36),
      if_neg (by unfold t;omega : ¬t<36)] at u
    exact u
  have h := reg.2
  simp only [Function.comp_def,repaintAll,paintedEnd] at h
  exact h
#print axioms paintValid
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 620000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired
variable {t : ℕ}

theorem paintTurn (k : Fin 3) (x : Ticket) (u : Vector11) (c : Col) (h : t<44) :
    Event.turn (repaint k x u c) t = Event.turn x t := by
  rw [←sameDir k _ t h,←sameDir k x t h]
  simp only [repaint,Equiv.apply_symm_apply]

theorem paintSite (k : Fin 3) (x : Ticket) (u : Vector11) (c : Col) (h : t≤44) :
    (Event.path k (repaint k x u c)).site t = (Event.path k x).site t := by
  rw [paintedPath,upTo _ _ h]

theorem paintEarly (k : Fin 3) (x : Ticket) (b : Bucket n) (r : Paired.Ranks (Fin n))
    (c : Fin n → Col) (d : Col) (hi : j<36) :
    let B := repaintAll k b r c
    let X := repaint k x r.2 d
    First (Event.tapes k B) (Event.path k X) (Event.digits ∘ B) (Event.digits X) j ↔
      First (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) j := by
  intro B X
  have test (a : ℕ) (q : a ≤ j) :
      (Direct (Event.tapes k B) (Event.path k X) (Event.digits ∘ B) (Event.digits X) a ↔
       Direct (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) a) ∧
      (Immediate (Event.tapes k B) (Event.path k X) a ↔ Immediate (Event.tapes k b) (Event.path k x) a) := by
    have u : a<44 := by omega
    have sib : Sibling (Event.path k X) a = Sibling (Event.path k x) a := by
      rw [Sibling,Sibling,paintSite _ _ _ _ u.le,show (Event.path k X).dir a =
        (Event.path k x).dir a from paintTurn k x r.2 d u]
    simp only [Direct,Visited,GoodSend,Immediate,sib,Event.tapes,B,X,repaintAll,
      Function.comp_apply,paintSite _ _ _ _ u.le,paintSite _ _ _ _ (show a+1≤44 by omega),
      paintTurn _ _ _ _ u,paintedDigit _ _ _ _ _ u,if_pos (show a<36 by omega),
      iff_self,and_self]
  rw [First,First,(test j le_rfl).1,(test j le_rfl).2]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  refine forall_congr' fun t => forall_congr' fun l => ?_
  rw [(test t l.le).1,(test t l.le).2]

theorem sameTrail {a u : Tapes (Fin n)} {f : FrameOf} {l r : ℤ}
    (e : (Cover.profile f a j h).Trail 0 (size h) l r xs)
    (sites : ∀ z ∈ xs, a.pos z.key (j+z.i)=u.pos z.key (j+z.i)) :
    (Cover.profile f u j h).Trail 0 (size h) l r xs := by
  induction e with
  | done => exact .done
  | @take l r z ys t v _ ih =>
    refine .take ⟨⟨t.1.1,t.1.2.1,t.1.2.2.1,?_⟩,t.2⟩ v (ih fun q m => sites q (List.mem_cons_of_mem _ m))
    rw [←sites z List.mem_cons_self]
    exact t.1.2.2.2

theorem backCover (r : Paired.Ranks (Fin n)) (c : Fin n → Col) (d : Col)
    (hi : j<36) (height : h≤11) (dates : xs.length ≤ 44-j)
    (e : realization k (repaint k x r.2 d) j h (repaintAll k b r c) xs) :
    realization k x j h b xs := by
  have f : firstFrame k (repaint k x r.2 d) j = firstFrame k x j := by
    have a : (Event.path k (repaint k x r.2 d)).dir j=(Event.path k x).dir j :=
      paintTurn _ _ _ _ (by omega)
    rw [firstFrame,firstFrame,Sibling,Sibling,paintSite _ _ _ _ (by omega : j≤44),a]
  rw [realization,f] at e
  apply sameTrail e
  intro z hz
  have u := Cover.levels e height z hz
  exact paintSite k (b z.key) _ _ (by omega)
#print axioms paintEarly
#print axioms backCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 620000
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

def evidence (k : Fin 3) (p : Fin 44) (m : Fin 9) (x : Ticket) (b : Bucket n) :=
  Reentry.Uniform2754.HighSource.LateCount.Full.prior k p.val x b ∧ ∃ xs, realization k x p.val (span p.val) b xs ∧ xs.length=m.val+3

theorem extracted (hi : p.val < 36) (ord : ordered p m)
    (r : Paired.Ranks (Fin n)) (c : Fin n → Col) (d : Col)
    (h : completeClass p.val (span p.val) (span_le p.val) m k n
      (repaintAll k b r c) (repaint k x r.2 d)) :
    evidence k p m x b ∧ finalEight (Event.path k x) (Event.path k ∘ b) r d c := by
  have size : m.val < 8 ∧ m.val+3 ≤ 44-p.val := by unfold ordered at ord;rw [if_pos (show p.val≤35 by omega)] at ord;omega
  have len := (counted _ _ _ _ _ _ _ _ h).2.1 size.1
  let xs := Reentry.Uniform2754.HighSource.selected k n p.val (span p.val) (span_le p.val)
    (repaint k x r.2 d) (repaintAll k b r c)
  have act : realization k (repaint k x r.2 d) p.val (span p.val) (repaintAll k b r c) xs := by
    unfold xs Reentry.Uniform2754.HighSource.selected
    rw [dif_pos h.1]
    exact (physicalShapes k n p.val (span p.val) (repaint k x r.2 d) (repaintAll k b r c) h.1 (span_le _)).choose_spec.1
  exact ⟨⟨(paintEarly k x b r c d hi).mp h.1.1.2,xs,
    backCover r c d hi (span_le _) (len.trans_le size.2) act,len⟩,
    paintValid k x b r c d h.1.1.1⟩

def terminalBatch (k : Fin 3) (x : Ticket) (b : Bucket n) :=
  avg (finalMean (Event.path k x) (Event.path k ∘ b))

def runBill (k : Fin 3) (p : Fin 44) (m : Fin 9) (x : Ticket) (b : Bucket n) :=
  if evidence k p m x b then terminalBatch k x b else 0

theorem outerDraw (k : Fin 3) (n : ℕ) (hi : p.val < 36) (ord : ordered p m) :
    Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.piece k n p.val m ≤ Load.unitCap k * avg (fun x => avg (runBill (n:=n) k p m x)) := by
  let E := completeClass p.val (span p.val) (span_le p.val) m k n
  let F (x : Ticket) (b : Bucket n) := Masks.ind (E b x)
  have eq : Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.piece k n p.val m = Load.unitCap k * avg (fun x => avg (F x)) := by
    rw [Paired.swapAvg F,←avgTimes]
    rfl
  rw [eq,refreshMean k F]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  apply avgMono
  intro x
  apply avgMono
  intro b
  unfold runBill
  by_cases e : evidence k p m x b
  · rw [if_pos e]
    refine avgMono fun r => avgMono fun c => avgMono fun d => indicMono ?_
    exact fun q => (extracted hi ord r c d q).2
  rw [if_neg e]
  have zero (r : Paired.Ranks (Fin n)) (c : Fin n → Col) (d : Col) :
      F (repaint k x r.2 d) (repaintAll k b r c)=0 :=
    if_neg (fun q => e (extracted hi ord r c d q).1)
  have : Nonempty (Paired.Ranks (Fin n)) :=
    ⟨fun t _ => ⟨0,(Paths.limits t.val).1⟩,fun t => ⟨0,(Paths.limits t.val).1⟩⟩
  simp only [zero,avgConst,le_refl]
#print axioms outerDraw
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired
variable {y : Ticket} {p : Fin 44} {m : Fin 9}

theorem oldEvidence (q : SamePast k p.val x y) (same : Event.digits y=Event.digits x)
    (e : evidence k p m y b) : evidence k p m x b := by
  have sib (i : ℕ) (hi : i ≤ p.val) : Sibling (Event.path k y) i=Sibling (Event.path k x) i := by
    have dir : (Event.path k y).dir i = (Event.path k x).dir i := by
      have h := q.sites (i+1) (by omega)
      rw [Path.follows,Path.follows,q.sites i (by omega)] at h
      exact stepChoice h
    rw [Sibling,Sibling,q.sites i (by omega),dir]
  obtain ⟨⟨hj,notD,notI,prev⟩,L,t,len⟩ := e
  rw [realization,pastFrame q] at t
  refine ⟨⟨hj,?_,?_,?_⟩,L,t,len⟩
  · simpa only [Direct,GoodSend,same,sib _ le_rfl] using notD
  · simpa only [Immediate,sib _ le_rfl] using notI
  intro t ht
  simpa only [Direct,GoodSend,Immediate,same,sib t ht.le] using prev t ht

def chooseList (k : Fin 3) (p : Fin 44) (m : Fin 9) (x : Ticket) (b : Bucket n) :=
  if h : evidence k p m x b then h.2.choose else []

def batches (v : Population k n p.val x) (m : Fin 9) :=
  (univ.filter (fun b : Bucket n => evidence k p m x b ∧
    Reentry.Uniform2754.HighSource.history v.H b)).image (chooseList k p m x)

theorem batchSpec (v : Population k n p.val x) (u : xs ∈ batches (p:=p) v m) :
    xs.length=m.val+3 ∧ ∃ b, Reentry.Uniform2754.HighSource.history v.H b ∧
      realization k x p.val (span p.val) b xs := by
  obtain ⟨b,hb,rfl⟩ := mem_image.mp u
  obtain ⟨e,h⟩ := (mem_filter.mp hb).2
  rw [chooseList,dif_pos e]
  exact ⟨e.2.choose_spec.2,b,h,e.2.choose_spec.1⟩

theorem terminalNN (k : Fin 3) (x : Ticket) (b : Bucket n) : 0 ≤ terminalBatch k x b := by
  unfold terminalBatch finalMean avg
  refine div_nonneg (sum_nonneg fun r _ => div_nonneg (sum_nonneg fun c _ =>
    div_nonneg (sum_nonneg fun d _ => ?_) (by positivity)) (by positivity)) (by positivity)
  unfold Masks.ind
  split <;> norm_num

theorem sumRegions (hn : 0<n) (q : SamePast k p.val x y) (same : Event.digits y=Event.digits x)
    (m : Fin 9) :
    (∑ b : Bucket n, runBill k p m y b) ≤
      ∑ H ∈ regions k hn p.isLt x, let v := representative k hn p.isLt x H
        ∑ L ∈ batches (p:=p) v m, finalBatch (populationBatch v L) k y := by
  let f := fun (H : Region n) (L : List (Cover.Mark (Fin n))) (b : Bucket n) =>
    if b ∈ Fintype.piFinset (populationBatch (representative k hn p.isLt x H) L)
      then terminalBatch k y b else 0
  have nn (H L b) : 0 ≤ f H L b := by unfold f;split;exact terminalNN ..;exact le_rfl
  have eq (H : Region n) (L : List (Cover.Mark (Fin n))) :
      finalBatch (populationBatch (representative k hn p.isLt x H) L) k y =
      ∑ b, f H L b := by
    unfold f
    rw [←sum_filter,filter_mem_eq_inter,univ_inter];rfl
  simp_rw [eq]
  simp_rw [sum_comm (s:=batches _ _) (t:=univ)]
  rw [sum_comm (s:=regions _ _ _ _)]
  apply sum_le_sum
  intro b _
  unfold runBill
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
#print axioms sumRegions
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {m : Fin 9}

def fullMeasure (v : Population k n p.val x) (xs : List (Cover.Mark (Fin n))) :=
  match xs.getLast? with
  | none => 0
  | some z => ∑ live ∈ surviving xs, costBody (p:=p) v xs z live

theorem granted (v : Population k n p.val x) (e : xs ∈ batches (p:=p) v m)
    (lo : 32 ≤ p.val) (hi : p.val < 36) (ord : ordered p m) :
    avg (fun c => finalBatch (populationBatch v xs) k (rolledTarget p x c)) ≤
      fullMeasure (p:=p) v xs := by
  obtain ⟨len,b,_,act⟩ := batchSpec v e
  have nonempty : xs ≠ [] := by intro q;rw [q,List.length_nil] at len;omega
  have hz := List.getLast?_eq_getLast nonempty
  rw [fullMeasure,hz]
  have size : xs.length ≤ 10 ∧ xs.length ≤ 44-p.val := by unfold ordered at ord;rw [if_pos (show p.val≤35 by omega)] at ord;omega
  exact grantPopulation v act (span_le _) (by unfold span;omega) size.1 lo (by omega)
    size.2 _ hz

def rateTotal (k : Fin 3) (p : Fin 44) (m : Fin 9) (hn : 0<n) (x : Ticket) :=
  ∑ H ∈ regions k hn p.isLt x,
    ∑ L ∈ batches (p:=p) (representative k hn p.isLt x H) m,
      fullMeasure (p:=p) (representative k hn p.isLt x H) L

theorem grantSums (hn : 0<n) (lo : 32 ≤ p.val) (hi : p.val < 36) (ord : ordered p m) :
    avg (fun c => ∑ b : Bucket n, runBill k p m (rolledTarget p x c) b) ≤
      rateTotal k p m hn x := by
  refine (avgMono (fun c => sumRegions hn (p:=p) (x:=x) (y:=rolledTarget p x c)
    (pastWide c (by omega)) (by unfold Event.digits rolledTarget;rw [Wide.ranks]) m)).trans ?_
  unfold rateTotal
  simp only [sumAvg8]
  exact sum_le_sum fun H _ => sum_le_sum fun L hl => granted _ hl lo hi ord
#print axioms grantSums
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired
variable {m : Fin 9}

theorem fixedDigits (x : Ticket) (s : Bool) : Event.digits (fixed36 x s)=Event.digits x := by
  simp only [fixed36,force,setAt,dif_pos (show 35+1+0<46 by decide)]
  split_ifs <;> rfl

theorem single36 (v : Population k n 35 x) (e : realization k x 35 h b xs)
    (height : h ≤ 11) (short : xs.length ≤ 8)
    (z : Cover.Mark (Fin n)) (stop : xs.getLast? = some z) (zero : z.i=0)
    (s : Bool) (live : Finset (Fin n)) :
    finalBatch (estate v xs (fixed36 x s) live) k (fixed36 x s) ≤
    costBody (p:=35) v xs z live := by
  have mem := List.mem_of_getLast? stop
  have own := owns mem
  have eq := uniqueHead e height (by omega) z mem rfl
  have free := labelStable v e height (by omega) (by omega) z.key
  rw [←eq,zero] at free
  let U := estate v xs (fixed36 x s) live
  have sel : U z.key = batchOf (marked v xs z.key) := if_pos own
  have start (y : Ticket) (hy : y ∈ U z.key) :
      (firstFrame k (fixed36 x s) 35).atSite 0
        ((Event.path k y).site (36+0)) (1024+size 0) := by
    rw [sel] at hy
    have l := labelPoint v z.key own y hy
    rw [←eq,(endMark e z mem).mpr stop,zero] at l
    rw [pastFrame (preserved36 k x s)]
    exact l
  refine (normalizedSplice (k:=k) (x:=fixed36 x s) (p:=35) (g:=0) z.key U sel free
    (free.later (by change 36 ≤ 37;decide)) (by decide) (by decide) (by decide) (by decide)
    start (ticketStatus xs live) (ticketMass v xs live) (ticketRate (p:=35) v xs live)
    (by rw [sel,ticketMass,if_pos own])
    (individual (p:=35) v e height (by change 35+h ≤ 46;omega) (by omega)
      (by decide) (by decide) z stop (preserved36 k x s) live)).trans_eq ?_
  have on (c : Bits (36-((35:Fin 44).val+1+0))) :
      liveBit (slicePos k (fixed36 x s) 35 0 c) (Event.path k (fixed36 x s)) = .centered := by
    obtain ⟨y,rfl⟩ := sliceOnto (k:=k) (x:=fixed36 x s) (p:=35) (g:=0) (by decide) c
    rw [liveBit,←sliceExact (by decide),at36,if_pos rfl]
  simp only [on,costBody,zero,sliceMass,sum_const,card_univ,bitCount,nsmul_eq_mul,
    show 36-((35:Fin 44).val+1+0)=0 by decide,show (35:Fin 44).val+1+0-36=0 by decide,
    show 36-((35:Fin 44).val+1)=0 by decide,pow_zero,Nat.cast_one,one_mul,mul_one,div_one,
    sub_self,zero_mul,add_zero]

def fastMeasure (v : Population k n 35 x) (xs : List (Cover.Mark (Fin n))) :=
  if 0 < generation (xs.map Cover.forget) then fullMeasure (p:=35) v xs / 2 else fullMeasure (p:=35) v xs

set_option maxHeartbeats 2200000 in
theorem halfMeasure (v : Population k n 35 x) (e : xs ∈ batches (p:=35) v m)
    (ord : ordered 35 m) :
    (∑ s, finalBatch (populationBatch v xs) k (fixed36 x s))/2 ≤ fastMeasure v xs := by
  obtain ⟨len,b,real,act⟩ := batchSpec (p:=35) (m:=m) (xs:=xs) v e
  have nonempty : xs ≠ [] := by intro q;rw [q,List.length_nil] at len;omega
  let z := xs.getLast nonempty
  have hz : xs.getLast?=some z := List.getLast?_eq_getLast nonempty
  have short : xs.length ≤ 8 := by
    change (40 ≤ 35 ∨ m.val+3 ≤ 8) at ord
    omega
  have same : generation (xs.map Cover.forget)=z.i := by
    simp only [generation,List.getLast?_map,hz,Option.map_some,Option.getD_some]
    rfl
  rw [fastMeasure,same,fullMeasure,hz]
  by_cases p : 0 < z.i
  · rw [if_pos p]
    change _ ≤ (∑ live ∈ surviving xs, costBody (p:=35) v xs z live) / 2
    conv_rhs => rw [sum_div]
    exact pairPopulation v act (span_le _) short z hz p real
  rw [if_neg p]
  have u (s : Bool) : finalBatch (populationBatch v xs) k (fixed36 x s) ≤
      ∑ live ∈ surviving xs, costBody (p:=35) v xs z live := by
    rw [sectorSum]
    exact sum_le_sum fun l _ => single36 v act (span_le _) short z hz (by omega) s l
  rw [Fintype.sum_bool,div_le_iff₀ (by norm_num : (0:ℚ)<2),mul_two]
  exact add_le_add (u true) (u false)
#print axioms halfMeasure
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {m : Fin 9}

def fastTotal (k : Fin 3) (m : Fin 9) (hn : 0<n) (x : Ticket) :=
  ∑ H ∈ regions k hn (by decide : 35 < 44) x,
    ∑ L ∈ batches (p:=35) (representative k hn (by decide : 35<44) x H) m,
      fastMeasure (representative k hn (by decide : 35<44) x H) L

theorem sumFast (hn : 0<n) (ord : ordered 35 m) :
    (∑ s, ∑ b : Bucket n, runBill k 35 m (fixed36 x s) b) / 2 ≤ fastTotal k m hn x := by
  refine le_trans (div_le_div_of_nonneg_right (sum_le_sum fun s _ =>
    sumRegions (k:=k) (p:=35) hn (preserved36 k x s) (fixedDigits x s) m)
    (by norm_num : (0:ℚ)≤2)) ?_
  rw [sum_comm,sum_div]
  apply sum_le_sum
  intro H _
  rw [sum_comm,sum_div]
  exact sum_le_sum fun L hl => halfMeasure _ hl ord

def scheduleTotal (k : Fin 3) (p : Fin 44) (m : Fin 9) (hn : 0<n) (x : Ticket) :=
  if p=35 then fastTotal k m hn x else rateTotal k p m hn x

theorem grantPiece (k : Fin 3) (hn : 0<n) (lo : 32 ≤ p.val) (hi : p.val < 36)
    (ord : ordered p m) :
    Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.piece k n p.val m ≤ Load.unitCap k *
      avg (fun x => scheduleTotal k p m hn x / Fintype.card (Bucket n)) := by
  refine (outerDraw k n hi ord).trans (mul_le_mul_of_nonneg_left ?_ (Load.capPos k))
  by_cases eq : p=35
  · subst p
    rw [resample36]
    refine avgMono fun x => ?_
    simp only [scheduleTotal,if_true,avg,←sum_div]
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right (sumFast hn ord) (Nat.cast_nonneg _)
  rw [resampleBits (p.val+1) (36-(p.val+1)) (by omega)]
  refine avgMono fun x => ?_
  rw [scheduleTotal,if_neg eq]
  refine le_trans ?_ (div_le_div_of_nonneg_right (grantSums (x:=x) (k:=k) hn lo hi ord)
    (Nat.cast_nonneg _))
  simp only [rolledTarget,avg,←sum_div]
  exact (div_right_comm ..).le

def scheduleBill (k : Fin 3) (p : Fin 44) (i : Fin 28) :=
  ∑ m : Fin 9, if ordered p m then scale k i *
    (Load.unitCap k * avg (fun x => scheduleTotal k p m (Nat.succ_pos i.val) x /
      Fintype.card (Bucket (i.val+1)))) else 0

theorem directEarly (k : Fin 3) (i : Fin 28) (lo : 32 ≤ p.val) (hi : p.val < 36) :
    direct p k i ≤ scheduleBill k p i := by
  unfold direct scheduleBill
  apply sum_le_sum
  intro m _
  split
  next ord =>
    unfold Late.part
    exact mul_le_mul_of_nonneg_left (grantPiece k (Nat.succ_pos i.val) lo hi ord) (by unfold scale Load.commonPrice Load.common;positivity)
  exact le_rfl
#print axioms directEarly
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
