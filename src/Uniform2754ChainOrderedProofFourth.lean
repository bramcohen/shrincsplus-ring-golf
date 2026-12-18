import Uniform2754ChainRepairFourJoin
import Uniform2754ChainOrderedProofLastFour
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
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {d : ℕ} {S : Finset Ticket}

namespace Fourth
def mix10 (u v : Vector11) : Vector11 :=
  fun i => if i.val<10 then u i else v i

theorem mixTwice (u v : Vector11) : mix10 (mix10 u v) (mix10 v u)=u := by
  funext i
  unfold mix10
  split <;> rfl

def repaint (k : Fin 3) (x : Ticket) (u : Vector11) (c : Col) : Ticket :=
  let t := draw k x
  (draw k).symm (t.1,mix10 t.2.1 u,c,t.2.2.2)

def tint (k : Fin 3) (x : Ticket) (u : Vector11) := mix10 u (draw k x).2.1

theorem twicePaint (k : Fin 3) (x : Ticket) (u : Vector11) (c : Col) :
    repaint k (repaint k x u c) (tint k x u) (draw k x).2.2.1 = x := by
  simp [repaint,tint,mixTwice]

theorem twiceTint (k : Fin 3) (x : Ticket) (u : Vector11) (c : Col) :
    tint k (repaint k x u c) (tint k x u)=u := by
  simp [repaint,tint,mixTwice]


def kept (k : Fin 3) (b : Bucket n) := fun i => (draw k (b i)).2.2.1
def repaintAll (k : Fin 3) (b : Bucket n) (r : Paired.Ranks (Fin n)) :
    Bucket n := fun i => repaint k (b i) (fun t => r.1 t i) (kept k b i)

abbrev PaintSamples (n : ℕ) := Ticket × Bucket n × Paired.Ranks (Fin n) × Col

def paintSwap (k : Fin 3) (z : PaintSamples n) : PaintSamples n :=
  let x := z.1
  let b := z.2.1
  let r := z.2.2.1
  let d := z.2.2.2
  (repaint k x r.2 d,repaintAll k b r,
    (fun t i => tint k (b i) (fun a => r.1 a i) t,tint k x r.2),
    (draw k x).2.2.1)

theorem paintTwice (k : Fin 3) : Function.Involutive (paintSwap (n:=n) k) := by
  rintro ⟨x,b,⟨r,u⟩,d⟩
  simp only [paintSwap,repaintAll,twicePaint,twiceTint,Prod.mk.injEq,true_and]
  simp [repaint,tint]
  funext i
  simp [repaintAll,kept,repaint,mixTwice]

theorem refreshMean (k : Fin 3) (f : Ticket → Bucket n → ℚ) :
    avg (fun x => avg (f x)) =
    avg (fun x => avg (fun b => avg (fun r : Paired.Ranks (Fin n) =>
      avg (fun d => f (repaint k x r.2 d) (repaintAll k b r))))) := by
  let : Nonempty (Paired.Ranks (Fin n)) :=
    ⟨fun t _ => ⟨0,(Paths.limits t.val).1⟩,fun t => ⟨0,(Paths.limits t.val).1⟩⟩
  have h := avgCongr (paintTwice (n:=n) k).toPerm (fun v => f v.1 v.2.1)
  change avg (fun v : PaintSamples n => f v.1 v.2.1) =
    avg (fun v : PaintSamples n => f (repaint k v.1 v.2.2.1.2 v.2.2.2)
      (repaintAll k v.2.1 v.2.2.1)) at h
  simp only [PaintSamples,avgProd (A:=Ticket),avgProd (A:=Bucket n),
    avgProd (A:=Paired.Ranks (Fin n)),avgConst (A:=Col),
    avgConst (A:=Paired.Ranks (Fin n))] at h
  exact h

variable {t : ℕ}
def finalFour {H : Type} (w : Path) (a : H → Path) (R : Ranks H) (b : Col) (c : H → Col) :=
  let y := completePath w b
  let v := fun j => completePath (a j) (c j)
  (∀ i : Fin 4, Joined (paths v) (45-(40+i.val)) (40+i.val+1) (Sibling y (40+i.val)) ∨
      covered y v R (40+i.val)) ∧
    Guard (fun j => PhysicalRanks.realize ((a j).site 44) (c j)) (PhysicalRanks.realize (w.site 44) b)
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
      if t<40 then Event.digits x t else Paths.ordinary u t := by
  change Paths.ordinary (draw k (repaint k x u c)).2.1 t =
    if t<40 then Paths.ordinary (draw k x).2.1 t else Paths.ordinary u t
  simp only [repaint,Equiv.apply_symm_apply,Paths.ordinary,dif_pos (show t/4<11 by omega),mix10]
  by_cases h : t<40
  · rw [if_pos (by omega : t/4<10),if_pos h]
  rw [if_neg (by omega : ¬t/4<10),if_neg h]

theorem paintValid (k : Fin 3) (x : Ticket) (b : Bucket n) (r : Paired.Ranks (Fin n))
    (d : Col)
    (reg : Event.regular k (repaintAll k b r) (repaint k x r.2 d)) :
    finalFour (Event.path k x) (Event.path k ∘ b) r d (kept k b) := by
  let B := repaintAll k b r
  let X := repaint k x r.2 d
  have tp : Event.tapes k B = paths (fun j => completePath (Event.path k (b j)) (kept k b j)) := by
    have q : (fun j => Event.path k (B j)) = (fun j => completePath (Event.path k (b j)) (kept k b j)) :=
      funext fun j => paintedPath _ _ _ _
    rw [←q];rfl
  constructor
  · intro i
    let t := 40+i.val
    have ti : t<44 := by unfold t;omega
    have z : Contacts.Valid (Event.tapes k B) (Event.path k X) (Event.digits ∘ B) (Event.digits X) t :=
      reg.1 t ti
    rw [tp,show Event.path k X = _ from paintedPath k x r.2 d] at z
    rcases z with q|⟨j,h,u⟩
    · exact Or.inl q
    refine Or.inr (Or.inr ⟨j,h,?_⟩)
    change Event.digits (repaint k x r.2 d) t ≤
      Event.digits (repaint k (b j) (fun l => r.1 l j) (kept k b j)) t at u
    rw [paintedDigit _ _ _ _ _ ti,paintedDigit _ _ _ _ _ ti,if_neg (by unfold t;omega : ¬t<40),
      if_neg (by unfold t;omega : ¬t<40)] at u
    exact u
  have h := reg.2
  simp only [Function.comp_def,repaintAll,paintedEnd,kept] at h
  exact h
theorem paintTurn (k : Fin 3) (x : Ticket) (u : Vector11) (c : Col) (h : t<44) :
    Event.turn (repaint k x u c) t = Event.turn x t := by
  rw [←sameDir k _ t h,←sameDir k x t h]
  simp only [repaint,Equiv.apply_symm_apply]

theorem paintSite (k : Fin 3) (x : Ticket) (u : Vector11) (c : Col) (h : t≤44) :
    (Event.path k (repaint k x u c)).site t = (Event.path k x).site t := by
  rw [paintedPath,upTo _ _ h]

theorem paintEarly (k : Fin 3) (x : Ticket) (b : Bucket n) (r : Paired.Ranks (Fin n))
    (d : Col) (hi : j<40) :
    let B := repaintAll k b r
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
      paintTurn _ _ _ _ u,paintedDigit _ _ _ _ _ u,if_pos (show a<40 by omega),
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

theorem backCover (r : Paired.Ranks (Fin n)) (d : Col)
    (hi : j<40)
    (e : realization k (repaint k x r.2 d) j h (repaintAll k b r) xs) :
    realization k x j h b xs := by
  have f : firstFrame k (repaint k x r.2 d) j = firstFrame k x j := by
    have a : (Event.path k (repaint k x r.2 d)).dir j=(Event.path k x).dir j :=
      paintTurn _ _ _ _ (by omega)
    rw [firstFrame,firstFrame,Sibling,Sibling,paintSite _ _ _ _ (by omega : j≤44),a]
  rw [realization,f] at e
  apply sameTrail e
  intro z hz

  have eq : Event.path k (repaintAll k b r z.key)=Event.path k (b z.key) := by
    unfold repaintAll kept
    rw [paintedPath,←paintedPath k _ (draw k (b z.key)).2.1]
    have id (x : Vector11) : mix10 x x=x := by funext i; unfold mix10;split <;> rfl
    simp [repaint,id]
  exact congrArg (fun a : Path => a.site (j+1+z.i)) eq

open Reentry.Uniform2754.HighSource.Return.OrbitBill
variable {p : Fin 44} {m : Fin 9}
theorem extracted (hi : p.val < 40) (ord : ordered p m)
    (r : Paired.Ranks (Fin n)) (d : Col)
    (h : completeClass p.val (span p.val) (span_le p.val) m k n
      (repaintAll k b r) (repaint k x r.2 d)) :
    evidence k p m x b ∧ finalFour (Event.path k x) (Event.path k ∘ b) r d (kept k b) := by
  have size : m.val < 8 := by unfold ordered at ord;split at ord <;> omega
  have len := (counted _ _ _ _ _ _ _ _ h).2.1 size
  let xs := Reentry.Uniform2754.HighSource.selected k n p.val (span p.val) (span_le p.val)
    (repaint k x r.2 d) (repaintAll k b r)
  have act : realization k (repaint k x r.2 d) p.val (span p.val) (repaintAll k b r) xs := by
    unfold xs Reentry.Uniform2754.HighSource.selected
    rw [dif_pos h.1]
    exact (physicalShapes k n p.val (span p.val) (repaint k x r.2 d) (repaintAll k b r) h.1 (span_le _)).choose_spec.1
  exact ⟨⟨(paintEarly k x b r d hi).mp h.1.1.2,xs,
    backCover r d hi act,len⟩,
    paintValid k x b r d h.1.1.1⟩

def terminalBatch (k : Fin 3) (x : Ticket) (b : Bucket n) :=
  avg (fun r => avg (fun d => Masks.ind (finalFour (Event.path k x) (Event.path k ∘ b) r d (kept k b))))

def runBill (k : Fin 3) (p : Fin 44) (m : Fin 9) (x : Ticket) (b : Bucket n) :=
  if evidence k p m x b then terminalBatch k x b else 0

theorem outerDraw (k : Fin 3) (n : ℕ) (hi : p.val < 40) (ord : ordered p m) :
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
    refine avgMono fun r => avgMono fun d => indicMono ?_
    exact fun q => (extracted hi ord r d q).2
  rw [if_neg e]
  have zero (r : Paired.Ranks (Fin n)) (d : Col) :
      F (repaint k x r.2 d) (repaintAll k b r)=0 :=
    if_neg (fun q => e (extracted hi ord r d q).1)
  have : Nonempty (Paired.Ranks (Fin n)) :=
    ⟨fun t _ => ⟨0,(Paths.limits t.val).1⟩,fun t => ⟨0,(Paths.limits t.val).1⟩⟩
  simp only [zero,avgConst,le_refl]

#print axioms outerDraw
end Fourth
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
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
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {d : ℕ} {S : Finset Ticket}

namespace Fourth
variable {I J : Type} {P : I → Path} {Q : J → Path}

structure Bridge (f : FrameOf) (p : Fin 44) (P : I → Path) (Q : J → Path) : Prop where
  leaf : ∀ i, inside f (45-p.val) ((P i).site 46) → ∃ h, (P i).site 46 = (Q h).site 46
  sent : ∀ i t, p.val < t → t < 46 → inside f (t-p.val) (nextSite (P i) t) →
    ∃ h, nextSite (P i) t = nextSite (Q h) t

theorem Bridge.transfer {f : FrameOf} (s : Bridge f p P Q) {t d : ℕ} {y : Site}
    (a : p.val < t) (b : d+t=46) (c : inside f (t-(p.val+1)) y)
    (h : Joined (paths P) d t y) : Joined (paths Q) d t y := by
  induction d generalizing t y with
  | zero =>
    have et : t=46 := by omega
    subst t
    obtain ⟨i,e⟩ := h
    obtain ⟨j,r⟩ := s.leaf i (by rw [show (P i).site 46=y from e,show 45-p.val=46-(p.val+1) by omega];exact c)
    exact ⟨j,r.symm.trans e⟩
  | succ d ih =>
    intro z
    have next := insideMore c z
    rw [show t-(p.val+1)+1=t-p.val by omega] at next
    rcases h z with q|⟨i,e⟩
    · exact Or.inl (ih (by omega) (by omega) (by simpa using next) q)
    change nextSite (P i) t = move y z at e
    rw [← e] at next
    obtain ⟨j,r⟩ := s.sent i t a (by omega) next
    exact Or.inr ⟨j,r.symm.trans e⟩


def shadowPath (k : Fin 3) (x : Ticket) (p : Fin 44) (xs : List (Cover.Mark (Fin n)))
    (a : Bucket n) (i : Fin n) :=
  if i ∈ owners xs then carry k x p (heads xs i).i (a i) else Event.path k (a i)

def allowed (xs : List (Cover.Mark (Fin n))) (z : Cover.Mark (Fin n)) (i : Fin n) :=
  i ∈ owners xs → heads xs i=z

structure Transition (k : Fin 3) (x : Ticket) (p : Fin 44) (w : Ticket) (q : Path) (P : Prop) : Prop where
  sent : ∀ t, p.val<t → t<46 →
    inside (firstFrame k x p.val) (t-p.val) (nextSite (Event.path k w) t) →
      P ∧ nextSite (Event.path k w) t = nextSite q t
  leaf : inside (firstFrame k x p.val) (45-p.val) ((Event.path k w).site 46) →
      P ∧ (Event.path k w).site 46=q.site 46
  endGuard : ∀ c : Col, Echo (Event.terminal k w) (endAt q (Event.terminal k w).word)
      (PhysicalRanks.realize ((Event.path k x).site 44) c) P

theorem eachMove (v : Population k n p.val x) (e : realization k x p.val (span p.val) b xs)
    (lo : 36≤p.val) {z : Cover.Mark (Fin n)} (stop : xs.getLast?=some z)
    (a : Bucket n) (ha : a ∈ Fintype.piFinset (populationBatch v xs)) (i : Fin n) :
    Transition k x p (a i) (shadowPath k x p xs a i) (allowed xs z i) := by
  unfold shadowPath
  by_cases m : i ∈ owners xs
  · rw [if_pos m]
    let r := heads xs i
    obtain ⟨mem,key,_⟩ := headSpec i m
    have bound := (Cover.Band.Trail.after _ e _ mem).1.1
    obtain ⟨lower,upper,_⟩ := (Cover.Band.Trail.after _ e _ mem).1.2
    have nat : (r.x.toNat:ℤ)=r.x := Int.toNat_of_nonneg lower
    have top : r.x.toNat ≤ 2^r.i := by
      have u : (r.x.toNat:ℤ)≤(2:ℤ)^r.i := by rw [nat];exact upper
      exact_mod_cast u
    have sizeBound : r.i ≤ 8 := by
      change r.i < min 11 (45-p.val) at bound
      omega
    have start : (firstFrame k x p.val).atSite r.i ((Event.path k (a i)).site (p.val+1+r.i))
        (↑(1024+r.x.toNat:ℕ)) := by
      rw [Nat.cast_add,nat]
      exact labelPoint v i m (a i) (Fintype.mem_piFinset.mp ha i)
    have last (eq : r.x.toNat=2^r.i) : allowed xs z i := by
      have same : r.x=size r.i := by rw [←nat,eq];simp [size]
      exact fun _ => Option.some.inj (((endMark e r mem).mp same).symm.trans stop)
    constructor
    · intro t l u hit
      obtain ⟨ok,eq⟩ := echoSend top sizeBound start l (by omega) _ hit rfl
      exact ⟨last ok,eq.symm⟩
    · intro hit
      obtain ⟨ok,eq⟩ := echoSite (t:=45) top sizeBound start (by omega) (by omega) _ hit rfl
      exact ⟨last ok,eq.symm⟩
    exact fun c => (shadowEcho top sizeBound lo start c).relabel last
  rw [if_neg m]
  have on : allowed xs z i := fun q => (m q).elim
  refine ⟨fun _ _ _ _ => ⟨on,rfl⟩,fun _ => ⟨on,rfl⟩,fun _ => ?_⟩
  exact ⟨rfl,fun g => ⟨on,g⟩,fun g => ⟨on,g⟩,fun _ _ g => ⟨on,g⟩,fun _ _ g => ⟨on,g⟩⟩
#print axioms eachMove

end Fourth
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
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
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {d : ℕ} {S : Finset Ticket}

namespace Fourth
variable {J : Type}
def rawFour (w : Path) (a : J → Path) (ends : J → End) (R : Ranks J) (b : Col) :=
  let y := completePath w b
  (∀ i : Fin 4, Joined (paths a) (45-(40+i.val)) (40+i.val+1) (Sibling y (40+i.val)) ∨
      covered y a R (40+i.val)) ∧
    Guard ends (PhysicalRanks.realize (w.site 44) b)

def pull (f : J → Fin n) (R : Ranks (Fin n)) : Ranks J :=
  (fun t j => R.1 t (f j),R.2)

def shadowGuard (k : Fin 3) (x : Ticket) (p : Fin 44) (xs : List (Cover.Mark (Fin n)))
    (a : Bucket n) (i : Fin n) :=
  endAt (shadowPath k x p xs a i) (Event.terminal k (a i)).word

theorem asPath (k : Fin 3) (a : Bucket n) :
    (fun i => completePath ((Event.path k ∘ a) i) (kept k a i)) = Event.path k ∘ a := by
  funext i
  have eq := paintedPath k (a i) (draw k (a i)).2.1 (kept k a i)
  have id (u : Vector11) : mix10 u u=u := by funext j;unfold mix10;split <;> rfl
  simpa [kept,repaint,id] using eq.symm

theorem transport (v : Population k n p.val x) (e : realization k x p.val (span p.val) b xs)
    (lo : 36≤p.val) (hi : p.val<40) {z : Cover.Mark (Fin n)} (stop : xs.getLast?=some z)
    (a : Bucket n) (ha : a ∈ Fintype.piFinset (populationBatch v xs))
    (f : J → Fin n) (collectLabel : ∀ i, allowed xs z i → ∃ j,f j=i) (R : Ranks (Fin n)) (c : Col)
    (h : finalFour (Event.path k x) (Event.path k ∘ a) R c (kept k a)) :
    rawFour (Event.path k x) (shadowPath k x p xs a ∘ f)
      (shadowGuard k x p xs a ∘ f) (pull f R) c := by
  have m := eachMove v e lo stop a ha
  have bridge : Bridge (firstFrame k x p.val) p (Event.path k ∘ a) (shadowPath k x p xs a ∘ f) := by
    constructor
    · intro i hit
      obtain ⟨ok,eq⟩ := (m i).leaf hit
      obtain ⟨j,rfl⟩ := collectLabel i ok
      exact ⟨j,eq⟩
    intro i t l u hit
    obtain ⟨ok,eq⟩ := (m i).sent t l u hit
    obtain ⟨j,rfl⟩ := collectLabel i ok
    exact ⟨j,eq⟩
  dsimp only [finalFour] at h
  rw [asPath] at h
  constructor
  · intro i
    let t := 40+i.val
    have l : p.val<t := by unfold t;omega
    have u : t<44 := by unfold t;omega
    have lift (q : Joined (paths (Event.path k ∘ a)) (45-t) (t+1)
        (Sibling (completePath (Event.path k x) c) t)) :=
      bridge.transfer (by omega : p.val < t+1) (by omega : 45-t+(t+1)=46)
        (show inside (firstFrame k x p.val) (t+1-(p.val+1)) (Sibling (completePath (Event.path k x) c) t) by
          rw [plays _ _ u,Nat.add_sub_add_right];exact inCone l) q
    rcases h.1 i with q|q|⟨j,g,r⟩
    · exact Or.inl (lift q)
    · exact Or.inl (lift (visitedJoined _ _ _ _ q))
    change nextSite (Event.path k (a j)) t = Sibling (completePath (Event.path k x) c) t at g
    obtain ⟨ok,eq⟩ := (m j).sent t l (by omega) (by rw [g,plays _ _ u];exact inCone l)
    obtain ⟨j',rfl⟩ := collectLabel j ok
    exact Or.inr (Or.inr ⟨j',eq.symm.trans g,r⟩)
  have guard : Guard (Event.terminal k ∘ a) (PhysicalRanks.realize ((Event.path k x).site 44) c) := h.2
  obtain ⟨⟨i,hs⟩,⟨j,ht⟩,q⟩ := guard
  obtain ⟨oi,si⟩ := ((m i).endGuard c).s hs
  obtain ⟨oj,tj⟩ := ((m j).endGuard c).target ht
  obtain ⟨i',rfl⟩ := collectLabel i oi
  obtain ⟨j',rfl⟩ := collectLabel j oj
  refine ⟨⟨i',si⟩,⟨j',tj⟩,?_⟩
  rcases q with ⟨r,hr⟩|rest
  · obtain ⟨ok,q⟩ := ((m r).endGuard c).r hr
    obtain ⟨r',rfl⟩ := collectLabel r ok
    exact Or.inl ⟨r',q⟩
  right
  intro d
  obtain ⟨r,hd⟩ := rest d
  obtain ⟨ok,q⟩ := ((m r).endGuard c).alt d hd
  obtain ⟨r',rfl⟩ := collectLabel r ok
  exact ⟨r',q⟩
#print axioms transport

open Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Coins Coins.Forty
variable {a : J → Path} {w : Path} {R : Ranks J} {L : Rows J}

def ShortRows (a : J → Path) (w : Path) (R : Ranks J) (L : Rows J) :=
  ∀ i : Fin 8, ((4 ≤ i.val → covered w a R (36+i.val)) ∧ L i=[]) ∨
    (4 ≤ i.val ∧ ¬ covered w a R (36+i.val) ∧ lastHalf a w i (L i))

theorem chooseRows (h : ∀ i : Fin 4, Joined (paths a) (45-(40+i.val)) (40+i.val+1) (Sibling w (40+i.val)) ∨
      covered w a R (40+i.val)) : ∃ L, ShortRows a w R L := by
  have m (i : Fin 8) : ∃ xs, ((4 ≤ i.val → covered w a R (36+i.val)) ∧ xs=[]) ∨
      (4 ≤ i.val ∧ ¬covered w a R (36+i.val) ∧ lastHalf a w i xs) := by
    by_cases c : 4 ≤ i.val → covered w a R (36+i.val)
    · exact ⟨[],.inl ⟨c,rfl⟩⟩
    push Not at c
    have u := h ⟨i.val-4,by omega⟩
    simp only [show 40+(i.val-4)=36+i.val by omega] at u
    obtain ⟨xs,z⟩ := lastCover (i:=i) u c.2
    exact ⟨xs,.inr ⟨c.1,c.2,z⟩⟩
  choose L h using m
  exact ⟨L,h⟩

theorem ShortRows.used (e : ShortRows a w R L) (x : Slot L) :
    4≤x.1.val ∧ lastHalf a w x.1 (L x.1) := by
  have z := (e x.1).resolve_left fun h => by have v := x.2.isLt;simp [h.2] at v
  exact ⟨z.1,z.2.2⟩

theorem ShortRows.keys (e : ShortRows a w R L) :
    Function.Injective (fun x : Slot L => (item L x).key) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have m := (e.used ⟨i,x⟩).2
  by_cases eq : i=j
  · subst j
    exact congrArg (Sigma.mk i) (lastInj m (show ((L i).get x).key=((L i).get y).key from h))
  exact (lastSeparate m (e.used ⟨j,y⟩).2 eq (List.get_mem _ x) (List.get_mem _ y) h).elim

theorem ShortRows.layout (e : ShortRows a w R L) :
    Reentry.Partial.pattern L ∈ layouts (Reentry.Partial.counts L) ∧
    (∀ i, Reentry.Partial.counts L i=0 ↔ (4 ≤ i.val → covered w a R (36+i.val))) := by
  constructor
  · apply Fintype.mem_piFinset.mpr
    intro i
    unfold slotMenu Reentry.Partial.counts Reentry.Partial.pattern
    rcases e i with ⟨_,g⟩|⟨_,_,v⟩
    · simp [g]
    rw [if_neg (noEmpty _ v)]
    exact List.mem_toFinset.mpr (lastList v)
  intro i
  unfold Reentry.Partial.counts
  rcases e i with ⟨h,g⟩|⟨u,c,v⟩
  · exact iff_of_true (by rw [g]; rfl) h
  exact iff_of_false (noEmpty _ v) (fun z => c (z u))
#print axioms ShortRows.layout

theorem hearFour {a : Fin n → Path} {w : Path} {R : Ranks (Fin n)} {t : ℕ}
    {v : DrawRanks n} (c : Col) (u : t<44)
    (target : digit v.1 t=Paths.ordinary R.2 t)
    (other : ∀ i,digit (v.2 i) t=stripDigits R.1 i t) :
    covered (completePath w c) a R t ↔
      ∃ i,sends (a i) w t (digit v.1 t) (digit (v.2 i) t) := by
  simp_rw [sends_eq,target,other]
  unfold covered Direct Visited GoodSend
  rw [plays _ _ u]
  exact exists_or.symm

theorem upTo45 (a : Path) (c : Col) (h : c.1=a.dir 44) (i : ℕ) (hi : i≤45) :
    (completePath a c).site i=a.site i := by
  by_cases low : i≤44
  · exact upTo a c low
  have eq : i=44+1 := by omega
  rw [eq,(completePath a c).follows 44,a.follows 44,upTo _ _ le_rfl]
  exact congrArg _ h

def onDuty (a : Fin n → Path) (w : Path) (L : Rows (Fin n)) (f : Fin 4 → Fin n) (i : Fin n) :=
  Forty.awake w a i ∨ (∃ d,∃ m∈L d,m.key=i) ∨ ∃ d,f d=i

theorem enterScene {a : Fin n → Path} {w : Path} {R : Ranks (Fin n)} {ends : Fin n → End}
    {v : DrawRanks n} {c : Col} (C : Fin n → Col) (agree : ∀ i,(C i).1=(a i).dir 44)
    (done : ∀ i, ends i = PhysicalRanks.realize ((a i).site 44) (C i))
    (target : ∀ t, digit v.1 t=Paths.ordinary R.2 t)
    (other : ∀ i t,digit (v.2 i) t=stripDigits R.1 i t)
    (h : rawFour w a ends R c) :
    ∃ T L f, Scene w a v T (c,C) L f ∧ ∀ i,i∉T → (a i).site 40 ≠ w.site 40 := by
  obtain ⟨L,e⟩ := chooseRows h.1
  have get (d : Fin 4) : ∃ i,Masks.supplies (ends i) (PhysicalRanks.realize (w.site 44) c) d :=
    (Masks.splitGuard _ _).mp h.2 d
  choose f good using get
  let T := univ.filter (onDuty a w L f)
  have sub (i) (p : onDuty a w L f i) : i ∈ T := mem_filter.mpr ⟨mem_univ _,p⟩
  refine ⟨T,L,f,?_,?_⟩
  swap
  · intro i no eq
    apply no
    refine sub _ (Or.inl ⟨4,le_rfl,?_⟩)
    intro silent
    have ok : (Reentry.event (a i) w (36+(4:Fin 8).val)).central=true := (Reentry.startEq ..).mpr eq
    rw [silent] at ok
    contradiction
  refine ⟨e.layout.1,e.keys,?_,?_,?_,fun _ m => (mem_filter.mp m).2,?_⟩
  · intro d
    rw [e.layout.2]
    apply forall_congr'
    intro u
    rw [hearFour c (by omega) (target _) (fun i => other i _)]
    constructor
    · rintro ⟨i,p⟩
      exact ⟨i,sub _ (Or.inl ⟨d,u,by
        intro z
        rw [Coins.sends,z] at p
        exact Nat.not_lt_zero _ p⟩),p⟩
    exact fun ⟨i,_,q⟩ => ⟨i,q⟩
  · intro d m hm
    rcases e d with o|o
    · rw [o.2] at hm;contradiction
    obtain ⟨lim,r,cost⟩ := halfSmall o.2.2 hm
    refine ⟨lim,cost,r.1,r.2.1,?_⟩
    change (Reentry.Partial.frame (completePath w c) (36+d.val)).atSite m.i
      ((completePath (a m.key) (C m.key)).site (36+d.val+1+m.i)) (1024+m.x)
    rw [upTo45 _ _ (agree _) _ (by omega)]
    exact r.2.2
  · intro d m p; exact sub _ (Or.inr (Or.inl ⟨d,m,p,rfl⟩))
  intro d
  exact ⟨sub _ (Or.inr (Or.inr ⟨d,rfl⟩)),by rw [←done];exact good d⟩
#print axioms enterScene

end Fourth
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
