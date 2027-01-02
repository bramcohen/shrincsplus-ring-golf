import Uniform2754ChainRepairNames
import Uniform2754ChainRepairReserve
import Uniform2754ChainRepairTariff
import Uniform2754ChainRepairOffered
import Uniform2754ChainRepairSheet
import Uniform2754ChainRepairOpen
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
section
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins

variable {Y : Wide.Repair.Offer (Fin n)}
theorem sameTicket (x : Wide.Repair.Row (Fin n)) (d : (x.map Prod.fst).Nodup)
    {i : Fin n} {t u : Wide.Ticket} (v : (i,t)∈x) (w : (i,u)∈x) : t=u := by
  induction x with
  | nil => contradiction
  | cons p x ih =>
    obtain ⟨a,l⟩ := List.nodup_cons.mp d
    rcases List.mem_cons.mp v with rfl|v1
    · rcases List.mem_cons.mp w with e|g
      · exact (Prod.mk.inj e).2.symm
      exact (a (List.mem_map.mpr ⟨_,g,rfl⟩)).elim
    rcases List.mem_cons.mp w with rfl|w1
    · exact (a (List.mem_map.mpr ⟨_,v1,rfl⟩)).elim
    exact ih l v1 w1

theorem named (h : (labelSeq Y).Nodup) (p : Fin n × Wide.Ticket) (e : p∈Y.flatten) :
    booked Y p.1=some p.2 := by
  unfold booked
  rw [dif_pos (show ∃ t,(p.1,t)∈Y.flatten from ⟨p.2,e⟩)]
  exact congrArg some (sameTicket _ h (Exists.choose_spec (show ∃ t,(p.1,t)∈Y.flatten from ⟨p.2,e⟩)) e)

def evolve (s : ℕ) : List Wide.Ticket → (ℕ → ℚ) → ℚ
  | [],f => f 0
  | t::ts,f => evolve s ts (fun j => markedFee s t 1 false * f j + markedFee s t 1 true * f (j+1))

theorem evolveEq (s : ℕ) (x : Wide.Repair.Row (Fin n)) (d : (x.map Prod.fst).Nodup)
    (a : ∀ p∈x,booked Y p.1=some p.2) (f : ℕ → ℚ) :
    (∑ L∈(x.map Prod.fst).toFinset.powerset,
      (∏ i∈(x.map Prod.fst).toFinset,Credit.bill s .dark (booked Y i) (decide (i∈L))) * f L.card) =
    evolve s (x.map Prod.snd) f := by
  induction x generalizing f with
  | nil => simp [evolve]
  | cons p x ih =>
    obtain ⟨m,b⟩ := List.nodup_cons.mp d
    have u : p.1∉(x.map Prod.fst).toFinset := by simpa using m
    have k := a p List.mem_cons_self
    rw [List.map_cons,List.toFinset_cons,sum_powerset_insert u,←sum_add_distrib,
      List.map_cons,evolve,←ih b (fun z y => a z (List.mem_cons_of_mem _ y))]
    apply sum_congr rfl
    intro L h
    have o : p.1∉L := fun e => u (mem_powerset.mp h e)
    have eq : (∏ i∈(x.map Prod.fst).toFinset,
        Credit.bill s .dark (booked Y i) (decide (i∈insert p.1 L))) =
        (∏ i∈(x.map Prod.fst).toFinset,Credit.bill s .dark (booked Y i) (decide (i∈L))) := by
      refine prod_congr rfl fun i y => ?_
      have ne : i≠p.1 := fun e => u (e ▸ y)
      simp [ne]
    rw [prod_insert u,prod_insert u,eq,card_insert_of_notMem o,k,decide_eq_false o,
      decide_eq_true (mem_insert_self _ _)]
    have same (c : Bool) : Credit.bill s .dark (some p.2) c = markedFee s p.2 1 c := rfl
    rw [same,same]
    ring

theorem reserveEq (s a k N : ℕ) (E : ℕ → ℕ → ℚ) (d : (labelSeq Y).Nodup) :
    backstop s a k N Y E =
      evolve s (tags Y).flatten (fun j => reserves s a k j (N-a-(tags Y).flatten.length) E) := by
  unfold labelSeq at d
  have c : (marksOf Y).card=(tags Y).flatten.length := by
    rw [marksOf,List.toFinset_card_of_nodup d,flattenTags,List.length_map,List.length_map]
  rw [backstop,c,flattenTags]
  exact evolveEq s Y.flatten d (named d) (fun j => reserves s a k j (N-a-(Y.flatten.map Prod.snd).length) E)
#print axioms reserveEq
end Coins
end

section
section
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins

namespace Sheet
variable {q z : ℕ} {E O : ℕ → ℕ → ℚ}
def applyBack (x : Sheet n) (q z : ℕ) (f : Finset (Fin n) → ℚ) :=
  avg (fun v => ∑ r∈menu q z 28 v x.A x.Y,
    floorCost 28 x.Y r x.T * f (final r)) * x.fee 28 q z

theorem monoBack (x : Sheet n) {f g : Finset (Fin n) → ℚ} (e : ∀ K,f K≤g K) :
    x.applyBack q z f ≤ x.applyBack q z g := by
  apply mul_le_mul_of_nonneg_right _ (x.positive _ _ _)
  refine avgMono fun v => sum_le_sum fun r _ => ?_
  exact mul_le_mul_of_nonneg_left (e _) (costLow _ _ _ _)

theorem sumBack {I : Type} (x : Sheet n) (R : Finset I) (f : I → Finset (Fin n) → ℚ) :
    (∑ i∈R,x.applyBack q z (f i))=x.applyBack q z (fun k => ∑ i∈R,f i k) := by
  unfold applyBack
  rw [←sum_mul,←avgLinear R (fun i v => ∑ r∈menu q z 28 v x.A x.Y,
    floorCost 28 x.Y r x.T * f i (final r))]
  refine congrArg (· * _) (congrArg avg ?_)
  funext v
  simp only [mul_sum]
  rw [sum_comm]

theorem master (x : Sheet n) :
    x.applyBack q z (fun K => terminalFee x.T K O) = x.fare 28 q z none O := by
  unfold applyBack fare playLine
  simp only [reduceCtorEq,IsEmpty.forall_iff,implies_true,filter_true]

theorem foldCost (p : Roles n) :
    avg (ordinaryCharge q z 28 E p) * p.fee q z 28 =
    (front p).applyBack q z (fun K => (back p).fare 32 q z (some K) E) := by
  rw [splitOrder]
  change _ * ((front p).fee 28 q z*(back p).fee 32 q z) =
    avg (fun v => ∑ r∈menu q z 28 v p.A p.ys.1, floorCost 28 p.ys.1 r (rest p) *
      (avg (fun w => endsHere q z E p w (some (final r))) * (back p).fee 32 q z)) *
      (front p).fee 28 q z
  rw [mul_comm ((front p).fee _ _ _),←mul_assoc]
  refine congrArg (· * _) ?_
  unfold avg
  rw [div_mul_eq_mul_div,sum_mul]
  simp only [sum_mul,mul_assoc]

theorem folded (h : fixed q z n 32 E O) (x : Sheet n) (R : Finset (Roles n))
    (a : ∀ p∈R,front p=x) :
    (∑ p∈R,avg (ordinaryCharge q z 28 E p) * p.fee q z 28) ≤ x.fare 28 q z none O := by
  have eq (p : Roles n) (e : p∈R) :
      avg (ordinaryCharge q z 28 E p) * p.fee q z 28 =
      x.applyBack q z (fun K => (back p).fare 32 q z (some K) E) := by
    rw [foldCost,a p e]
  rw [sum_congr rfl eq,sumBack x R (fun p K => (back p).fare 32 q z (some K) E),←master]
  apply monoBack
  intro K
  have u := h x.T K (R.image back) (by
    intro y m
    obtain ⟨p,e,rfl⟩ := mem_image.mp m
    rw [←a p e]
    rfl)
  rw [sum_image (show Set.InjOn back ↑R from fun p e r l => fromBoth ((a p e).trans (a r l).symm))] at u
  exact u
#print axioms folded
end Sheet
end Coins
end

variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins

variable {E O H : ℕ → ℕ → ℚ} {q z : ℕ} {C : ℕ → ℚ}
theorem twoSheets (f : fixed q z n 32 E O) (g : looseStart q z n 28 O C) :
    normal q z n 28 C E := by
  intro U R h
  have map : ∀ p∈R,front p∈R.image front := fun p e => mem_image_of_mem front e
  rw [←sum_fiberwise_of_maps_to map]
  refine le_trans ?_ (g U (R.image front) ?_)
  · exact sum_le_sum fun x _ => Sheet.folded f x _ (fun _ hp => (mem_filter.mp hp).2)
  intro x m
  obtain ⟨p,e,rfl⟩ := mem_image.mp m
  exact h p e

theorem oneSheet (g : looseStart q z n 32 E C) : normal q z n 32 C E := by
  intro U R h
  let S := R.filter (fun p => p.A=∅ ∧ p.ys.1=[])
  have eq (p : Roles n) :
      avg (ordinaryCharge q z 32 E p) * p.fee q z 32 =
      if p.A=∅ ∧ p.ys.1=[] then (back p).fare 32 q z none E else 0 := by
    unfold ordinaryCharge
    by_cases l : p.A=∅ ∧ p.ys.1=[]
    · simp only [Roles.fee,if_pos l,if_neg (by decide : (32:ℕ)≠28),one_mul]
      rfl
    simp [avg,l]
  rw [sum_congr rfl (fun p _ => eq p),←sum_filter]
  have u := g U (S.image back) (by
    intro y m
    obtain ⟨p,e,rfl⟩ := mem_image.mp m
    obtain ⟨b,d,t⟩ := mem_filter.mp e
    rw [←h p b]
    simp only [Roles.support,d,t,marksOf,List.flatten_nil,List.map_nil,List.toFinset_nil,
      union_empty]
    rfl)
  have inj : Set.InjOn (back (n:=n)) ↑S := by
    intro p a r b e
    obtain ⟨_,i,j⟩ := mem_filter.mp a
    obtain ⟨_,l,m⟩ := mem_filter.mp b
    refine fromBoth ?_ e
    unfold front
    rw [i,j,l,m]
    exact congrArg (fun x => (⟨∅,[],x.support⟩ : Sheet n)) e
  rw [sum_image inj] at u
  exact u

theorem stack28 (m : correct n E) (f : fixed q z n 32 E O) (g : fixed q z n 28 O H)
    (c : ∀ i≤n,allocate H i≤C i * i.factorial) : Plan.repairedCeiling q z n k 28 C :=
  normalCeiling (Or.inl rfl) m (twoSheets f (fixedStart g c))

theorem stack32 (m : correct n E) (f : fixed q z n 32 E O)
    (c : ∀ i≤n,allocate O i≤C i * i.factorial) : Plan.repairedCeiling q z n k 32 C :=
  normalCeiling (Or.inr rfl) m (oneSheet (fixedStart f c))
#print axioms stack28
#print axioms stack32
end Coins
end

section
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins

variable {F G : ℕ → ℚ}

theorem evolveZero (s : ℕ) (x : List Wide.Ticket) :
    evolve s x (fun _ => 0)=0 := by
  induction x with
  | nil => rfl
  | cons t x ih => simp [evolve,ih]

theorem evolvePlus (s : ℕ) (x : List Wide.Ticket) (F G : ℕ → ℚ) :
    evolve s x (fun k => F k+G k)=evolve s x F+evolve s x G := by
  induction x generalizing F G with
  | nil => rfl
  | cons t x ih =>
    rw [evolve,evolve,evolve,←ih]
    apply congrArg (evolve s x)
    funext j
    ring

theorem evolveScale (s : ℕ) (x : List Wide.Ticket) (v : ℚ) (F : ℕ → ℚ) :
    evolve s x (fun k => v*F k)=v*evolve s x F := by
  induction x generalizing F with
  | nil => rfl
  | cons t x ih =>
    rw [evolve,evolve,←ih]
    apply congrArg (evolve s x)
    funext j
    ring

theorem evolvePos (s : ℕ) (x : List Wide.Ticket) (p : ∀ i,0≤F i) :
    0≤evolve s x F := by
  induction x generalizing F with
  | nil => exact p _
  | cons t x ih =>
    rw [evolve]
    apply ih
    exact fun i => add_nonneg (mul_nonneg (Credit.pinLow zero_le_one _ _ _) (p _))
      (mul_nonneg (Credit.pinLow zero_le_one _ _ _) (p _))

theorem evolveSum {I : Type} [DecidableEq I] (s : ℕ) (x : List Wide.Ticket) (D : Finset I) (f : I → ℕ → ℚ) :
    evolve s x (fun j => ∑ i∈D,f i j) = ∑ i∈D,evolve s x (f i) := by
  induction D using Finset.induction_on with
  | empty => simp [evolveZero]
  | insert i D m ih => simp only [sum_insert m,evolvePlus,ih]

theorem evolveAppend (s : ℕ) (x y : List Wide.Ticket) (f : ℕ → ℚ) :
    evolve s (x++y) f = evolve s x (fun i => evolve s y (fun j => f (i+j))) := by
  induction x generalizing f with
  | nil => simp [evolve]
  | cons t x ih =>
    rw [List.cons_append,evolve,ih,evolve]
    apply congrArg (evolve s x)
    funext i
    rw [evolvePlus,evolveScale,evolveScale]
    simp only [Nat.add_right_comm i 1]
#print axioms evolveAppend
end Coins
end

section
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins

variable {A : Finset (Fin n)} {q z : ℕ} {d : Fin 4} {g l : ℕ}
    {Y : Wide.Repair.Offer (Fin n)} {x : Wide.Repair.Row (Fin n)} {ds : List (Fin 4)}

def fitsRow (s : ℕ) (d : Fin 4) : ℕ → ℕ → List Wide.Ticket → Prop
  | r,g,[] => g=0 ∨ r=0
  | 0,_,_::_ => False
  | r+1,g,t::ts => 0<g ∧ Wide.Repair.legal s d t ∧ t.j≠0 ∧ fitsRow s d r (g-t.credit (Wide.Repair.cut s d)) ts

def permitted (s : ℕ) (d : Fin 4) (g : ℕ) (x : List Wide.Ticket) :=
  fitsRow s d 2 g x ∨ (0<g ∧ ∃ t,x=[t] ∧ Wide.Repair.legal s d t ∧ t.j=0)

theorem stripAllowed (a : Wide.Repair.allowed s d l g A x) :
    fitsRow s d l g (x.map Prod.snd) := by
  induction x generalizing l g A with
  | nil => simpa only [Wide.Repair.allowed,List.map_nil,fitsRow] using a
  | cons p x ih =>
    cases l with
    | zero => simp [Wide.Repair.allowed] at a
    | succ l =>
      obtain ⟨i,t⟩ := p
      rw [Wide.Repair.allowed] at a
      exact ⟨a.1,a.2.2.1,a.2.2.2.1,ih a.2.2.2.2⟩

theorem stripRequest (a : Wide.Repair.request s d g A x) :
    permitted s d g (x.map Prod.snd) := by
  rcases a with v|⟨p,i,t,rfl,_,u,l⟩
  · exact Or.inl (stripAllowed v)
  exact Or.inr ⟨p,t,rfl,u,l⟩

def script (s q z : ℕ) : List (Fin 4) → ℕ → Template → Prop
  | [],_,[] => True
  | d::ds,a,x::xs => permitted s d (Wide.Repair.quota s q z d a) x ∧ script s q z ds (a+x.length) xs
  | _,_,_ => False

def tariffRow (J : ℕ) : ℕ → List Wide.Ticket → ℚ
  | _,[] => 1
  | g,t::ts => if t.j=0 then 1 else min 1 ((t.credit J:ℚ)/g)*tariffRow J (g-t.credit J) ts

def scriptFee (s q z : ℕ) : List (Fin 4) → ℕ → Template → ℚ
  | [],_,[] => 1
  | d::ds,a,x::xs => tariffRow (Wide.Repair.cut s d) (Wide.Repair.quota s q z d a) x * scriptFee s q z ds (a+x.length) xs
  | _,_,_ => 0

theorem stripWeight (J g : ℕ) (x : Wide.Repair.Row (Fin n)) :
    Wide.Repair.weight J g x=tariffRow J g (x.map Prod.snd) := by
  induction x generalizing g with
  | nil => simp [Wide.Repair.weight,tariffRow]
  | cons p x ih =>
    obtain ⟨i,t⟩ := p
    simp only [List.map_cons,Wide.Repair.weight,tariffRow,ih]

theorem stripSchedule (h : Wide.Repair.schedule s q z ds A Y) :
    script s q z ds A.card (tags Y) ∧
      Wide.Repair.quote s q z A.card Y=scriptFee s q z ds A.card (tags Y) := by
  rw [←h.quoteEq]
  induction ds generalizing A Y with
  | nil =>
    cases Y with
    | nil => simp [script,scriptFee,tags,Wide.Repair.factor]
    | cons => simp [Wide.Repair.schedule] at h
  | cons d ds ih =>
    cases Y with
    | nil => simp [Wide.Repair.schedule] at h
    | cons x Y =>
      rw [Wide.Repair.schedule] at h
      obtain ⟨u,e⟩ := ih h.2
      rw [h.1.card.1] at u e
      rw [Wide.Repair.factor,stripWeight,e]
      change script _ _ _ _ _ ((x.map Prod.snd)::tags Y) ∧
        _ = scriptFee _ _ _ _ _ ((x.map Prod.snd)::tags Y)
      rw [script,scriptFee,List.length_map]
      exact ⟨⟨stripRequest h.1,u⟩,rfl⟩
#print axioms stripSchedule
end Coins
end

section
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins

variable {U A : Finset (Fin n)} {q z k : ℕ} {E : ℕ → ℕ → ℚ} {P : Ask}
    {Y : Wide.Repair.Offer (Fin n)} {ds : List (Fin 4)} {m : Finset (Fin 4)}

def tagScore (s q z N a k : ℕ) (ds : List (Fin 4)) (E : ℕ → ℕ → ℚ) (T : Template) :=
  evolve s T.flatten (fun j => reserves s a k j (N-a-T.flatten.length) E) *
    scriptFee s q z ds a T

def acceptsScripts (q z n s : ℕ) (E : ℕ → ℕ → ℚ) (P : Ask) :=
  ∀ N≤n,∀ a≤N,∀ k≤a,∀ m,∀ D : Finset Template,(∀ T∈D,script s q z (holesFor m) a T) →
    (∑ T∈D,((N-a).descFactorial T.flatten.length:ℚ) * tagScore s q z N a k (holesFor m) E T)
      ≤ P N a k m

theorem tagScoreEq (h : Wide.Repair.schedule s q z (holesFor m) A Y) (N k : ℕ) (E : ℕ → ℕ → ℚ) :
    tender q z s N k A m E Y=tagScore s q z N A.card k (holesFor m) E (tags Y) := by
  rw [tender,if_pos h,tagScore,reserveEq _ _ _ _ _ h.distinct.1,(stripSchedule h).2]

theorem tagScorePositive (h : ∀ k l,0≤E k l) (e : Wide.Repair.schedule s q z ds A Y) (N k : ℕ) :
    0 ≤ tagScore s q z N A.card k ds E (tags Y) := by
  unfold tagScore
  rw [←(stripSchedule e).2,←reserveEq s A.card k N E e.distinct.1]
  apply mul_nonneg _ (quoteZero _ _ _ _ _)
  apply sum_nonneg
  intro L _
  apply mul_nonneg (dutiesNN _ _ _)
  apply sum_nonneg
  intro t _
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg (rentalNN _) _) (h _ _))

theorem stackScripts (h : ∀ k l,0≤E k l) (a : A ⊆ U)
    (D : Finset (Wide.Repair.Offer (Fin n))) (T : Template)
    (ok : ∀ Y∈D,tags Y=T ∧ marksOf Y⊆U ∧ Wide.Repair.schedule s q z (holesFor m) A Y)
    (someY : ∃ Y,tags Y=T ∧ Wide.Repair.schedule s q z (holesFor m) A Y) :
    (∑ Y∈D,tender q z s U.card k A m E Y) ≤
      ((U.card-A.card).descFactorial T.flatten.length:ℚ) * tagScore s q z U.card A.card k (holesFor m) E T := by
  obtain ⟨Y,rfl,y⟩ := someY
  have c := nameCount U A a D (tags Y) (by
    intro Z v
    obtain ⟨p,u,w⟩ := ok Z v
    exact ⟨p,u,w.distinct⟩)
  have eq (Z) (v : Z∈D) :
      tender q z s U.card k A m E Z=tagScore s q z U.card A.card k (holesFor m) E (tags Y) := by
    rw [tagScoreEq (ok Z v).2.2,(ok Z v).1]
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr c) (tagScorePositive h y _ _)

theorem scripted (h : ∀ k l,0≤E k l) (p : acceptsScripts q z n s E P) : acceptsAsks q z n s E P := by
  intro U A a k l m D u
  let R := D.filter (fun Y => Wide.Repair.schedule s q z (holesFor m) A Y)
  have eq : (∑ Y∈D,tender q z s U.card k A m E Y) =
      ∑ Y∈R,tender q z s U.card k A m E Y := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro Y v j
    exact if_neg (fun w => j (mem_filter.mpr ⟨v,w⟩))
  rw [eq,←sum_fiberwise_of_maps_to (show ∀ Y∈R,tags Y∈R.image tags from fun Y e => mem_image_of_mem _ e)]
  refine le_trans ?_ (p U.card (by simpa using card_le_univ U) _ (card_le_card a) _ l m (R.image tags) ?_)
  · apply sum_le_sum
    intro T t
    obtain ⟨Y,v,rfl⟩ := mem_image.mp t
    refine stackScripts h a _ _ ?_ ⟨Y,rfl,(mem_filter.mp v).2⟩
    intro Z z
    obtain ⟨y,e⟩ := mem_filter.mp z
    exact ⟨e,u _ (mem_filter.mp y).1,(mem_filter.mp y).2⟩
  intro T t
  obtain ⟨Y,v,rfl⟩ := mem_image.mp t
  exact (stripSchedule (mem_filter.mp v).2).1
#print axioms scripted
end Coins
end

section
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins

variable {q z g a : ℕ} {d : Fin 4} {t : Wide.Ticket} {ts : List Wide.Ticket}
    {T : Template} {ds : List (Fin 4)}

def alternates (d : Fin 4) (p : Fin 9 × Bool) : Wide.Ticket :=
  ⟨d,p.1.val,Wide.Repair.width (if p.2 then p.1.val else p.1.val-1),by omega⟩

def alphabet (d : Fin 4) := univ.image (alternates d)

theorem allLetters (h : Wide.Repair.legal s d t) : t∈alphabet d := by
  unfold alphabet
  rcases t with ⟨i,j,n,e⟩
  have eq : i=d := h.1
  subst i
  have u : (options 8 j n).Nonempty := h.2.2.1
  rcases Wide.Repair.classify e u with rfl|⟨_,rfl⟩
  · exact mem_image.mpr ⟨(⟨j,by omega⟩,true),mem_univ _,rfl⟩
  exact mem_image.mpr ⟨(⟨j,by omega⟩,false),mem_univ _,rfl⟩

attribute [local irreducible] alphabet

def lines (s : ℕ) (d : Fin 4) (g : ℕ) :=
  (insert ([] : List Wide.Ticket)
    (((alphabet d).image fun t => [t]) ∪
      ((alphabet d ×ˢ alphabet d).image fun x => [x.1,x.2]))).filter (permitted s d g)

theorem selectLine (e : permitted s d g ts) : ts∈lines s d g := by
  unfold lines
  refine mem_filter.mpr ⟨?_,e⟩
  rcases e with f|⟨_,t,rfl,h,_⟩
  · cases ts with
    | nil => exact mem_insert_self ..
    | cons x ys =>
      rw [fitsRow] at f
      have u := allLetters f.2.1
      apply mem_insert_of_mem
      cases ys with
      | nil => exact mem_union_left _ (mem_image.mpr ⟨x,u,rfl⟩)
      | cons y zs =>
        have k := f.2.2.2
        rw [fitsRow] at k
        have v := allLetters k.2.1
        cases zs with
        | nil => exact mem_union_right _ (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨u,v⟩,rfl⟩)
        | cons => exact (show False from k.2.2.2).elim
  exact mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨_,allLetters h,rfl⟩))

attribute [local irreducible] lines

def scripts (s q z : ℕ) : List (Fin 4) → ℕ → Finset Template
  | [],_ => {[]}
  | d::ds,a => (lines s d (Wide.Repair.quota s q z d a)).biUnion fun x =>
    (scripts s q z ds (a+x.length)).image (List.cons x)

theorem scriptMem (e : script s q z ds a T) : T∈scripts s q z ds a := by
  induction ds generalizing T a with
  | nil =>
    cases T with
    | nil => rw [scripts];exact mem_singleton_self _
    | cons => simp only [script] at e
  | cons d ds ih =>
    cases T with
    | nil => simp only [script] at e
    | cons x T =>
      rw [script] at e
      rw [scripts]
      exact mem_biUnion.mpr ⟨x,selectLine e.1,mem_image_of_mem _ (ih e.2)⟩

theorem scriptSum (s q z : ℕ) (d : Fin 4) (ds : List (Fin 4)) (a : ℕ) (f : Template → ℚ) :
    (∑ T∈scripts s q z (d::ds) a,f T) =
      ∑ x∈lines s d (Wide.Repair.quota s q z d a),∑ R∈scripts s q z ds (a+x.length),f (x::R) := by
  rw [scripts]
  rw [sum_biUnion]
  · refine sum_congr rfl fun x _ => sum_image ?_
    exact fun i _ j _ e => (List.cons.inj e).2
  intro i _ j _ h
  apply disjoint_left.mpr
  intro T y z
  obtain ⟨v,_,rfl⟩ := mem_image.mp y
  obtain ⟨w,_,e⟩ := mem_image.mp z
  exact h (List.cons.inj e).1.symm
#print axioms scriptSum
end Coins
end

section
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins

abbrev TicketTail := ℕ → ℕ → ℚ

def descend (s q z : ℕ) (e : TicketTail) : List (Fin 4) → ℕ → ℕ → ℕ → ℚ
  | [],_,j,l => e j l
  | d::ds,a,j,l =>
      ∑ x∈lines s d (Wide.Repair.quota s q z d a),
        tariffRow (Wide.Repair.cut s d) (Wide.Repair.quota s q z d a) x *
          evolve s x (fun i => descend s q z e ds (a+x.length) (j+x.length) (l+i))

def valued (s q z : ℕ) (e : TicketTail) (ds : List (Fin 4)) (a j l : ℕ) (T : Template) :=
  scriptFee s q z ds a T * evolve s T.flatten (fun i => e (j+T.flatten.length) (l+i))

theorem valuedCons (s q z : ℕ) (e : TicketTail) (d : Fin 4) (ds : List (Fin 4)) (a j l : ℕ)
    (x : List Wide.Ticket) (T : Template) :
    valued s q z e (d::ds) a j l (x::T) =
      tariffRow (Wide.Repair.cut s d) (Wide.Repair.quota s q z d a) x *
        evolve s x (fun i => valued s q z e ds (a+x.length) (j+x.length) (l+i) T) := by
  simp only [valued,scriptFee,List.flatten_cons,List.length_append,evolveAppend,
    evolveScale,Nat.add_assoc,mul_assoc]

theorem pooledTickets (s q z : ℕ) (e : TicketTail) (ds : List (Fin 4)) (a j l : ℕ) :
    (∑ T ∈ scripts s q z ds a,valued s q z e ds a j l T) =
    descend s q z e ds a j l := by
  induction ds generalizing a j l with
  | nil => simp [scripts,valued,scriptFee,evolve,descend]
  | cons d ds ih =>
    rw [scriptSum,descend]
    apply sum_congr rfl
    intro x _
    simp only [valuedCons,←mul_sum]
    rw [←evolveSum s x _ (fun T i => valued s q z e ds (a+x.length) (j+x.length) (l+i) T)]
    simp_rw [ih]

theorem tariffPos (J g : ℕ) (x : List Wide.Ticket) : 0≤tariffRow J g x := by
  induction x generalizing g with
  | nil => exact zero_le_one
  | cons t x ih =>
    rw [tariffRow]
    split
    · exact zero_le_one
    exact mul_nonneg (le_min zero_le_one (by positivity)) (ih _)

theorem scriptPos (s q z : ℕ) (ds : List (Fin 4)) (a : ℕ) (T : Template) :
    0 ≤ scriptFee s q z ds a T := by
  induction ds generalizing a T with
  | nil => cases T with
    | nil => exact zero_le_one
    | cons => exact le_rfl
  | cons d ds ih =>
    cases T with
    | nil => exact le_rfl
    | cons x T => exact mul_nonneg (tariffPos _ _ _) (ih _ _)

theorem scriptUpper (s q z : ℕ) (e : TicketTail) (ds : List (Fin 4)) (a : ℕ) (D : Finset Template)
    (p : ∀ j l,0≤e j l) (ok : ∀ T∈D,script s q z ds a T) :
    (∑ T∈D,valued s q z e ds a 0 0 T) ≤ descend s q z e ds a 0 0 := by
  rw [←pooledTickets]
  exact sum_le_sum_of_subset_of_nonneg (fun T h => scriptMem (ok T h)) fun _ _ _ =>
    mul_nonneg (scriptPos _ _ _ _ _ _) (evolvePos _ _ (fun i => p _ _))
#print axioms scriptUpper
end Coins
end

variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins

variable {q z : ℕ} {E O H : ℕ → ℕ → ℚ} {P : Ask} {G : Supply}

def settleTail (s N a k : ℕ) (E : ℕ → ℕ → ℚ) : TicketTail :=
  fun j l => ((N-a).descFactorial j:ℚ) * reserves s a k l (N-a-j) E

def askCost (s q z : ℕ) (E : ℕ → ℕ → ℚ) : Ask := fun N a k m =>
  descend s q z (settleTail s N a k E) (holesFor m) a 0 0

def numerical (q z n s : ℕ) (E : ℕ → ℕ → ℚ) (P : Ask) :=
  ∀ N≤n,∀ a≤N,∀ k≤a,∀ m, askCost s q z E N a k m ≤ P N a k m

theorem represent (s q z N a k : ℕ) (E : ℕ → ℕ → ℚ) (ds : List (Fin 4)) (T : Template) :
    ((N-a).descFactorial T.flatten.length:ℚ) * tagScore s q z N a k ds E T =
      valued s q z (settleTail s N a k E) ds a 0 0 T := by
  simp only [tagScore,valued,settleTail,Nat.zero_add,evolveScale]
  ring

theorem budgeted (p : ∀ k l,0≤E k l) (h : numerical q z n s E P) : acceptsScripts q z n s E P := by
  intro N w a u k v m D t
  simp only [represent]
  refine (scriptUpper s q z (settleTail s N a k E) (holesFor m) a D ?_ t).trans (h N w a u k v m)
  intro j l
  apply mul_nonneg (Nat.cast_nonneg _)
  apply sum_nonneg
  exact fun r _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg (rentalNN _) _) (p _ _))

structure BlockBook (q z n s : ℕ) (E O : ℕ → ℕ → ℚ) (P : Ask) (G : Supply) : Prop where
  positive : ∀ k l,0≤E k l
  asks : numerical q z n s E P
  ranks : acceptsRuns n s P G
  total : acceptTotals n G O

theorem BlockBook.bound (h : BlockBook q z n s E O P G) : fixed q z n s E O :=
  singleBlock (fun i j _ => h.positive i j) (scripted h.positive (budgeted h.positive h.asks))
    h.ranks h.total

theorem receipt28 {F : Ask} {J : Supply} {C : ℕ → ℚ}
    (m : correct n E) (f : BlockBook q z n 32 E O P G) (g : BlockBook q z n 28 O H F J)
    (c : ∀ i≤n,allocate H i≤C i * i.factorial) : Plan.repairedCeiling q z n k 28 C :=
  stack28 m f.bound g.bound c

theorem receipt32 {C : ℕ → ℚ}
    (m : correct n E) (f : BlockBook q z n 32 E O P G)
    (c : ∀ i≤n,allocate O i≤C i * i.factorial) : Plan.repairedCeiling q z n k 32 C :=
  stack32 m f.bound c
#print axioms receipt28
#print axioms receipt32
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
