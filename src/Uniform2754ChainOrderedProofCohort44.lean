import Uniform2754ChainLateProofRecover
import Uniform2754ChainOrderedProofGuardSplit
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
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {d : ℕ} {S : Finset Ticket}


namespace Close
open Reentry.Uniform2754.HighSource.Return.OrbitBill

def ending (p : Fin 44) (g : List Tile) :=
  Fourth.carried countPay 1 (endRate p (generation g))

theorem endNN (p : Fin 44) (g : List Tile) (a b : ℕ) : 0 ≤ ending p g a b := by
  have h (i j : ℕ) : 0 ≤ countPay i j := by
    unfold countPay
    split
    · exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
    exact le_rfl
  exact add_nonneg (mul_nonneg zero_le_one (h a b))
    (mul_nonneg (by unfold endRate; positivity) (h (a+1) b))

def inner (p : Fin 44) (g : List Tile) (W : Fin n → Rates) (S : Finset (Fin n)) :=
  Reentry.Uniform2754.HighSource.sizeFactor g.length *
    (∏ i ∈ S,(W i).selected)*tally Sᶜ W (ending p g) 0 0

theorem innerNN (p : Fin 44) (g : List Tile) (S : Finset (Fin n)) :
    0 ≤ inner p g (rates44 v) S := by
  have h (i : Fin n) := liftNN v i
  have z (i : Fin n) : 0 ≤ (rates44 v i).fresh := by
    have u := h i
    simp only [rates44]
    unfold guardUnits
    split <;> positivity
  refine mul_nonneg (mul_nonneg ?_ (prod_nonneg fun i _ => v.rateNN i)) (sum_nonneg fun L _ => ?_)
  · unfold Reentry.Uniform2754.HighSource.sizeFactor
    split <;> norm_num
  refine mul_nonneg (prod_nonneg fun i _ => ?_) (sum_nonneg fun K _ =>
    mul_nonneg (prod_nonneg fun i _ => z i) (endNN _ _ _ _))
  have u := h i
  unfold weightAt
  simp only [rates44,pointRate]
  split_ifs <;> positivity

theorem evidenceData (v : Population k n p.val x) (a : xs∈batches (p:=p) v) :
    ∃ b,Reentry.Uniform2754.HighSource.history v.H b ∧
      realization k x p.val (span p.val) b xs ∧ 3 ≤ xs.length := by
  obtain ⟨b,h,rfl⟩ := mem_image.mp a
  obtain ⟨e,bh⟩ := (mem_filter.mp h).2
  rw [chooseList,dif_pos e]
  exact ⟨b,bh,e.2.choose_spec⟩

theorem eligible44 (v : Population k n p.val x) (lo : 40 ≤ p.val)
    (hb : Reentry.Uniform2754.HighSource.history v.H b)
    (e : realization k x p.val (span p.val) b xs) :
    owners xs ⊆ active v 44 xs.length := by
  by_cases h : xs.length≤10
  · exact eligible v 44 (by omega) (span_le _) h hb e
  intro i hi
  obtain ⟨m,q,_⟩ := headSpec i hi
  have mark := (Cover.Band.Trail.after _ e _ m).1.2
  have fit : (heads xs i).i < min 11 (45-p.val) := (Cover.Band.Trail.after _ e _ m).1.1
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · intro c
    have ce : (Event.tapes k b).pos (heads xs i).key (p.val+1)=(Event.path k x).site (p.val+1) := by
      rw [q]
      exact v.center i c _ (hb i)
    have g := centerTooLate ce mark
    omega
  intro r
  unfold cutoff
  split_ifs <;> omega

theorem batchInner (v : Population k n p.val x) (e : xs∈batches (p:=p) v) :
    guardFee (p:=p) v xs = inner p (xs.map Cover.forget) (rates44 v) (owners xs) := by
  obtain ⟨b,_,act,len⟩ := evidenceData v e
  have ne : xs≠[] := by intro q;rw [q,List.length_nil] at len;omega
  have last := List.getLast?_eq_some_getLast ne
  have eq := reduce (p:=p) v xs _ (List.getLast_mem ne)
  have gen : generation (xs.map Cover.forget)=(xs.getLast ne).i := by
    simp only [generation,List.getLast?_map,last,Option.map_some,Option.getD_some]
    rfl
  rw [guardFee,last,inner,ending,gen,List.length_map]
  simp only [eq,rates44]
def shapes (p : Fin 44) (d : ℕ) (A : Finset (Fin n)) (W : Fin n → Rates) :=
  ∑ g ∈ templates (span p.val) d,
    ∑ S ∈ A.powersetCard d,(d.factorial:ℚ) * inner p g W S

theorem reindex (v : Population k n p.val x) (lo : 40≤p.val)
    (pos : ∀ g S,0 ≤ inner p g (rates44 v) S) :
    (∑ xs ∈ (batches (p:=p) v).filter (fun L => L.length=d), guardFee (p:=p) v xs) ≤ shapes p d (active v 44 d) (rates44 v) := by
  let A := active v 44 d
  let P := Equiv.Perm (Fin d)
  let B := templates (span p.val) d ×ˢ (A.powersetCard d ×ˢ (univ : Finset P))
  let F := fun y : List Tile × Finset (Fin n) × P => inner p y.1 (rates44 v) y.2.1
  have result : (∑ y ∈ B,F y)=shapes p d (active v 44 d) (rates44 v) := by
    simp only [B,F,A,shapes,sum_product,sum_const,card_univ,P,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  rw [←result]
  refine overcount _ B _ F (fun y _ => pos _ _) (fun L y =>
    L.map Cover.forget=y.1 ∧ owners L=y.2.1 ∧ Reentry.Uniform2754.HighSource.keys y.2.1 y.2.2=L.map Cover.Mark.key) ?_ ?_
  · intro L hL
    obtain ⟨h,len⟩ := mem_filter.mp hL
    obtain ⟨b,hb,act,_⟩ := evidenceData v h
    have z := menuCode act (span_le _) (Or.inl (by unfold span;omega))
    have allow := eligible44 v lo hb act
    rw [len] at z allow
    obtain ⟨route,set,σ,code⟩ := z
    refine ⟨(L.map Cover.forget,owners L,σ),mem_product.mpr ⟨List.mem_toFinset.mpr route,
      mem_product.mpr ⟨mem_powersetCard.mpr ⟨allow,(mem_powersetCard.mp set).2⟩,mem_univ _⟩⟩,⟨rfl,rfl,code⟩,?_⟩
    exact (batchInner v h).le
  rintro a c y ⟨u,_,z⟩ ⟨w,_,q⟩
  exact uniqueMarks (u.trans w.symm) (z.symm.trans q)
#print axioms reindex

def basket44 (p : Fin 44) (d : ℕ) (B : Multiset Rates) :=
  ∑ g ∈ templates (span p.val) d,
    (d.factorial:ℚ)*Reentry.Uniform2754.HighSource.sizeFactor g.length*evaluate B (ending p g) d 0 0

theorem folded (A : Finset (Fin n)) (W : Fin n → Rates) :
    shapes p d A W = basket44 p d (inventory univ A W) := by
  unfold shapes basket44
  apply sum_congr rfl
  intro g _
  rw [←compiled,family,univ_inter,mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [inner,show univ \ S=Sᶜ by rfl]
  ring

def cohort44 (p : Fin 44) (d : ℕ) (v : Population k n p.val x) :=
  inventory univ (active v 44 d) (rates44 v)


def allBaskets (p : Fin 44) (v : Population k n p.val x) :=
  ∑ d∈Icc 3 n,basket44 p d (cohort44 p d v)

theorem bySize (v : Population k n p.val x) (lo : 40≤p.val) :
    (∑ L ∈ batches (p:=p) v,guardFee (p:=p) v L) ≤ allBaskets p v := by
  have enough (L) (hL : L∈batches (p:=p) v) : L.length∈Icc 3 n := by
    obtain ⟨b,_,e,low⟩ := evidenceData v hL
    have m := (mem_powersetCard.mp (menuCode e (span_le _) (Or.inl (by unfold span;omega))).2.1).2
    exact mem_Icc.mpr ⟨low,by simpa [m] using card_le_univ (owners L)⟩
  unfold allBaskets cohort44
  refine le_trans ?_ (sum_le_sum (s:=Icc 3 n) fun d _ =>
    (reindex (d:=d) v lo (innerNN _ _)).trans_eq (folded _ _))
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun L hL => ?_
  simp [enough L hL]

def aggregate44 (k : Fin 3) (p : Fin 44) (hn : 0<n) (x : Ticket) :=
  ∑ H ∈ Reentry.Uniform2754.HighSource.LateCount.Full.regions k hn p.isLt x,
    let v := representative k hn p.isLt x H
    probability (Reentry.Uniform2754.HighSource.history v.H) * allBaskets p v

def total44 (k : Fin 3) (p : Fin 44) (i : Fin 28) :=
  scale k i * (Load.unitCap k * avg (aggregate44 k p (Nat.succ_pos i.val)))

theorem direct44 (k : Fin 3) (i : Fin 28) (lo : 40≤p.val) :
    Late.direct p k i ≤ total44 k p i := by
  refine (lastFour k i lo).trans ?_
  unfold guardTotal total44
  apply mul_le_mul_of_nonneg_left _ (by unfold scale Load.commonPrice Load.common;positivity)
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  apply avgMono
  intro x
  unfold regionTotal aggregate44
  apply sum_le_sum
  intro H _
  dsimp only
  exact mul_le_mul_of_nonneg_left (bySize _ lo) (probNN _)
#print axioms direct44
end Close
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
namespace Census
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

abbrev Tag := ℕ → Site → Fin 5
abbrev Rich (k : Fin 3) (j : ℕ) := Reentry.Uniform2754.HighSource.LateCount.Full.Label k j × Fin 5

local instance : DecidableEq TraceLabel := Classical.typeDecidableEq _
variable (f : Tag)
def code (k : Fin 3) (j : ℕ) (x y : Ticket) (r : ℕ) : Rich k j :=
  (labelCode k j x y r,f r ((Event.path k y).site r))

def carries (x y : Ticket) (v : Rich k j) :=
  hasLabel x y v.1 ∧ f v.1.val.stop ((Event.path k y).site v.1.val.stop)=v.2

def price (k : Fin 3) (j : ℕ) (x : Ticket) (v : Rich k j) :=
  avg (wordMultiplicity k x j (code f k j x) v)

theorem single (x y : Ticket) (v : Rich k j) :
    wordMultiplicity k x j (code f k j x) v y =
      if carries f x y v then 1 else 0 := by
  let S := (choicesAt k x y j).filter (fun r => code f k j x y r = v)
  have uniq : ∀ r ∈ S, r = v.1.val.stop := by
    intro r hr
    obtain ⟨m,e⟩ := mem_filter.mp hr
    have le := mem_range.mp (mem_filter.mp m).1
    rw [← e]
    change r = r%(j+2)
    exact (Nat.mod_eq_of_lt le).symm
  have mem : v.1.val.stop ∈ S ↔ carries f x y v := by
    simp [S,code,carries,hasLabel,and_assoc,Prod.ext_iff]
  change (S.card : ℚ) = _
  split
  · rename_i h
    have eq : S = {v.1.val.stop} := by
      ext r
      rw [mem_singleton]
      exact ⟨uniq r,fun e => by rw [e];exact mem.mpr h⟩
    simp [eq]
  · rename_i h
    have eq : S = ∅ := eq_empty_of_forall_notMem fun r m =>
      h (mem.mp (by rw [← uniq r m]; exact m))
    simp [eq]

theorem prefixRate (x : Ticket) (v : Rich k j) (h : v.1.val.stop ≤ 44) :
    price f k j x v = avg (fun w : FirstBits k v.1.val.stop =>
      if carries f x (liftHead k h w) v then (1:ℚ) else 0) := by
  rw [← headMean k h]
  unfold price
  apply congrArg avg
  funext y
  refine (single f x y v).trans ?_
  have same := sameHead h (liftEq k h (headOf k h y)).symm
  have eq : labelCode k j x y v.1.val.stop =
      labelCode k j x (liftHead k h (headOf k h y)) v.1.val.stop := by
    apply Subtype.ext
    simp only [labelCode,imageCode,Nat.mod_eq_of_lt (stopLe v.1),labelPrefix same x j]
  simp only [carries,hasLabel,choicesAt,mem_filter,singlePrefix same x j,eq,same.pos _ le_rfl]

def rootAllowed (x : Ticket) (v : Rich k j) (s : Site) :=
  ∃ y, carries f x y v ∧ (Event.path k y).site 0 = s

def arcAllowed (x : Ticket) (v : Rich k j) : Passage :=
  fun t s d => ∃ y, carries f x y v ∧ (Event.path k y).site t = s ∧ (Event.path k y).dir t = d

def routeRate (x : Ticket) (v : Rich k j) :=
  avg fun u : Fin (Event.width k) =>
    if rootAllowed f x v (Reentry.Uniform2754.HighSource.LateCount.Full.startSite k u) then
      Reentry.Uniform2754.HighSource.LateCount.Full.propagate (arcAllowed f x v) v.1.val.stop 0 (Reentry.Uniform2754.HighSource.LateCount.Full.startSite k u) else 0

theorem routeUpper (x : Ticket) (v : Rich k j) (hj : j < 44) :
    price f k j x v ≤ routeRate f x v := by
  have lt := stopLe v.1
  have h : v.1.val.stop ≤ 44 := by omega
  rw [prefixRate f x v h,avgProd]
  unfold routeRate
  apply avgMono
  intro u
  let y := fun w : Bits v.1.val.stop => liftHead k h (u,w)
  have root (w) : (Event.path k (y w)).site 0 = Reentry.Uniform2754.HighSource.LateCount.Full.startSite k u := by
    apply Fin.ext
    have g := congrArg Fin.val (congrArg Prod.fst (liftEq k h (u,w)))
    exact g
  have steps (w) (m : carries f x (y w) v) :
      Reentry.Uniform2754.HighSource.LateCount.Full.passes (arcAllowed f x v) 0 (Reentry.Uniform2754.HighSource.LateCount.Full.startSite k u) w := by
    have z := passPath (arcAllowed f x v) (Event.path k (y w)) 0 v.1.val.stop
      (fun _ _ _ => ⟨y w,m,rfl,rfl⟩)
    have d : Reentry.read (Event.path k (y w)) 0 v.1.val.stop = w := by
      funext i
      unfold Reentry.read
      rw [zero_add]
      exact congrFun (congrArg Prod.snd (liftEq k h (u,w))) i
    rw [root w,d] at z
    exact z
  split
  · rw [← propagateEq]
    apply avgMono
    intro w
    change (if carries f x (y w) v then (1:ℚ) else 0) ≤ _
    split
    · rename_i m
      rw [if_pos (steps w m)]
    · split <;> norm_num
  · rename_i no
    refine le_trans ?_ (avgConst (A := Bits v.1.val.stop) 0).le
    apply avgMono
    intro w
    exact le_of_eq (if_neg (fun m => no ⟨y w,m,root w⟩))

def valid (x y : Ticket) (v : Rich k j) :=
  rootAllowed f x v ((Event.path k y).site 0) ∧
  ∀ t, t < v.1.val.stop → arcAllowed f x v t ((Event.path k y).site t) ((Event.path k y).dir t)

theorem recover {x y : Ticket} {v : Rich k j} (a : valid f x y v) (hj : j < 44) :
    carries f x y v := by
  have old : traced x y v.1 := by
    obtain ⟨z,h,e⟩ := a.1
    refine ⟨⟨z,h.1,e⟩,fun t ht => ?_⟩
    obtain ⟨u,b,m⟩ := a.2 t ht
    exact ⟨u,b.1,m⟩
  refine ⟨recoverLabel old hj,?_⟩
  suffices h : ∃ z, carries f x z v ∧
      (Event.path k z).site v.1.val.stop=(Event.path k y).site v.1.val.stop by
    obtain ⟨z,h,e⟩ := h
    rw [←e]
    exact h.2
  by_cases l : 0 < v.1.val.stop
  · obtain ⟨z,hz,s,d⟩ := a.2 (v.1.val.stop-1) (by omega)
    have e := (Event.path k z).follows (v.1.val.stop-1)
    rw [s,d,← (Event.path k y).follows,show v.1.val.stop-1+1=v.1.val.stop by omega] at e
    exact ⟨z,hz,e⟩
  · obtain ⟨z,hz,s⟩ := a.1
    exact ⟨z,hz,by rw [show v.1.val.stop=0 by omega];exact s⟩

theorem rateExact (x : Ticket) (v : Rich k j) (hj : j < 44) :
    price f k j x v = routeRate f x v := by
  apply le_antisymm (routeUpper f x v hj)
  have lt := stopLe v.1
  have h : v.1.val.stop ≤ 44 := by omega
  rw [prefixRate f x v h,avgProd]
  unfold routeRate
  apply avgMono
  intro u
  by_cases root : rootAllowed f x v (Reentry.Uniform2754.HighSource.LateCount.Full.startSite k u)
  · rw [if_pos root,← propagateEq]
    apply avgMono
    intro w
    let y := liftHead k h (u,w)
    have z : (Event.path k y).site 0 = Reentry.Uniform2754.HighSource.LateCount.Full.startSite k u := by
      apply Fin.ext
      have g := congrArg Fin.val (congrArg Prod.fst (liftEq k h (u,w)))
      exact g
    have d : Reentry.read (Event.path k y) 0 v.1.val.stop = w := by
      funext i
      unfold Reentry.read
      rw [zero_add]
      exact congrFun (congrArg Prod.snd (liftEq k h (u,w))) i
    split
    · rename_i ok
      have a : valid f x y v := by
        refine ⟨by rw [z];exact root,fun i hi => ?_⟩
        have f : Reentry.Uniform2754.HighSource.LateCount.Full.passes (arcAllowed f x v) 0 ((Event.path k y).site 0)
            (Reentry.read (Event.path k y) 0 v.1.val.stop) := by rw [z,d];exact ok
        exact passAt f i (by omega) (by omega)
      exact le_of_eq (if_pos (recover f a hj)).symm
    · split <;> norm_num
  · rw [if_neg root]
    refine le_trans (avgConst (A := Bits v.1.val.stop) 0).ge ?_
    apply avgMono
    intro w
    split <;> norm_num


#print axioms rateExact
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
