import Uniform2754ChainRepairExactLane
import Uniform2754ChainRepairLaneAdd
import Uniform2754ChainRepairReceipt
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
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
namespace Visits
open _root_.Uniform2754.Transition (centeredMenu arrivalMenu byRuns byVisits many bucket
section
   uncovered started charge bucketHit StatePrice)
variable {A K U : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {f : StatePrice}

open Paths
theorem localAvg (i : Fin n) (f : (Fin n → Rank) → ℚ) :
    avg f = avg (fun v => avg (fun y => f (Function.update v i y))) := by
  let e (p : (Fin n → Rank) × Rank) := (Function.update p.1 i p.2,p.1 i)
  have invol : Function.Involutive e := by
    intro p
    simp [e]
  exact averagePass f e invol

theorem reduced (j : Fin 11) (g : Word4 → ℚ) :
    avg (fun z : Rank => g (quad (4*j.val) z)) = avg (fun d : Rank8 j => g (vec j.val d)) := by
  letI : Nonempty Vector11 := ⟨fun i => ⟨0,(Paths.limits i.val).1⟩⟩
  have e (z : Rank) : quad (4*j.val) z = vec j.val ((splitRanks z).1 j) := by
    funext d
    unfold quad digit
    rw [ordinaryAt _ _ j (by omega),vec]
  simp_rw [e]
  rw [avgCongr splitRanks,avgProd]
  simp only [Equiv.apply_symm_apply,avgConst]
  rw [refresh8 j]
  simp only [Function.update_self,avgConst]

def tagAt (s : ℕ) (v : Fin n → Rank) := fun i => quad s (v i)
theorem updateAt (s : ℕ) (v : Fin n → Rank) (i : Fin n) (w : Rank) :
    tagAt s (Function.update v i w) = Function.update (tagAt s v) i (quad s w) := by
  funext j
  by_cases h : j=i <;> simp [tagAt,h]

def precise (s : ℕ) (x : Word4) (A K : Finset (Fin n)) (f : StatePrice) :=
  avg (fun v => ∑ r∈incomingRuns A K,
    shares A r * f (final r).card (skip x (tagAt s v) A r))

def applyOne (j : Fin 11) (x : Word4) (fresh : Bool) (f : StatePrice) : StatePrice :=
  fun k m => ∑ z∈(lane fresh).toFinset,directMass z 1 *
    avg (fun d : Rank8 j => f (k+liveBit z) (stripMask x (vec j.val d) z m))

theorem payOne (j : Fin 11) (x : Word4) (a : i∉A) (v : Fin n → Rank)
    (m : r∈traces A) (z : Run) (f : StatePrice) :
    avg (fun b : Rank => shares (insert i A) (Function.update r i z) *
      f (final (Function.update r i z)).card (skip x
        (tagAt (4*j.val) (Function.update v i b)) (insert i A) (Function.update r i z))) =
      shares A r * (directMass z 1 * avg (fun d : Rank8 j =>
        f ((final r).card+liveBit z) (stripMask x (vec j.val d) z (skip x (tagAt (4*j.val) v) A r)))) := by
  simp only [sharesAdd a,updateAt,skipAdd a,survivorAdd a m z,Return.avgMultiple,mul_assoc]
  rw [reduced j (fun y => f ((final r).card+liveBit z) (stripMask x y z (skip x (tagAt (4*j.val) v) A r)))]
#print axioms payOne
end

section
section
   uncovered started charge bucketHit StatePrice)
variable {A K U : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {f : StatePrice}

def offsets (f : StatePrice) : ℕ → StatePrice
  | 0 => f
  | t+1 => fun j M => f j M - ∑ D∈M.powerset.erase M,offsets f t j D

theorem settled (f : StatePrice) (t j : ℕ) (M : Set4) (h : M.card ≤ t) :
    offsets f (t+1) j M = offsets f t j M := by
  induction t generalizing M with
  | zero =>
    have e := card_eq_zero.mp (show M.card=0 from by omega)
    simp [offsets,e]
  | succ t ih =>
    rw [offsets,offsets]
    apply congrArg (f j M - ·)
    refine sum_congr rfl fun D e => ?_
    obtain ⟨ne,v⟩ := mem_erase.mp e
    have smaller := card_lt_card (show D⊂M from
      ⟨mem_powerset.mp v,fun l => ne (Subset.antisymm (mem_powerset.mp v) l)⟩)
    exact ih _ (by omega)

def basis (S : Set4) (g : ℕ → ℚ) : StatePrice := fun j M => if S⊆M then g j else 0

theorem decompose (f : StatePrice) :
    f = fun j M => ∑ S : Set4,basis S (fun i => offsets f 4 i S) j M := by
  funext j M
  have c : M.card ≤ 4 := by simpa using card_le_univ M
  have h := settled f 4 j M c
  rw [offsets] at h
  simp only [basis]
  rw [←sum_filter]
  have e : (univ.filter fun S => S⊆M) = M.powerset := by ext i;simp
  rw [e,←add_sum_erase _ _ (mem_powerset_self M)]
  exact (sub_eq_iff_eq_add.mp h)
#print axioms decompose
end

   uncovered started charge bucketHit StatePrice)
variable {A K U : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {f : StatePrice}

open Paths

def missesAll (j : Fin 11) (x : Word4) (z : Run) (S : Set4) :=
  avg (fun d : Rank8 j => Masks.ind (S ⊆ stripMask x (vec j.val d) z univ))

theorem failIff (x y : Word4) (z : Run) (S M : Set4) :
    S ⊆ stripMask x y z M ↔ S ⊆ M ∧ S ⊆ stripMask x y z univ := by
  constructor
  · intro a
    exact ⟨fun i b => (mem_filter.mp (a b)).1,
      fun i b => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (a b)).2⟩⟩
  rintro ⟨h,w⟩ i b
  exact mem_filter.mpr ⟨h b,(mem_filter.mp (w b)).2⟩

def packet (j : Fin 11) (x : Word4) (fresh : Bool) (S : Set4) (z : Run) :=
  directMass z 1 * missesAll j x z S

def coefficient (j : Fin 11) (x : Word4) (fresh : Bool) (S : Set4) (b : Bool) :=
  ∑ z∈(lane fresh).toFinset, if (z.atSlot 3).live=b then packet j x fresh S z else 0

def pairStep (j : Fin 11) (x : Word4) (fresh : Bool) (S : Set4) (g : ℕ → ℚ) :=
  fun k => coefficient j x fresh S false * g k + coefficient j x fresh S true * g (k+1)

theorem applyBasis (j : Fin 11) (x : Word4) (fresh : Bool) (S : Set4) (g : ℕ → ℚ) :
    applyOne j x fresh (basis S g)=basis S (pairStep j x fresh S g) := by
  funext k M
  change _ = if S⊆M then pairStep j x fresh S g k else 0
  by_cases h : S⊆M
  · rw [if_pos h,pairStep,coefficient,coefficient,sum_mul,sum_mul,←sum_add_distrib]
    apply sum_congr rfl
    intro z _
    have law (d : Rank8 j) :
        basis S g (k+liveBit z) (stripMask x (vec j.val d) z M) =
          g (k+liveBit z) * Masks.ind (S⊆stripMask x (vec j.val d) z univ) := by
      simp only [basis,failIff x _ z S M,h,true_and,Masks.ind,mul_ite,mul_one,mul_zero]
    simp only [law,Return.avgMultiple,packet,missesAll]
    cases e : (z.atSlot 3).live <;> simp [liveBit,e] <;> ring
  rw [if_neg h]
  apply sum_eq_zero
  intro z _
  have law (d : Rank8 j) : basis S g (k+liveBit z) (stripMask x (vec j.val d) z M) = 0 :=
    if_neg (fun m => h ((failIff _ _ _ _ _).mp m).1)
  simp only [law,avg,sum_const_zero,zero_div,mul_zero]
#print axioms applyBasis
end

section
   uncovered started charge bucketHit StatePrice)
variable {A K U : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {f : StatePrice}

open Paths
def flag (S : Set4) : Masks.Mask := fun i => decide (i∈S)

theorem halfDirect (fresh : Bool) : ∀ z∈lane fresh,directMass z 1=halfBits8 z := by
  cases fresh <;> decide +kernel

theorem packet_eq (j : Fin 11) (x : Rank8 j) (fresh : Bool) (S : Set4)
    (z : Run) (m : z∈lane fresh) :
    packet j (vec j.val x) fresh S z=rate4 j.val x (flag S) z := by
  rw [packet,halfDirect fresh z m,rateEq4,ratioEq4 _ _ ((laneTraits fresh z).mp m).1]
  apply congrArg (halfBits8 z * ·)
  apply congrArg avg
  funext y
  apply congrArg Masks.ind
  apply propext
  constructor
  · intro h i w
    exact (mem_filter.mp (h (of_decide_eq_true w))).2
  intro h i l
  exact mem_filter.mpr ⟨mem_univ _,h i (decide_eq_true l)⟩

def selected : Bool → Bool → List Run
  | false,false => still4
  | false,true => [.initial 4]
  | true,false => new4
  | true,true => thru4

theorem picked (fresh b : Bool) :
    ((lane fresh).toFinset.filter (fun z => (z.atSlot 3).live=b))=(selected fresh b).toFinset ∧
    (selected fresh b).Nodup := by cases fresh <;> cases b <;> decide +kernel

theorem column_eq (j : Fin 11) (x : Rank8 j) (fresh b : Bool) (S : Set4) :
    coefficient j (vec j.val x) fresh S b =
    ((selected fresh b).map (rate4 j.val x (flag S))).sum := by
  rw [coefficient,←sum_filter,←List.sum_toFinset _ (picked fresh b).2,←(picked fresh b).1]
  refine sum_congr rfl fun z m => ?_
  exact packet_eq j x fresh S z (List.mem_toFinset.mp (mem_filter.mp m).1)

theorem columnsEqual (j : Fin 11) (x : Rank8 j) (S : Set4) :
    let f := rate4 j.val x (flag S)
    coefficient j (vec j.val x) false S false = partA8 f ∧
    coefficient j (vec j.val x) false S true = partB8 f ∧
    coefficient j (vec j.val x) true S false = partX8 f ∧
    coefficient j (vec j.val x) true S true = partY8 f := by
  simp only [column_eq,selected,partA8,partB8,partX8,partY8,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero,true_and]
#print axioms columnsEqual
end

section
   uncovered started charge bucketHit StatePrice)
variable {A K U : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {f : StatePrice}

open Paths
abbrev Chart := Set4 → ℕ → ℚ
def unveil (W : Chart) : StatePrice := fun k M => ∑ S : Set4,basis S (W S) k M
def stepChart (j : Fin 11) (x : Word4) (fresh : Bool) (W : Chart) : Chart :=
  fun S => pairStep j x fresh S (W S)

theorem addMasks (j : Fin 11) (x : Word4) (fresh : Bool) (W : Chart) :
    applyOne j x fresh (unveil W)=unveil (stepChart j x fresh W) := by
  funext k M
  have h (S : Set4) := congrFun (congrFun (applyBasis j x fresh S (W S)) k) M
  have eq : unveil (stepChart j x fresh W) k M =
      ∑ S : Set4,applyOne j x fresh (basis S (W S)) k M :=
    sum_congr rfl fun S _ => (h S).symm
  rw [eq]
  simp only [applyOne,unveil]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [←mul_sum,avgLinear univ (fun S d => basis S (W S) (k+liveBit z)
      (stripMask x (vec j.val d) z M))]

theorem manyMasks (j : Fin 11) (x : Word4) (fresh : Bool) (W : Chart) (k : ℕ) :
    (applyOne j x fresh)^[k] (unveil W) = unveil ((stepChart j x fresh)^[k] W) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,addMasks]

def foldedMasks (j : Fin 11) (x : Word4) (f : StatePrice) (k d : ℕ) :=
  (stepChart j x false)^[k] ((stepChart j x true)^[d] (fun S u => offsets f 4 u S))

theorem reducedMasks (j : Fin 11) (x : Word4) (f : StatePrice) (k d : ℕ) :
    many (applyOne j x) f k d 0 univ =
    ∑ S : Set4,foldedMasks j x f k d S 0 := by
  have e : f=unveil (fun S u => offsets f 4 u S) := decompose _
  conv_lhs => rw [many,e,manyMasks,manyMasks]
  simp only [unveil,basis,subset_univ,if_true,foldedMasks]
#print axioms reducedMasks
end

section
section
   uncovered started charge bucketHit StatePrice)
variable {A K U : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {f : StatePrice}

def openMask (A : Finset (Fin n)) (r : Fin n → Run) :=
  uncovered (fun j : ↥A => r j.val)

theorem atInsert (a : i∉A) (m : r∈traces A) {z : Run} {fresh : Bool} (q : z∈lane fresh)
    (f : StatePrice) :
    f (final (Function.update r i z)).card (openMask (insert i A) (Function.update r i z)) =
      _root_.Uniform2754.Transition.move f (final r).card (openMask A r) (bucket z) := by
  have v := ((laneTraits fresh _).mp q).1
  have e : r i=.dark := not_not.mp (mt (traced m).2.mp a)
  have absent : i∉final r := by simp [finalTrue,e,Run.atSlot,Reentry.Event.live]
  have alive := laneSurvive fresh z q
  have eq : final (Function.update r i z) = if bucket z=5 then insert i (final r) else final r := by
    ext j
    by_cases ne : j=i
    · subst j
      split <;> simp [finalTrue,alive,absent, *]
    split <;> simp [finalTrue,ne]
  have value (d : Fin 4) : d∈openMask (insert i A) (Function.update r i z) ↔
      d∈openMask A r ∧ bucket z≠d.val := by
    simp only [openMask,uncovered,BlockCut.Correction.misses,mem_filter,mem_univ,true_and,Subtype.exists,
      exists_prop,not_exists,not_and]
    rw [forall_mem_insert]
    have u : (∀ j∈A,¬BlockCut.automatic
        ((Function.update r i z j).atSlot d.val)) ↔
        (∀ j∈A,¬BlockCut.automatic ((r j).atSlot d.val)) := by
      apply forall_congr'
      intro j
      apply forall_congr'
      intro g
      rw [Function.update_of_ne (show j≠i from fun b => a (b ▸ g))]
    rw [u,Function.update_self,bucketHit z v]
    tauto
  rw [eq]
  unfold _root_.Uniform2754.Transition.move
  by_cases h : bucket z<4
  · rw [dif_pos h,if_neg (by omega : bucket z≠5)]
    apply congrArg (f _)
    ext d
    rw [value,mem_erase]
    simp [Fin.ext_iff,eq_comm,and_comm]
  rw [dif_neg h]
  have o : openMask (insert i A) (Function.update r i z)=openMask A r := by
    ext d
    rw [value,and_iff_left (by omega : bucket z≠d.val)]
  rw [o]
  split
  · rw [card_insert_of_notMem absent]
  rfl
#print axioms atInsert
end

   uncovered started charge bucketHit StatePrice)
variable {A K U : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {f : StatePrice}

def directSum (A K : Finset (Fin n)) (f : StatePrice) :=
  ∑ r∈incomingRuns A K, shares A r * f (final r).card (openMask A r)

theorem peel (h : K⊆insert i A) (a : i∉A) (f : StatePrice) :
    directSum (insert i A) K f =
      directSum A (K.erase i) (byRuns (decide (i∉K)) f) := by
  unfold directSum
  rw [expand h a]
  refine sum_congr rfl fun r m => ?_
  rw [←laneSum,mul_sum]
  refine sum_congr rfl fun z v => ?_
  have eq : shares (insert i A) (Function.update r i z)=directMass z 1 * shares A r := by
    rw [shares,prod_insert a,Function.update_self,shares]
    refine congrArg (_ * ·) (prod_congr rfl fun j e => ?_)
    rw [Function.update_of_ne (show j≠i from fun b => a (b ▸ e))]
  rw [eq,atInsert a (mem_filter.mp m).1 (List.mem_toFinset.mp v) f]
  ring

theorem emptySum (f : StatePrice) : directSum (∅ : Finset (Fin n)) ∅ f=f 0 univ := by
  have no : incomingRuns (∅ : Finset (Fin n)) ∅={fun _ => Run.dark} := by
    ext r
    rw [mem_singleton]
    refine ⟨fun a => funext fun i => out a (notMem_empty _),?_⟩
    rintro rfl
    exact complete (Subset.refl _) (by simp) (fun _ _ => rfl)
  have e : openMask (∅ : Finset (Fin n)) (fun _ => .dark)=univ := by
    ext i
    simp [openMask,uncovered,BlockCut.Correction.misses]
  rw [directSum,no,sum_singleton,e,shares,prod_empty,one_mul]
  simp [final,Run.atSlot,Reentry.Event.live]

theorem bySize (op : Bool → StatePrice → StatePrice)
    (F : Finset (Fin n) → Finset (Fin n) → StatePrice → ℚ)
    (nilF : ∀ f,F ∅ ∅ f=f 0 univ)
    (pop : ∀ {i : Fin n} {A K : Finset (Fin n)},K⊆insert i A → i∉A → ∀ f,
      F (insert i A) K f=F A (K.erase i) (op (decide (i∉K)) f))
    (h : K⊆A) (f : StatePrice) :
    F A K f=many op f K.card (A.card-K.card) 0 univ := by
  induction A using Finset.strongInductionOn generalizing K f with
  | _ A ih =>
    by_cases e : A=K
    · subst K
      rcases A.eq_empty_or_nonempty with rfl|⟨i,m⟩
      · exact nilF f
      have j := pop (K:=A) (A:=A.erase i) (i:=i) (by rw [insert_erase m])
        (notMem_erase i A) f
      rw [insert_erase m,ih _ (erase_ssubset m) (Subset.refl _)] at j
      rw [j,many,many,Nat.sub_self,Nat.sub_self,show decide (i∉A)=false from
        decide_eq_false (not_not.mpr m)]
      simp only [Function.iterate_zero,id_eq]
      conv_rhs => rw [←card_erase_add_one m,Function.iterate_succ_apply]
    obtain ⟨i,m,b⟩ := exists_of_ssubset (show K⊂A from ⟨h,fun k => e (Subset.antisymm k h)⟩)
    have sub : K⊆A.erase i := by
      intro j v
      exact mem_erase.mpr ⟨fun u => b (u ▸ v),h v⟩
    have j := pop (K:=K) (A:=A.erase i) (i:=i) (by rw [insert_erase m];exact h)
      (notMem_erase i A) f
    rw [insert_erase m,erase_eq_of_notMem b,decide_eq_true b,ih _ (erase_ssubset m) sub] at j
    have card : A.card-K.card = (A.erase i).card-K.card+1 := by
      have := card_le_card sub
      have := card_erase_add_one m
      omega
    rw [j,many,many,card,Function.iterate_succ_apply]
theorem counted (h : K⊆A) (f : StatePrice) :
    directSum A K f=many byRuns f K.card (A.card-K.card) 0 univ :=
  bySize byRuns directSum emptySum (fun {_ _ _} => peel) h f
#print axioms counted
end

section
   uncovered started charge bucketHit StatePrice)
variable {A K U : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {f : StatePrice}

theorem liveStart (m : r∈incomingRuns A K) :
    started (fun i : ↥A => r i.val) ↔ K.Nonempty := by
  obtain ⟨z,rfl⟩ := mem_filter.mp m
  constructor
  · rintro ⟨i,j,o⟩
    refine ⟨i.val,firstTrue.mpr ?_⟩
    change r i.val=.initial j at o
    rw [o]
    cases j <;> simp [Run.atSlot,Reentry.Event.central]
  rintro ⟨i,g⟩
  refine ⟨⟨i,(bothTraced z).1 g⟩,?_⟩
  have e := firstTrue.mp g
  change ∃ j,r i=.initial j
  cases t : r i <;> rw [t] at e <;> simp [Run.atSlot,Reentry.Event.central] at e ⊢
  all_goals split_ifs at e <;> simp [Reentry.Event.central] at e <;> omega

def tolls (P : Ask) (N k d : ℕ) : StatePrice :=
  fun j m => _root_.Uniform2754.Transition.charge m (0<k) (P N (k+d) j)

def byCount (P : Ask) (N k d : ℕ) :=
  many byVisits (tolls P N k d) k d 0 univ

theorem legacy (g : s=28 ∨ s=32) (P : Ask) (N : ℕ) (h : K⊆A) :
    proposal s N A K P ≤ byCount P N K.card (A.card-K.card) := by
  have eq : byCount P N K.card (A.card-K.card)=
      directSum A K (tolls P N K.card (A.card-K.card)) := by
    rw [counted h,byCount,_root_.Uniform2754.Transition.allCounts]
  rw [eq,←avgConst (A:=DrawRanks n) (directSum _ _ _)]
  apply avgMono
  intro v
  apply sum_le_sum
  intro r m
  have e := maskPrice s v A r g (P N A.card (final r).card)
  rw [propext (liveStart m),←card_pos] at e
  unfold tolls
  rw [Nat.add_sub_of_le (card_le_card h)]
  exact mul_le_mul_of_nonneg_left e (sharesNN _ _)

theorem either (g : s=28 ∨ s=32) (P : Ask) (G : Supply) (c : ℕ)
    (heavy : ∀ N≤n,∀ k d,k+d≤N → c≤k+d → byCount P N k d ≤ G N k d)
    (light : ∀ U A K : Finset (Fin n),K⊆A → A⊆U → A.card<c →
      proposal s U.card A K P ≤ G U.card K.card (A.card-K.card)) :
    acceptsRuns n s P G := by
  intro U A K h a
  by_cases e : A.card<c
  · exact light U A K h a e
  refine (legacy g _ _ h).trans (heavy _ (by simpa using card_le_univ U) _ _ ?_ ?_)
  · rw [Nat.add_sub_of_le (card_le_card h)];exact card_le_card a
  rw [Nat.add_sub_of_le (card_le_card h)]
  omega
#print axioms either
end

section
section
   uncovered started charge bucketHit StatePrice)
variable {A K U : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {f : StatePrice}

open Paths
theorem avgTerms {I J V : Type} [Fintype V] (D : Finset I) (E : Finset J) (g : I → J → V → ℚ) :
    avg (fun v => ∑ i∈D,∑ j∈E,g i j v) = ∑ i∈D,∑ j∈E,avg (g i j) := by
  rw [avgLinear D (fun i v => ∑ j∈E,g i j v)]
  exact sum_congr rfl fun i _ => avgLinear E (g i)

theorem exactPeel (j : Fin 11) (x : Word4) (h : K⊆insert i A) (a : i∉A) (f : StatePrice) :
    precise (4*j.val) x (insert i A) K f =
      precise (4*j.val) x A (K.erase i) (applyOne j x (decide (i∉K)) f) := by
  unfold precise
  rw [localAvg i]
  apply congrArg avg
  funext v
  simp_rw [expand h a]
  let g (r : Fin n → Run) (z : Run) (b : Rank) :=
    shares (insert i A) (Function.update r i z) *
      f (final (Function.update r i z)).card (skip x
        (tagAt (4*j.val) (Function.update v i b)) (insert i A) (Function.update r i z))
  rw [avgTerms _ _ g]
  apply sum_congr rfl
  intro r m
  rw [applyOne,mul_sum]
  exact sum_congr rfl fun z _ => payOne j x a v (mem_filter.mp m).1 z f

theorem exactNil (s : ℕ) (x : Word4) (f : StatePrice) :
    precise s x (∅ : Finset (Fin n)) ∅ f=f 0 univ := by
  have no : incomingRuns (∅ : Finset (Fin n)) ∅={fun _ => Run.dark} := by
    ext r
    rw [mem_singleton]
    refine ⟨fun a => funext fun i => out a (notMem_empty _),?_⟩
    rintro rfl
    exact complete (Subset.refl _) (by simp) (fun _ _ => rfl)
  simp [precise,no,shares,skip,final,Run.atSlot,Reentry.Event.live,avgConst]

theorem twoAverages (N : ℕ) (P : Ask) (j : Fin 11) (A K : Finset (Fin n)) :
    proposal (4*j.val) N A K P =
      avg (fun d : Rank8 j => precise (4*j.val) (vec j.val d) A K (P N A.card)) := by
  rw [proposal,avgProd,←reduced j (fun x => precise (4*j.val) x A K (P N A.card))]
  simp only [skipEq,precise]
  rfl
#print axioms exactPeel
#print axioms twoAverages
end

   uncovered started charge bucketHit StatePrice)
variable {A K U : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {f : StatePrice}

open Paths

def uniformPrice (j : Fin 11) (P : Ask) (N k d : ℕ) :=
  avg (fun b : Rank8 j => many (applyOne j (vec j.val b)) (P N (k+d)) k d 0 univ)

theorem quantitative (j : Fin 11) (P : Ask) (N : ℕ) (h : K⊆A) :
    proposal (4*j.val) N A K P=uniformPrice j P N K.card (A.card-K.card) := by
  rw [twoAverages,uniformPrice,Nat.add_sub_of_le (card_le_card h)]
  apply congrArg avg
  funext b
  exact bySize (applyOne j (vec j.val b)) (precise (4*j.val) (vec j.val b))
    (exactNil _ _) (fun {_ _ _} => exactPeel _ _) h _

def chart (j : Fin 11) (c : ℕ) (P : Ask) : Supply :=
  fun N k d => if k+d<c then uniformPrice j P N k d else byCount P N k d

theorem tabled (j : Fin 11) (mid : j.val=7 ∨ j.val=8) (c : ℕ) (P : Ask) (G : Supply)
    (check : ∀ N≤n,∀ k d,k+d≤N → chart j c P N k d ≤ G N k d) :
    acceptsRuns n (4*j.val) P G := by
  apply either (n:=n) (s:=4*j.val) (by omega) P G c
  · intro N a k d b e
    simpa only [chart,if_neg (not_lt_of_ge e)] using check N a k d b
  intro U A K h m l
  have u := check U.card (by simpa using card_le_univ U) K.card (A.card-K.card)
    (by rw [Nat.add_sub_of_le (card_le_card h)];exact card_le_card m)
  rw [chart,if_pos (show K.card+(A.card-K.card)<c by rw [Nat.add_sub_of_le (card_le_card h)];exact l)] at u
  rw [quantitative j P U.card h]
  exact u

theorem closing (j : Fin 11) (mid : j.val=7 ∨ j.val=8) (c : ℕ) (q z : ℕ)
    (E O : ℕ → ℕ → ℚ) (P : Ask) (G : Supply)
    (p : ∀ k l,0≤E k l) (a : numerical q z n (4*j.val) E P)
    (check : ∀ N≤n,∀ k d,k+d≤N → chart j c P N k d ≤ G N k d)
    (m : acceptTotals n G O) : BlockBook q z n (4*j.val) E O P G :=
  ⟨p,a,tabled j mid c P G check,m⟩
#print axioms closing
end

section
   uncovered started charge bucketHit StatePrice)
variable {A K U : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {f : StatePrice}

def march (a b : ℚ) (g : ℕ → ℚ) (j : ℕ) := a*g j+b*g (j+1)

theorem columnSucc (a b : ℚ) (t i : ℕ) (p : i≤t) :
    select8 a b (t+1) (i+1) = a * select8 a b t (i+1) + b * select8 a b t i := by
  by_cases e : i=t
  · subst i
    simp [select8,pow_succ]
    ring
  rw [select8,select8,select8,Nat.choose_succ_succ,Nat.cast_add,
    Nat.add_sub_add_right,show t-i=(t-(i+1))+1 by omega,pow_succ,pow_succ]
  ring

theorem columnZero (a b : ℚ) (t : ℕ) :
    select8 a b (t+1) 0=a*select8 a b t 0 := by simp [select8,pow_succ];ring

theorem marching (a b : ℚ) (t : ℕ) (g : ℕ → ℚ) (j : ℕ) :
    (march a b)^[t] g j = ∑ i∈range (t+1),select8 a b t i*g (j+i) := by
  induction t generalizing j with
  | zero => simp [select8]
  | succ t ih =>
    rw [Function.iterate_succ_apply',march,ih,ih,mul_sum,mul_sum]
    have extra : (∑ i∈range (t+1),a*(select8 a b t i*g (j+i))) =
        ∑ i∈range (t+1+1),a*(select8 a b t i*g (j+i)) := by
      rw [sum_range_succ _ (t+1)]
      simp [select8]
    rw [extra,sum_range_succ' _ (t+1),sum_range_succ' _ (t+1),columnZero]
    rw [add_right_comm,←sum_add_distrib]
    congr 1
    · apply sum_congr rfl
      intro i m
      rw [columnSucc a b t i (by have := mem_range.mp m;omega),
        show j+1+i=j+(i+1) by omega]
      ring
    ring

theorem marchStep (j : Fin 11) (x : Word4) (fresh : Bool) (S : Set4) (W : Chart) (t : ℕ) :
    (stepChart j x fresh)^[t] W S =
      (march (coefficient j x fresh S false) (coefficient j x fresh S true))^[t] (W S) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',stepChart,ih]
    rfl
#print axioms marchStep
#print axioms marching
end

   uncovered started charge bucketHit StatePrice)
variable {A K U : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {f : StatePrice}

open Paths
theorem foldedEq (j : Fin 11) (x : Rank8 j) (S : Set4) (f : StatePrice) (k d : ℕ) :
    foldedMasks j (vec j.val x) f k d S 0 =
      let g := rate4 j.val x (flag S)
      ∑ u∈range (k+1),∑ v∈range (d+1),
        select8 (partA8 g) (partB8 g) k u *
        select8 (partX8 g) (partY8 g) d v * offsets f 4 (u+v) S := by
  obtain ⟨a,b,c,e⟩ := columnsEqual j x S
  rw [foldedMasks,marchStep,marchStep,a,b,c,e,marching]
  refine sum_congr rfl fun u _ => ?_
  rw [marching,mul_sum]
  exact sum_congr rfl fun v _ => by simp [mul_assoc]

def momentPrice (j : Fin 11) (P : Ask) (N k d : ℕ) :=
  ∑ S : Set4,∑ u∈range (k+1),∑ v∈range (d+1),
    moment8 k d u v j (flag S) * offsets (P N (k+d)) 4 (u+v) S

theorem momentEq (j : Fin 11) (P : Ask) (N k d : ℕ) :
    uniformPrice j P N k d=momentPrice j P N k d := by
  have swap {I V : Type} [Fintype V] (D : Finset I) (g : V → I → ℚ) :
      avg (fun v => ∑ i∈D,g v i) = ∑ i∈D,avg (fun v => g v i) :=
    avgLinear D (fun i v => g v i)
  have multiple {V : Type} [Fintype V] (g : V → ℚ) (r : ℚ) :
      avg (fun v => g v * r)=avg g * r := by rw [avg,avg,←sum_mul];ring
  simp only [uniformPrice,reducedMasks,foldedEq,swap,multiple,momentPrice,moment8]
#print axioms momentEq
end Visits
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
