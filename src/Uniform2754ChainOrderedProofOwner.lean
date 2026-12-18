import Uniform2754ChainOrderedProofMiddle
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 580000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {y : Ticket}

def ownerAt (xs : List (Cover.Mark (Fin n))) (a : Fin n) : ℕ :=
  if m : a ∈ owners xs then (List.mem_iff_get.mp (headSpec a m).1).choose.val else 0

def ownerRate (p : Fin 44) (xs : List (Cover.Mark (Fin n))) (a : Fin n) : ℚ :=
  1/2^(farAge p (ownerAt xs a) - (heads xs a).i)

theorem uniqueHead (e : realization k x j h b xs) (height : h ≤ 11)
    (short : xs.length ≤ 10) {a : Fin n}
    (z : Cover.Mark (Fin n)) (m : z ∈ xs) (eq : z.key=a) : z=heads xs a := by
  have own : a ∈ owners xs := eq ▸ owns m
  obtain ⟨u,hu⟩ := List.mem_iff_get.mp m
  obtain ⟨r,hr⟩ := List.mem_iff_get.mp (headSpec a own).1
  have v : u=r := Cover.distinct e height (by omega) (show (xs.get u).key=(xs.get r).key by
    rw [hu,hr,eq,(headSpec a own).2.1])
  exact hu.symm.trans ((congrArg xs.get v).trans hr)

theorem exactIndex (e : realization k x j h b xs) (height : h ≤ 11)
    (short : xs.length ≤ 10) (i : Fin xs.length) :
    ownerAt xs (xs.get i).key=i.val := by
  have m := owns (List.get_mem xs i)
  let q := List.mem_iff_get.mp (headSpec _ m).1
  have z : q.choose=i := Cover.distinct e height (by omega)
    (show (xs.get q.choose).key=(xs.get i).key by rw [q.choose_spec,(headSpec _ m).2.1])
  rw [ownerAt,dif_pos m];exact congrArg Fin.val z

theorem labelStable (e : realization k x j h b xs) (height : h ≤ 11) (last : j+h ≤ 46)
    (short : xs.length ≤ 10) (a : Fin n) :
    Exposed k (j+1+(heads xs a).i) (marked v xs a) := by
  apply markedFree v e last
  intro z m eq
  rw [uniqueHead e height short z m eq]

theorem labelPoint (a : Fin n) (m : a ∈ owners xs) (z : Ticket)
    (hz : z ∈ batchOf (marked v xs a)) :
    (firstFrame k x j).atSite (heads xs a).i
      ((Event.path k z).site (j+1+(heads xs a).i)) (1024+(heads xs a).x) := by
  have u := headSpec _ m
  exact ((takeTicket _ _).mp hz).2 _ u.1 u.2.1

theorem labelInput (v : Population k n p.val x) (e : realization k x p.val h b xs)
    (height : h ≤ 11) (last : p.val+h ≤ 46) (short : xs.length ≤ 10)
    (lo : 32 ≤ p.val) (hi : p.val ≤ 35)
    (endLabel : Cover.Mark (Fin n)) (stop : xs.getLast? = some endLabel)
    (q : SamePast k p.val x y) (a : Fin n) (m : a ∈ owners xs) (ne : a≠endLabel.key) :
    let S := batchOf (marked v xs a)
    Flex.Input (Event.path k) (Event.path k y) S .pending
      (fun t => if t then (S.card:ℚ)*ownerRate p xs a else (S.card:ℚ)) := by
  intro S
  let z := heads xs a
  obtain ⟨mem,key,_⟩ := headSpec a m
  obtain ⟨lower,upper,_⟩ := (Cover.Band.Trail.after _ e _ mem).1.2
  have bound : z.x < size z.i := by
    refine lt_of_le_of_ne upper ?_
    intro eq
    have u := Option.some.inj (((endMark e z mem).mp eq).symm.trans stop)
    exact ne (key.symm.trans (congrArg Cover.Mark.key u))
  have nat : (z.x.toNat:ℤ)=z.x := Int.toNat_of_nonneg lower
  have top : z.x.toNat < 2^z.i := by
    have u : (z.x.toNat:ℤ)<(2:ℤ)^z.i := by rw [nat];exact bound
    exact_mod_cast u
  have far : z.x.toNat=0 → ownerAt xs a=0 := by
    intro zero
    obtain ⟨i,r⟩ := List.mem_iff_get.mp mem
    have u := exactIndex e height short i
    rw [r,key] at u
    exact u.trans (farOnly e i (by rw [r];change z.x=0;omega))
  have early : z.i ≤ 8 := by
    have := Cover.levels e height _ mem
    unfold z;omega
  refine markerInput lo hi early top far (labelStable v e height last short a) S (Subset.refl _) ?_
  intro r hr
  rw [pastFrame q]
  push_cast
  rw [nat]
  exact labelPoint v a m r hr
#print axioms labelInput
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 580000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {y : Ticket}

def estate (xs : List (Cover.Mark (Fin n))) (y : Ticket) (live : Finset (Fin n)) (a : Fin n) :=
  if a ∈ owners xs then batchOf (marked v xs a) else atStart k j y a v.H (decide (a ∈ live))

def ticketMass (xs : List (Cover.Mark (Fin n))) (live : Finset (Fin n)) (a : Fin n) : ℚ :=
  if a ∈ owners xs then (batchOf (marked v xs a)).card else
  let M := ((batchOf (v.H a)).card:ℚ)
  if a ∈ live then M*(1/2^(min 11 (36-begins v a)))
  else if a ∈ v.C then M*(1-1/2^(36-(j+1))) else M

def ticketStatus (xs : List (Cover.Mark (Fin n))) (live : Finset (Fin n)) (a : Fin n) : Status :=
  if a ∈ owners xs then .pending else if a ∈ live then .centered else .pending

def ticketRate (v : Population k n p.val x) (xs : List (Cover.Mark (Fin n)))
    (live : Finset (Fin n)) (a : Fin n) : ℚ :=
  if a ∈ owners xs then ownerRate p xs a
  else if a ∈ live then 1 else if a ∈ v.C then 1/2^8 else ratePer v a

theorem individual (v : Population k n p.val x) (e : realization k x p.val h b xs)
    (height : h ≤ 11) (last : p.val+h ≤ 46) (short : xs.length ≤ 10)
    (lo : 32 ≤ p.val) (hi : p.val ≤ 35)
    (endLabel : Cover.Mark (Fin n)) (stop : xs.getLast? = some endLabel)
    (q : SamePast k p.val x y) (live : Finset (Fin n))
    (a : Fin n) (ne : a≠endLabel.key) :
    Flex.Input (Event.path k) (Event.path k y) (estate v xs y live a) (ticketStatus xs live a)
      (fun b => if b then ticketMass v xs live a * ticketRate v xs live a
        else ticketMass v xs live a) := by
  by_cases m : a ∈ owners xs
  · simp only [ticketMass,ticketRate,ticketStatus,estate,if_pos m]
    exact labelInput v e height last short lo hi endLabel stop q a m ne
  simp only [ticketMass,ticketRate,ticketStatus,estate,if_neg m]
  by_cases l : a ∈ live
  · simp only [if_pos l,decide_eq_true l,mul_one,ite_self]
    exact standardInput v q lo hi a true
  simp only [if_neg l,decide_eq_false l]
  by_cases c : a ∈ v.C
  · simp only [if_pos c]
    exact offInput v q lo hi a c
  simp only [if_neg c]
  exact standardInput v q lo hi a false

theorem closeGrant (v : Population k n p.val x) (e : realization k x p.val h b xs)
    (height : h ≤ 11) (last : p.val+h ≤ 46) (short : xs.length ≤ 10)
    (lo : 32 ≤ p.val) (hi : p.val ≤ 35) (dates : xs.length ≤ 44-p.val)
    (z : Cover.Mark (Fin n)) (stop : xs.getLast? = some z)
    (live : Finset (Fin n)) :
    let F := withRole z.key p z.i (ticketStatus xs live) (ticketRate v xs live)
    avg (fun c => ∑ a ∈ Fintype.piFinset (estate v xs (rolledTarget p x c) live),
       avg (finalMean (Event.path k (rolledTarget p x c)) (Event.path k ∘ a))) ≤
      (∏ j, ticketMass v xs live j)*2^(p.val+1+z.i-36) *
        (F .centered + ((2:ℚ)^(36-(p.val+1))-1)*F .pending) / 2^(36-(p.val+1)) := by
  have mem := List.mem_of_getLast? stop
  have own := owns mem
  have depth := Cover.levels e height _ mem
  have eq := uniqueHead e height short z mem rfl
  have free := labelStable v e height last short z.key
  rw [←eq] at free
  refine grantBound (k:=k) (p:=p) (g:=z.i) z.key x
    (fun c => estate v xs (rolledTarget p x c) live) ?_ free (free.later (by omega))
    lo hi (by omega) (by omega) ?_ (ticketStatus xs live) (ticketMass v xs live) (ticketRate v xs live) ?_ ?_
  · intro c
    rw [estate,if_pos own]
  · intro y hy
    have l := labelPoint v z.key own y hy
    rw [←eq,(endMark e z mem).mpr stop] at l
    exact l
  · rw [ticketMass,if_pos own]
  exact fun c => individual v e height last short lo hi z stop (pastWide c (by omega)) live
#print axioms closeGrant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 580000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired

theorem preserved36 (k : Fin 3) (x : Ticket) (s : Bool) : SamePast k 35 x (fixed36 x s) := by
  have past (i : ℕ) (h : i<36) : Event.turn (fixed36 x s) i = Event.turn x i := by
    simp only [fixed36,force,setAt,dif_pos (show 35+1+0<46 by decide)]
    split_ifs <;> first | rfl | rw [toggleTurn,if_neg (by omega)]
  refine ⟨?_,past 35 (by decide),?_⟩
  · simp only [fixed36,force,setAt,dif_pos (show 35+1+0<46 by decide)]
    split_ifs <;> rfl
  intro i hi
  induction i with
  | zero =>
    simp only [fixed36,force,setAt,dif_pos (show 35+1+0<46 by decide)]
    split_ifs <;> rfl
  | succ i ih =>
    rw [Path.follows,Path.follows,ih (by omega)]
    exact congrArg _ (past _ (by omega))

theorem close36 (v : Population k n 35 x) (e : realization k x 35 h b xs)
    (height : h ≤ 11) (short : xs.length ≤ 8)
    (z : Cover.Mark (Fin n)) (stop : xs.getLast? = some z) (pos : 0 < z.i)
    (live : Finset (Fin n)) (real : Reentry.Uniform2754.HighSource.history v.H b) :
    (∑ s, ∑ a ∈ Fintype.piFinset (estate v xs x live),
      avg (finalMean (Event.path k (fixed36 x s)) (Event.path k ∘ a))) / 2 ≤
       2^(z.i-1) * (∏ j, ticketMass v xs live j) *
       withRole z.key 35 z.i (ticketStatus xs live) (ticketRate (p:=35) v xs live) .centered := by
  have mem := List.mem_of_getLast? stop
  have own := owns mem
  have depth := Cover.levels e height _ mem
  have eq := uniqueHead e height (by omega) z mem rfl
  have free := labelStable v e height (by omega) (by omega) z.key
  rw [←eq] at free
  let U := estate v xs x live
  have sel : U z.key = batchOf (marked v xs z.key) := if_pos own
  have start (s : Bool) (y : Ticket) (hy : y ∈ U z.key) :
      (firstFrame k (fixed36 x s) 35).atSite z.i
        ((Event.path k y).site (36+z.i)) (1024+size z.i) := by
    rw [sel] at hy
    have l := labelPoint v z.key own y hy
    rw [←eq,(endMark e z mem).mpr stop] at l
    rw [pastFrame (preserved36 k x s)]
    exact l
  have ne : (U z.key).Nonempty := by
    rw [sel]
    refine ⟨b z.key,(takeTicket _ _).mpr ⟨real _,?_⟩⟩
    intro a m hkey
    rw [←hkey]
    exact (Cover.Band.Trail.after _ e _ m).1.2.2.2
  have h := halve36 (k:=k) z.key x U _ sel free (free.later (by omega)) (by omega) pos start
    (ticketStatus xs live) (ticketMass v xs live) (ticketRate (p:=35) v xs live)
    (fun s j ej => by
      have a := individual (p:=35) v e height (by change 35+h≤46;omega) (by omega)
        (by decide) (by decide) z stop (preserved36 k x s) live j ej
      unfold estate at a
      unfold atStart at a
      rw [(preserved36 k x s).sites 36 le_rfl] at a
      exact a) ne
  have mass : (fun j => if j=z.key then ((U z.key).card:ℚ) else ticketMass v xs live j) =
      ticketMass v xs live := by
    funext j
    by_cases q : j=z.key
    · subst j;rw [if_pos rfl,sel,ticketMass,if_pos own]
    exact if_neg q
  dsimp only at h
  rw [mass] at h
  exact h
#print axioms close36
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 580000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired

def finalBatch (U : Fin n → Finset Ticket) (k : Fin 3) (y : Ticket) :=
  ∑ a ∈ Fintype.piFinset U, avg (finalMean (Event.path k y) (Event.path k ∘ a))

def populationBatch (xs : List (Cover.Mark (Fin n))) :=
  fun a => batchOf (marked v xs a)

def centersOf (xs : List (Cover.Mark (Fin n))) (k : Fin 3) (y : Ticket) (a : Bucket n) :=
  ((owners xs)ᶜ).filter (fun j => (Event.path k (a j)).site 36=(Event.path k y).site 36)

theorem sectorSum (xs : List (Cover.Mark (Fin n))) (y : Ticket) :
    finalBatch (populationBatch v xs) k y =
      ∑ live ∈ ((owners xs)ᶜ).powerset, finalBatch (estate v xs y live) k y := by
  have mem (a : Bucket n) (j : Fin n) (hj : j ∉ owners xs) :
      a j ∈ populationBatch v xs j ↔ a j ∈ batchOf (v.H j) := by
    rw [populationBatch,takeTicket,takeTicket,marked]
    exact ⟨And.left,fun q => ⟨q,fun z m eq => (hj (eq ▸ owns m)).elim⟩⟩
  let S := Fintype.piFinset (populationBatch v xs)
  have inside (a : Bucket n) (_ : a ∈ S) : centersOf xs k y a ∈ ((owners xs)ᶜ).powerset :=
    mem_powerset.mpr (filter_subset ..)
  have eq (live : Finset (Fin n)) (hl : live ∈ ((owners xs)ᶜ).powerset) :
      S.filter (fun a => centersOf xs k y a=live) = Fintype.piFinset (estate v xs y live) := by
    ext a
    rw [mem_filter]
    conv_rhs => rw [Fintype.mem_piFinset]
    constructor
    · rintro ⟨m,rfl⟩
      intro j
      by_cases own : j ∈ owners xs
      · rw [estate,if_pos own]
        exact Fintype.mem_piFinset.mp m j
      rw [estate,if_neg own,atStart,mem_filter]
      exact ⟨(mem a j own).mp (Fintype.mem_piFinset.mp m j),by
        simp [centersOf,own]⟩
    intro m
    constructor
    · refine Fintype.mem_piFinset.mpr ?_
      intro j
      have q := m j
      rw [estate] at q
      by_cases own : j ∈ owners xs
      · rw [if_pos own] at q;exact q
      rw [if_neg own] at q
      exact (mem a j own).mpr (mem_filter.mp q).1
    ext j
    by_cases own : j ∈ owners xs
    · have ne : j ∉ live := fun h => (mem_compl.mp (mem_powerset.mp hl h)) own
      simp [centersOf,own,ne]
    have q := m j
    rw [estate,if_neg own,atStart,mem_filter] at q
    by_cases h : j ∈ live
    · have same := of_decide_eq_true (q.2.trans (decide_eq_true h))
      simp [centersOf,h,own,same]
    have ne := of_decide_eq_false (q.2.trans (decide_eq_false h))
    simp [centersOf,h,own,ne]
  unfold finalBatch
  rw [←sum_fiberwise_of_maps_to inside]
  exact sum_congr rfl fun live hl => by rw [eq live hl]
#print axioms sectorSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 580000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired
variable {p : Fin 44}

def surviving (xs : List (Cover.Mark (Fin n))) := ((owners xs)ᶜ).powerset

def costBody (v : Population k n p.val x) (xs : List (Cover.Mark (Fin n)))
    (z : Cover.Mark (Fin n)) (live : Finset (Fin n)) :=
  let F := withRole z.key p z.i (ticketStatus xs live) (ticketRate v xs live)
  (∏ j, ticketMass v xs live j)*2^(p.val+1+z.i-36) *
        (F .centered + ((2:ℚ)^(36-(p.val+1))-1)*F .pending) / 2^(36-(p.val+1))

theorem grantPopulation (v : Population k n p.val x) (e : realization k x p.val h b xs)
    (height : h ≤ 11) (last : p.val+h ≤ 46) (short : xs.length ≤ 10)
    (lo : 32 ≤ p.val) (hi : p.val ≤ 35) (dates : xs.length ≤ 44-p.val)
    (z : Cover.Mark (Fin n)) (stop : xs.getLast? = some z) :
    avg (fun c => finalBatch (populationBatch v xs) k (rolledTarget p x c)) ≤
      ∑ live ∈ surviving xs, costBody (p:=p) v xs z live := by
  simp_rw [sectorSum]
  rw [sumAvg8]
  exact sum_le_sum fun live _ => closeGrant (p:=p) v e height last short lo hi dates z stop live

theorem pairPopulation (v : Population k n 35 x) (e : realization k x 35 h b xs)
    (height : h ≤ 11) (short : xs.length ≤ 8)
    (z : Cover.Mark (Fin n)) (stop : xs.getLast? = some z) (pos : 0 < z.i)
    (real : Reentry.Uniform2754.HighSource.history v.H b) :
    (∑ s, finalBatch (populationBatch v xs) k (fixed36 x s))/2 ≤
      ∑ live ∈ surviving xs, costBody (p:=35) v xs z live / 2 := by
  have eq (s : Bool) (live : Finset (Fin n)) :
      estate v xs (fixed36 x s) live = estate v xs x live := by
    funext j
    unfold estate atStart
    rw [(preserved36 k x s).sites 36 le_rfl]
  simp_rw [sectorSum,eq]
  rw [sum_comm,sum_div]
  apply sum_le_sum
  intro live _
  refine (close36 v e height short z stop pos live real).trans_eq ?_
  unfold costBody
  dsimp only
  rw [show 36-((35:Fin 44).val+1)=0 by decide, show (35:Fin 44).val+1+z.i-36=z.i by
    change 36+z.i-36=z.i;omega, pow_zero,sub_self,zero_mul,add_zero,div_one]
  rw [show (2:ℚ)^z.i=2^(z.i-1)*2 by rw [←pow_succ,Nat.sub_add_cancel pos]]
  ring
#print axioms grantPopulation
#print axioms pairPopulation
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
