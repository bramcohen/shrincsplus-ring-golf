import Uniform2754ChainOrderedProofSaturation
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {d g : ℕ} {S : Finset Ticket}
namespace Close

def engaged (F : Ticket → Site × Col) (s : Site) (w : Ticket) :=
  ∃ c : Col,Affects (PhysicalRanks.realize (F w).1 (F w).2) (PhysicalRanks.realize s c)

structure One (F : Ticket → Site × Col) (S : Finset Ticket) (s : Site)
    (M r : ℚ) (live : Bool) : Prop where
  total : (S.card:ℚ) ≤ M
  pos : 0 ≤ M*r
  on : ∀ w ∈ S,engaged F s w → allowed s live (F w).1
  point : ∀ w ∈ S,engaged F s w →
    (((S.filter fun z => F z=F w).card:ℚ)) ≤ M*r/Fintype.card Col

theorem combined {I : Type} [DecidableEq I] [Fintype I]
    {F : I → Ticket → Site × Col} {B : I → Finset Ticket} {s : Site} {M r : I → ℚ} {live : I → Bool}
    (ok : ∀ i,One (F i) (B i) s (M i) (r i) (live i)) :
    Input F B (fun i => (B i).filter (engaged (F i) s)) s M r live := by
  refine ⟨fun i => (ok i).total,fun i w hw c hit => mem_filter.mpr ⟨hw,c,hit⟩,?_⟩
  intro i y
  unfold Masks.perColumn
  rw [←mul_div_assoc,mul_assoc _ (volume _),sideWeight]
  let U := ((B i).filter (engaged (F i) s)).filter (fun z => F i z=y)
  rcases U.eq_empty_or_nonempty with he|⟨w,hw⟩
  · unfold U at he
    rw [he,card_empty,Nat.cast_zero]
    apply div_nonneg _ (Nat.cast_nonneg _)
    split <;> simp [(ok i).pos]
  obtain ⟨u,rfl⟩ := mem_filter.mp hw
  obtain ⟨m,e⟩ := mem_filter.mp u
  rw [if_pos ((ok i).on _ m e),mul_one]
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) ((ok i).point _ m e)
  exact fun _ h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩

theorem unused (F : Ticket → Site × Col) (s : Site) (off : ∀ w ∈ S,¬engaged F s w) :
    One F S s S.card 0 false := by
  exact ⟨le_rfl,by simp,fun w hw e => (off w hw e).elim,fun w hw e => (off w hw e).elim⟩

theorem near {H : Ticket → Prop} (free : Exposed k (p.val+1+g) H)
    (ready : closedAt k (p.val+1+g) (batchOf H))
    (lo : 40 ≤ p.val) (limit : p.val+1+g ≤ 45) :
    One (carriedTag k x p g) (batchOf H) ((Event.path k x).site 44)
      (batchOf H).card (endRate p g) true := by
  refine ⟨le_rfl,by unfold endRate;positivity,?_,fun w _ _ => shadowPrice free ready lo limit _⟩
  rintro w _ ⟨c,hit⟩
  exact closeOnly (shadowStart w) (by omega) p.isLt (affectsTouch hit)

def pointRate (d : ℕ) : ℚ := 1/2^(min 11 (44-d))

theorem plainPrice {H : Ticket → Prop} (free : Exposed k d H) (date : d ≤ 44)
    (ready : closedAt k d (batchOf H)) (s : Site × Col) :
    (((batchOf H).filter fun a => closeTag k a=s).card:ℚ) ≤
      ((batchOf H).card:ℚ)*pointRate d/Fintype.card Col := by
  let U := (batchOf H).filter fun w => (Event.path k w).site 44=s.1
  have closed : closedAt k d U := by
    intro w hw c h
    exact mem_filter.mpr ⟨ready w (mem_filter.mp hw).1 c h,(paintSite k w _ c le_rfl).trans (mem_filter.mp hw).2⟩
  have cost := sparseCount (sparsePoint free date le_rfl s.1 U (filter_subset _ _) (fun _ h => (mem_filter.mp h).2))
  have sep : separates k d (columnAt k) := fun w y e => ⟨Or.inr (congrArg Prod.fst e),congrArg Prod.snd e⟩
  refine le_trans (inspectColumn _ sep closed ?_ ?_) ?_
  · intro w hw
    obtain ⟨mem,eq⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem,congrArg Prod.fst eq⟩
  · intro w hw y hy
    exact congrArg Prod.snd ((mem_filter.mp hw).2.trans (mem_filter.mp hy).2.symm)
  rw [show d-44=0 by omega,pow_zero,mul_one]
  exact div_le_div_of_nonneg_right cost (Nat.cast_nonneg _)
#print axioms plainPrice

theorem quiet {b' : Bucket n} (gen : generated v b') (i : Fin n) :
    closedAt k d (batchOf (v.H i)) := by
  intro w hw c _
  rw [takeTicket] at hw ⊢
  exact stableEnd v gen i _ _ hw

theorem current {b' : Bucket n} (gen : generated v b') (i : Fin n) (center : i ∈ v.C)
    (lo : 40 ≤ j) (hi : j<44) :
    One (closeTag k) (batchOf (v.H i)) ((Event.path k x).site 44)
      (batchOf (v.H i)).card (pointRate (j+1)) true := by
  refine ⟨le_rfl,by unfold pointRate;positivity,?_,fun w _ _ =>
    plainPrice (v.stay i center) hi (quiet v gen _) _⟩
  rintro w hw ⟨c,hit⟩
  exact closeOnly (v.center i center _ ((takeTicket _ _).mp hw)) (by omega) hi (affectsTouch hit)

def groupAt (i : Fin n) (hot : Bool) :=
  (batchOf (v.H i)).filter fun w => decide ((Event.path k w).site 44=(Event.path k x).site 44)=hot

theorem freshLive {b' : Bucket n} (gen : generated v b') (i : Fin n) (hi : j<44) :
    One (closeTag k) (groupAt v i true) ((Event.path k x).site 44)
      ((batchOf (v.H i)).card*pointRate (begins v i)) 1 true := by
  have free := freeFresh v i
  have date := (beginsUpper v i).trans hi
  refine ⟨?_,by unfold pointRate;positivity,fun w h _ => (show (Event.path k w).site 44=(Event.path k x).site 44 from of_decide_eq_true (mem_filter.mp h).2),?_⟩
  · exact sparseCount (sparsePoint free date le_rfl _ _ (filter_subset _ _)
      (fun _ h => of_decide_eq_true (mem_filter.mp h).2))
  intro w _ _
  rw [mul_one]
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (plainPrice free date (quiet v gen _) (closeTag k w))
  exact fun _ h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩

theorem freshOff {b' : Bucket n} (gen : generated v b') (i : Fin n) (hi : j<44) :
    One (closeTag k) (groupAt v i false) ((Event.path k x).site 44)
      (batchOf (v.H i)).card (guardUnits (begins v i)/2048) false := by
  have date := (beginsUpper v i).trans hi
  refine ⟨Nat.cast_le.mpr (card_filter_le ..),by unfold guardUnits;positivity,?_,?_⟩
  · rintro w hw ⟨c,hit⟩
    exact PhysicalRanks.loc (of_decide_eq_false (mem_filter.mp hw).2) (touchSupport (affectsTouch hit))
  rintro w hw ⟨c,hit⟩
  have age := actualAge v i (fun _ => w) ((takeTicket _ _).mp (mem_filter.mp hw).1)
    (by omega) (affectsTouch hit) (of_decide_eq_false (mem_filter.mp hw).2)
  have same : guardUnits (begins v i)/2048=pointRate (begins v i) := by
    unfold guardUnits pointRate
    rw [max_eq_right age,show (2048:ℚ)=2^11 by norm_num]
    field_simp
    rw [←pow_add,show 11-(44-begins v i)+min 11 (44-begins v i)=11 by omega]
  rw [same]
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (plainPrice (freeFresh v i) date (quiet v gen _) (closeTag k w))
  exact fun _ h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
#print axioms freshOff
end Close
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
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

open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {m : Fin 9}

namespace Close
theorem lastUnique (e : realization k x p.val (span p.val) b xs) (lo : 40 ≤ p.val)
    (z : Cover.Mark (Fin n)) (mz : z ∈ xs) (a : Fin n) (q : z.key=a) :
    z=heads xs a := by
  have less : z.i < min 11 (45-p.val) := (Cover.Band.Trail.after _ e z mz).1.1
  exact (atMostTwo e (span_le _) a (q ▸ owns mz) z mz q).resolve_right (fun h => by obtain ⟨_,v,_⟩ := h;omega)

def forecast (k : Fin 3) (x : Ticket) (p : Fin 44) (z : Cover.Mark (Fin n)) (i : Fin n) :=
  if i=z.key then carriedTag k x p z.i else closeTag k

theorem moved {z : Cover.Mark (Fin n)} (v : Population k n p.val x)
    (e : realization k x p.val (span p.val) b xs) (lo : 40≤p.val)
    (stop : xs.getLast?=some z) (a : Bucket n) (ha : a ∈ Fintype.piFinset (populationBatch v xs))
    (c : Col)
    (h : Guard (Event.terminal k ∘ a) (PhysicalRanks.realize ((Event.path k x).site 44) c)) :
    Guard (fun i => PhysicalRanks.decode i (forecast k x p z i (a i)))
      (PhysicalRanks.realize ((Event.path k x).site 44) c) := by
  let E := PhysicalRanks.realize ((Event.path k x).site 44) c
  have all (i : Fin n) : Echo (Event.terminal k (a i))
      (PhysicalRanks.decode i (forecast k x p z i (a i))) E True := by
    unfold forecast
    split
    next eq =>
      subst i
      have mem := List.mem_of_getLast? stop
      have key : z=heads xs z.key := lastUnique e lo z mem z.key rfl
      have u := markedEcho v e (by omega) stop ⟨rfl,rfl,fun _ _ => rfl⟩ c z.key (owns mem)
        (Fintype.mem_piFinset.mp ha z.key)
      rw [←key] at u
      exact u.relabel (fun _ => trivial)
    have tag : PhysicalRanks.decode i (closeTag k (a i))=Event.terminal k (a i) := rfl
    rw [tag]
    exact ⟨rfl,fun g => ⟨trivial,g⟩,fun g => ⟨trivial,g⟩,fun _ _ g => ⟨trivial,g⟩,fun _ _ g => ⟨trivial,g⟩⟩
  obtain ⟨⟨i,hs⟩,⟨j,ht⟩,q⟩ := h
  refine ⟨⟨i,((all i).s hs).2⟩,⟨j,((all j).target ht).2⟩,?_⟩
  rcases q with ⟨t,hr⟩|rest
  · exact Or.inl ⟨t,((all t).r hr).2⟩
  right
  intro d
  obtain ⟨t,hd⟩ := rest d
  exact ⟨t,((all t).alt _ hd).2⟩

theorem noReturnMarker {z : Cover.Mark (Fin n)} (v : Population k n p.val x)
    (e : realization k x p.val (span p.val) b xs) (lo : 40≤p.val)
    (stop : xs.getLast?=some z) (i : Fin n) (m : i ∈ owners xs) (ne : i≠z.key)
    (w : Ticket) (hw : w ∈ batchOf (marked v xs i)) :
    ¬engaged (closeTag k) ((Event.path k x).site 44) w := by
  rintro ⟨c,q⟩
  have u := markedEcho v e (by omega) stop ⟨rfl,rfl,fun _ _ => rfl⟩ c i m hw
  have no (same : heads xs i=z) : False := ne ((headSpec i m).2.1.symm.trans (congrArg Cover.Mark.key same))
  rcases q with r|s|t|⟨d,a⟩
  · exact no (u.r r).1
  · exact no (u.s s).1
  · exact no (u.target t).1
  exact no (u.alt d a).1

def partitioned (xs : List (Cover.Mark (Fin n))) (L : Finset (Fin n)) (i : Fin n) :=
  if i ∈ owners xs then batchOf (marked v xs i)
  else if i ∈ v.C then batchOf (v.H i) else groupAt v i (decide (i ∈ L))

def mass (xs : List (Cover.Mark (Fin n))) (L : Finset (Fin n)) (i : Fin n) : ℚ :=
  if i ∈ owners xs then (batchOf (marked v xs i)).card else
    ((batchOf (v.H i)).card : ℚ)*(if i ∈ v.C then 1 else if i ∈ L then pointRate (begins v i) else 1)

def color (xs : List (Cover.Mark (Fin n))) (z : Cover.Mark (Fin n)) (L : Finset (Fin n)) (i : Fin n) :=
  if i ∈ owners xs then decide (i=z.key) else if i ∈ v.C then true else decide (i ∈ L)

def charge (v : Population k n p.val x) (xs : List (Cover.Mark (Fin n))) (z : Cover.Mark (Fin n))
    (L : Finset (Fin n)) (i : Fin n) :=
  if i ∈ owners xs then (if i=z.key then endRate p z.i else 0)
  else if i ∈ v.C then pointRate (p.val+1)
  else if i ∈ L then 1 else guardUnits (begins v i)/2048

theorem perLabel {z : Cover.Mark (Fin n)} {b' : Bucket n} (v : Population k n p.val x)
    (e : realization k x p.val (span p.val) b xs) (lo : 40≤p.val)
    (stop : xs.getLast?=some z) (gen : generated v b') (L : Finset (Fin n)) (i : Fin n) :
    One (forecast k x p z i) (partitioned v xs L i) ((Event.path k x).site 44)
      (mass v xs L i) (charge (p:=p) v xs z L i) (color v xs z L i) := by
  have mem := List.mem_of_getLast? stop
  by_cases own : i ∈ owners xs
  · simp only [forecast,partitioned,mass,charge,color,if_pos own]
    by_cases eq : i=z.key
    · subst i
      simp only [if_true,decide_true]
      have same (a : Cover.Mark (Fin n)) (ma : a ∈ xs) (same : a.key=z.key) : a=z :=
        (lastUnique e lo a ma _ same).trans (lastUnique e lo z mem _ rfl).symm
      have low : z.i < min 11 (45-p.val) := (Cover.Band.Trail.after _ e _ mem).1.1
      refine near (markedFree v e (by unfold span;omega) _ z.i
        (fun a ha eq => by rw [same _ ha eq])) ?_ lo (by omega)
      exact markedClosed v gen e _ (fun a ha eq => by rw [same _ ha eq])
    simp only [if_neg eq,decide_eq_false eq]
    exact unused _ _ (noReturnMarker v e lo stop i own eq)
  have ne : i ≠ z.key := fun q => own (q.symm ▸ owns mem)
  simp only [forecast,partitioned,mass,charge,color,if_neg own,if_neg ne]
  by_cases center : i ∈ v.C
  · simp only [if_pos center,mul_one]
    exact current v gen i center lo p.isLt
  by_cases live : i ∈ L
  · simp only [if_neg center,if_pos live,decide_eq_true live]
    exact freshLive v gen i p.isLt
  simp only [if_neg center,if_neg live,decide_eq_false live,mul_one]
  exact freshOff v gen i p.isLt
#print axioms perLabel

def liveSet (xs : List (Cover.Mark (Fin n))) (a : Bucket n) :=
  ((owners xs ∪ v.C)ᶜ).filter fun i => (Event.path k (a i)).site 44=(Event.path k x).site 44

theorem unfoldBatches (xs : List (Cover.Mark (Fin n))) (f : Bucket n → ℚ) :
    (∑ a ∈ Fintype.piFinset (populationBatch v xs), f a) =
      ∑ L ∈ ((owners xs ∪ v.C)ᶜ).powerset,∑ a ∈ Fintype.piFinset (partitioned v xs L),f a := by
  let U := Fintype.piFinset (populationBatch v xs)
  have mem (a : Bucket n) (i : Fin n) (hi : i ∉ owners xs) :
      a i ∈ populationBatch v xs i ↔ a i ∈ batchOf (v.H i) := by
    rw [populationBatch,takeTicket,takeTicket,marked]
    exact ⟨And.left,fun q => ⟨q,fun z m eq => (hi (eq ▸ owns m)).elim⟩⟩
  have lim (a : Bucket n) (_ : a ∈ U) : liveSet v xs a ∈ ((owners xs ∪ v.C)ᶜ).powerset :=
    mem_powerset.mpr (filter_subset ..)
  have eq (L : Finset (Fin n)) (hl : L ∈ ((owners xs ∪ v.C)ᶜ).powerset) :
      U.filter (fun a => liveSet v xs a=L) = Fintype.piFinset (partitioned v xs L) := by
    ext a
    rw [mem_filter]
    conv_rhs => rw [Fintype.mem_piFinset]
    constructor
    · rintro ⟨m,rfl⟩
      intro i
      by_cases own : i ∈ owners xs
      · rw [partitioned,if_pos own]
        exact Fintype.mem_piFinset.mp m i
      rw [partitioned,if_neg own]
      have h := (mem a i own).mp (Fintype.mem_piFinset.mp m i)
      split
      · exact h
      next nc =>
        rw [groupAt,mem_filter]
        exact ⟨h,by simp [liveSet,own,nc]⟩
    intro m
    constructor
    · refine Fintype.mem_piFinset.mpr ?_
      intro i
      have q := m i
      unfold partitioned at q
      split at q
      · exact q
      next ne =>
        apply (mem a i ne).mpr
        split at q
        · exact q
        exact (mem_filter.mp q).1
    ext i
    by_cases own : i ∈ owners xs ∪ v.C
    · have ne : i ∉ L := fun h => (mem_compl.mp (mem_powerset.mp hl h)) own
      simp only [liveSet,mem_filter,mem_compl,own,not_true_eq_false,false_and,ne]
    have q := m i
    have facts := not_or.mp (mt mem_union.mpr own)
    rw [partitioned,if_neg facts.1,if_neg facts.2,groupAt,mem_filter] at q
    by_cases h : i ∈ L
    · have same := of_decide_eq_true (q.2.trans (decide_eq_true h))
      simp [liveSet,h,facts.1,facts.2,same]
    have ne := of_decide_eq_false (q.2.trans (decide_eq_false h))
    simp [liveSet,h,facts.1,facts.2,ne]
  rw [←sum_fiberwise_of_maps_to lim]
  exact sum_congr rfl fun L hl => by rw [eq L hl]
#print axioms unfoldBatches

end Close
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
