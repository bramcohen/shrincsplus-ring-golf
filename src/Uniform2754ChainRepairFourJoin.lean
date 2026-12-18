import Uniform2754ChainRepairBillsInt
import Uniform2754ChainRepairFourBase
import Uniform2754ChainRepairFourCash
import Uniform2754ChainRepairTransfer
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

namespace Forty
open PhysicalRanks Paired
variable {a : Fin n → Contacts.Path} {T : Finset (Fin n)}
  {v : DrawRanks n} {b : Bonus n} {l : Rows (Fin n)} {f : Fin 4 → Fin n}

def cut (l : Rows (Fin n)) : Rows (Fin n) := fun d => if 4≤d.val then l d else []

theorem cut_mem {d : Fin 8} {m : Mark (Fin n)} : m∈cut l d ↔ 4≤d.val ∧ m∈l d := by
  by_cases h : 4≤d.val <;> simp [cut,h]

theorem cut_keys (e : Function.Injective (fun x : Slot l => (item l x).key)) :
    Function.Injective (fun x : Slot (cut l) => (item (cut l) x).key) := by
  have bound (x : Slot (cut l)) : x.2.val < (l x.1).length := by
    have g := (cut_mem.mp (List.get_mem _ x.2)).1
    simpa only [cut,if_pos g] using x.2.isLt
  let g : Slot (cut l) → Slot l := fun x => ⟨x.1,x.2.val,bound x⟩
  have same (x : Slot (cut l)) : item l (g x) = item (cut l) x := by
    have z := (cut_mem.mp (List.get_mem _ x.2)).1
    simp [item,g,List.get_eq_getElem,cut,z]
  intro x y h
  have eq : g x=g y := e (by simp only [same]; exact h)
  have a : x.1=y.1 := congrArg (fun z : Slot l => z.1) eq
  have c : x.2.val=y.2.val := congrArg (fun z : Slot l => z.2.val) eq
  rcases x with ⟨d,x⟩
  rcases y with ⟨j,y⟩
  change d=j at a
  subst j
  exact congrArg (Sigma.mk d) (Fin.ext c)

structure Scene (w : Contacts.Path) (a : Fin n → Contacts.Path) (v : DrawRanks n)
    (T : Finset (Fin n)) (b : Bonus n) (l : Rows (Fin n)) (f : Fin 4 → Fin n) : Prop where
  layout : pattern l ∈ Reentry.Partial.layouts (Reentry.Partial.counts l)
  keys : Function.Injective (fun x : Slot l => (item l x).key)
  gaps : ∀ d, Reentry.Partial.counts l d=0 ↔ (4≤d.val → heard a w v T (36+d.val))
  markers : ∀ d,∀ m∈l d,m.i ≤ 8-d.val ∧ m.x≤ size m.i/2 ∧
      markAt (completePath (a m.key) (b.2 m.key)) (completePath w b.1) (36+d.val) m.i m.x
  marked : ∀ d,∀ m∈l d,m.key∈T
  active : ∀ i∈T, awake w a i ∨ (∃ d,∃ m∈l d,m.key=i) ∨ ∃ d,f d=i
  team : ∀ d,f d∈T ∧ Masks.supplies (realize ((a (f d)).site 44) (b.2 (f d)))
    (realize (w.site 44) b.1) d

theorem scene {t : Tape} {x : Fin n → Seed}
    (u : Finish (goal 40 (shift b t)) (play ∘ shifts b x) (refresh v b) T l f) :
    Scene (goal 40 t) (play ∘ x) v T b (cut l) f := by
  have w := switchedGoal t b.1 (by decide : 40≤44)
  have a (i : Fin n) := switchedSeed (x i) (b.2 i)
  refine ⟨?_,cut_keys u.keys,?_,?_,?_,?_,?_⟩
  · apply Fintype.mem_piFinset.mpr
    intro d
    by_cases h : 4≤d.val
    · simpa only [pattern,Reentry.Partial.counts,cut,if_pos h] using Fintype.mem_piFinset.mp u.layout d
    simp [pattern,Reentry.Partial.counts,cut,h,slotMenu]
  · intro d
    by_cases h : 4≤d.val
    · have g := u.gaps d h
      have z (i : Fin n) := same44.events (by omega : 36+d.val<44) (a i).agree w.agree
      simp only [Reentry.Partial.counts,cut,h,true_implies,heard,sends,
        Function.comp_apply,shifts,shift,refresh,digitsSame,z] at g ⊢
      exact g
    simp [Reentry.Partial.counts,cut,h]
  · intro d m p
    obtain ⟨e,g⟩ := cut_mem.mp p
    obtain ⟨i,h,y⟩ := u.markers d e _ g
    exact ⟨i,h,(a m.key).stamp w (by omega) (by omega) y⟩
  · intro d m p
    exact u.marked d (cut_mem.mp p).1 m (cut_mem.mp p).2
  · intro i h
    rcases u.active i h with ⟨d,z,m⟩|⟨d,z,y,m,j⟩|⟨d,p⟩
    · exact Or.inl ⟨d,z,fun e => m ((same44.events (by omega : 36+d.val<44) (a i).agree w.agree).trans e)⟩
    · exact Or.inr (Or.inl ⟨d,y,cut_mem.mpr ⟨z,m⟩,j⟩)
    exact Or.inr (Or.inr ⟨d,p⟩)
  intro d
  have j := u.team d
  simp only [Function.comp_apply,shifts,shift,refresh,(a (f d)).at44,w.at44] at j
  exact j

theorem Scene.outer (h : Scene w a v T b l f) (x : Slot l) :
    outerAt (completePath (a (item l x).key) (b.2 (item l x).key)) (completePath w b.1) 36 x.1.val := by
  obtain ⟨j,u,t⟩ := h.markers x.1 _ (List.get_mem _ x.2)
  have z := size_pos ((l x.1).get x.2).i
  exact ⟨_,by omega,by omega,_,by omega,t⟩

theorem Scene.hit (h : Scene w a v T b l f) (x : Slot l) :
    extendedSite (a (item l x).key) (b.2 (item l x).key) (stamped w l x).1=(stamped w l x).2 := by
  obtain ⟨u,_,z⟩ := h.markers x.1 _ (List.get_mem _ x.2)
  rw [markAt,extFrame w b.1 (by omega : 36+x.1.val<44)] at z
  change extendedSite _ _ (36+x.1.val+1+((l x.1).get x.2).i)=_
  rw [←extSite _ _ (by omega)]
  exact locate z.2.2
#print axioms scene
end Forty
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut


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

namespace Forty
open PhysicalRanks Paired
variable {a : Fin n → Contacts.Path} {T : Finset (Fin n)}
  {v : DrawRanks n} {b : Bonus n} {l : Rows (Fin n)} {f : Fin 4 → Fin n}
  {r : Fin n → Run} {i : Fin n}

def used (T : Finset (Fin n)) (a : Fin n → Contacts.Path) (w : Contacts.Path) :=
  T ∩ Wide.busy a w 40

theorem lowerDark (p : Models8 (a i) w .dark) : Models (a i) w 40 .dark := by
  refine ⟨trivial,fun d h => ?_⟩
  have t : Reentry.event (a i) w (36+(4+d))=.silent := p.2 (4+d) (by omega)
  rw [←Nat.add_assoc] at t
  exact t

theorem fromAwake (p : awake w a i) (h : i∈T) : i∈used T a w := by
  obtain ⟨d,m,z⟩ := p
  refine mem_inter.mpr ⟨h,mem_filter.mpr ⟨mem_univ _,fun q => z ?_⟩⟩
  rw [show 36+d.val=40+(d.val-4) by omega]
  exact q.2 _ (by omega)

theorem Scene.teamMember (h : Scene w a v T b l f) (m : i∈univ.image f) :
    i∈T ∧ Affects (realize ((a i).site 44) (b.2 i)) (realize (w.site 44) b.1) := by
  obtain ⟨d,_,rfl⟩ := mem_image.mp m
  exact ⟨(h.team d).1,Masks.suppliesAffects (h.team d).2⟩

theorem Scene.live (h : Scene w a v T b l f) (p : r∈traces (used T a w))
    (u : realizes r a w 40 (used T a w)) (m : i∈univ.image f) :
    (i∈used T a w → i∈final r) ∧
       Reentry.Partial.allowed (w.site 44) ((r i).atSlot 3).live ((a i).site 44) := by
  obtain ⟨j,t⟩ := h.teamMember m
  by_cases e : (a i).site 44=w.site 44
  · have g : i∈used T a w := mem_inter.mpr ⟨j,Wide.Repair.outgoing
      (mem_filter.mpr ⟨mem_univ _,e⟩)⟩
    have z : i∈final r := by
      rw [←(keysets p u).2]
      exact mem_filter.mpr ⟨g,e⟩
    exact ⟨fun _ => z,by rw [Reentry.Partial.allowed,if_pos (finalTrue.mp z)];exact e⟩
  have k : i∉used T a w := fun q => (mem_filter.mp (mem_inter.mp q).2).2 (lowerDark (allQuiet t e))
  have o : ¬((r i).atSlot 3).live=true := fun z => k ((bothTraced p).2 (finalTrue.mpr z))
  refine ⟨fun m => (k m).elim,?_⟩
  rw [Reentry.Partial.allowed,if_neg o]
  exact PhysicalRanks.loc e (touchSupport (affectsTouch t))

theorem Scene.items (h : Scene w a v T b l f) (j : Fin n) :
    j∈(T\used T a w)\(univ.image f\used T a w) ↔ ∃ x : Slot l,(item l x).key=j := by
  constructor
  · intro e
    obtain ⟨m,o⟩ := mem_sdiff.mp e
    obtain ⟨p,q⟩ := mem_sdiff.mp m
    rcases h.active j p with g|⟨d,y,t,rfl⟩|⟨d,rfl⟩
    · exact (q (fromAwake g p)).elim
    · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp t
      exact ⟨⟨d,i⟩,rfl⟩
    exact (o (mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _),q⟩)).elim
  rintro ⟨x,rfl⟩
  have g : Models8 (a (item l x).key) w .dark := by
    refine ⟨trivial,fun j hj => ?_⟩
    rw [←extSlot _ _ (b.2 (item l x).key) b.1 hj]
    exact lastSilent (h.outer x) x.1.isLt j hj
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h.marked x.1 _ (List.get_mem _ x.2),?_⟩,?_⟩
  · intro m
    exact (mem_filter.mp (mem_inter.mp m).2).2 (lowerDark g)
  intro m
  exact allFree (h.outer x) x.1.isLt (h.teamMember (mem_sdiff.mp m).1).2

theorem seen40 (d : Fin 4) :
    heard a w v T (40+d.val) ↔ heard a w v (used T a w) (40+d.val) := by
  constructor
  · rintro ⟨i,m,s⟩
    refine ⟨i,mem_inter.mpr ⟨m,mem_filter.mpr ⟨mem_univ _,fun z => ?_⟩⟩,s⟩
    have t : Reentry.event (a i) w (40+d.val)=.silent := z.2 d.val d.isLt
    rw [sends,t] at s
    exact Nat.not_lt_zero _ s
  rintro ⟨i,m,s⟩
  exact ⟨i,(mem_inter.mp m).1,s⟩

theorem Scene.paid (h : Scene w a v T b l f) (u : realizes r a w 40 (used T a w)) (d : Fin 8) :
    Reentry.Partial.counts l d=0 ↔ blankAt (holes 40 v (used T a w) r).toFinset d := by
  rw [h.gaps,←holes_eq u]
  by_cases e : 4≤d.val
  · obtain ⟨j,rfl⟩ : ∃ j : Fin 4,upper8 j=d :=
      ⟨⟨d.val-4,by omega⟩,Fin.ext (by simp [upper8];omega)⟩
    have inj : Function.Injective upper8 := fun _ _ m => Fin.ext (Nat.add_left_cancel (congrArg Fin.val m))
    have k : j∈([0,1,2,3] : List (Fin 4)) := by fin_cases j <;> simp
    have im (S : Finset (Fin 4)) : upper8 j∈S.image upper8 ↔ j∈S :=
      ⟨fun h => by obtain ⟨i,m,z⟩ := mem_image.mp h;exact inj z ▸ m,mem_image_of_mem _⟩
    simp only [e,true_implies,blankAt,im,
      missed,List.mem_toFinset,List.mem_filter,k,true_and,decide_eq_true_eq,not_not]
    rw [show 36+(upper8 j).val=40+j.val by simp [upper8];omega,seen40]
  refine iff_of_true (fun m => (e m).elim) ?_
  rintro q
  obtain ⟨j,_,rfl⟩ := mem_image.mp q
  exact e (by simp [upper8])
#print axioms Scene.paid
end Forty
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut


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

namespace Forty
open PhysicalRanks Paired
variable {A T G H L : Finset (Fin n)} {r : Fin n → Run} {F : Assign n}
local instance (n : ℕ) : DecidableEq (Fin n → Seed × PhysicalRanks.Column) := Classical.typeDecidableEq _
abbrev Offers (n : ℕ) := Finset (Fin n → Seed × PhysicalRanks.Column)

theorem collect {I : Type} (S : Finset I) (X : I → PhysicalRanks.Column → Offers n)
    (W : I → ℚ) (p : ℚ)
    (h : ∀ i∈S,(∑ b,((X i b).card:ℚ))≤p*W i) :
    (∑ b,((S.biUnion fun i => X i b).card:ℚ)) ≤ p * ∑ i∈S,W i := by
  refine (sum_le_sum (g:=fun b => ∑ i∈S, ((X i b).card:ℚ)) fun b _ => ?_).trans ?_
  · exact_mod_cast (card_biUnion_le (s:=S) (t:=fun i => X i b))
  rw [sum_comm,mul_sum]
  exact sum_le_sum h

def team (w : Contacts.Path) (T A : Finset (Fin n)) (v : DrawRanks n)
    (r : Fin n → Run) (G H : Finset (Fin n)) (b : PhysicalRanks.Column) : Offers n :=
  if G.card+H.card≤4 then
    (plans w (holes 40 v A r).toFinset ((T\A)\H)).biUnion fun F => winners w T A r (G∪H) F b
  else ∅

def base (n : ℕ) := 1020^(n+1)*(2^46:ℚ)^n

theorem team_le (v : DrawRanks n) (p : r∈traces A) (u : G⊆final r) (z : H⊆T\A) :
    (∑ b, ((team w T A v r G H b).card:ℚ)) ≤
      base n * shares A r * (Visits.unitFee G.card H.card *
       polyPrice ((T\A).card-H.card) (holes 40 v A r).toFinset.card) := by
  by_cases h : G.card+H.card≤4
  · simp only [team,if_pos h]
    refine (collect _ (fun F => winners w T A r (G∪H) F)
      (fun _ => Visits.unitFee G.card H.card) (base n*shares A r)
      (fun _ _ => countBound p u z h)).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_comm (Visits.unitFee G.card H.card)]
    have q := cards w (holes 40 v A r).toFinset ((T\A)\H)
    rw [card_sdiff_of_subset z] at q
    apply mul_le_mul_of_nonneg_left
    · apply mul_le_mul_of_nonneg_right (by exact_mod_cast q)
      rw [Visits.unitFee, if_pos h]
      unfold merged
      positivity
    unfold base shares directMass
    positivity
  simp [team,h,Visits.unitFee]

theorem sums (S : Finset (Fin n)) (f : ℕ → ℚ) :
    (∑ G∈S.powerset,f G.card) = ∑ i∈range (S.card+1),(S.card.choose i:ℚ)*f i := by
  rw [sum_powerset]
  refine sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ _G∈S.powersetCard i, f i := sum_congr rfl fun G h => congrArg f (mem_powersetCard.mp h).2
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_powersetCard]

def joined (w : Contacts.Path) (T A : Finset (Fin n)) (v : DrawRanks n)
    (r : Fin n → Run) (b : PhysicalRanks.Column) : Offers n :=
  (final r).powerset.biUnion fun G => (T\A).powerset.biUnion fun H => team w T A v r G H b

theorem joined_le (v : DrawRanks n) (p : r∈traces A) (a : A⊆T) :
    (∑ b, ((joined w T A v r b).card:ℚ)) ≤ base n * dues T.card A v r := by
  let f := fun g h => Visits.unitFee g h * polyPrice ((T\A).card-h) (holes 40 v A r).toFinset.card
  refine (collect (final r).powerset (fun G b => (T\A).powerset.biUnion fun H => team w T A v r G H b)
      (fun G => ∑ H∈(T\A).powerset, f G.card H.card) (base n*shares A r)
      (fun G g => collect _ (team w T A v r G) (fun H => f G.card H.card) _
        (fun H h => team_le v p (mem_powerset.mp g) (mem_powerset.mp h)))).trans (le_of_eq ?_)
  rw [dues,←mul_assoc,sums _ (fun g => ∑ H∈(T\A).powerset, f g H.card)]
  congr 1
  rw [Visits.endFare,←card_sdiff_of_subset a]
  refine sum_congr rfl fun g _ => ?_
  rw [sums _ (f g),mul_sum]
  refine sum_congr rfl fun h _ => ?_
  unfold f
  ring

def fullWinners (w : Contacts.Path) (T : Finset (Fin n)) (v : DrawRanks n)
    (b : PhysicalRanks.Column) : Offers n :=
  T.powerset.biUnion fun K => (T\K).powerset.biUnion fun X =>
    (incomingRuns (K∪X) K).biUnion fun r => joined w T (K∪X) v r b

theorem full_le (v : DrawRanks n) :
    (∑ b, ((fullWinners w T v b).card:ℚ)) ≤ base n * demand T v := by
  refine collect T.powerset (fun K b => (T\K).powerset.biUnion fun X =>
    (incomingRuns (K∪X) K).biUnion fun r => joined w T (K∪X) v r b)
    (fun K => ∑ X∈(T\K).powerset,row T.card (K∪X) K v) _ ?_
  intro K k
  refine collect (T\K).powerset (fun X b =>
    (incomingRuns (K∪X) K).biUnion fun r => joined w T (K∪X) v r b)
    (fun X => row T.card (K∪X) K v) _ ?_
  intro X x
  refine collect _ (joined w T (K∪X) v) (dues T.card (K∪X) v) _ ?_
  intro r h
  exact joined_le v (mem_filter.mp h).1 (union_subset (mem_powerset.mp k)
    ((mem_powerset.mp x).trans sdiff_subset))
#print axioms full_le
end Forty
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut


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

namespace Forty
open PhysicalRanks Paired
variable {T : Finset (Fin n)} {x : Fin n → Seed} {v : DrawRanks n} {b : Bonus n}
  {l : Rows (Fin n)} {f : Fin 4 → Fin n} {t : Tape}

local instance (n : ℕ) : DecidableEq (Fin n → Seed × Aux) := Classical.typeDecidableEq _
theorem Scene.winner (u : x∈Fintype.piFinset (pool 40 T))
    (h : Scene w (play ∘ x) v T b l f) :
    (fun i => (x i,b.2 i)) ∈ fullWinners w T v b.1 := by
  let A := used T (play ∘ x) w
  let L := univ.image f
  let G := L ∩ A
  let H := L \ A
  have sub : A⊆T := inter_subset_left
  obtain ⟨r,p,m⟩ := models4 (show A⊆Wide.busy (play ∘ x) w 40 from inter_subset_right)
  have k := (bothTraced p).1
  have z : first r∪(A\first r)=A := union_sdiff_of_subset k
  unfold fullWinners
  refine mem_biUnion.mpr ⟨first r,mem_powerset.mpr (k.trans sub),?_⟩
  refine mem_biUnion.mpr ⟨A\first r,mem_powerset.mpr (sdiff_subset_sdiff sub (Subset.refl _)),?_⟩
  rw [z]
  refine mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨p,rfl⟩,?_⟩
  have g : G⊆final r := by
    intro i e
    exact (h.live p m (mem_inter.mp e).1).1 (mem_inter.mp e).2
  have j : H⊆T\A := by
    intro i e
    obtain ⟨q,o⟩ := mem_sdiff.mp e
    exact mem_sdiff.mpr ⟨(h.teamMember q).1,o⟩
  have eq : G∪H=L := by unfold G H;ext; simp;tauto
  have len : G.card+H.card≤4 := by
    have dis : Disjoint G H := disjoint_sdiff.mono_left inter_subset_right
    rw [←card_union_of_disjoint dis,eq]
    exact card_image_le.trans (by simp)
  unfold joined
  refine mem_biUnion.mpr ⟨G,mem_powerset.mpr g,?_⟩
  refine mem_biUnion.mpr ⟨H,mem_powerset.mpr j,?_⟩
  rw [Forty.team,if_pos len,eq]
  obtain ⟨F,y,s⟩ := assigned (w:=w) h.layout (h.paid m) h.keys h.items
  refine mem_biUnion.mpr ⟨F,y,?_⟩
  unfold winners
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,?_⟩
  · intro i
    have z : x i∈source w T A r i := mem_filter.mpr ⟨Fintype.mem_piFinset.mp u _,m i⟩
    by_cases e : i∈L
    · simp only [box,if_pos e]
      exact mem_product.mpr ⟨mem_filter.mpr ⟨z,(h.live p m e).2⟩,mem_univ _⟩
    simp only [box,if_neg e]
    have a : (x i,b.2 i)∈(source w T A r i) ×ˢ (univ : Finset Aux) := mem_product.mpr ⟨z,mem_univ (b.2 i)⟩
    split
    · rename_i c
      obtain ⟨t,rfl⟩ := (h.items i).mp (mem_sdiff.mpr ⟨mem_sdiff.mpr c,
        fun q => e (mem_sdiff.mp q).1⟩)
      refine mem_filter.mpr ⟨a,?_⟩
      rw [s t]
      exact h.hit t
    exact a
  exact (Masks.splitGuard _ _).mpr fun d =>
    ⟨⟨f d,mem_image_of_mem _ (mem_univ _)⟩,(h.team d).2⟩

def passed (T : Finset (Fin n)) (v : DrawRanks n) (t : Tape) (j : Aux)
    (x : Fin n → Seed) (c : Fin n → Aux) := runEnd T (flip ((v,t,x),(j,c))).1

theorem local_le (T : Finset (Fin n)) (v : DrawRanks n) (t : Tape) :
    avg (fun b : Bonus n => ∑ x∈Fintype.piFinset (pool 40 T),
      Masks.ind (passed T v t b.1 x b.2)) ≤ (2^46:ℚ)^n * demand T v := by
  rw [tune _ (passed T v t),Fintype.card_fin,cardColumn,Nat.cast_ofNat,div_le_iff₀ (by positivity)]
  refine le_trans ?_ ((full_le (w:=goal 40 t) (T:=T) v).trans (le_of_eq (by unfold base; ring)))
  refine sum_le_sum fun b _ => ?_
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun z i => (z.1 i,z.2 i)) ?_ ?_
  · rintro ⟨x,c⟩ m
    obtain ⟨g,h⟩ := mem_filter.mp m
    obtain ⟨l,f,y⟩ := h
    have h1 : x∈Fintype.piFinset (pool 40 T) := (mem_product.mp g).1
    have h2 := scene (x:=x) (T:=T) (t:=t) (l:=l) (f:=f) (b:=(b,c)) (v:=v) y
    exact Scene.winner (x:=x) (b:=(b,c)) h1 h2
  intro z _ y _ e
  exact Prod.ext (funext fun i => congrArg Prod.fst (congrFun e i))
    (funext fun i => congrArg Prod.snd (congrFun e i))

theorem global_le (T : Finset (Fin n)) :
    wholeMean (pool 40 T) (fun z => Masks.ind (runEnd T z)) ≤
      (2^46:ℚ)^n * allocate due T.card := by
  rw [renewed (fun i => poolStable T i (by decide))]
  unfold wholeMean
  rw [avgSwap,←pooled T]
  conv_rhs => rw [avg,←mul_div_assoc,mul_sum]
  rw [avg]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine sum_le_sum fun v _ => ?_
  rw [avgSwap,←avgConst (A:=Tape) ((2^46:ℚ)^n * _)]
  exact avgMono (fun t => local_le T v t)

theorem at40 {C : ℕ → ℚ} (p : ∀ i≤n,allocate due i ≤ C i*i.factorial) :
    landingCeiling (on40 n k) C := by
  refine landMean (by decide) runEnd decoded40 ?_
  intro T
  refine (global_le T).trans ?_
  rw [mul_comm ((2^46:ℚ)^n)]
  apply mul_le_mul_of_nonneg_right (p _ _) (by positivity)
  simpa using card_le_univ T
#print axioms at40
end Forty
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut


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

namespace Integers
open Paths _root_.Alias29 _root_.Alias29.CDF

open Visits

def front40 (Y : Profile) : Sheet := fun i l => Y i l 0

theorem price40 (Y : Profile) (q : ℕ) (g : ready) (u : upper40 Y q)
    (i l : ℕ) (h : i+l≤q) : Forty.due i l ≤ cash (front40 Y) i l := by
  let X := fun a b t => guard a b (0+t)
  have w : (fun a b t => endFare a b (0+t)) = bill X meter := by
    funext a b t
    exact endEq ..
  unfold Forty.due firstFare
  rw [w]
  refine (quoteBound 10 (.inr rfl) 6 _ _ i l (fun _ _ _ _ _ => le_rfl)).trans ?_
  exact (lastUpper X meter (by decide) g i l).trans (cashLe (u i l h 0 (by decide)))

theorem rates40 (Y : Profile) (q : ℕ) (g : ready) (u : upper40 Y q)
    (v : ℕ → ℕ) (p : ∀ j≤n,alloc (front40 Y) j≤v j) (e : n≤q) :
    ∀ j≤n,allocate Forty.due j ≤ census v j * j.factorial := by
  intro j hj
  refine le_trans ?_ (allocateBound _ _ n p j hj)
  refine sum_le_sum fun i h => ?_
  have x := mem_range.mp h
  exact mul_le_mul_of_nonneg_left (price40 Y q g u _ _ (by omega)) (by positivity)
#print axioms rates40

end Integers
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

