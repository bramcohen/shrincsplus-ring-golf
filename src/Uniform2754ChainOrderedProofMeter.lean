import Uniform2754ChainOrderedProofFourth
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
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
open Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Coins Coins.Forty PhysicalRanks Paired

variable {X : Type}
structure Batch40 (n : ℕ) (X : Type) where
  U : Fin n → Finset X
  path : Fin n → X → Path
  color : Fin n → X → Col
  cash : Fin n → Option Bool → ℚ

namespace Batch40
variable (D : Batch40 n X) (w : Path) (A T K L : Finset (Fin n)) (r : Fin n → Run) (F : Assign n)

def tag (i : Fin n) (x : X) := ((D.path i x).site 44,D.color i x)
def wage (i : Fin n) := D.cash i (if i ∈ T then some (decide (i ∈ K)) else none)
def toll (T K : Finset (Fin n)) := ∏ i, D.wage T K i

def source (w : Path) (A : Finset (Fin n)) (r : Fin n → Run) (i : Fin n) :=
  (D.U i).filter fun x => if i ∈ A then Models (D.path i x) w 40 (r i) else (D.path i x).site 40≠w.site 40

def stampLate (w : Path) (e : Pin) := ∃ d : Fin 8,4≤d.val ∧ ∃ j ≤ 8-d.val,∃ x : ℤ,
  0 ≤ x ∧ x ≤ size j/2 ∧ e=Reentry.Partial.letter w d (j,x)

def box (i : Fin n) :=
  let S := D.source w A r i
  if i∈L then
    S.filter fun x => Reentry.Partial.allowed (w.site 44) ((r i).atSlot 3).live ((D.path i x).site 44)
  else if i∈T ∧ i∉A then
    let e := (F i).getD (0,0)
    S.filter fun x => stampLate w e ∧ extendedSite (D.path i x) (D.color i x) e.1=e.2
  else S

def offer (b : Col) :=
  (Fintype.piFinset (D.box w A T L r F)).filter fun a =>
    Guard (fun i : ↥L => PhysicalRanks.decode i (observe L D.tag a i)) (realize (w.site 44) b)


def price (i : Fin n) :=
  D.wage T (Coins.first r) i * (if i∈A then directMass (r i) 1 else 1) *
    (if i∈L then volume ((r i).atSlot 3).live else 1)

structure Sound (D : Batch40 n X) (w : Path) : Prop where
  nn : ∀ i z, 0≤D.cash i z
  off : ∀ A T L r F, r∈traces A → A⊆T → L⊆T → ∀ i, i∉L →
    ((D.box w A T L r F i).card:ℚ) ≤ D.price A T L r i
  point : ∀ A T L r F, r∈traces A → A⊆T → L⊆T → ∀ i, i∈L → ∀ y,
    (((D.box w A T L r F i).filter (fun x => D.tag i x=y)).card:ℚ) ≤
      D.price A T L r i * (side (w.site 44) ((r i).atSlot 3).live y.1/Fintype.card Col)

theorem total :
    (∏ i,D.price A T L r i)=D.toll T (Coins.first r) * Coins.shares A r *
      ∏ i : ↥L,volume ((r i.val).atSlot 3).live := by
  simp only [price,prod_mul_distrib,←prod_filter,filter_mem_eq_inter,univ_inter,
    prod_subtype L (fun _ => Iff.rfl),Coins.shares,toll]

variable {D w A T L r} {G H : Finset (Fin n)}

theorem count (ok : Sound D w) (p : r∈traces A) (a : A⊆T) (u : G⊆final r) (v : H⊆T \ A)
    (h : G.card+H.card≤4) :
    (∑ b,((D.offer w A T (G∪H) r F b).card:ℚ)) ≤
       1020*D.toll T (Coins.first r)*Coins.shares A r * Visits.unitFee G.card H.card := by
  let L := G∪H
  have e : Fintype.card ↥L ≤ 4 :=
    by rw [Fintype.card_coe]; exact (card_union_le _ _).trans h
  have sub : L ⊆ T := union_subset (u.trans ((bothTraced p).2.trans a)) (v.trans sdiff_subset)
  have key := priceWitness L D.tag (D.box w A T L r F)
    (D.price A T L r) (w.site 44) (faces r L)
    (fun j y => ok.point A T L r F p a sub _ j.property y) (ok.off A T L r F p a sub)
  have q (z : Fin n → X) :
      (∑ b : Col, if Guard (fun i : ↥L => PhysicalRanks.decode i (observe L D.tag z i))
         (realize (w.site 44) b) then (1:ℚ) else 0) =
      1020 * fraction (w.site 44) (observe L D.tag z) := by
    rw [PhysicalRanks.fraction,Masks.pass,mul_sum]
    apply sum_congr rfl
    intro b _
    rw [←mul_assoc,PhysicalRanks.uniform,show (1020:ℚ)*(1/1020)=1 by norm_num,one_mul]
    rfl
  change (∑ b,((D.offer w A T L r F b).card:ℚ)) ≤ _
  simp only [offer,←sum_boole]
  rw [sum_comm]
  simp_rw [q,←mul_sum]
  refine (mul_le_mul_of_nonneg_left key (by norm_num : (0:ℚ)≤1020)).trans (le_of_eq ?_)
  rw [total]
  have m := mergedJoint (faces r L) e
  obtain ⟨b,c⟩ := facesCount p u v
  change Reentry.Partial.heads (faces r L)=G.card at b
  change edges (faces r L)=H.card at c
  rw [b,c] at m
  rw [Visits.unitFee,if_pos h,←m]
  simp only [faces,Reentry.Partial.volume,mul_assoc]
  rfl
#print axioms count


variable (D) in
def base (T K : Finset (Fin n)) := (1020:ℚ)*D.toll T K

theorem gather {I : Type} (S : Finset I) (X : I → PhysicalRanks.Column → Finset (Fin n → X))
    (W : I → ℚ) (p : ℚ)
    (h : ∀ i∈S,(∑ b,((X i b).card:ℚ))≤p*W i) :
    (∑ b,((S.biUnion fun i => X i b).card:ℚ)) ≤ p * ∑ i∈S,W i := by
  refine (sum_le_sum (g:=fun b => ∑ i∈S, ((X i b).card:ℚ)) fun b _ => ?_).trans ?_
  · exact_mod_cast (card_biUnion_le (s:=S) (t:=fun i => X i b))
  rw [sum_comm,mul_sum]
  exact sum_le_sum h

def team (D : Batch40 n X) (w : Contacts.Path) (T A : Finset (Fin n)) (v : DrawRanks n)
    (r : Fin n → Run) (G H : Finset (Fin n)) (b : PhysicalRanks.Column) : Finset (Fin n → X) :=
  if G.card+H.card≤4 then
    (plans w (holes 40 v A r).toFinset ((T\A)\H)).biUnion fun F => D.offer w A T (G∪H) r F b
  else ∅

theorem individualTeam (ok : D.Sound w) (a : A⊆T) (v : DrawRanks n) (p : r∈traces A) (u : G⊆final r) (z : H⊆T\A) :
    (∑ b, ((D.team w T A v r G H b).card:ℚ)) ≤
      D.base T (Coins.first r) * Coins.shares A r * (Visits.unitFee G.card H.card *
       (Reentry.Partial.polyPrice ((T\A).card-H.card) (holes 40 v A r).toFinset.card:ℚ)) := by
  by_cases h : G.card+H.card≤4
  · simp only [team,if_pos h]
    refine (gather _ (fun F => D.offer w A T (G∪H) r F)
      (fun _ => Visits.unitFee G.card H.card) (D.base T (Coins.first r)*Coins.shares A r)
      (fun _ _ => count _ ok p a u z h)).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_comm (Visits.unitFee G.card H.card)]
    have q := cards w (holes 40 v A r).toFinset ((T\A)\H)
    rw [card_sdiff_of_subset z] at q
    apply mul_le_mul_of_nonneg_left
    · apply mul_le_mul_of_nonneg_right (by exact_mod_cast q)
      rw [Visits.unitFee, if_pos h]
      unfold merged
      positivity
    have nn : 0 ≤ D.toll T (Coins.first r) := prod_nonneg fun _ _ => ok.nn _ _
    unfold base Coins.shares directMass
    positivity
  simp [team,h,Visits.unitFee]

def joined (D : Batch40 n X) (w : Contacts.Path) (T A : Finset (Fin n)) (v : DrawRanks n)
    (r : Fin n → Run) (b : PhysicalRanks.Column) : Finset (Fin n → X) :=
  (final r).powerset.biUnion fun G => (T\A).powerset.biUnion fun H => D.team w T A v r G H b

theorem allTeams (ok : D.Sound w) (v : DrawRanks n) (p : r∈traces A) (a : A⊆T) :
    (∑ b, ((D.joined w T A v r b).card:ℚ)) ≤ D.base T (Coins.first r) * dues T.card A v r := by
  let f := fun g h => Visits.unitFee g h * (Reentry.Partial.polyPrice ((T\A).card-h) (holes 40 v A r).toFinset.card:ℚ)
  refine (gather (final r).powerset (fun G b => (T\A).powerset.biUnion fun H => D.team w T A v r G H b)
      (fun G => ∑ H∈(T\A).powerset, f G.card H.card) (D.base T (Coins.first r)*Coins.shares A r)
      (fun G g => gather _ (D.team w T A v r G) (fun H => f G.card H.card) _
        (fun H h => individualTeam ok a v p (mem_powerset.mp g) (mem_powerset.mp h)))).trans (le_of_eq ?_)
  rw [dues,←mul_assoc,sums _ (fun g => ∑ H∈(T\A).powerset, f g H.card)]
  congr 1
  rw [Visits.endFare,←card_sdiff_of_subset a]
  refine sum_congr rfl fun g _ => ?_
  rw [sums _ (f g),mul_sum]
  refine sum_congr rfl fun h _ => ?_
  unfold f
  ring


def winners (D : Batch40 n X) (w : Contacts.Path) (T : Finset (Fin n)) (v : DrawRanks n)
    (b : PhysicalRanks.Column) : Finset (Fin n → X) :=
  T.powerset.biUnion fun K => (T\K).powerset.biUnion fun X =>
    (Coins.incomingRuns (K∪X) K).biUnion fun r => D.joined w T (K∪X) v r b

theorem full_le (ok : D.Sound w) (v : DrawRanks n) :
    (∑ b, ((D.winners w T v b).card:ℚ)) ≤ ∑ K∈T.powerset,D.base T K * ∑ X∈(T\K).powerset,Forty.row T.card (K∪X) K v := by
  unfold winners
  refine (sum_le_sum (g:=fun b => ∑ K∈T.powerset,
    (((T\K).powerset.biUnion fun X => (Coins.incomingRuns (K∪X) K).biUnion fun r =>
      D.joined w T (K∪X) v r b).card:ℚ)) fun b _ => ?_).trans ?_
  · exact_mod_cast (card_biUnion_le (s:=T.powerset) ..)
  rw [sum_comm]
  apply sum_le_sum
  intro K k
  refine gather (T\K).powerset (fun X b =>
    (Coins.incomingRuns (K∪X) K).biUnion fun r => D.joined w T (K∪X) v r b)
    (fun X => Forty.row T.card (K∪X) K v) _ ?_
  intro X x
  refine gather _ (D.joined w T (K∪X) v) (dues T.card (K∪X) v) _ ?_
  intro r h
  conv_rhs => lhs;rw [←(mem_filter.mp h).2]
  exact allTeams ok v (mem_filter.mp h).1 (union_subset (mem_powerset.mp k)
    ((mem_powerset.mp x).trans sdiff_subset))


theorem winner {x : Fin n → X} {b : Col} {l : Reentry.Partial.Rows (Fin n)} {f : Fin 4 → Fin n}
    {v : DrawRanks n} (u : x∈Fintype.piFinset D.U)
    (h : Scene w (fun i => D.path i (x i)) v T (b,fun i => D.color i (x i)) l f)
    (no : ∀ i,i∉T → (D.path i (x i)).site 40≠w.site 40) :
    x ∈ D.winners w T v b := by
  let A := Forty.used T (fun i => D.path i (x i)) w
  let L := univ.image f
  let G := L ∩ A
  let H := L \ A
  have sub : A⊆T := inter_subset_left
  obtain ⟨r,p,m⟩ := models4 (show A⊆Wide.busy (fun i => D.path i (x i)) w 40 from inter_subset_right)
  have k := (bothTraced p).1
  have z : Coins.first r∪(A\Coins.first r)=A := union_sdiff_of_subset k
  unfold winners
  refine mem_biUnion.mpr ⟨Coins.first r,mem_powerset.mpr (k.trans sub),?_⟩
  refine mem_biUnion.mpr ⟨A\Coins.first r,mem_powerset.mpr (sdiff_subset_sdiff sub (Subset.refl _)),?_⟩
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
  rw [Batch40.team,if_pos len,eq]
  obtain ⟨F,y,s⟩ := Forty.assigned (w:=w) h.layout (h.paid m) h.keys h.items
  refine mem_biUnion.mpr ⟨F,y,?_⟩

  unfold offer
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,?_⟩
  · intro i
    have live : x i∈D.source w A r i := by
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mp u _,?_⟩
      split
      · exact m i ‹_›
      rename_i notA
      by_cases active : i∈T
      · intro eq
        apply notA
        refine fromAwake ⟨4,le_rfl,?_⟩ active
        intro silent
        have ok : (Reentry.event (D.path i (x i)) w (36+(4:Fin 8).val)).central=true := (Reentry.startEq ..).mpr eq
        rw [silent] at ok
        contradiction
      exact no i active
    by_cases e : i∈L
    · simp only [box,if_pos e]
      exact mem_filter.mpr ⟨live,(h.live p m e).2⟩
    simp only [box,if_neg e]
    split
    · rename_i c
      obtain ⟨t,rfl⟩ := (h.items i).mp (mem_sdiff.mpr ⟨mem_sdiff.mpr c,
        fun q => e (mem_sdiff.mp q).1⟩)
      refine mem_filter.mpr ⟨live,?_⟩
      rw [s t]
      obtain ⟨le,up,q⟩ := h.markers t.1 _ (List.get_mem _ t.2)
      have lo : 4 ≤ t.1.val := by
        by_contra lt
        have z := (h.gaps t.1).mpr (fun a => (lt a).elim)
        unfold Reentry.Partial.counts at z
        have := t.2.isLt
        omega
      exact ⟨⟨t.1,lo,_,le,_,q.1,up,rfl⟩,h.hit t⟩
    exact live
  exact (Masks.splitGuard _ _).mpr fun d =>
    ⟨⟨f d,mem_image_of_mem _ (mem_univ _)⟩,(h.team d).2⟩
#print axioms winner


variable {m : ℕ}

def mini (v : DrawRanks m) : Ranks (Fin m) :=
  (fun t i => (Paths.splitRanks (v.2 i)).1 t,(Paths.splitRanks v.1).1)

def rollRanks (f : Fin m ↪ Fin n) (R : Ranks (Fin n)) (v : DrawRanks m) : Ranks (Fin n) :=
  (fun t => Function.extend f ((mini v).1 t) (R.1 t),(mini v).2)

def rollDraw (f : Fin m ↪ Fin n) (R : Ranks (Fin n)) (v : DrawRanks m) : DrawRanks m :=
  (Paths.splitRanks.symm (R.2,(Paths.splitRanks v.1).2),fun i =>
    Paths.splitRanks.symm ((fun t => R.1 t (f i)),(Paths.splitRanks (v.2 i)).2))

def exchangeRanks (f : Fin m ↪ Fin n) (s : Ranks (Fin n) × DrawRanks m) :=
  (rollRanks f s.1 s.2,rollDraw f s.1 s.2)

theorem pullRank (f : Fin m ↪ Fin n) (R : Ranks (Fin n)) (v : DrawRanks m) :
    pull f (rollRanks f R v)=mini v := by
  refine Prod.ext ?_ rfl
  funext t i
  exact f.injective.extend_apply _ _ _

theorem involRank (f : Fin m ↪ Fin n) : Function.Involutive (exchangeRanks f) := by
  rintro ⟨R,v⟩
  change (rollRanks f (rollRanks f R v) (rollDraw f R v),rollDraw f (rollRanks f R v) (rollDraw f R v))=(R,v)
  apply Prod.ext
  · apply Prod.ext
    · funext t i
      by_cases h : ∃ j,f j=i
      · obtain ⟨j,rfl⟩ := h
        simp [rollRanks,mini,rollDraw,f.injective.extend_apply]
      simp only [rollRanks,Function.extend_apply' _ _ _ h]
    simp [rollRanks,mini,rollDraw]
  apply Prod.ext
  · simp [rollRanks,mini,rollDraw]
  funext i
  simp [rollDraw,rollRanks,mini,f.injective.extend_apply]

theorem drawAvg (f : Fin m ↪ Fin n) (F : Ranks (Fin m) → ℚ) :
    avg (fun R => F (pull f R))=avg (fun v => F (mini v)) := by
  let : Nonempty (Ranks (Fin n)) :=
    ⟨fun t _ => ⟨0,(Paths.limits t.val).1⟩,fun t => ⟨0,(Paths.limits t.val).1⟩⟩
  let : Nonempty (DrawRanks m) := ⟨0,fun _ => 0⟩
  have h := avgCongr (involRank f).toPerm (fun s => F (pull f s.1))
  change avg (fun s : Ranks (Fin n) × DrawRanks m => F (pull f s.1)) =
    avg (fun s : Ranks (Fin n) × DrawRanks m => F (pull f (rollRanks f s.1 s.2))) at h
  simp only [pullRank,avgProd (A:=Ranks (Fin n)),avgConst (A:=DrawRanks m),avgConst (A:=Ranks (Fin n))] at h
  exact h
#print axioms drawAvg


def result (D : Batch40 n X) (w : Path) (x : Fin n → X) (R : Ranks (Fin n)) (c : Col) :=
  rawFour w (fun i => D.path i (x i)) (fun i => PhysicalRanks.decode i (D.tag i (x i))) R c

def cost (D : Batch40 n X) :=
  ∑ T : Finset (Fin n),∑ K∈T.powerset, D.toll T K * Forty.due K.card (T.card-K.card)

theorem includeAll (agree : ∀ i x, (D.color i x).1=(D.path i x).dir 44)
    (v : DrawRanks n) (b : Col) :
    (∑ x∈Fintype.piFinset D.U,Masks.ind (D.result w x (mini v) b)) ≤
      ∑ T : Finset (Fin n),((D.winners w T v b).card:ℚ) := by
  have sub : (Fintype.piFinset D.U).filter (fun x => D.result w x (mini v) b) ⊆
      univ.biUnion (fun T : Finset (Fin n) => D.winners w T v b) := by
    intro x h
    obtain ⟨u,r⟩ := mem_filter.mp h
    obtain ⟨T,l,f,s,off⟩ := enterScene (v:=v) (fun i => D.color i (x i)) (fun i => agree _ _)
      (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) r
    exact mem_biUnion.mpr ⟨T,mem_univ _,winner u s off⟩
  simp only [Masks.ind,sum_boole]
  exact_mod_cast (card_le_card sub).trans (card_biUnion_le ..)

theorem pooled (ok : D.Sound w) (agree : ∀ i x, (D.color i x).1=(D.path i x).dir 44) :
    (∑ x∈Fintype.piFinset D.U,avg (fun R => avg (fun c => Masks.ind (D.result w x R c)))) ≤ D.cost := by
  have h (x : Fin n → X) :
      avg (fun R => avg (fun c => Masks.ind (D.result w x R c))) =
        avg (fun v => avg (fun c => Masks.ind (D.result w x (mini v) c))) := by
    exact drawAvg (Function.Embedding.refl _) (fun R => avg (fun c => Masks.ind (D.result w x R c)))
  simp only [h,←sumAvg8]
  refine le_trans (avgMono fun v => avgMono fun b => includeAll agree v b) ?_
  simp only [sumAvg8,cost]
  apply sum_le_sum
  intro T _
  have atV (v : DrawRanks n) :
      avg (fun b => ((D.winners w T v b).card:ℚ)) ≤
        ∑ K∈T.powerset,D.toll T K * ∑ X∈(T\K).powerset,Forty.row T.card (K∪X) K v := by
    rw [avg,cardColumn,div_le_iff₀ (by norm_num)]
    refine (full_le ok v).trans (le_of_eq ?_)
    simp only [base,sum_mul,Nat.cast_ofNat]
    exact sum_congr rfl fun _ _ => by ring
  refine (avgMono atV).trans (le_of_eq ?_)
  rw [sumAvg8]
  refine sum_congr rfl fun K hk => ?_
  rw [avgTimes,partialDue T K (mem_powerset.mp hk),terminalFee,if_pos (mem_powerset.mp hk)]
#print axioms pooled


#print axioms full_le
end Batch40
end Fourth
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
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
open Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Coins Coins.Forty PhysicalRanks Paired

variable {X : Type}

namespace Batch40
variable (D : Batch40 n X) (w : Path)

def flight (i : Fin n) (r : Run) :=
  (D.U i).filter fun x => Models (D.path i x) w 40 r

def absent (i : Fin n) := (D.U i).filter fun x => (D.path i x).site 40≠w.site 40

def linePrice (i : Fin n) (r : Run) :=
  D.cash i (some (r.atSlot 0).central) * directMass r 1

structure Price (i : Fin n) : Prop where
  nn : ∀ z,0 ≤ D.cash i z
  absent : ((D.absent w i).card:ℚ) ≤ D.cash i none
  flight : ∀ r : Run,r.valid → r≠.dark → ((D.flight w i r).card:ℚ) ≤ D.linePrice i r
  pin : ∀ e : Pin,stampLate w e →
    (((D.absent w i).filter fun x => extendedSite (D.path i x) (D.color i x) e.1=e.2).card:ℚ)
      ≤ D.cash i (some false)
  tail : ∀ r : Run,r.valid → r≠.dark → ∀ y : Site × Col, Reentry.Partial.allowed (w.site 44) (r.atSlot 3).live y.1 →
    (((D.flight w i r).filter fun x => D.tag i x=y).card:ℚ) ≤ D.linePrice i r / Fintype.card Col
  edge : ∀ y : Site × Col,Reentry.Partial.allowed (w.site 44) false y.1 →
    (((D.absent w i).filter fun x => D.tag i x=y).card:ℚ) ≤ D.cash i (some false) / Fintype.card Col

variable {D w}
theorem ready (p : ∀ i,D.Price w i) : D.Sound w := by
  refine ⟨fun i => (p i).nn,?_,?_⟩
  · intro A T L r F tr sub _ i out
    simp only [box,if_neg out,price,wage,mul_one]
    by_cases a : i∈A
    · have yes := sub a
      simp only [if_pos yes,if_pos a,if_neg (show ¬(i∈T ∧ i∉A) from fun z => z.2 a),source,
        Coins.first,mem_filter,mem_univ,true_and,show ∀ b : Bool,decide (b=true)=b from by decide]
      exact (p i).flight _ (traced tr).1 ((traced tr).2.mpr a)
    have no : i∉Coins.first r := fun h => a ((bothTraced tr).1 h)
    by_cases b : i∈T
    · let e := (F i).getD (0,0)
      simp only [if_pos b,if_neg a,if_pos (show i∈T ∧ i∉A from ⟨b,a⟩),decide_eq_false no,
        mul_one,source]
      by_cases u : stampLate w e
      · simpa only [e,absent,show stampLate w ((F i).getD (0,0)) from u,true_and] using (p i).pin e u
      simp only [show ¬stampLate w ((F i).getD (0,0)) from u,false_and,filter_false,card_empty,Nat.cast_zero]
      exact (p i).nn _
    simp only [if_neg b,if_neg a,if_neg (show ¬(i∈T ∧ i∉A) from fun z => b z.1),mul_one,source]
    exact (p i).absent
  intro A T L r F tr sub st i hi y
  simp only [box,if_pos hi,price,wage,if_pos (st hi)]
  rw [←mul_div_assoc,mul_assoc _ (volume _),sideWeight]
  by_cases ok : Reentry.Partial.allowed (w.site 44) ((r i).atSlot 3).live y.1
  · rw [if_pos ok,mul_one]
    refine le_trans (Nat.cast_le.mpr (card_le_card
      (show _ ⊆ (D.source w A r i).filter (fun x => D.tag i x=y) from ?_))) ?_
    · intro x h;exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
    by_cases a : i∈A
    · simp only [if_pos a,source,Coins.first,mem_filter,mem_univ,true_and,show ∀ b : Bool,decide (b=true)=b from by decide]
      exact (p i).tail _ (traced tr).1 ((traced tr).2.mpr a) y ok
    have no : i∉Coins.first r := fun h => a ((bothTraced tr).1 h)
    have off : ((r i).atSlot 3).live=false := Bool.eq_false_iff.mpr fun z =>
      a ((bothTraced tr).2 (finalTrue.mpr z))
    rw [off] at ok
    simp only [if_neg a,source,decide_eq_false no,mul_one]
    exact (p i).edge _ ok
  · rw [if_neg ok,mul_zero,zero_div]
    suffices z : ((D.source w A r i).filter (fun x =>
        Reentry.Partial.allowed (w.site 44) ((r i).atSlot 3).live ((D.path i x).site 44))).filter
        (fun x => D.tag i x=y) = ∅ by rw [z,card_empty,Nat.cast_zero]
    apply eq_empty_of_forall_notMem
    intro x hx
    rw [←(mem_filter.mp hx).2] at ok
    exact ok (mem_filter.mp (mem_filter.mp hx).1).2
#print axioms ready

theorem through40 {a w : Path} {t : ℕ} (lo : 36≤t) (hi : t≤40)
    (eq : a.site t=w.site t) (same : a.site 44=w.site 44) :
    a.site 40=w.site 40 := by
  have q := (Reentry.sameCenter a w 36 (t-36)).mpr (by rw [Nat.add_sub_of_le lo];exact eq)
  obtain ⟨j,_,_,h⟩ := centerRun8 a w _ (by omega) q
  have g := (Reentry.sameCenter a w 36 8).mpr same
  rw [←Reentry.carry a w 36 7,h 7 (by omega) (by decide)] at g
  have l : 7<j := by
    by_contra bad
    simp only [Run.atSlot,if_neg bad] at g
    split at g <;> contradiction
  apply (Reentry.sameCenter a w 36 4).mp
  rw [h 4 (by omega) (by decide),Run.atSlot,if_pos (by omega : 4<j)]
  rfl
theorem noLater {a : Path} {t : ℕ} (lo : 36 ≤ p.val) (hi : p.val < 40)
    (at0 : (firstFrame k x p.val).atSite 0 (a.site (p.val+1)) 1)
    (demand : (40≤t ∧ t<44 ∧ ∃ b, a.site t=Reentry.source ((Event.path k x).site t) b) ∨ stampLate (Event.path k x) (t,a.site t)) :
    False := by
  have age : p.val+1 ≤ t := by
    rcases demand with ⟨q,_⟩|⟨d,dl,l,_,r,_,_,q⟩
    · omega
    simp only [Reentry.Partial.letter,Prod.mk.injEq] at q;omega
  have bad : t≤45 := by
    rcases demand with ⟨_,u,_⟩|⟨d,_,l,m,_,_,_,q⟩
    · omega
    simp only [Reentry.Partial.letter,Prod.mk.injEq] at q;omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le age
  have u := Nat.pow_le_pow_right (by decide : 0<2) (show d ≤ 10 by omega)
  change 2^d ≤ 1024 at u
  obtain ⟨z,low,hz,b⟩ := cone at0 d
  rw [pow_succ] at hz
  have impossible (y : ℕ) (yl : 2^d ≤ y) (yh : y ≤ 2^(d+1))
      (q : (firstFrame k x p.val).atSite d (a.site (p.val+1+d)) (↑(1024+y:ℕ))) : False :=
    by rw [pow_succ] at yh;exact different (by omega) (by omega) (b.symm.trans q)
  rcases demand with ⟨_,_,r,q⟩|⟨l,_,m,_,z',zl,zh,q⟩
  · obtain ⟨y,r,s,f⟩ := sourceCone (a:=a) (g:=d) (anchor k x p.val) r q
    exact impossible y r s f
  simp only [Reentry.Partial.letter,Prod.mk.injEq] at q
  have q1 : p.val+1+(36+l.val-(p.val+1))=36+l.val := by omega
  have w : (siblingFrame (Event.path k x) (p.val+1+(36+l.val-(p.val+1)))).atSite m
         (a.site (p.val+1+d)) (1024+z') := by
    rw [q1,q.2]
    exact atTarget ..
  obtain ⟨y,r,s,f⟩ := lateCone (anchor k x p.val) _ _ z' _ w zl (by have := size_pos m;omega)
  rw [show 36+l.val-(p.val+1)+1+m=d by omega] at r s f
  exact impossible y r s f


end Batch40
end Fourth
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
