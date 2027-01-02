import Uniform2754ChainRepairGapClass
import Uniform2754ChainLateProofPrunedPrice
import Uniform2754ChainPrefixProofOpenPopulation
import Uniform2754ChainLateProofEarlier
import Uniform2754ChainPrefixProofOpenPrice
import Uniform2754ChainRepairGapPairs
import Uniform2754ChainPrefixProofOpenTileGroup
import Uniform2754ChainLateProofMoment
import Uniform2754HighSourceOrbitAverage
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace GapEdges
variable {xs ys : Demand n}

def taggedFirsts (xs : Demand n) (D : Finset Tile) (T : Finset (Fin n))
    (σ : Equiv.Perm (Fin D.card)) : Prop :=
  owners xs = T ∧ ∃ h : T.card = D.card, ∀ a : T,
    home xs a.val = (D.equivFin.symm (σ (T.equivFinOfCardEq h a))).val

theorem encodeFirsts (r : Regular xs) (D : Finset Tile)
    (e : (xs.map forget).toFinset \ seen xs = D) :
    owners xs ∈ (univ : Finset (Fin n)).powersetCard D.card ∧
      ∃ σ, taggedFirsts xs D (owners xs) σ := by
  have eq : (owners xs).image (home xs) = D := r.firsts.trans e
  have size : (owners xs).card = D.card := by
    rw [←eq,card_image_of_injOn r.headInj]
  refine ⟨mem_powersetCard.mpr ⟨subset_univ _,size⟩,?_⟩
  let u : ↥(owners xs) → ↥D := fun a => ⟨home xs a.val,by
    rw [←eq];exact mem_image_of_mem _ a.property⟩
  have inj : Function.Injective u := by
    intro a b h
    exact Subtype.ext (r.headInj a.property b.property (congrArg Subtype.val h))
  let v := Equiv.ofBijective u ((Fintype.bijective_iff_injective_and_card u).mpr
    ⟨inj,by simpa using size⟩)
  let c := (owners xs).equivFinOfCardEq size
  refine ⟨c.symm.trans (v.trans D.equivFin),rfl,size,?_⟩
  intro a
  change home xs a.val = (D.equivFin.symm (D.equivFin (v (c.symm (c a))))).val
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rfl

theorem sameFirsts {D : Finset Tile} {T : Finset (Fin n)} {σ : Equiv.Perm (Fin D.card)}
    (r : Regular xs) (q : Regular ys) (p : xs.map forget = ys.map forget)
    (w : seen xs = seen ys) (a : taggedFirsts xs D T σ) (b : taggedFirsts ys D T σ) :
    xs = ys := by
  obtain ⟨ax,h,f⟩ := a
  obtain ⟨ay,_,g⟩ := b
  apply uniqueMarks p
  have same : ∀ z ∈ xs, ∀ t ∈ ys, forget z=forget t → z.key=t.key := by
    intro z hz t ht e
    have h1 := r.locate hz
    rw [p,w,e,q.locate ht] at h1
    have a1 : z.key ∈ T := ax ▸ owns hz
    have a2 : t.key ∈ T := ay ▸ owns ht
    have h2 := (g ⟨t.key,a2⟩).symm.trans (h1.trans (f ⟨z.key,a1⟩))
    exact congrArg Subtype.val ((T.equivFinOfCardEq h).injective
      (σ.injective (D.equivFin.symm.injective (Subtype.ext h2.symm))))
  have helper : ∀ (l m : Demand n), l ⊆ xs → m ⊆ ys → l.map forget = m.map forget →
      l.map Mark.key = m.map Mark.key := by
    intro l
    induction l with
    | nil => intro m _ _ h;cases m <;> simp at h ⊢
    | cons z l ih =>
      rintro (_|⟨t,m⟩) hl hm h
      · simp at h
      simp only [List.map_cons,List.cons.injEq] at h ⊢
      exact ⟨same z (hl (by simp)) t (hm (by simp)) h.1,
        ih m (fun _ hu => hl (List.mem_cons_of_mem _ hu))
          (fun _ hu => hm (List.mem_cons_of_mem _ hu)) h.2⟩
  exact helper xs ys (List.Subset.refl _) (List.Subset.refl _) p
end GapEdges
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace GapEdges

open LateCount.Full
variable {j : ℕ}
def segment (k : Fin 3) (x : Ticket) (j : ℕ) (b : Bucket n) (g : ℤ)
    (l : List Tile) (s : Finset Tile) (u : Demand n) :=
  u.map forget = l ∧ seen u = s ∧ Regular u ∧
    ∃ y xs ys, Split (firstFrame k x j) (Event.tapes k b) (j+1) y g xs ys ∧ u = xs++ys

theorem singlePattern (v : LateCount.Full.Population k n j x) (last : j < 34)
    (g : ℤ) (l : List Tile) (s : Finset Tile) :
    probability (fun b => history v.H b ∧ ∃ u, segment k x j b g l s u) ≤
      v.price (l.toFinset \ s).card := by
  let D := l.toFinset \ s
  let B := fun (T : Finset (Fin n)) (σ : Equiv.Perm (Fin D.card)) (b : Bucket n) =>
    history v.H b ∧ ∃ u, segment k x j b g l s u ∧ taggedFirsts u D T σ
  apply orderedUnion _ _ _ _ _ B
  · rintro b ⟨hb,u,m⟩
    obtain ⟨e,σ,w⟩ := encodeFirsts m.2.2.1 D (by rw [m.1,m.2.1])
    exact ⟨_,e,σ,hb,u,m,w⟩
  intro T hT σ
  by_cases t : ∃ b, B T σ b
  · obtain ⟨b,hb,u,⟨p,q,r,y,xs,ys,a,rfl⟩,w⟩ := t
    have bound := v.sideUpper last hb a (xs++ys) (fun _ h => h)
    rw [w.1] at bound
    refine le_trans ?_ bound
    apply probMono
    rintro c ⟨hc,z,⟨p',q',r',y',xs',ys',a',rfl⟩,w'⟩
    rw [sameFirsts r r' (p.trans p'.symm) (q.trans q'.symm) w w']
    exact ⟨hc, fun _ m => (sideMarker a' m).2.2⟩
  have zero : probability (B T σ) = 0 := by simp [probability,avg,Masks.ind,not_exists.mp t]
  rw [zero]
  exact mul_nonneg (mul_nonneg (probNN _) (by norm_num)) (prod_nonneg fun a _ => v.rateNN a)
end GapEdges
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace GapEdges

open LateCount.Full
variable {j : ℕ}

abbrev Signature := List Tile × Finset Tile

def admissible (j n : ℕ) (k : Fin 3) (g : ℕ) (L : Finset Signature) :=
  ∀ (x : Ticket) (b : Bucket n) (y : ℤ) (xs ys : Demand n),
    Split (firstFrame k x j) (Event.tapes k b) (j+1) y g xs ys →
    (xs++ys).length ≤ n+2 → Regular (xs++ys) → legal ((xs++ys).map forget) (seen (xs++ys)) →
    (((xs++ys).map forget),seen (xs++ys)) ∈ L

def order (u : Signature) := (u.1.toFinset \ u.2).card

theorem groupedOpen {I : Type} (s : Finset I) (v : I → LateCount.Full.Population k n j x)
    (P : Bucket n → Prop) (last : j < 34) (g : ℕ) {L : Finset Signature}
    (ok : admissible j n k g L) (cover : ∀ b, P b → ∃ a ∈ s, history (v a).H b) :
    probability (fun b => P b ∧ unfinished k n j g b x) ≤
      ∑ u ∈ L, ∑ a ∈ s, (v a).price (order u) := by
  refine bucketUnion _ L (fun u b => P b ∧ ∃ z, segment k x j b g u.1 u.2 z)
    _ ?_ ?_
  · rintro b ⟨p,y,xs,ys,e,m,r⟩
    exact ⟨_,ok x b y xs ys e (by simpa using m) r r.matching,
      p,xs++ys,rfl,rfl,r,y,xs,ys,e,rfl⟩
  intro u _
  refine bucketUnion _ s (fun a b => history (v a).H b ∧ ∃ z, segment k x j b g u.1 u.2 z)
    _ ?_ (fun a _ => singlePattern (v a) last g u.1 u.2)
  rintro b ⟨p,m⟩
  obtain ⟨a,h,t⟩ := cover b p
  exact ⟨a,h,t,m⟩
end GapEdges
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace SheetMass
variable {S : Finset Spot}

variable {X : Type} [DecidableEq X]



open GapEdges

structure Boundary where
  y : ℤ
  count : ℕ
  tiles : List Tile
  repeats : Finset Tile

def Boundary.read (y : ℤ) (xs ys : Demand n) : Boundary :=
  ⟨y,xs.length,(xs++ys).map forget,GapEdges.seen (xs++ys)⟩

def Boundary.form (n : ℕ) (b : Boundary) : Pattern :=
  ⟨b.tiles,rekey (b.tiles.map fun z => Sum.inl (β:=Fin n) (fromTile b.tiles b.repeats z)),
    (b.tiles.toFinset \ b.repeats).card,
    ∑ z ∈ b.repeats, (10-(fromTile b.tiles b.repeats z).1)⟩

theorem readForm {xs ys : Demand n} (y : ℤ) (e : Regular (xs++ys)) :
    code (xs++ys) = (Boundary.read y xs ys).form n := by
  have count := congrArg Finset.card e.firsts
  rw [card_image_of_injOn e.headInj] at count
  unfold code
  rw [←keyLinks e.nd,e.roles,count,e.bits]
  rfl
end SheetMass
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace SheetMass
variable {S : Finset Spot}

variable {X : Type} [DecidableEq X]



open GapEdges

variable {j : ℕ}

def captures (k : Fin 3) (n j : ℕ) (g : ℤ) (L : Finset Boundary) :=
  ∀ (x : Ticket) (b : Bucket n) (y : ℤ) (xs ys : Demand n),
    Split (firstFrame k x j) (Event.tapes k b) (j+1) y g xs ys →
    xs.length+ys.length ≤ n+2 → Regular (xs++ys) →
    GapEdges.legal ((xs++ys).map forget) (GapEdges.seen (xs++ys)) → Boundary.read y xs ys ∈ L

theorem priceAll {I : Type} (s : Finset I) (v : I → LateCount.Full.Population k n j x)
    (P : Bucket n → Prop) (l : 32 ≤ j) (hi : j < 34) {g : ℤ} (small : g ≤ 28)
    {L : Finset Boundary} (ok : captures k n j g L)
    (cover : ∀ b, P b → ∃ a ∈ s, history (v a).H b) :
    probability (fun b => P b ∧ unfinished k n j g b x) ≤
      ∑ u ∈ L, ∑ a ∈ s, classCost (v a) g (u.form n) := by
  let B := fun (u : Boundary) (a : I) (b : Bucket n) => ∃ xs ys : Demand n,
        fixedGap (v a) u.y g xs ys b ∧ xs.length=u.count ∧ Regular (xs++ys) ∧
          code (xs++ys)=u.form n
  refine bucketUnion _ L (fun u b => ∃ a ∈ s, B u a b) _ ?_ ?_
  · rintro b ⟨p,y,xs,ys,e,m,r⟩
    obtain ⟨a,h,t⟩ := cover b p
    exact ⟨_,ok x b y xs ys e m r r.matching,a,h,xs,ys,⟨t,e⟩,rfl,r,readForm y r⟩
  intro u _
  exact bucketUnion _ s (B u) _ (fun _ h => h) (fun a _ =>
    groupPrice (v a) l hi (y:=u.y) small (u.form n) u.count (B u a) (fun _ h => h))
end SheetMass
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace GapEdges


open LateCount Paired Return.OrbitBill
variable {j : ℕ} {A : Ticket → Bucket n → Prop}
theorem partialLeaf (hj : j < 34) (g : ℕ)
    (visible : ∀ b, Exposed k (j+1) (fun x => A x b))
    (needed : ∀ b x, byWidth j g k n b x → A x b)
    (F : Ticket → ℚ)
    (pay : ∀ x, probability (fun b => A x b ∧ unfinished k n j g b x) ≤ F x) :
    occurrenceCost (byWidth j g) k n ≤
      Load.unitCap k * (avg F * leafFactor n (j+1)) := by
  let E := fun (b : Bucket n) (x : Ticket) => A x b ∧ unfinished k n j g b x
  have seenE (b : Bucket n) : Exposed k (j+1) (E b) := by
    rintro a ha z x d ⟨h,y,xs,ys,e,m,w⟩
    refine ⟨visible b a ha z x d h,y,xs,ys,?_,m,w⟩
    rw [frame_eq k (by omega) ha]
    exact e
  have cap (b : Bucket n) :
      probability (fun x => byWidth j g k n b x) ≤ probability (E b) * leafFactor n (j+1) := by
    apply leaf b (seenE b) (by omega)
    exact fun x e => ⟨⟨needed b x e,e.2⟩,e.1.1.1.2⟩
  rw [occurrenceCost,avgTimes]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  refine (avgMono cap).trans ?_
  simp_rw [mul_comm (probability _),avgTimes]
  rw [mul_comm (avg _)]
  apply mul_le_mul_of_nonneg_left _ (by unfold leafFactor; positivity)
  unfold probability
  rw [swapAvg (fun b x => Masks.ind (E b x))]
  exact avgMono pay
end GapEdges
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace GapEdges


open LateCount LateCount.Full Paired Return.OrbitBill
variable {j : ℕ} {A : Ticket → Bucket n → Prop}
theorem segmentBill {I : Type} (hj : j < 34) (g : ℕ) {L : Finset Signature}
    (ok : admissible j n k g L) (bounded : ∀ u ∈ L, order u ≤ n)
    (visible : ∀ b, Exposed k (j+1) (fun x => A x b))
    (needed : ∀ b x, byWidth j g k n b x → A x b)
    (s : Ticket → Finset I) (v : ∀ x, I → LateCount.Full.Population k n j x)
    (cover : ∀ x b, A x b → ∃ a ∈ s x, history (v x a).H b)
    (M : ℕ → ℚ)
    (upper : ∀ d ≤ n, Load.unitCap k * avg (fun x => ∑ a ∈ s x, (v x a).price d) ≤ M d) :
    occurrenceCost (byWidth j g) k n ≤ (∑ u ∈ L, M (order u)) * leafFactor n (j+1) := by
  refine (partialLeaf hj g visible needed _
    (fun x => groupedOpen (s x) (v x) (A x) hj g ok (cover x))).trans ?_
  rw [←mul_assoc,meanSum,mul_sum]
  apply mul_le_mul_of_nonneg_right _ (by unfold leafFactor; positivity)
  exact sum_le_sum fun u hu => upper _ (bounded u hu)
end GapEdges
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace SheetMass
variable {S : Finset Spot}

variable {X : Type} [DecidableEq X]



open GapEdges

open LateCount LateCount.Full Paired Return.OrbitBill
variable {j : ℕ} {A : Ticket → Bucket n → Prop}

def coefficient (g : ℕ) (u : Pattern) (r : ℕ) :=
  tileFee g u * ((3*g+2).choose r : ℚ) * 4^r * (1/2:ℚ)^u.bits

def stencil (g : ℕ) (u : Pattern) (M : ℕ → ℚ) :=
  ∑ r ∈ range (3*g+2+1), coefficient g u r * M (u.degree+r)

theorem costStencil (v : LateCount.Full.Population k n j x) (g : ℕ) (u : Pattern) :
    classCost v g u = stencil g u v.price := by
  unfold classCost Tilt.binomial stencil
  rw [Int.toNat_natCast,mul_sum]
  apply sum_congr rfl
  intro r _
  unfold coefficient LateCount.Full.Population.price
  ring

theorem stencilSum {I : Type} (s : Finset I) (V : I → ℕ → ℚ) (g : ℕ) (u : Pattern) :
    ∑ i ∈ s, stencil g u (V i) = stencil g u (fun d => ∑ i ∈ s, V i d) := by
  unfold stencil
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => (mul_sum ..).symm

theorem stencilAverage (u : Pattern) (g : ℕ) (V : Ticket → ℕ → ℚ) (m : ℚ) :
    m * avg (fun x => stencil g u (V x)) =
    stencil g u (fun d => m * avg (fun x => V x d)) := by
  unfold stencil
  rw [meanSum,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [Return.avgMultiple,mul_left_comm]

theorem boundaryBill {I : Type} (l : 32 ≤ j) (hi : j < 34) (g : ℕ) (small : g ≤ 28)
    {L : Finset Boundary} (ok : captures k n j g L)
    (visible : ∀ b, Exposed k (j+1) (fun x => A x b))
    (needed : ∀ b x, byWidth j g k n b x → A x b)
    (s : Ticket → Finset I) (v : ∀ x, I → LateCount.Full.Population k n j x)
    (cover : ∀ x b, A x b → ∃ a ∈ s x, history (v x a).H b)
    (M : ℕ → ℚ)
    (upper : ∀ d, Load.unitCap k * avg (fun x => ∑ a ∈ s x, (v x a).price d) ≤ M d) :
    occurrenceCost (byWidth j g) k n ≤
      (∑ u ∈ L, stencil g (u.form n) M) * leafFactor n (j+1) := by
  refine (partialLeaf hi g visible needed _
    (fun x => priceAll (s x) (v x) (A x) l hi (by exact_mod_cast small) ok (cover x))).trans ?_
  rw [←mul_assoc,meanSum,mul_sum]
  apply mul_le_mul_of_nonneg_right _ (by unfold leafFactor; positivity)
  refine sum_le_sum fun u _ => ?_
  simp_rw [costStencil,stencilSum]
  rw [stencilAverage]
  unfold stencil
  refine sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (upper _) ?_
  unfold coefficient
  exact mul_nonneg (mul_nonneg (mul_nonneg (tileNN _ _) (by positivity))
    (by positivity)) (by positivity)
end SheetMass
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace SheetMass
variable {S : Finset Spot}

variable {X : Type} [DecidableEq X]



open GapEdges

open LateCount LateCount.Full Paired Return.OrbitBill
variable {j : ℕ} {A : Ticket → Bucket n → Prop}


def confined (n : ℕ) (M : ℕ → ℚ) (d : ℕ) := if d ≤ n then M d else 0

theorem extendMoments {I : Type}
    (s : Ticket → Finset I) (v : ∀ x, I → LateCount.Full.Population k n j x)
    (M : ℕ → ℚ)
    (upper : ∀ d ≤ n, Load.unitCap k * avg (fun x => ∑ a ∈ s x, (v x a).price d) ≤ M d)
    (d : ℕ) :
    Load.unitCap k * avg (fun x => ∑ a ∈ s x, (v x a).price d) ≤ confined n M d := by
  unfold confined
  split
  · exact upper d ‹_›
  rename_i h
  have no : (univ : Finset (Fin n)).powersetCard d = ∅ :=
    powersetCard_eq_empty.mpr (by simpa using Nat.lt_of_not_ge h)
  simp [LateCount.Full.Population.price,orderedCost,subsetCost,no,avg]

def gapShifted (g d : ℕ) (M : ℕ → ℚ) :=
  Tilt.binomial (3*g+2) (fun r => M (d+r)) / 5^(g+1)

theorem splitStencil (g : ℕ) (u : Pattern) (M : ℕ → ℚ) :
    stencil g u M =
    (∏ z ∈ u.route.toFinset, tileRate (3*g+2) z) * (1/2:ℚ)^u.bits *
      gapShifted g u.degree M := by
  unfold stencil coefficient tileFee gapShifted Tilt.binomial
  rw [Int.toNat_natCast,← mul_div_assoc,mul_sum,sum_div]
  apply sum_congr rfl
  intro r _
  ring
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
