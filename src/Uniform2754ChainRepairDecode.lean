import Uniform2754ChainRepairQuota
import Uniform2754ChainRepairCanonical
import Uniform2754ChainRepairShapes
import Uniform2754ChainRepairQuote
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
section
section
open Finset
open scoped Classical
namespace MaxFee
variable {I J : Type} (code : I → J) (fee : I → ℚ)
def maximal (W M : Finset I) :=
  ∀ i∈W, ∃ m∈M, code m=code i ∧ fee i ≤ fee m

theorem prune (W : Finset I) : ∃ M : Finset I,M ⊆ W ∧ Set.InjOn code (M:Set I) ∧
    maximal code fee W M := by
  classical
  let _ : DecidableEq I := Classical.typeDecidableEq _
  let _ : DecidableEq J := Classical.typeDecidableEq _
  let D := W.image code
  have get (d : ↥D) : ∃ i∈W, code i=d.val ∧ ∀ a∈W,code a=d.val → fee a ≤ fee i := by
    let T := W.filter fun i => code i=d.val
    obtain ⟨a,h,u⟩ := mem_image.mp d.property
    obtain ⟨i,j,m⟩ := exists_max_image T fee ⟨a,mem_filter.mpr ⟨h,u⟩⟩
    exact ⟨i,(mem_filter.mp j).1,(mem_filter.mp j).2,fun b v e =>
      m b (mem_filter.mpr ⟨v,e⟩)⟩
  choose f hit val best using get
  refine ⟨D.attach.image f,?_,?_,?_⟩
  · intro i h
    obtain ⟨d,_,rfl⟩ := mem_image.mp h
    exact hit d
  · intro i h j k same
    obtain ⟨d,_,rfl⟩ := mem_image.mp h
    obtain ⟨e,_,rfl⟩ := mem_image.mp k
    exact congrArg f (Subtype.ext ((val d).symm.trans (same.trans (val e))))
  intro i h
  let d : ↥D := ⟨code i, mem_image_of_mem code h⟩
  exact ⟨f d,mem_image_of_mem f (mem_attach _ d),val d,best d i h rfl⟩

theorem bill {W M A : Finset I} (good : maximal code fee W M)
    (sub : A ⊆ W) (unique : Set.InjOn code (A : Set I)) (score : I → ℚ)
    (nn : ∀ i∈M,0 ≤ score i)
    (eq : ∀ a∈A,∀ i∈M,code i=code a → fee i=score i) :
    ∑ a∈A,fee a ≤ ∑ i∈M,score i := by
  classical
  let _ : DecidableEq I := Classical.typeDecidableEq _
  let _ : DecidableEq J := Classical.typeDecidableEq _
  choose f mem val cost using fun a : ↥A => good a.val (sub a.property)
  have inj : Function.Injective f := by
    intro a b h
    exact Subtype.ext (unique a.property b.property ((val a).symm.trans
      ((congrArg code h).trans (val b))))
  have ss : A.attach.image f ⊆ M := by
    intro i h
    obtain ⟨d,_,rfl⟩ := mem_image.mp h
    exact mem d
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ss (fun i h _ => nn i h))
  rw [sum_image inj.injOn,←sum_attach]
  exact sum_le_sum fun a _ => (cost a).trans_eq (eq a.val a.property _ (mem a) (val a))
end MaxFee
end

open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Plan
variable {q z j m : ℕ} {p : ℚ} {i : Fin 63} {y : ℤ} {xs : Demand n} {s : Finset Spot}
variable (d : Plan n k r j i y xs)
def timed (q z : ℕ) (s : Finset Spot) (x : Ticket) (b : Bucket n) (c : Line n k j B) :=
  d.permit s x b ∧ 0 ≤ c.2.2 ∧ viable q z B k x b c.1 ∧
    c.2.2=shares q z B k x b c.1 ∧
    ∃ (l : B ≤ 44) (sub : s⊆slotsHere d.w.width d.w.depth) (a : ↥s ↪ Fin n)
       (T : Finset (Fin n)) (_ : pinned36 k x b T)
       (u : Fin n → Role) (h : d.paid B x b (used B k x b T c.1) u a),
      c.2.1=d.makePaid l sub h ∧ ∀ j∈c.2.1.S,Timing.chosen k B x b c.1 j (c.2.1.v j)

theorem timed.asIssued {q z : ℕ} {x : Ticket} {b : Bucket n} {c : Line n k j B}
    (h : d.timed q z s x b c) : d.issued q z s x b c := by
  obtain ⟨u,t,v,m,l,sub,a,T,et,w,p,eq,_⟩ := h
  exact ⟨u,t,v,m,l,sub,a,T,Or.inr et,w,p,eq⟩

def lineID (c : Line n k j B) := (c.1,c.2.1)

theorem printTimed (l : B=28 ∨ B=32) (sub : s⊆slotsHere d.w.width d.w.depth)
    (hq : n ≤ q) (v : Wave.valid q z) (x : Ticket) (b : Bucket n) :
    ∃ A : Finset (Line n k j B), (∀ c ∈ A, d.timed q z s x b c) ∧
      Set.InjOn lineID (A : Set (Line n k j B)) ∧
      Masks.ind (d.permit s x b) ≤ ∑ c ∈ A,c.2.2 := by
  let _ : DecidableEq (Line n k j B) := Classical.typeDecidableEq _
  by_cases h : d.permit s x b
  · obtain ⟨a,T,et,L,valid,tot⟩ := d.timedExtraction l h hq v
    have get (ys : ↥L) : ∃ u, d.paid B x b (used B k x b T ys.val) u a ∧
        ∀ i∈used B k x b T ys.val,Timing.chosen k B x b ys.val i (u i) :=
      (valid ys.val ys.property).1.2
    choose u hu hw using get
    let out : ↥L → Line n k j B := fun ys =>
      (ys.val,d.makePaid (by omega) sub (hu ys),shares q z B k x b ys.val)
    have inj : Function.Injective out := fun _ _ e => Subtype.ext (congrArg Prod.fst e)
    refine ⟨L.attach.image out,?_,?_,?_⟩
    · intro c hc
      obtain ⟨o,_,rfl⟩ := mem_image.mp hc
      refine ⟨h,(valid _ o.property).2,(valid _ o.property).1.1,rfl,
        by omega,sub,a,T,et,u o,hu o,rfl,?_⟩
      intro i hi
      change i∈used B k x b T o.val at hi
      simpa only [out,makePaid,if_pos hi] using hw o i hi
    · intro a ha b hb e
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp hb
      exact congrArg out (Subtype.ext (congrArg Prod.fst e))
    rw [Masks.ind,if_pos h,sum_image inj.injOn]
    rw [←sum_attach] at tot
    exact tot
  exact ⟨∅,by simp,by simp [Set.InjOn],by simp [Masks.ind,h]⟩

private theorem collectTimed {X Y Z : Type} [Fintype X] [Fintype Y] (A : X → Y → Finset Z) :
    ∃ W : Finset Z, (∀ c∈W,∃ x b,c ∈ A x b) ∧ ∀ x b,A x b ⊆ W := by
  let _ : DecidableEq Z := Classical.typeDecidableEq _
  refine ⟨univ.biUnion fun x => univ.biUnion (A x),?_,?_⟩
  · intro c hc
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hc
    obtain ⟨b,_,hb⟩ := mem_biUnion.mp hx
    exact ⟨x,b,hb⟩
  exact fun x b c h => mem_biUnion.mpr ⟨x,mem_univ _,mem_biUnion.mpr ⟨b,mem_univ _,h⟩⟩

theorem timedBook (l : B=28 ∨ B=32) (sub : s⊆slotsHere d.w.width d.w.depth)
    (hq : n ≤ q) (v : Wave.valid q z)
    (Z : Scale) (lo : 29 ≤ n) (hi : n ≤ 73)
    (path : Route n (j+1) m p) (start : j+1 ≤ m) (stop : m ≤ B) (cut : j+12≤B) :
    ∃ W : Finset (Line n k j B), (∀ c∈W,∃ x b,d.timed q z s x b c) ∧
      Set.InjOn lineID (W : Set (Line n k j B)) ∧
      avg (fun x => probability (d.permit s x)) ≤
        ∑ c∈W,c.2.2*c.2.1.amount d.frame d.w.width m p Z := by
  choose A ok ids pay using d.printTimed l sub hq v
  obtain ⟨W,hit,subA⟩ := collectTimed A
  have entry (c) (hc : c∈W) : ∃ x b,d.timed q z s x b c := by
    obtain ⟨x,b,hb⟩ := hit c hc
    exact ⟨x,b,ok x b c hb⟩
  have nn (c) (hc : c∈W) : 0 ≤ c.2.2 := by
    obtain ⟨_,_,u⟩ := entry c hc
    exact u.2.1
  obtain ⟨M,subM,uniq,fee⟩ := MaxFee.prune lineID (fun c => c.2.2) W
  refine ⟨M,(fun c h => entry c (subM h)),uniq,
    Chart.weightedTotal Z lo hi path start stop cut (by omega) M
    (fun c => c.2.1) (fun c => c.2.2) _ (fun c h => nn c (subM h)) ?_⟩
  intro x b
  refine le_trans (pay x b) (MaxFee.bill lineID (fun c => c.2.2) fee
    (subA x b) (ids x b) _ ?_ ?_)
  · intro c h
    exact mul_nonneg (nn c (subM h)) (by unfold Masks.ind;split <;> norm_num)
  intro c hc t _ he
  obtain ⟨u,_,_,_,l',sub',_,_,_,_,e,z,_⟩ := ok x b c hc
  have eq : t.2.1=c.2.1 := congrArg Prod.snd he
  rw [eq,z,Masks.ind,if_pos (d.emittedPaid l' sub' e u stop),mul_one]
#print axioms timedBook
end Plan
end

open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
section
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Plan
variable {q z j m : ℕ} {p : ℚ} {i : Fin 63} {y : ℤ} {xs : Demand n} {s : Finset Spot}
variable (d : Plan n k r j i y xs)
variable (W : Finset (Line n k j B))
def realizedRow (q z B : ℕ) (k : Fin 3) (U : Finset (Fin n)) (v : DrawRanks n) (e : Key n) :=
  ∃ (x : Ticket) (b : Bucket n) (T : Finset (Fin n)), pinned36 k x b T ∧
    Event.regular k b x ∧ viable q z B k x b e.1 ∧
    U=used B k x b T e.1 ∧ e.2.2=shares q z B k x b e.1 ∧
    sameLate (B/4) x.2 v.1 ∧ e.2.1.1=readBits x B (46-B) ∧
    (∀ i∈U,sameLate (B/4) (b i).2 (v.2 i) ∧ Timing.chosen k B x b e.1 i (e.2.1.2 i)) ∧
    ∀ i∉U,e.2.1.2 i=⟨0,0,[]⟩

theorem realizedLine (valid : ∀ c∈W,∃ x b,d.timed q z s x b c) (a : ↥s ↪ Fin n) (U : Finset (Fin n))
    (y : Population n) (v : DrawRanks n) {e : Key n} (m : e∈d.keyed W a U (rerankAll (B/4) y v)) :
    realizedRow q z B k U v e := by
  let _ : DecidableEq (Key n) := Classical.typeDecidableEq _
  obtain ⟨c,h,rfl⟩ := mem_image.mp m
  obtain ⟨p,ok⟩ := mem_filter.mp h
  obtain ⟨u,_,su⟩ := mem_filter.mp p
  obtain ⟨x,b,_,_,fit,cost,l,sub,a',T,et,w,t,eq,chosen⟩ := valid c u
  dsimp only at su
  rw [eq] at su ok chosen
  change used B k x b T c.1=U at su
  subst U
  unfold project
  rw [eq]
  refine ⟨x,b,T,et,t.2.1,fit,rfl,cost,?_,rfl,?_,?_⟩
  · have same : refresh (B/4) y.1.2 v.1=x.2 := ok.1.2
    rw [←same]
    exact sameRefresh _ _ _
  · intro j hj
    have same : refresh (B/4) (y.2 j).2 (v.2 j)=(b j).2 := (ok.2 j).1.2 hj
    refine ⟨?_,?_⟩
    · rw [←same]
      exact sameRefresh _ _ _
    exact chosen j hj
  intro j hj
  simp only [Chart.shape,makePaid,if_neg hj]

def keyID (e : Key n) := (e.1,e.2.1)
theorem uniqueKeys (valid : d.issuedSet W q z s) (uniq : Set.InjOn lineID (W : Set (Line n k j B)))
    (a : ↥s ↪ Fin n) (U : Finset (Fin n)) (z : Population n) :
    Set.InjOn keyID (d.keyed W a U z : Set (Key n)) := by
  let _ : DecidableEq (Key n) := Classical.typeDecidableEq _
  intro i h j k same
  obtain ⟨c,hc,rfl⟩ := mem_image.mp h
  obtain ⟨e,he,rfl⟩ := mem_image.mp k
  obtain ⟨ch,ca,cd,cs⟩ := d.fixedLines W valid a U z c hc
  obtain ⟨eh,ea,ed,es⟩ := d.fixedLines W valid a U z e he
  have cw : c ∈ W := (mem_filter.mp (mem_filter.mp hc).1).1
  have ew : e ∈ W := (mem_filter.mp (mem_filter.mp he).1).1
  apply congrArg project
  apply uniq cw ew
  have h1 := congrArg Prod.fst same
  have h2 := congrArg Prod.snd same
  exact Prod.ext h1
    (Chart.extShape (ch.trans eh.symm) (ca.trans ea.symm) (cd.trans ed.symm)
      (cs.trans es.symm) h2)

def repairedCeiling (q z n : ℕ) (k : Fin 3) (B : ℕ) (C : ℕ → ℚ) :=
  ∀ U : Finset (Fin n),∀ W : DrawRanks n → Finset (Key n),
  (∀ v,∀ e∈W v,realizedRow q z B k U v e) →
  (∀ v,Set.InjOn keyID (W v : Set (Key n))) →
  avg (fun v => ∑ e∈W v,e.2.2 * cost U e.2.1) ≤ C U.card * U.card.factorial

theorem repairedPrice (l : B=28 ∨ B=32) (sub : s⊆slotsHere d.w.width d.w.depth)
    (hq : n ≤ q) (v : Wave.valid q z)
    (Z : Scale) (zero : ∀ r,Z.V r 0=0) (lo : 29 ≤ n) (hi : n ≤ 73)
    (pos : 0 ≤ p) (path : Route n (j+1) m p) (start : j+1 ≤ m) (stop : m ≤ B) (cut : j+12≤B)
    {C : ℕ → ℚ} (h : loose (B/4) d.Q) (g : ∀ i,loose (B/4) (d.A i))
    (rate : repairedCeiling q z n k B C) :
    avg (fun x => probability (d.permit s x)) ≤
      (∑ a : ↥s ↪ Fin n,d.baseMass a) * totalCensus n (j+12) B m p Z s C := by
  obtain ⟨W,valid,uniq,pay⟩ := d.timedBook l sub hq v Z lo hi path start stop cut
  have covered : d.issuedSet W q z s := by
    intro c hc
    obtain ⟨x,b,t⟩ := valid c hc
    exact ⟨x,b,timed.asIssued d t⟩
  have nn (c) (hc : c∈W) : 0 ≤ c.2.2 := by
    obtain ⟨_,_,u⟩ := valid c hc
    exact u.2.1
  refine pay.trans (Weighted.complete W (fun c => c.2.1) (fun c => c.2.2)
    nn Z zero m pos (d.orderedRankBill W covered h g ?_) ?_)
  · intro a U z _
    simp_rw [d.orderedShaped W covered]
    exact rate U _ (fun v _ => d.realizedLine W valid a U z v)
      (fun _ => d.uniqueKeys W covered uniq a U _)
  intro c hc
  obtain ⟨x,b,_,_,_,_,l,sub,a,T,et,u,e,r⟩ := covered c hc
  exact ⟨a,by rw [r];rfl⟩
#print axioms repairedPrice
end Plan
end

variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Plan
variable {U : Finset (Fin n)} {v : DrawRanks n} {e : Key n} {q z : ℕ}

def entries (U : Finset (Fin n)) (e : Key n) (ys : Wide.Repair.Offer (Fin n)) :=
  U.filter fun i => i∉marksOf ys ∧ (e.2.1.2 i).lag < 4

theorem realizes28 (h : realizedRow q z 28 k U v e) :
    ∃ (x : Ticket) (b : Bucket n),viable q z 28 k x b e.1 ∧
      entries U e e.1.1 = Wide.Repair.direct k b x 28 ∧
      e.2.2 = Wide.Repair.quote 28 q z (entries U e e.1.1).card e.1.1 *
        Wide.Repair.quote 32 q z (Wide.Repair.direct k b x 32).card e.1.2 := by
  obtain ⟨x,b,T,_,_,h,rfl,c,_,_,ch,_⟩ := h
  have init := h.2
  rw [if_pos rfl] at init
  refine ⟨x,b,h,?_⟩
  have act : entries (used 28 k x b T e.1) e e.1.1 = Wide.Repair.direct k b x 28 := by
    ext i
    rw [entries,mem_filter]
    have sub (m : i∈Wide.Repair.direct k b x 28) : 28=28 ∧ i∈paidHere k x b 28 e.1.1 :=
      ⟨rfl,mem_union.mpr (Or.inl m)⟩
    constructor
    · rintro ⟨m,d,f⟩
      have u := (ch i m).2.1.1
      rw [Timing.whenPaid] at u
      split at u
      · rename_i prior
        exact (mem_union.mp prior.2).resolve_right d
      split at u
      · rw [Timing.onTime] at u
        split at u
        · have low := u.1
          omega
        obtain ⟨t,_,l⟩ := u
        omega
      have low := u.1
      omega
    intro m
    have mem : i∈used 28 k x b T e.1 := by
      rw [used,if_pos rfl]
      exact mem_union.mpr (Or.inr (sub m).2)
    have u := (ch i mem).2.1.1
    rw [Timing.whenPaid,if_pos (sub m),Timing.onTime,if_pos m] at u
    have t := u.2.1
    exact ⟨mem,disjoint_left.mp init.shape.1 m,by omega⟩
  exact ⟨act,by rw [c,shares,if_pos rfl,act,init.quoteEq,h.1.quoteEq]⟩

theorem realizes32 (h : realizedRow q z 32 k U v e) :
    e.1.1=[] ∧ e.2.2 = Wide.Repair.quote 32 q z (entries U e e.1.2).card e.1.2 := by
  obtain ⟨x,b,T,_,_,h,rfl,c,_,_,ch,_⟩ := h
  have ne : (32:ℕ)≠28 := by decide
  have act : entries (used 32 k x b T e.1) e e.1.2 = Wide.Repair.direct k b x 32 := by
    ext i
    rw [entries,mem_filter]
    have sub (m : i∈Wide.Repair.direct k b x 32) : i∈paidHere k x b 32 e.1.2 :=
      mem_union.mpr (Or.inl m)
    constructor
    · rintro ⟨m,d,f⟩
      have u := (ch i m).2.1.1
      rw [Timing.whenPaid,if_neg (fun t => ne t.1)] at u
      split at u
      · rename_i prior
        exact (mem_union.mp prior).resolve_right d
      have low := u.1
      omega
    intro m
    have mem : i∈used 32 k x b T e.1 :=
      mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (sub m))))
    have u := (ch i mem).2.1.1
    rw [Timing.whenPaid,if_neg (fun t => ne t.1),if_pos (sub m),Timing.onTime,if_pos m] at u
    have t := u.2.1
    exact ⟨mem,disjoint_left.mp h.1.shape.1 m,by omega⟩
  exact ⟨by simpa only [ne,if_false] using h.2,by rw [c,shares,if_neg ne,one_mul,act,h.1.quoteEq]⟩
#print axioms realizes28
#print axioms realizes32
end Plan
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
