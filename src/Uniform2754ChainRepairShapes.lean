import Uniform2754ChainRepairWeighted
import Uniform2754ChainRepairTerminal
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

namespace Plan
variable {q z j m : ℕ} {p : ℚ} {i : Fin 63} {y : ℤ} {xs : Demand n} {s : Finset Spot}
variable (d : Plan n k r j i y xs)
abbrev Line (n : ℕ) (k : Fin 3) (j B : ℕ) :=
  OrderedOffers n × Chart n k (j+1) (j+12) B × ℚ

def issued (q z : ℕ) (s : Finset Spot) (x : Ticket) (b : Bucket n) (c : Line n k j B) :=
  d.permit s x b ∧ 0 ≤ c.2.2 ∧ viable q z B k x b c.1 ∧
    c.2.2=shares q z B k x b c.1 ∧
    ∃ (l : B ≤ 44) (sub : s⊆slotsHere d.w.width d.w.depth) (a : ↥s ↪ Fin n)
       (T : Finset (Fin n)) (_ : essential 36 k x b T ∨ pinned36 k x b T)
       (u : Fin n → Role) (h : d.paid B x b (used B k x b T c.1) u a),
      c.2.1=d.makePaid l sub h

theorem printPaid (l : B=28 ∨ B=32) (sub : s⊆slotsHere d.w.width d.w.depth)
    (hq : n ≤ q) (v : Wave.valid q z) (x : Ticket) (b : Bucket n) :
    ∃ A : Finset (Line n k j B), (∀ c ∈ A, d.issued q z s x b c) ∧
      Masks.ind (d.permit s x b) ≤ ∑ c ∈ A,c.2.2 := by
  let _ : DecidableEq (Line n k j B) := Classical.typeDecidableEq _
  by_cases h : d.permit s x b
  · obtain ⟨a,T,et,L,valid,tot⟩ := d.extractPaid l h hq v
    have get (ys : ↥L) : ∃ u, d.paid B x b (used B k x b T ys.val) u a :=
      (valid ys.val ys.property).1.2
    choose u hu using get
    let out : ↥L → Line n k j B := fun ys =>
      (ys.val,d.makePaid (by omega) sub (hu ys),shares q z B k x b ys.val)
    have inj : Function.Injective out := fun _ _ e => Subtype.ext (congrArg Prod.fst e)
    refine ⟨L.attach.image out,?_,?_⟩
    · intro c hc
      obtain ⟨o,_,rfl⟩ := mem_image.mp hc
      exact ⟨h,(valid _ o.property).2,(valid _ o.property).1.1,rfl,
        by omega,sub,a,T,Or.inl et,u o,hu o,rfl⟩
    rw [Masks.ind,if_pos h,sum_image inj.injOn]
    rw [←sum_attach] at tot
    exact tot
  exact ⟨∅,by simp,by simp [Masks.ind,h]⟩

private theorem collectAll {X Y Z : Type} [Fintype X] [Fintype Y] (A : X → Y → Finset Z) :
    ∃ W : Finset Z, (∀ c∈W,∃ x b,c ∈ A x b) ∧ ∀ x b,A x b ⊆ W := by
  let _ : DecidableEq Z := Classical.typeDecidableEq _
  refine ⟨univ.biUnion fun x => univ.biUnion (A x),?_,?_⟩
  · intro c hc
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp hc
    obtain ⟨b,_,hb⟩ := mem_biUnion.mp hx
    exact ⟨x,b,hb⟩
  exact fun x b c h => mem_biUnion.mpr ⟨x,mem_univ _,mem_biUnion.mpr ⟨b,mem_univ _,h⟩⟩

theorem finiteBook (l : B=28 ∨ B=32) (sub : s⊆slotsHere d.w.width d.w.depth)
    (hq : n ≤ q) (v : Wave.valid q z)
    (Z : Scale) (lo : 29 ≤ n) (hi : n ≤ 73)
    (path : Route n (j+1) m p) (start : j+1 ≤ m) (stop : m ≤ B) (cut : j+12≤B) :
    ∃ W : Finset (Line n k j B), (∀ c∈W,∃ x b,d.issued q z s x b c) ∧
      avg (fun x => probability (d.permit s x)) ≤
        ∑ c∈W,c.2.2*c.2.1.amount d.frame d.w.width m p Z := by
  choose A ok pay using d.printPaid l sub hq v
  obtain ⟨W,hit,subA⟩ := collectAll A
  have entry (c) (hc : c∈W) : ∃ x b,d.issued q z s x b c := by
    obtain ⟨x,b,hb⟩ := hit c hc
    exact ⟨x,b,ok x b c hb⟩
  have nn (c) (hc : c∈W) : 0 ≤ c.2.2 := by
    obtain ⟨_,_,u⟩ := entry c hc
    exact u.2.1
  refine ⟨W,entry,Chart.weightedTotal Z lo hi path start stop cut (by omega) W
    (fun c => c.2.1) (fun c => c.2.2) _ nn ?_⟩
  intro x b
  have subW := subA x b
  refine le_trans (pay x b) (le_trans ?_ (sum_le_sum_of_subset_of_nonneg subW ?_))
  · apply sum_le_sum
    intro c hc
    obtain ⟨u,_,_,_,l',sub',_,_,_,_,e,z⟩ := ok x b c hc
    rw [z,Masks.ind,if_pos (d.emittedPaid l' sub' e u stop),mul_one]
  intro c hc _
  exact mul_nonneg (nn c hc) (by unfold Masks.ind;split <;> norm_num)
#print axioms finiteBook
end Plan
end

variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Plan
variable {q z j m : ℕ} {p : ℚ} {i : Fin 63} {y : ℤ} {xs : Demand n} {s : Finset Spot}
variable (d : Plan n k r j i y xs)
variable (W : Finset (Line n k j B))
section
def issuedSet (q z : ℕ) (s : Finset Spot) := ∀ c∈W,∃ x b,d.issued q z s x b c
def sector (a : ↥s ↪ Fin n) (U : Finset (Fin n)) :=
  Weighted.same W (fun c => c.2.1) a U

theorem orderedAdmitted (valid : d.issuedSet W q z s)
    (a : ↥s ↪ Fin n) (U : Finset (Fin n))
    (c : Line n k j B) (m : c ∈ sector W a U)
    (y : Population n) (e : c.2.1.compatible d.frame d.w.width y) :
    common d.target (d.helpers a) y := by
  obtain ⟨u,eq,_⟩ := mem_filter.mp m
  obtain ⟨x,b,_,_,_,_,l,sub,_,_,_,_,h,r⟩ := valid c u
  dsimp only at eq
  rw [r] at e eq
  refine ⟨e.1.1,?_⟩
  unfold helpers
  rw [←eq]
  exact fun i => ⟨(e.2 i).1.1,(e.2 i).2⟩

def orderedBill (a : ↥s ↪ Fin n) (U : Finset (Fin n)) (y : Population n) :=
  ∑ c∈sector W a U,c.2.2 * c.2.1.rate d.frame d.w.width y

theorem orderedRankBill (valid : d.issuedSet W q z s)
    {C : ℕ → ℚ} (h : loose (B/4) d.Q) (g : ∀ i,loose (B/4) (d.A i))
    (rate : ∀ (a : ↥s ↪ Fin n) (U : Finset (Fin n)) y,common d.target (d.helpers a) y →
      avg (fun v => d.orderedBill W a U (rerankAll (B/4) y v)) ≤ C U.card * U.card.factorial) :
    Weighted.enough W (fun c => c.2.1) (fun c => c.2.2) s d.frame d.w.width d.baseMass C := by
  intro a U
  refine (Weighted.rateSum (sector W a U) (fun c : Line n k j B => c.2.1) (fun c => c.2.2)
    _ _ _ (d.orderedAdmitted W valid a U)).le.trans ?_
  rw [baseMass,mul_assoc _ (C U.card)]
  exact refreshed (freeTarget k r j h) (freeHeld _ (freeMarked xs k r j g)) _ (rate a U)

theorem orderedPrice (l : B=28 ∨ B=32) (sub : s⊆slotsHere d.w.width d.w.depth)
    (hq : n ≤ q) (v : Wave.valid q z)
    (Z : Scale) (zero : ∀ r,Z.V r 0=0) (lo : 29 ≤ n) (hi : n ≤ 73)
    (pos : 0 ≤ p) (path : Route n (j+1) m p) (start : j+1 ≤ m) (stop : m ≤ B) (cut : j+12≤B)
    {C : ℕ → ℚ} (h : loose (B/4) d.Q) (g : ∀ i,loose (B/4) (d.A i))
    (rate : ∀ W : Finset (Line n k j B), d.issuedSet W q z s →
      ∀ (a : ↥s ↪ Fin n) (U : Finset (Fin n)) y,common d.target (d.helpers a) y →
      avg (fun v => d.orderedBill W a U (rerankAll (B/4) y v)) ≤ C U.card * U.card.factorial) :
    avg (fun x => probability (d.permit s x)) ≤
      (∑ a : ↥s ↪ Fin n,d.baseMass a) * totalCensus n (j+12) B m p Z s C := by
  obtain ⟨W,valid,pay⟩ := d.finiteBook l sub hq v Z lo hi path start stop cut
  refine pay.trans (Weighted.complete W (fun c => c.2.1) (fun c => c.2.2)
    ?_ Z zero m pos (d.orderedRankBill W valid h g (rate W valid)) ?_)
  · intro c hc
    obtain ⟨_,_,u⟩ := valid c hc
    exact u.2.1
  intro c hc
  obtain ⟨x,b,_,_,_,_,l,sub,a,T,et,u,e,r⟩ := valid c hc
  exact ⟨a,by rw [r];rfl⟩
#print axioms orderedPrice
end

abbrev Key (n : ℕ) := OrderedOffers n × Shape n × ℚ
def project (c : Line n k j B) : Key n := (c.1,c.2.1.shape,c.2.2)
def selectedLines (a : ↥s ↪ Fin n) (U : Finset (Fin n)) (z : Population n) :=
  (sector W a U).filter fun c => c.2.1.compatible d.frame d.w.width z

theorem fixedLines (valid : d.issuedSet W q z s) (a : ↥s ↪ Fin n) (U : Finset (Fin n))
    (z : Population n) (c : Line n k j B) (m : c ∈ d.selectedLines W a U z) :
    c.2.1.H=(fun x => d.target x ∧ x.2=z.1.2) ∧
    c.2.1.A=(fun i x => markedHistory d.A xs k r j i x ∧ (i∈U → x.2=(z.2 i).2)) ∧
    c.2.1.D=schedule a ∧ c.2.1.S=U := by
  obtain ⟨p,e⟩ := mem_filter.mp m
  obtain ⟨u,eq,su⟩ := mem_filter.mp p
  obtain ⟨x,b,_,_,_,_,l,sub,_,_,_,_,h,r⟩ := valid c u
  refine ⟨?_,?_,eq,su⟩
  · rw [r] at e ⊢
    have ee : z.1.2=x.2 := e.1.2
    rw [ee]
    rfl
  dsimp only at su
  rw [r] at e su ⊢
  rw [←su]
  funext t q
  apply propext
  refine and_congr Iff.rfl ?_
  have ee : t∈_ → (z.2 t).2=(b t).2 := (e.2 t).1.2
  exact ⟨fun a h => (a h).trans (ee h).symm,fun a h => (a h).trans (ee h)⟩

theorem uniqueLines (valid : d.issuedSet W q z s) (a : ↥s ↪ Fin n) (U : Finset (Fin n))
    (z : Population n) : Set.InjOn project (d.selectedLines W a U z : Set (Line n k j B)) := by
  intro c u e v hv
  obtain ⟨ch,ca,cd,cs⟩ := d.fixedLines W valid a U z c u
  obtain ⟨eh,ea,ed,es⟩ := d.fixedLines W valid a U z e v
  have same := congrArg Prod.snd hv
  have l := congrArg Prod.fst hv
  have m := congrArg Prod.snd same
  exact Prod.ext l (Prod.ext
    (Chart.extShape (ch.trans eh.symm) (ca.trans ea.symm) (cd.trans ed.symm)
      (cs.trans es.symm) (congrArg Prod.fst same)) m)

def keyed (a : ↥s ↪ Fin n) (U : Finset (Fin n)) (z : Population n) : Finset (Key n) :=
  let _ : DecidableEq (Key n) := Classical.typeDecidableEq _
  (d.selectedLines W a U z).image project

theorem orderedShaped (valid : d.issuedSet W q z s) (a : ↥s ↪ Fin n) (U : Finset (Fin n))
    (z : Population n) :
    d.orderedBill W a U z = ∑ e∈d.keyed W a U z,e.2.2*cost U e.2.1 := by
  let _ : DecidableEq (Key n) := Classical.typeDecidableEq _
  rw [keyed,sum_image (d.uniqueLines W valid a U z),selectedLines,sum_filter,orderedBill]
  refine sum_congr rfl fun c m => ?_
  have hs : c.2.1.S=U := (mem_filter.mp m).2.2
  simp only [project,Chart.rate,Chart.weight,hs,Masks.ind,ite_mul,mul_ite,zero_mul,mul_zero,
    one_mul,cost,Chart.shape]

def possible (q z B : ℕ) (k : Fin 3) (U : Finset (Fin n)) (v : DrawRanks n) (e : Key n) :=
  ∃ (x : Ticket) (b : Bucket n) (T : Finset (Fin n)), (essential 36 k x b T ∨ pinned36 k x b T) ∧
    Event.regular k b x ∧ viable q z B k x b e.1 ∧
    U=used B k x b T e.1 ∧ e.2.2=shares q z B k x b e.1 ∧
    sameLate (B/4) x.2 v.1 ∧ e.2.1.1=readBits x B (46-B) ∧
    (∀ i∈U,sameLate (B/4) (b i).2 (v.2 i) ∧ allowed B (e.2.1.2 i) ∧
        visit k B ⟨(Event.path k x).site B,false⟩ (e.2.1.2 i) (b i)) ∧
    ∀ i∉U,e.2.1.2 i=⟨0,0,[]⟩

theorem emittedLine (valid : d.issuedSet W q z s) (a : ↥s ↪ Fin n) (U : Finset (Fin n))
    (y : Population n) (v : DrawRanks n) {e : Key n} (m : e∈d.keyed W a U (rerankAll (B/4) y v)) :
    possible q z B k U v e := by
  let _ : DecidableEq (Key n) := Classical.typeDecidableEq _
  obtain ⟨c,h,rfl⟩ := mem_image.mp m
  obtain ⟨p,ok⟩ := mem_filter.mp h
  obtain ⟨u,_,su⟩ := mem_filter.mp p
  obtain ⟨x,b,_,_,fit,cost,l,sub,a',T,et,w,t,eq⟩ := valid c u
  dsimp only at su
  rw [eq] at su ok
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
    simpa only [Chart.shape,makePaid,if_pos hj] using t.2.2.1 j hj
  intro j hj
  simp only [Chart.shape,makePaid,if_neg hj]
#print axioms orderedShaped
#print axioms emittedLine
end Plan
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
