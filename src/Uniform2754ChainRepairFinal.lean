import Uniform2754ChainRepairTimedBook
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
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
