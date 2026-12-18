import Uniform2754ChainRepairPricing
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

