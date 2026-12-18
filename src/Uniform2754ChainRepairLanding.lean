import Uniform2754ChainRepairAnchorSite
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
variable {j : ℕ} {i : Fin 63} {y : ℤ} {xs : Demand n} {s : Finset Spot}
variable (d : Plan n k r j i y xs) (o : Anchor n k B)

theorem siteAdmitted (a : ↥s ↪ Fin n) (U : Finset (Fin n))
    (c : Chart n k (j+1) (j+12) B) (m : c∈Chart.same (d.fixedBook o s) a U)
    (z : Population n) (e : c.compatible d.frame d.w.width z) :
    common d.target (d.helpers a) z := by
  obtain ⟨u,eq,_⟩ := mem_filter.mp m
  obtain ⟨x,b,_,⟨_,l,sub,S,v,i,w,_,rfl⟩,_⟩ := d.listedSite o _ u
  refine ⟨e.1.1,?_⟩
  unfold helpers
  rw [←eq]
  exact fun i => ⟨(e.2 i).1.1,(e.2 i).2⟩

def siteBill (a : ↥s ↪ Fin n) (U : Finset (Fin n)) (z : Population n) :=
  ∑ c∈Chart.same (d.fixedBook o s) a U,c.rate d.frame d.w.width z

theorem siteRankBill {C : ℕ → ℚ} (h : loose (B/4) d.Q) (g : ∀ i,loose (B/4) (d.A i))
    (rate : ∀ (a : ↥s ↪ Fin n) (U : Finset (Fin n)) z,common d.target (d.helpers a) z →
      avg (fun v => d.siteBill o a U (rerankAll (B/4) z v)) ≤ C U.card * U.card.factorial) :
    Chart.enough (d.fixedBook o s) s d.frame d.w.width d.baseMass C := by
  intro a U
  rw [Chart.rateSum _ _ _ _ (d.siteAdmitted o a U),baseMass,mul_assoc _ (C U.card)]
  exact refreshed (freeTarget k r j h) (freeHeld _ (freeMarked xs k r j g)) _ (rate a U)
#print axioms siteRankBill
def siteSelected (a : ↥s ↪ Fin n) (U : Finset (Fin n)) (z : Population n) :=
  (Chart.same (d.fixedBook o s) a U).filter fun c => c.compatible d.frame d.w.width z

theorem siteFixed (a : ↥s ↪ Fin n) (U : Finset (Fin n)) (z : Population n)
    (c : Chart n k (j+1) (j+12) B) (m : c∈d.siteSelected o a U z) :
    c.H=(fun x => d.target x ∧ x.2=z.1.2) ∧
    c.A=(fun i x => markedHistory d.A xs k r j i x ∧ (i∈U → x.2=(z.2 i).2)) ∧
    c.D=schedule a ∧ c.S=U := by
  obtain ⟨p,e⟩ := mem_filter.mp m
  obtain ⟨u,eq,su⟩ := mem_filter.mp p
  refine ⟨?_,?_,eq,su⟩
  · obtain ⟨x,b,_,⟨_,l,sub,S,v,i,w,_,rfl⟩,_⟩ := d.listedSite o _ u
    have ee : z.1.2=x.2 := e.1.2
    rw [ee]
    rfl
  obtain ⟨x,b,_,⟨_,l,sub,S,v,i,w,_,rfl⟩,_⟩ := d.listedSite o _ u
  change S=U at su
  subst S
  funext t q
  apply propext
  refine and_congr Iff.rfl ?_
  have ee : t∈U → (z.2 t).2=(b t).2 := (e.2 t).1.2
  exact ⟨fun a h => (a h).trans (ee h).symm,fun a h => (a h).trans (ee h)⟩

theorem siteUnique (a : ↥s ↪ Fin n) (U : Finset (Fin n)) (z : Population n) :
    Set.InjOn (fun c : Chart n k (j+1) (j+12) B => c.shape) (d.siteSelected o a U z : Set (Chart n k (j+1) (j+12) B)) := by
  intro c u e v hv
  obtain ⟨ch,ca,cd,cs⟩ := d.siteFixed o a U z c u
  obtain ⟨eh,ea,ed,es⟩ := d.siteFixed o a U z e v
  exact Chart.extShape (ch.trans eh.symm) (ca.trans ea.symm) (cd.trans ed.symm)
    (cs.trans es.symm) hv

def siteEmitting (a : ↥s ↪ Fin n) (U : Finset (Fin n)) (z : Population n) :=
  (d.siteSelected o a U z).image Chart.shape

theorem siteShaped (a : ↥s ↪ Fin n) (U : Finset (Fin n)) (z : Population n) :
    d.siteBill o a U z = ∑ e∈d.siteEmitting o a U z,cost U e := by
  rw [siteEmitting,sum_image (d.siteUnique o a U z),siteSelected,sum_filter,siteBill]
  refine sum_congr rfl fun c m => ?_
  have hs : c.S=U := (mem_filter.mp m).2.2
  simp only [Chart.rate,Chart.weight,hs,Masks.ind,ite_mul,zero_mul,one_mul,cost,Chart.shape]
#print axioms siteShaped
theorem siteOccurs (a : ↥s ↪ Fin n) (U : Finset (Fin n)) (z : Population n) (v : DrawRanks n)
    {e : Shape n} (m : e∈d.siteEmitting o a U (rerankAll (B/4) z v)) :
    landing o U v e := by
  obtain ⟨c,h,rfl⟩ := mem_image.mp m
  obtain ⟨p,q⟩ := mem_filter.mp h
  obtain ⟨u,_,su⟩ := mem_filter.mp p
  obtain ⟨x,b,_,⟨_,l,sub,S,w,i,t,ok,rfl⟩,first⟩ := d.listedSite o _ u
  change S=U at su
  subst S
  refine ⟨x,b,ok,?_,rfl,?_,?_⟩
  · have eq : refresh (B/4) z.1.2 v.1=x.2 := q.1.2
    rw [←eq]
    exact sameRefresh _ _ _
  · intro j h
    have eq : refresh (B/4) (z.2 j).2 (v.2 j)=(b j).2 := (q.2 j).1.2 h
    refine ⟨?_,?_⟩
    · rw [←eq]
      exact sameRefresh _ _ _
    exact first j h
  intro j h
  simp only [Chart.shape,makePaid,if_neg h]

theorem landingPrice (lo : 29 ≤ n) (hi : n ≤ 73) (sub : s⊆slotsHere d.w.width d.w.depth)
    {C : ℕ → ℚ} (h : loose (B/4) d.Q) (g : ∀ i,loose (B/4) (d.A i))
    (rate : landingCeiling o C) (z : Scale) (zero : ∀ r,z.V r 0=0)
    {m : ℕ} {p : ℚ} (pos : 0 ≤ p) (route : Route n (j+1) m p)
    (start : j+1 ≤ m) (stop : m ≤ B) (cut : j+12 ≤ B) (last : B≤44) :
    avg (fun x => probability (d.permit s x)) ≤
      (∑ a : ↥s ↪ Fin n,d.baseMass a) * totalCensus n (j+12) B m p z s C := by
  refine (Chart.total (f:=d.frame) (g:=d.w.width) z lo hi route start stop cut last (d.fixedBook o s) (d.permit s) ?_).trans ?_
  · intro x b v
    obtain ⟨c,e,a⟩ := (BatchPlan.compact (d.applied s B) (d.anchoredSite o s) (d.sitePrint o s)).choose_spec.1
      x b ⟨last,sub,v⟩
    exact ⟨c,e,a.1.1 _ stop⟩
  refine Chart.complete _ z zero m pos ?_ ?_
  · apply d.siteRankBill o h g
    intro a U w _
    simp_rw [siteShaped]
    exact rate U _ (fun v _ => d.siteOccurs o a U w v)
  intro c m
  obtain ⟨x,b,_,⟨_,l,sub,S,v,a,t,_,rfl⟩,_⟩ := d.listedSite o _ m
  exact ⟨a,rfl⟩
#print axioms landingPrice
end Plan
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

