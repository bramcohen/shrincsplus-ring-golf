import Uniform2754ChainRepairGapFreeBook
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


namespace FreeBook
variable {a t : ℕ}
variable (d : Case n k a t) (e : ↥(∅ : Finset Spot) ↪ Fin n) (U : Finset (Fin n)) (z : Population n)

def selection := (Chart.same (book d) e U).filter fun c => c.compatible d.f 0 z

theorem properties (c : Chart n k a t 40) (m : c∈selection d e U z) :
    c.H=(fun x => d.H x ∧ x.2=z.1.2) ∧
    c.A=(fun i x => d.A i x ∧ (i∈U → x.2=(z.2 i).2)) ∧
    c.D=schedule e ∧ c.S=U := by
  obtain ⟨p,h⟩ := mem_filter.mp m
  obtain ⟨q,u,w⟩ := mem_filter.mp p
  obtain ⟨x,b,_,_,_,H,A,_⟩ := listing d c q
  change c.H z.1 ∧ history (held k d.f t 0 c.A c.D) z.2 at h
  rw [H,A,w] at h
  refine ⟨?_,?_,u,w⟩
  · rw [H,show z.1.2=x.2 from h.1.2]
  rw [A,w]
  funext i y
  apply propext
  refine and_congr Iff.rfl ?_
  have ee : i∈U → (z.2 i).2=(b i).2 := (h.2 i).1.2
  exact ⟨fun a h => (a h).trans (ee h).symm,fun a h => (a h).trans (ee h)⟩

theorem unique :
    Set.InjOn (fun c : Chart n k a t 40 => c.shape) (selection d e U z : Set (Chart n k a t 40)) := by
  intro c u g v hv
  obtain ⟨ch,ca,cd,cs⟩ := properties d e U z c u
  obtain ⟨eh,ea,ed,es⟩ := properties d e U z g v
  exact Chart.extShape (ch.trans eh.symm) (ca.trans ea.symm) (cd.trans ed.symm)
    (cs.trans es.symm) hv

def shapes := (selection d e U z).image Chart.shape

theorem shaped : (∑ c∈Chart.same (book d) e U,c.rate d.f 0 z) =
    ∑ x∈shapes d e U z,Plan.cost U x := by
  rw [shapes,sum_image (unique d e U z),selection,sum_filter]
  refine sum_congr rfl fun c m => ?_
  have hs : c.S=U := (mem_filter.mp m).2.2
  simp only [Chart.rate,Chart.weight,hs,Masks.ind,ite_mul,zero_mul,one_mul,Plan.cost,Chart.shape]

theorem occurs (v : DrawRanks n) {x : Shape n}
    (m : x∈shapes d e U (rerankAll 10 z v)) :
    landing (Coins.Forty.on40 n k) U v x := by
  obtain ⟨c,h,rfl⟩ := mem_image.mp m
  obtain ⟨p,q⟩ := mem_filter.mp h
  obtain ⟨u,_,su⟩ := mem_filter.mp p
  obtain ⟨x,b,_,_,⟨_,ok⟩,H,A,_,bs,first,other⟩ := listing d c u
  subst U
  change c.H (rerankAll 10 z v).1 ∧ history (held k d.f t 0 c.A c.D) (rerankAll 10 z v).2 at q
  rw [H,A] at q
  refine ⟨x,b,ok,?_,bs,?_,other⟩
  · have eq : refresh 10 z.1.2 v.1=x.2 := q.1.2
    rw [←eq]
    exact sameRefresh _ _ _
  intro j h
  have eq : refresh 10 (z.2 j).2 (v.2 j)=(b j).2 := (q.2 j).1.2 h
  refine ⟨?_,first j h⟩
  rw [←eq]
  exact sameRefresh _ _ _
#print axioms occurs
end FreeBook
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

