import Uniform2754ChainRepairWeighted
import Uniform2754ChainRepairBook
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
end Plan
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

