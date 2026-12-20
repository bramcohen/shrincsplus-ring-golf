import Uniform2754LatePrefixCover
import Uniform2754LatePrefixReplay

/-! Replace a sample of full tickets by its direction data, the erased
trace, and the price of the rank tests that survive erasure. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open RankMask Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

namespace Prefix

/-- Feasibility depends on the routes alone. Ranks of a generating
witness may differ from those of the current sample. -/
def possible (k : Fin 3) (tr : Trace n j) (r : RawRoute) (u : Fin n → RawRoute) :=
  ∃ (x : Ticket) (b y : Bucket n) (a : Schedule n j) (own : Fin n)
    (s : ∀ i, Exit k x b a own i) (h : prior k j x b),
    x.1 = r ∧ (∀ i, (y i).1 = u i) ∧ (∀ t, selected k x b t.val (a t)) ∧
    (∀ i, stopped k x a i (b i) (s i).stopAt) ∧ history (recorded h.1 s).H y ∧
    reduceAt k x y a = tr

def offer (k : Fin 3) (p : Profile) (tr : Trace n j) : RouteQuote (Fin n) (Pat n) :=
  fun r u =>
    let D := decode k (dummy r) (dummy ∘ u) tr
    ⟨D, (calendar k (dummy r) (dummy ∘ u) tr).tests,
      if possible k tr r u ∧ D.label j = p then D.cost else 0⟩

theorem offer_nn (k : Fin 3) (p : Profile) (tr : Trace n j) (r u) :
    0 ≤ (offer k p tr r u).fee := by
  simp only [offer]
  split
  · exact costOf_nonneg _ _ _
  · exact le_rfl

theorem offer_covers (k : Fin 3) (n j : ℕ) (p : Profile) :
    Covers k j p (univ : Finset (Trace n j)) (offer k p) := by
  intro x y b v g hy lab
  obtain ⟨h,a,f,s,ok,ends,rfl⟩ := g
  let tr := reduceAt k x y a
  let u := fun i => (y i).1
  have pos : possible k tr x.1 u :=
    ⟨x,b,y,a,_,s,h,rfl,fun _ => rfl,ok,ends,hy,rfl⟩
  have label : decode k (dummy x.1) (dummy ∘ u) tr = patOf (recorded h.1 s) :=
    decode_eq (y:=y) h.1 s ends hy
  have good : (offer k p tr x.1 u).tests.ok (vectorOf x) (vectorOf ∘ y) :=
    replay_calendar h s ok ends hy
  refine ⟨tr,mem_univ _,label,?_⟩
  change _ ≤ (offer k p tr x.1 u).pay x y
  rw [TraceQuote.pay,Masks.ind,if_pos good,mul_one]
  simp only [offer,label,if_pos (And.intro pos lab),le_refl]

theorem census_trace (k : Fin 3) (hn : 0 < n) (hj : j < 44) (p : Profile) :
    census k hn hj p ≤
      Load.unitCap k * traceTotal (univ : Finset (Trace n j)) (offer k p) :=
  (offer_covers k n j p).census_le hn hj (fun tr _ => offer_nn k p tr)

#print axioms census_trace
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
