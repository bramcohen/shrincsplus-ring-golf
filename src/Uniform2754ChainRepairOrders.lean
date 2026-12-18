import Uniform2754ChainRepairSheet
import Uniform2754ChainRepairBorrow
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


namespace Coins

variable {A U K : Finset (Fin n)} {q z : ℕ} {E O : ℕ → ℕ → ℚ}
    {Y : Wide.Repair.Offer (Fin n)}
abbrev Docket (n : ℕ) := Finset (Fin n) × Wide.Repair.Offer (Fin n)
def Sheet.docket (x : Sheet n) : Docket n := (x.A,x.Y)

def runMenu (q z s : ℕ) (v : DrawRanks n) (A K : Finset (Fin n)) (Y : Wide.Repair.Offer (Fin n)) :=
  (menu q z s v A Y).filter (fun r => ∀ k, some K=some k → k=first r)

def docketPrice (q z s N : ℕ) (K : Finset (Fin n)) (E : ℕ → ℕ → ℚ) (x : Docket n) :=
  avg (fun v => ∑ r∈runMenu q z s v x.1 K x.2,shares x.1 r *
    backstop s x.1.card (final r).card N x.2 E) *
  Wide.Repair.quote s q z x.1.card x.2

def ready (q z n s : ℕ) (E O : ℕ → ℕ → ℚ) :=
  ∀ U K : Finset (Fin n),∀ D : Finset (Docket n),(∀ x∈D,x.1 ∪ marksOf x.2 ⊆ U) →
    (∑ x∈D,docketPrice q z s U.card K E x) ≤ terminalFee U K O

theorem docketSum (h : covers n E) (D : Finset (Finset (Fin n)))
    (ok : ∀ T∈D,T ∪ (A ∪ marksOf Y)=U) (u : A ∪ marksOf Y ⊆ U) :
    (∑ T∈D,(Sheet.mk A Y T).fare s q z (some K) E) ≤
      docketPrice q z s U.card K E (A,Y) := by
  simp only [Sheet.fare,Sheet.fee]
  rw [←sum_mul,←avgLinear D (fun T => (Sheet.mk A Y T).playLine s q z (some K) E)]
  apply mul_le_mul_of_nonneg_right _ (quoteZero _ _ _ _ _)
  apply avgMono
  intro v
  simp only [Sheet.playLine]
  rw [sum_comm]
  apply sum_le_sum
  intro r m
  obtain ⟨t,l⟩ := mem_filter.mp (mem_filter.mp m).1
  exact boundedReserve _ h t l.distinct.2 u D ok

theorem docketPush (h : covers n E) (R : Finset (Sheet n)) (x : Docket n)
    (a : ∀ p∈R,p.docket=x) (ok : ∀ p∈R,p.support=U) (u : x.1 ∪ marksOf x.2 ⊆ U) :
    (∑ p∈R,p.fare s q z (some K) E) ≤ docketPrice q z s U.card K E x := by
  have eq (p) (e : p∈R) : p=Sheet.mk x.1 x.2 p.T := by rw [←a p e];rfl
  have inj : Set.InjOn (Sheet.T (n:=n)) ↑R := by
    intro p i r j b
    exact (eq p i).trans ((congrArg (Sheet.mk x.1 x.2) b).trans (eq r j).symm)
  have k := docketSum (s:=s) (q:=q) (z:=z) (K:=K) h (R.image Sheet.T) (by
    intro T m
    obtain ⟨p,e,rfl⟩ := mem_image.mp m
    rw [←a p e]
    exact ok p e) u
  rw [sum_image inj] at k
  refine le_trans (le_of_eq ?_) k
  exact sum_congr rfl fun p e => congrArg (fun y : Sheet n => y.fare s q z (some K) E) (eq p e)

theorem fixedReady (h : covers n E) (m : ready q z n s E O) : fixed q z n s E O := by
  intro U K R ok
  have good (x : Docket n) (e : x∈R.image Sheet.docket) : x.1 ∪ marksOf x.2 ⊆ U := by
    obtain ⟨p,v,rfl⟩ := mem_image.mp e
    rw [←ok p v]
    exact subset_union_right
  rw [←sum_fiberwise_of_maps_to (show ∀ p∈R,p.docket∈R.image Sheet.docket from
    fun p e => mem_image_of_mem Sheet.docket e)]
  refine le_trans ?_ (m U K _ good)
  exact sum_le_sum fun x e => docketPush h _ x (fun _ g => (mem_filter.mp g).2)
    (fun _ g => ok _ (mem_filter.mp g).1) (good _ e)
#print axioms fixedReady
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

