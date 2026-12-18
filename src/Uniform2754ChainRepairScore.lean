import Uniform2754ChainRepairTariff
import Uniform2754ChainRepairBills
import Uniform2754ChainRepairScript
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

variable {U A : Finset (Fin n)} {q z k : ℕ} {E : ℕ → ℕ → ℚ} {P : Ask}
    {Y : Wide.Repair.Offer (Fin n)} {ds : List (Fin 4)} {m : Finset (Fin 4)}

def tagScore (s q z N a k : ℕ) (ds : List (Fin 4)) (E : ℕ → ℕ → ℚ) (T : Template) :=
  evolve s T.flatten (fun j => reserves s a k j (N-a-T.flatten.length) E) *
    scriptFee s q z ds a T

def acceptsScripts (q z n s : ℕ) (E : ℕ → ℕ → ℚ) (P : Ask) :=
  ∀ N≤n,∀ a≤N,∀ k≤a,∀ m,∀ D : Finset Template,(∀ T∈D,script s q z (holesFor m) a T) →
    (∑ T∈D,((N-a).descFactorial T.flatten.length:ℚ) * tagScore s q z N a k (holesFor m) E T)
      ≤ P N a k m

theorem tagScoreEq (h : Wide.Repair.schedule s q z (holesFor m) A Y) (N k : ℕ) (E : ℕ → ℕ → ℚ) :
    tender q z s N k A m E Y=tagScore s q z N A.card k (holesFor m) E (tags Y) := by
  rw [tender,if_pos h,tagScore,reserveEq _ _ _ _ _ h.distinct.1,(stripSchedule h).2]

theorem tagScorePositive (h : ∀ k l,0≤E k l) (e : Wide.Repair.schedule s q z ds A Y) (N k : ℕ) :
    0 ≤ tagScore s q z N A.card k ds E (tags Y) := by
  unfold tagScore
  rw [←(stripSchedule e).2,←reserveEq s A.card k N E e.distinct.1]
  apply mul_nonneg _ (quoteZero _ _ _ _ _)
  apply sum_nonneg
  intro L _
  apply mul_nonneg (dutiesNN _ _ _)
  apply sum_nonneg
  intro t _
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg (rentalNN _) _) (h _ _))

theorem stackScripts (h : ∀ k l,0≤E k l) (a : A ⊆ U)
    (D : Finset (Wide.Repair.Offer (Fin n))) (T : Template)
    (ok : ∀ Y∈D,tags Y=T ∧ marksOf Y⊆U ∧ Wide.Repair.schedule s q z (holesFor m) A Y)
    (someY : ∃ Y,tags Y=T ∧ Wide.Repair.schedule s q z (holesFor m) A Y) :
    (∑ Y∈D,tender q z s U.card k A m E Y) ≤
      ((U.card-A.card).descFactorial T.flatten.length:ℚ) * tagScore s q z U.card A.card k (holesFor m) E T := by
  obtain ⟨Y,rfl,y⟩ := someY
  have c := nameCount U A a D (tags Y) (by
    intro Z v
    obtain ⟨p,u,w⟩ := ok Z v
    exact ⟨p,u,w.distinct⟩)
  have eq (Z) (v : Z∈D) :
      tender q z s U.card k A m E Z=tagScore s q z U.card A.card k (holesFor m) E (tags Y) := by
    rw [tagScoreEq (ok Z v).2.2,(ok Z v).1]
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr c) (tagScorePositive h y _ _)

theorem scripted (h : ∀ k l,0≤E k l) (p : acceptsScripts q z n s E P) : acceptsAsks q z n s E P := by
  intro U A a k l m D u
  let R := D.filter (fun Y => Wide.Repair.schedule s q z (holesFor m) A Y)
  have eq : (∑ Y∈D,tender q z s U.card k A m E Y) =
      ∑ Y∈R,tender q z s U.card k A m E Y := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro Y v j
    exact if_neg (fun w => j (mem_filter.mpr ⟨v,w⟩))
  rw [eq,←sum_fiberwise_of_maps_to (show ∀ Y∈R,tags Y∈R.image tags from fun Y e => mem_image_of_mem _ e)]
  refine le_trans ?_ (p U.card (by simpa using card_le_univ U) _ (card_le_card a) _ l m (R.image tags) ?_)
  · apply sum_le_sum
    intro T t
    obtain ⟨Y,v,rfl⟩ := mem_image.mp t
    refine stackScripts h a _ _ ?_ ⟨Y,rfl,(mem_filter.mp v).2⟩
    intro Z z
    obtain ⟨y,e⟩ := mem_filter.mp z
    exact ⟨e,u _ (mem_filter.mp y).1,(mem_filter.mp y).2⟩
  intro T t
  obtain ⟨Y,v,rfl⟩ := mem_image.mp t
  exact (stripSchedule (mem_filter.mp v).2).1
#print axioms scripted
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

