import Uniform2754ChainRepairDescent
import Uniform2754ChainRepairScore
import Uniform2754ChainRepairOffered
import Uniform2754ChainRepairStack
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

variable {q z : ℕ} {E O H : ℕ → ℕ → ℚ} {P : Ask} {G : Supply}

def settleTail (s N a k : ℕ) (E : ℕ → ℕ → ℚ) : TicketTail :=
  fun j l => ((N-a).descFactorial j:ℚ) * reserves s a k l (N-a-j) E

def askCost (s q z : ℕ) (E : ℕ → ℕ → ℚ) : Ask := fun N a k m =>
  descend s q z (settleTail s N a k E) (holesFor m) a 0 0

def numerical (q z n s : ℕ) (E : ℕ → ℕ → ℚ) (P : Ask) :=
  ∀ N≤n,∀ a≤N,∀ k≤a,∀ m, askCost s q z E N a k m ≤ P N a k m

theorem represent (s q z N a k : ℕ) (E : ℕ → ℕ → ℚ) (ds : List (Fin 4)) (T : Template) :
    ((N-a).descFactorial T.flatten.length:ℚ) * tagScore s q z N a k ds E T =
      valued s q z (settleTail s N a k E) ds a 0 0 T := by
  simp only [tagScore,valued,settleTail,Nat.zero_add,evolveScale]
  ring

theorem budgeted (p : ∀ k l,0≤E k l) (h : numerical q z n s E P) : acceptsScripts q z n s E P := by
  intro N w a u k v m D t
  simp only [represent]
  refine (scriptUpper s q z (settleTail s N a k E) (holesFor m) a D ?_ t).trans (h N w a u k v m)
  intro j l
  apply mul_nonneg (Nat.cast_nonneg _)
  apply sum_nonneg
  exact fun r _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg (rentalNN _) _) (p _ _))

structure BlockBook (q z n s : ℕ) (E O : ℕ → ℕ → ℚ) (P : Ask) (G : Supply) : Prop where
  positive : ∀ k l,0≤E k l
  asks : numerical q z n s E P
  ranks : acceptsRuns n s P G
  total : acceptTotals n G O

theorem BlockBook.bound (h : BlockBook q z n s E O P G) : fixed q z n s E O :=
  singleBlock (fun i j _ => h.positive i j) (scripted h.positive (budgeted h.positive h.asks))
    h.ranks h.total

theorem receipt28 {F : Ask} {J : Supply} {C : ℕ → ℚ}
    (m : correct n E) (f : BlockBook q z n 32 E O P G) (g : BlockBook q z n 28 O H F J)
    (c : ∀ i≤n,allocate H i≤C i * i.factorial) : Plan.repairedCeiling q z n k 28 C :=
  stack28 m f.bound g.bound c

theorem receipt32 {C : ℕ → ℚ}
    (m : correct n E) (f : BlockBook q z n 32 E O P G)
    (c : ∀ i≤n,allocate O i≤C i * i.factorial) : Plan.repairedCeiling q z n k 32 C :=
  stack32 m f.bound c
#print axioms receipt28
#print axioms receipt32
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

