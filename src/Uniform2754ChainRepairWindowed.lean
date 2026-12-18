import Uniform2754ChainRepairTransfer
import Uniform2754ChainRepairPostBill
import Uniform2754ChainRepairOutside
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
variable {K T : Finset (Fin n)} {v : DrawRanks n} {t : Tape} {b : Aux} {c : Fin n → Aux}
    {S : Fin n → Finset Seed}
def selectedSeeds (w : Contacts.Path) (S : Fin n → Finset Seed) (T K : Finset (Fin n)) (i : ↥T) :=
  (S i.val).filter fun x => ((play x).site 36=w.site 36 ↔ i.val∈K)
def terminalTrial (B : ℕ) (T K : Finset (Fin n)) (v : DrawRanks n) (t : Tape)
    (b : Aux) (x : Fin n → Seed) (c : Fin n → Aux) :=
  ends (goal B (shift (b,c) t)) (refresh v (b,c)) T K (shifts (b,c) x)
def localTrials (S : Fin n → Finset Seed) (B : ℕ) (T K : Finset (Fin n)) (v : DrawRanks n) (t : Tape) (b : Aux) :=
  ((Fintype.piFinset S) ×ˢ (univ:Finset (Fin n → Aux))).filter
    fun z => terminalTrial B T K v t b z.1 z.2

theorem insertSeed {x : Fin n → Seed} (h : B≤44) (p : x∈Fintype.piFinset S)
    (e : terminalTrial B T K v t b x c) :
    narrow T x c ∈ Post.space play (goal B t) (selectedSeeds (goal B t) S T K) (ordinaryRanks v T) b := by
  obtain ⟨k,l,f,u⟩ := e
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,?_⟩
  · intro i
    refine mem_product.mpr ⟨mem_filter.mpr ⟨Fintype.mem_piFinset.mp p i.val,?_⟩,mem_univ _⟩
    have mw := (sameGoal t (fstBits b) h).1 36 (by decide)
    have ma := (sameSeed (x i.val) (fstBits (c i.val))).1 36 (by decide)
    rw [k,central,mem_filter,and_iff_right i.property]
    exact iff_of_eq (congrArg₂ Eq ma.symm mw.symm)
  exact transfer (v:=v) (x:=x) (t:=t) (b:=(b,c)) h u

theorem localBound (h : B≤44) :
    (localTrials S B T K v t b).card ≤
    (Post.space play (goal B t) (selectedSeeds (goal B t) S T K) (ordinaryRanks v T) b).card *
      (∏ i : ↥(Tᶜ),(S i.val).card) * Fintype.card Aux ^ Fintype.card ↥(Tᶜ) := by
  refine restricted ?_
  intro z m
  obtain ⟨u,e⟩ := mem_filter.mp m
  exact ⟨(mem_product.mp u).1,insertSeed h (mem_product.mp u).1 e⟩
#print axioms localBound
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

