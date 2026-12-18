import Uniform2754ChainRepairGapPacket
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


namespace Forest
open Paired
variable {b c : ℕ} {g h : Fin n → Status} {T : Finset (Fin n)}
def ageCohort (b : ℕ) (g : Fin n → Status) (e : ℕ) :=
  univ.filter fun i => ageAt b (g i)=e
def star (b : ℕ) (g : Fin n → Status) (e : ℕ) :=
  (ageCohort b g e).filter fun i => badge (g i)=4

theorem oneStar (p : Restrict b g) (e : ℕ) (he : e<4) : (star b g e).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha f hf
  have qa := (mem_filter.mp (mem_filter.mp ha).1).2
  have qf := (mem_filter.mp (mem_filter.mp hf).1).2
  have za := (mem_filter.mp ha).2
  have zf := (mem_filter.mp hf).2
  exact p.2 a f (qa.trans_lt he) (qa.trans qf.symm) (by omega) (za.trans zf.symm)

theorem tierOlder {g : Status} (p : Paired.Legal b g) (q : g.live=false) :
    (4<tier b c g → (ageAt b g=1 ∨ ageAt b g=2) ∧ badge g=4) ∧
    (2<tier b c g → 4<tier b c g ∨ (c=0 ∧ ageAt b g=3 ∧ badge g=4)) ∧
    (1<tier b c g → ageAt b g=1 ∨ ageAt b g=2 ∨ (c<2 ∧ ageAt b g=3)) := by
  cases g with
  | centered => contradiction
  | pending => simp [tier]
  | released a i rad m =>
    simp only [tier,badge,ageAt,Paired.Legal] at *
    split_ifs <;> omega

def recent (b c : ℕ) (g : Fin n → Status) (r : ℕ) :=
  min n (r + (ageCohort b g 1).card + (ageCohort b g 2).card +
    (if c<2 then (ageCohort b g 3).card else 0))
def high (b c : ℕ) (g : Fin n → Status) (r : ℕ) :=
  min (recent b c g r) (min 1 r + (star b g 1).card + (star b g 2).card)
def mid (b c : ℕ) (g : Fin n → Status) (r : ℕ) :=
  min (recent b c g r-high b c g r) (if c=0 then (star b g 3).card else 0)

structure Change (b c : ℕ) (g h : Fin n → Status) (T : Finset (Fin n)) : Prop where
  legal : Restrict b g
  quiet : ∀ i,i∉T → h i=g i ∧ (g i).live=false
  once : ∀ a∈T,∀ i∈T,2<tier b c (h a) → 2<tier b c (h i) → a=i

theorem Change.all (q : Change b c g h T) :
    (univ.filter fun a => 1<tier b c (h a)).card ≤ recent b c g T.card := by
  let Z := if c<2 then ageCohort b g 3 else ∅
  apply le_min
  · simpa using card_le_univ (univ.filter fun a => 1<tier b c (h a))
  have sub : (univ.filter fun a => 1<tier b c (h a)) ⊆
      T ∪ ageCohort b g 1 ∪ ageCohort b g 2 ∪ Z := by
    intro a m
    by_cases e : a∈T
    · simp [e]
    obtain ⟨s,d⟩ := q.quiet a e
    have v := (tierOlder (c:=c) (q.legal.1 a) d).2.2 (by rw [←s];exact (mem_filter.mp m).2)
    simp only [Z,ageCohort,mem_union,mem_filter,mem_univ,true_and]
    rcases v with l|l|⟨t,l⟩ <;> simp [*]
  have u (i k : Finset (Fin n)) := card_union_le i k
  refine (card_le_card sub).trans ?_
  rw [show (if c<2 then (ageCohort b g 3).card else 0)=Z.card by unfold Z;split <;> simp]
  exact (u _ _).trans (Nat.add_le_add_right ((u _ _).trans
    (Nat.add_le_add_right (u _ _) _)) _)
#print axioms Change.all
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

