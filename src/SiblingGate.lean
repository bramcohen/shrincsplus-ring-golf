import SiblingLocal
namespace Short2755.Primary.Trio.Track.Sibling
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank TrioCross
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
open Block
attribute [local instance] records population
attribute [local irreducible] edge lastBit roll token priceOne echo


def send (x : Phys) (v : Path) (s : Index) (w : Word) : Vec := fun d =>
  if row s = 13 ∧ d.val=2 then topDigit s d else grant x v s w d
def leaves (x : Phys) (v : Path) (t : ℕ) :=
  if t=13 then lowPos v%256=wanted x%256 else active x v (t+1)
def ending {q : ℕ} (x : Phys) (B : Fin q → Path) (t : ℕ) :=
  univ.filter fun j => leaves x (B j) t
variable (i : Fin 31) (x : Phys) (B : Helpers i)
theorem endCount (hi : layer i = 0) (t : Fin 14) :
    (ending x B t).card = (pairedLane i x B t).output := by
  unfold ending pairedLane
  by_cases h : t.val=13
  · rw [if_pos h,alignedSet i x hi]
    simp only [leaves,if_pos h]
    rfl
  · simp only [leaves,if_neg h]
    rfl
def grantsAt (s : Index) (w : Column i) :=
  vectorMax (fun j => send x (B j) s (w j))
theorem forcedRanks (hi : layer i=0) (s : Index) (w : Column i) (a : Word) :
    forced i B (fun _ => w) x s a ↔ requirement s a ≤ grantsAt i x B s w := by
  unfold forced
  rw [show TrioCross.U i = 16 by simp [TrioCross.U,hi]]
  obtain ⟨hr,slot,uniq,bound⟩ := atRow s
  constructor
  · intro h d
    simp only [requirement,grantsAt,vectorMax,send,Block.grant]
    by_cases hd : d.val < width 16 (row s)
    · simp only [if_pos hd]
      apply (maximum _ _).mpr
      by_cases z : row s = 13 ∧ d.val=2
      · refine ⟨⟨0,by unfold load; split <;> omega⟩,?_⟩
        rw [if_pos z]
        exact topOK _ _ _
      simp only [if_neg z]
      have u := or_assoc.mpr (h _ hr slot d.val hd z)
      rw [freeTest x B _ _ hd] at u
      rcases u with ⟨j,f⟩|⟨j,t,b⟩
      · exact ⟨j,(powerTest _ _ _ _ _ _ _).mpr (.inl f)⟩
      · exact ⟨j,(powerTest _ _ _ _ _ _ _).mpr (.inr ⟨t,b⟩)⟩
    · rw [if_neg hd];exact Nat.zero_le _
  · intro h r k e d hd z
    have eq := uniq r k e
    subst r
    have u := h ⟨d,by omega⟩
    simp only [requirement,grantsAt,vectorMax,send,Block.grant,if_pos hd,if_neg z] at u
    obtain ⟨j,t⟩ := (maximum _ (digit s a d)).mp u
    apply or_assoc.mp
    rw [freeTest x B _ _ hd]
    rcases (powerTest _ _ _ _ _ _ _).mp t with f|⟨p,b⟩
    · exact .inl ⟨j,f⟩
    · exact .inr ⟨j,p,b⟩

theorem rankValue (hi : layer i=0) (s : Index) (w : Column i) :
    share i x B s w = rankRatio s (grantsAt i x B s w) := by
  simp only [share,umean,forcedRanks i x B hi,Word,Fintype.card_fin,Nat.cast_ofNat,sum_boole]
  rfl

variable (seven : Bool) (t : Fin 14)
theorem localExpansion (hi : layer i=0) (a : Item i x) (z : Shifts 14) :
    localWeight i x seven a z t = ∑ w : Column i, sampleMass i x seven t a *
      effect t (z t) (grantsAt i x (paths i x a) (slotAt t) w) := by
  simp only [localWeight,factor,select,rankValue i x _ hi,sampleMass,prod_div_distrib,
    prod_const,card_univ,Fintype.card_fin,umean,Column,Fintype.card_fun,Word,
    Nat.cast_pow,Nat.cast_ofNat,effect,Finset.sum_div,mul_sum]
  apply sum_congr rfl
  intro j _
  ring
#print axioms localExpansion
#print axioms endCount
end
end Short2755.Primary.Trio.Track.Sibling
