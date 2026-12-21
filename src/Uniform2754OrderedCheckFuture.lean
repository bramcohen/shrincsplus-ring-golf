import Uniform2754OrderedParticipants
import Uniform2754OrderedSameFrom
import Uniform2754OrderedGuardedMean
import Uniform2754OrderedContinuing
import Uniform2754ChainRepairPhysicalProductRanks
import Uniform2754OrderedGuardedWeight
import Alias29PinAllSeparate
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

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies} {u : Archive n}
    {x : Fin n → Seed} {b : Bonus n}

namespace Offers

section
variable {H : Fin n → Bool} {P : Fin n → Contacts.Path} {l : Rows (Fin n)}
    {ranks : DrawRanks n} {pick : Fin 4 → Fin n}

def pathCheck (s : ℕ) (w : Contacts.Path) (P : Fin n → Contacts.Path) (v : DrawRanks n) :=
  (∀ b, s ≤ b → b < 44 → Joined (paths P) (45-b) (b+1) (Sibling w b) ∨
    covered w P (symbols v) b) ∧
    Guard (fun i => endAt (P i) (column (v.2 i))) (endAt w (column v.1))

theorem checkedEvent (dates : calendar s bs) (before : s ≤ 36)
    (hot : ∀ i,H i=live (play (x i)) (goal B t) s)
    (check : pathCheck s (goal B t) (play ∘ x) v) :
    allEvent univ s B q f bs H (v,t,x) := by
  obtain ⟨l,rows⟩ := visitRows (fun i => check.1 (36+i.val) (by omega) (by omega))
  choose pick guard using (Contacts.Masks.splitGuard _ _).mp check.2
  let T := participating (goal B t) (play ∘ x) l pick
  let K := central (play ∘ x) (goal B t) 36 T
  let team : Teams n := ⟨(T,K),filter_subset _ _⟩
  refine ⟨team,mem_univ _,?_,hot,?_,rfl,l,pick,participantFinish rows guard⟩
  · intro b hb d
    have lo := (ascending dates).2 b hb
    have hi := tiny dates b hb
    exact check.1 _ (by omega) (by omega)
  intro i
  change i∈central (play ∘ x) (goal B t) 36 T ↔ live (play (x i)) (goal B t) 36=true
  have eq : live (play (x i)) (goal B t) 36=true ↔
      (play (x i)).site 36=(goal B t).site 36 := Reentry.sameCenter _ _ _ 0
  rw [central,mem_filter]
  exact ⟨fun h => eq.mpr h.2,fun h => ⟨participantLive (P:=play ∘ x) (l:=l) (pick:=pick) i h,eq.mp h⟩⟩
#print axioms checkedEvent
end

section
variable {H : Fin n → Bool} {P : Fin n → Contacts.Path} {l : Rows (Fin n)}
    {ranks : DrawRanks n} {pick : Fin 4 → Fin n}

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing
variable {A : Fin n → Contacts.Path} {W : Contacts.Path} {i j : ℕ}

theorem coveredFrom (eq : ∀ k,SameFrom s (P k) (A k)) (target : SameFrom s w W)
    (lo : s ≤ i) (hi : i<44) (h : covered w P (symbols v) i) :
    covered W A (symbols v) i := by
  rw [directSends] at h ⊢
  obtain ⟨k,send⟩ := h
  refine ⟨k,?_⟩
  rw [sends_eq,←target.sibling lo (by omega),←(eq k).site (i+1) (by omega) (by omega),
    ←(eq k).site i lo (by omega),←(eq k).dir i lo (by omega)]
  exact (sends_eq ..).mp send

theorem refreshSymbols (v : DrawRanks n) (b : Bonus n) : symbols (refresh v b)=symbols v := by
  simp only [symbols,refresh,setTag,Equiv.apply_symm_apply]

theorem physicalCheck (h : B≤44)
    (check : checkFrom s (goal B t) (play ∘ x) (symbols v) b.1 b.2) :
    pathCheck s (goal B (Coins.shift b t)) (play ∘ shifts b x) (refresh v b) := by
  have target := fromSwitch (s:=s) (switchedGoal t b.1 h)
  have eq (k) := fromSwitch (s:=s) (switchedSeed (x k) (b.2 k))
  constructor
  · intro i lo hi
    rw [refreshSymbols]
    rcases check.1 i lo hi with join|send
    · left
      change Joined _ _ _ (Sibling (goal B (swapEnds t (fstBits b.1))) i)
      rw [←target.sibling lo (by omega)]
      exact joinedFrom eq (by omega) (by omega) _ join
    exact Or.inr (coveredFrom eq target lo hi send)
  have guardEq (k : Fin n) :
      endAt ((play ∘ shifts b x) k) (column ((refresh v b).2 k)) =
        realize ((play (x k)).site 44) (b.2 k) :=
    (switchedSeed (x k) (b.2 k)).at44 (v.2 k)
  have targetEq : endAt (goal B (Coins.shift b t)) (column (refresh v b).1) =
      realize ((goal B t).site 44) b.1 := (switchedGoal t b.1 h).at44 v.1
  simp only [guardEq,targetEq]
  exact check.2
#print axioms physicalCheck
end

section
variable {H : Fin n → Bool} {P : Fin n → Contacts.Path} {l : Rows (Fin n)}
    {ranks : DrawRanks n} {pick : Fin 4 → Fin n}

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing
variable {A : Fin n → Contacts.Path} {W : Contacts.Path} {i j : ℕ}

theorem refreshMean (ok : ∀ i,stable (S i)) (F : Round n → Prop) :
    guardedMean t S F =
      avg (fun b : Bonus n => avg (fun v =>
        ∑ x ∈ Fintype.piFinset S, Contacts.Masks.ind
          (F (refresh v b,Coins.shift b t,shifts b x)))) := by
  unfold guardedMean
  rw [renewed ok]
  simp only [wholeMean,flip,Coins.shift,taps_swap,avgConst]

theorem futureMean (P : Fin n → Contacts.Path) (w : Contacts.Path) (s : ℕ) :
    avg (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.future s w P) =
      avg (fun b : Bonus n => avg (fun v =>
        Contacts.Masks.ind (checkFrom s w P (symbols v) b.1 b.2))) := by
  rw [←averageRanks,avgSwap (fun b : Bonus n => fun v =>
    Contacts.Masks.ind (checkFrom s w P (symbols v) b.1 b.2))]
  congr 1
  funext v
  rw [avgProd]
  exact avgSwap (fun c => fun b => Contacts.Masks.ind (checkFrom s w P (symbols v) b c))

theorem seedMean (S : Fin n → Finset Seed) (w : Contacts.Path) (s : ℕ) :
    (∑ x ∈ Fintype.piFinset S,avg (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.future s w (play ∘ x))) =
      avg (fun b : Bonus n => avg (fun v =>
        ∑ x ∈ Fintype.piFinset S, Contacts.Masks.ind
          (checkFrom s w (play ∘ x) (symbols v) b.1 b.2))) := by
  simp only [futureMean,sumAvg8]
#print axioms refreshMean
#print axioms seedMean
end

section
variable {H : Fin n → Bool} {P : Fin n → Contacts.Path} {l : Rows (Fin n)}
    {ranks : DrawRanks n} {pick : Fin 4 → Fin n}

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing
variable {A : Fin n → Contacts.Path} {W : Contacts.Path} {i j : ℕ}

def seedAverage (s : ℕ) (w : Contacts.Path) (S : Fin n → Finset Seed) :=
  (∑ x ∈ Fintype.piFinset S,avg (Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.future s w (play ∘ x))) / (Fintype.piFinset S).card

theorem paidSeeds (h : B ≤ 44) (dates : calendar s bs) (before : s ≤ 36)
    (ok : ∀ i,stable (S i)) (hot : ∀ i,∀ y∈S i,H i=live (play y) (goal B t) s) :
    seedAverage s (goal B t) S ≤ guardedAverage t S (allEvent univ s B q f bs H) := by
  unfold seedAverage guardedAverage
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [seedMean,refreshMean ok]
  refine avgMono fun b => avgMono fun v => sum_le_sum fun x hx => ?_
  have liveAt (i : Fin n) : H i=live (play (shifts b x i)) (goal B (Coins.shift b t)) s :=
    (hot i _ (Fintype.mem_piFinset.mp hx i)).trans
      (mirrorLive before (sameSeed (x i) (fstBits (b.2 i))) (sameGoal t (fstBits b.1) h)).symm
  unfold Contacts.Masks.ind
  split
  next check =>
    rw [if_pos (checkedEvent dates before liveAt (physicalCheck h check))]
  split <;> norm_num
#print axioms paidSeeds
end

end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
