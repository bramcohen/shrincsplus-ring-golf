import Uniform2754ChainRepairPhysicalUnionBound
import Uniform2754ChainRepairPass
import Uniform2754ChainRepairRefill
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

def symbols (v : DrawRanks n) : Ranks (Fin n) :=
  (fun i j => (splitRanks (v.2 j)).1 i,(splitRanks v.1).1)

def qualifies (s B q f : ℕ) (bs : List ℕ) (T K : Finset (Fin n)) (h : Fin n → Bool)
    (v : DrawRanks n) (t : Tape) (x : Fin n → Seed) :=
  offered bs q f (symbols v) (play ∘ x) (goal B t) ∧
    (∀ i,h i=live (play (x i)) (goal B t) s) ∧
    (∀ i,i∈K ↔ live (play (x i)) (goal B t) 36=true) ∧
    ends (goal B t) v T K x

theorem preserved (A : Ranks ↥T) (b : Bonus n) (l : s < 36) :
    covered w a (symbols (refresh (switchRanks T v A) b)) s ↔ covered w a (symbols v) s := by
  have x : digit (refresh (switchRanks T v A) b).1 s = digit v.1 s := by
    simp only [refresh,digitsSame]
    exact revisedDigit _ _ l
  have y (i : Fin n) : digit ((refresh (switchRanks T v A) b).2 i) s = digit (v.2 i) s := by
    simp only [refresh,digitsSame,switchRanks]
    split
    · exact revisedDigit _ _ l
    rfl
  unfold covered Direct GoodSend
  apply or_congr_right
  apply exists_congr
  intro i
  apply and_congr Iff.rfl
  change (digit (refresh (switchRanks T v A) b).1 s ≤ digit ((refresh (switchRanks T v A) b).2 i) s)
    ↔ (digit v.1 s ≤ digit (v.2 i) s)
  rw [x,y]

def requests (s B q f : ℕ) (bs : List ℕ) (T K : Finset (Fin n)) (h : Fin n → Bool)
    (v : DrawRanks n) (t : Tape) (A : Ranks ↥T) (b : Bonus n) (x : Fin n → Seed) :=
  qualifies s B q f bs T K h (refresh (switchRanks T v A) b) (Coins.shift b t) (shifts b x)

theorem refreshed (S : Fin n → Finset Seed) (ok : ∀ i,stable (S i))
    (F : DrawRanks n → Tape → (Fin n → Seed) → Prop) (T : Finset (Fin n)) :
    wholeMean S (fun z => Contacts.Masks.ind (F z.1 z.2.1 z.2.2)) =
      avg (fun v => avg (fun t => avg (fun A => avg (fun b : Bonus n =>
        ∑ x∈Fintype.piFinset S,Contacts.Masks.ind
          (F (refresh (switchRanks T v A) b) (Coins.shift b t) (shifts b x)))))) := by
  rw [renewed ok]
  unfold wholeMean
  rw [avgSwap]
  rw [averageEarlier T]
  apply congrArg avg
  funext v
  simp_rw [avgSwap (I:=Bonus n) (J:=Tape)]
  rw [avgSwap]
  apply congrArg avg
  funext t
  rfl

#print axioms preserved
#print axioms refreshed
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

