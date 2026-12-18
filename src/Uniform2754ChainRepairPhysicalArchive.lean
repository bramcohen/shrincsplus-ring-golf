import Uniform2754ChainRepairPhysicalMirror
import Uniform2754ChainRepairPhysicalConserve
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
open PhysicalRanks Paired Wide.Repair.Hybrid

structure Archive (n : ℕ) where
  tracks : Tracks n
  masks : Masks
  rows : Atlas (Fin n)

def truncate (X : Tracks n) (m : Masks) (bs : List ℕ) (us : Atlas (Fin n)) : Archive n :=
  ⟨fun i b => if b∈bs then X i b else .dark,fun b => if b∈bs then m b else [],us⟩

def rateAt (m : Masks) : List ℕ → Atlas (Fin n) → ℚ
  | [],[] => 1
  | b::bs,x::xs => chargeList b (m b) x * rateAt m bs xs
  | _,_ => 0

def Archive.rate (bs : List ℕ) (u : Archive n) := rateAt u.masks bs u.rows
def Archive.orders (g : ℕ) (c : Fin n → Account) (bs : List ℕ) (u : Archive n) :=
  acts g c u.masks u.tracks bs u.rows

def Archive.slice (B : ℕ) (t : Tape) (s g : ℕ) (S : Fin n → Finset Seed)
    (c : Fin n → Account) (bs : List ℕ) (u : Archive n) :=
  restrict (goal B t) s S (u.orders g c bs)

def Archive.price (S : Fin n → Finset Seed) (c : Fin n → Account) (s g : ℕ)
    (bs : List ℕ) (T K : Finset (Fin n)) (E : ℕ → ℕ → ℚ) (u : Archive n) :=
  ledger (fun i => (S i).card) c s g u.masks u.tracks bs u.rows T K E

variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {p : Choose (Fin n)}

theorem rateMatch (us : Atlas (Fin n))
    (eq : ∀ b∈bs,m b=Wide.Repair.missing a w R b) :
    rateAt m bs us=atlasPrice a w R bs us := by
  induction bs generalizing us with
  | nil => cases us <;> rfl
  | cons b bs ih =>
    cases us with
    | nil => rfl
    | cons y ys =>
      rw [rateAt,atlasPrice,eq b List.mem_cons_self,
        ih ys (fun i h => eq i (List.mem_cons_of_mem _ h))]

theorem project (us : Atlas (Fin n)) (z : Lanes n)
    (same : ∀ b∈bs,m b=m' b ∧ ∀ i,X i b=Y i b) :
    (∀ i d,script g i m (X i) d bs us=script g i m' (Y i) d bs us) ∧
      backward g m X z bs us=backward g m' Y z bs us ∧
      (compatible g m X z bs us ↔ compatible g m' Y z bs us) := by
  induction bs generalizing us with
  | nil => cases us <;> exact ⟨fun _ _ => rfl,rfl,Iff.rfl⟩
  | cons b bs ih =>
    cases us with
    | nil => exact ⟨fun _ _ => rfl,rfl,Iff.rfl⟩
    | cons y ys =>
      obtain ⟨first,tail,ok⟩ := ih ys (fun i h => same i (List.mem_cons_of_mem _ h))
      obtain ⟨k,l⟩ := same b List.mem_cons_self
      have e : ops g m X b y=ops g m' Y b y := by
        funext i
        simp only [ops,k,l]
      refine ⟨fun i d => ?_,?_,?_⟩
      · simp only [script,k,l,first]
      · rw [backward,backward,e,tail]
      · rw [compatible,compatible,e,tail,ok]
#print axioms project
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

