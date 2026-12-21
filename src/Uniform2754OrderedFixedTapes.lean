import Uniform2754OrderedCarrierPool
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

variable {τ : Tape}

variable {G d : ℕ} {y : Seed}

def occupiedBits (s r : ℕ) :=
  univ.image (fun b : Fin r => (⟨45-(s+b.val),by omega⟩ : Fin 46))

theorem occupiedBitsCount {r : ℕ} (h : s+r ≤ 46) : (occupiedBits s r).card=r := by
  unfold occupiedBits
  rw [card_image_of_injective,card_univ,Fintype.card_fin]
  intro b c eq
  have v : 45-(s+b.val)=45-(s+c.val) := congrArg Fin.val eq
  exact Fin.ext (by omega)

def fixedTapes (s r : ℕ) (choice : ℕ → Bool) :=
  Fintype.piFinset fun i : Fin 46 =>
    if i ∉ occupiedBits s r then univ else {choice (45-i.val-s)}

theorem fixedTapesCount {r : ℕ} (h : s+r ≤ 46) (choice : ℕ → Bool) :
    (fixedTapes s r choice).card = 2^(46-r) := by
  unfold fixedTapes
  rw [Fintype.card_piFinset]
  have eq (i : Fin 46) :
      (if i ∉ occupiedBits s r then univ else {choice (45-i.val-s)}).card =
        if i ∉ occupiedBits s r then 2 else 1 := by
    split <;> simp
  simp only [eq,←prod_filter,prod_const]
  have free : univ.filter (fun i => i ∉ occupiedBits s r) = (occupiedBits s r)ᶜ := by
    ext
    simp
  rw [free,card_compl,occupiedBitsCount h,Fintype.card_fin]

theorem written {r : ℕ} (h : s+r ≤ 46) (choice : ℕ → Bool) (t : Tape) :
    t ∈ fixedTapes s r choice ↔ ∀ b < r,bitAt t (s+b)=choice b := by
  rw [fixedTapes,Fintype.mem_piFinset]
  constructor
  · intro mem b hb
    have used : (⟨45-(s+b),by omega⟩ : Fin 46) ∈ occupiedBits s r :=
      mem_image.mpr ⟨⟨b,hb⟩,mem_univ _,rfl⟩
    have eq := mem ⟨45-(s+b),by omega⟩
    rw [if_neg (not_not.mpr used),mem_singleton] at eq
    simpa only [bitAt,show 45-(45-(s+b))-s=b by omega] using eq
  intro bits i
  split
  · exact mem_univ _
  next used =>
    obtain ⟨b,_,rfl⟩ := mem_image.mp (not_not.mp used)
    rw [mem_singleton]
    simpa only [bitAt,show 45-(45-(s+b.val))-s=b.val by omega] using bits b.val b.isLt

#print axioms fixedTapesCount
#print axioms written
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
