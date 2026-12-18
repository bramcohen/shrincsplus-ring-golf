import Uniform2754ChainRepairPhysicalChosen
import Uniform2754ChainRepairPhysicalAdaptive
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
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies}
    {x : Fin n → Seed} {b : Bonus n}

def strictRows (g q f : ℕ) (m : Masks) (Y : ℕ → Finset (Fin n))
    (X : Tracks n) (z : Lanes n) (M : Policies) : List ℕ → Atlas (Fin n) → Prop
  | [],[] => True
  | d::ds,x::xs =>
    let h := demand (backward g m X z ds xs)
    strict (M d h) g q f d (m d) (Y d) x ∧ strictRows g q f m Y X z M ds xs
  | _,_ => False

theorem focused (p : Choose (Fin n)) (g : ℕ) (M : Policies) (X : Tracks n) (z : Lanes n)
    (dates : calendar s bs)
    (choice : ∀ d∈bs,∀ xs,p d xs=M d (demand (backward g (Wide.Repair.missing a w R) X z
      (bs.filter fun i => decide (d < i)) xs)))
    (hq : n≤q) (vr : Wave.valid q f)
    (e : ∀ d∈bs,∀ j : Fin 4, Joined (paths a) (45-(d+j.val)) (d+j.val+1) (Sibling w (d+j.val)) ∨
      covered w a R (d+j.val)) :
    Pays (fun xs => Wide.Repair.Hybrid.possible p g q f a w R bs xs ∧
      strictRows g q f (Wide.Repair.missing a w R) (Wide.busy a w) X z M bs xs)
      (atlasPrice a w R bs) := by
  induction bs generalizing s with
  | nil => exact single [] ⟨trivial,trivial⟩ rfl
  | cons d ds ih =>
    obtain ⟨before,_⟩ := List.pairwise_cons.mp (ascending dates).1
    obtain ⟨rfl,stop,next⟩ := dates
    have same : ((d::ds).filter fun i => decide (d < i))=ds := by
      simp only [List.filter_cons,lt_self_iff_false,decide_false,Bool.false_eq_true,if_false]
      exact List.filter_eq_self.mpr (fun i hi => decide_eq_true (before i hi))
    have tail : ∀ i∈ds,∀ xs,p i xs=M i (demand (backward g (Wide.Repair.missing a w R) X z
        (ds.filter fun j => decide (i < j)) xs)) := by
      intro i hi xs
      rw [choice i (List.mem_cons_of_mem _ hi)]
      simp [not_lt.mpr (before i hi).le]
    have pay := ih next tail (fun i hi => e i (List.mem_cons_of_mem _ hi))
    have prev (xs : Atlas (Fin n)) (_ : Wide.Repair.Hybrid.possible p g q f a w R ds xs ∧
        strictRows g q f (Wide.Repair.missing a w R) (Wide.busy a w) X z M ds xs) :=
      narrowBlock (p d xs) g stop (by simpa using hq : Fintype.card (Fin n)≤q) vr (e d List.mem_cons_self)
    refine combine pay prev (fun xs x => x::xs) ?_ ?_
    · rintro ⟨i,x⟩ ⟨j,y⟩ eq
      simp at eq
      rcases eq with ⟨rfl,rfl⟩
      rfl
    intro xs x m u
    refine ⟨⟨⟨u.1,m.1⟩,⟨?_,m.2⟩⟩,by rw [atlasPrice,mul_comm]⟩
    have j := u.2
    rw [choice d List.mem_cons_self,same] at j
    exact j

#print axioms focused
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

