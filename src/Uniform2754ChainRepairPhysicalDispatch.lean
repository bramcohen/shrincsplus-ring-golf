import Uniform2754ChainRepairPhysicalCalendar
import Uniform2754ChainRepairPhysicalWhole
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
variable {bs : List ℕ} {p : Choose (Fin n)} {q z r : ℕ} {us : Atlas (Fin n)}
    {c : Fin n → Account} {X : Fin n → ℕ → Run} {a : Fin n → Contacts.Path}
    {R : Ranks (Fin n)}

def acts (r : ℕ) (c : Fin n → Account) (m : ℕ → List (Fin 4)) (X : Fin n → ℕ → Run)
    (bs : List ℕ) (us : Atlas (Fin n)) : Fin n → List Act :=
  fun i => script r i m (X i) (c i) bs us

def staged (w : Contacts.Path) (s : ℕ) (c : Fin n → Account)
    (a : Fin n → Contacts.Path) (g : Fin n → List Act) :=
  ∀ i, program s (c i) (g i) ∧ reads (a i) w s (g i) ∧
    (process s (c i) (g i)).hot=live (a i) w 36

theorem tiny (dates : calendar s bs) : ∀ b∈bs,b+4≤36 := by
  induction bs generalizing s with
  | nil => simp
  | cons b bs ih =>
    rw [calendar] at dates
    exact List.forall_mem_cons.mpr ⟨by have := dates.1;have := dates.2.1;omega,ih dates.2.2⟩

theorem dispatch (dates : calendar s bs) (p : Choose (Fin n)) (r : ℕ)
    (hq : n ≤ q) (v : Wave.valid q z)
    (e : ∀ b∈bs,∀ d : Fin 4, Joined (paths a) (45-(b+d.val)) (b+d.val+1) (Sibling w (b+d.val)) ∨
      covered w a R (b+d.val))
    (start : ∀ i,(c i).hot=live (a i) w s) :
    ∃ X : Fin n → ℕ → Run, (∀ i b,Models (a i) w b (X i b)) ∧
      Pays (fun us => Wide.Repair.Hybrid.possible p r q z a w R bs us ∧
        staged w s c a (acts r c (Wide.Repair.missing a w R) X bs us))
        (atlasPrice a w R bs) := by
  choose X hx using fun i b => classify (a i) w b
  obtain ⟨U,yes,sum⟩ := Wide.Repair.Hybrid.reverse p r bs (by simpa using hq : Fintype.card (Fin n)≤q)
    v (tiny dates) e
  refine ⟨X,hx,U,?_,sum⟩
  intro us hu
  obtain ⟨k,m⟩ := yes us hu
  exact ⟨⟨k,fun i => compile i (X i) dates k (fun b _ => hx i b) (start i)⟩,m⟩

theorem actual {H : Wide.Repair.Sample (Fin n)} {y : Ticket}
    (dates : calendar s bs) (p : Choose (Fin n)) (r : ℕ)
    (hq : n≤q) (v : Wave.valid q z) (reg : Event.regular k H y)
    (start : ∀ i,(c i).hot=live (Event.path k (H i)) (Event.path k y) s) :
    let a := Event.path k ∘ H
    let w := Event.path k y
    let R := Wide.Repair.ranks H y
    ∃ X : Fin n → ℕ → Run, (∀ i b,Models (a i) w b (X i b)) ∧
      Pays (fun us => Wide.Repair.Hybrid.possible p r q z a w R bs us ∧
        staged w s c a (acts r c (Wide.Repair.missing a w R) X bs us))
        (atlasPrice a w R bs) := by
  refine dispatch dates p r hq v ?_ start
  intro b hb d
  have := tiny dates b hb
  rcases reg.1 (b+d.val) (by omega) with hit|hit
  · exact Or.inl hit
  exact Or.inr (Or.inr hit)

#print axioms actual
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

