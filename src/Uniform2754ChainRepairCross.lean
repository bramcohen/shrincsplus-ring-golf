import Uniform2754ChainRepairLayers
import Uniform2754ChainRepairSections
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
variable {A : Finset (Fin n)} {a : Fin n → Contacts.Path} {v : DrawRanks n} {r : Fin n → Run}
    {q z : ℕ} {Y : Wide.Repair.Offer (Fin n)}

def gate (w : Contacts.Path) (s : ℕ) (A : Finset (Fin n)) (Y : Wide.Repair.Offer (Fin n))
    (r : Fin n → Run) (i : Fin n) (x : Seed) :=
   (i∈A → Models (play x) w s (r i)) ∧ ∀ t,(i,t)∈Y.flatten → t.keeps s (play x) w

def menu (q z s : ℕ) (v : DrawRanks n) (A : Finset (Fin n)) (Y : Wide.Repair.Offer (Fin n)) :=
  (traces A).filter fun r => Wide.Repair.schedule s q z (holes s v A r) A Y

theorem classifyBlock {x : Fin n → Seed} (u : block q z s v (play ∘ x) w A Y) :
    ∃ r∈menu q z s v A Y,(∀ i,gate w s A Y r i (x i)) ∧
    central (play ∘ x) w s A=first r ∧ central (play ∘ x) w (s+4) A=final r := by
  obtain ⟨r,p,m⟩ := models4 u.direct
  have h := u.selected
  rw [holes_eq m] at h
  exact ⟨r,mem_filter.mpr ⟨p,h⟩,fun i => ⟨m i,u.marked i⟩,keysets p m⟩

def ends (w : Contacts.Path) (v : DrawRanks n) (T : Finset (Fin n)) (K : Finset (Fin n))
    (x : Fin n → Seed) :=
  K=central (play ∘ x) w 36 T ∧ ∃ l f, Finish w (play ∘ x) v T l f

def tailCount (q z : ℕ) (w : Contacts.Path) (v : DrawRanks n) (S : Fin n → Finset Seed)
    (c : Roles n) (K : Option (Finset (Fin n))) :=
  ∑ r∈(menu q z 32 v c.D c.ys.2).filter (fun r => ∀ k,K=some k → k=first r),
    jointCount (sieve S (gate w 32 c.D c.ys.2 r)) (ends w v c.T (final r))

theorem tailPrice (q z : ℕ) (w : Contacts.Path) (v : DrawRanks n) (S : Fin n → Finset Seed)
    (c : Roles n) (K : Option (Finset (Fin n))) :
    jointCount S (fun x => (∀ k,K=some k → k=central (play ∘ x) w 32 c.D) ∧
      block q z 32 v (play ∘ x) w c.D c.ys.2 ∧
      ends w v c.T (central (play ∘ x) w 36 c.D) x) ≤ tailCount q z w v S c K := by
  unfold tailCount
  refine splitCount S _ _ (gate w 32 c.D c.ys.2) (fun r => ends w v c.T (final r)) ?_
  rintro x ⟨k,h,e⟩
  obtain ⟨r,m,g,f,l⟩ := classifyBlock h
  exact ⟨r,mem_filter.mpr ⟨m,fun j p => (k j p).trans f⟩,g,by rw [←l]; exact e⟩
#print axioms tailPrice
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

