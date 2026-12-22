import Uniform2754ChainThreeBook
import Uniform2754ChainThreeSlots
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 28000
set_option Elab.async false

open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Grant

variable {k : Fin 3} {n : ℕ} {j : Fin 44} {s : Fin 3}

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix (Role)
open Coins.Account Coins.Account.CarrierPaid Coins.Account.CarrierAlign
open Coins.Account.CarrierEvent Coins.Account.CarrierEncode
namespace Project

open Reentry.Partial.Flex.Wide.Repair.Hybrid
open Reentry.Uniform2754.HighSource
open Coins
open Rolling
open CarrierTapePaid CarrierClose CarrierSupply CarrierRolled CarrierAccept


structure Profile (n : ℕ) (j : Fin 44) where
  owner : Fin 64
  lit : Fin (n+1) → Bool
  traces : Fin (n+1) → Trace (alignedStart j)

def profile (j : Fin 44) (k : Fin 3) (b : Bucket (n+1)) (r : Ticket) : Profile n j :=
  ⟨r.1.1,lights j k r b,charts j k r b⟩

variable {hj : j.val ≤ 27} {g : Fin 3 ↪ Fin n} {r : Ticket} {b : Bucket (n+1)} {p : Atom n}

def Profile.pool (v : Profile n j) (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (p : Atom n) := row j s hj g k v.owner p v.lit v.traces

def catalog (j : Fin 44) (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (p : Atom n) :=
  (univ.filter (fun y : Bucket (n+1) × Ticket =>
    feasible j s k p ∧ 0 < fraction j p.1.val p.2 ∧ Holds j s hj g k y.2 y.1 p)).image
      (fun y => profile j k y.1 y.2)

theorem Holds.listed (h : Holds j s hj g k r b p) (hp : 0 < fraction j p.1.val p.2) :
    profile j k b r ∈ catalog j s hj g k p :=
  mem_image.mpr ⟨(b,r),mem_filter.mpr ⟨mem_univ _,h.feasible,hp,h⟩,rfl⟩

theorem Holds.covered (h : Holds j s hj g k r b p)
    {D : Finset (Profile n j)} (m : profile j k b r ∈ D) :
    1 ≤ ∑ l : Fin D.card, (1 : ℚ) * Masks.ind
      (((D.equivFin.symm l).val.pool s hj g k p).contains k (alignedStart j) b r) := by
  let y : ↥D := ⟨_,m⟩
  let i := D.equivFin y
  apply le_trans _ (single_le_sum (s:=univ) _ (mem_univ i))
  · dsimp only [i]
    rw [Equiv.symm_apply_apply]
    have hy : (y.val.pool s hj g k p).contains k (alignedStart j) b r := h.inRow
    simp only [Masks.ind,if_pos hy,one_mul,le_refl]
  · intro l _
    unfold Masks.ind
    split <;> norm_num

structure Menu (n : ℕ) (j : Fin 44) where
  q : ℕ
  f : ℕ
  wave : WaveCap (n+1) q f
  g : ℕ
  policy : Policies
  table : Price
  bins : ∀ d∈datesFrom (alignedStart j), BinBound (n:=n+1) g q f d policy (table d)

variable {i : Fin 25}

def manual (i : Fin 25) (j : Fin 44) (k : Fin 3) (hj : j.val ≤ 27) (s : Fin 3)
    (M : Menu (i.val+4) j) (D : Atom (i.val+4) → Finset (Profile (i.val+4) j))
    (ok : ∀ p, catalog j s hj (roles i) k p ⊆ D p) : Book i j k hj s where
  rows p := (D p).card
  p p l := ((D p).equivFin.symm l).val.pool s hj (roles i) k p
  w _ _ := 1
  positive _ _ := zero_le_one
  cover _ _ _ p _ hp h := h.covered (ok p (h.listed hp))
  valid _ _ := rowValid ..
  q := M.q
  f := M.f
  wave := M.wave
  g := M.g
  policy := M.policy
  table := M.table
  bins := M.bins

#print axioms Holds.listed
#print axioms Holds.covered
#print axioms manual


def totalRows (i : Fin 25) (j : Fin 44) (k : Fin 3) (hj : j.val ≤ 27) (s : Fin 3)
    (M : Menu (i.val+4) j) (D : Atom (i.val+4) → Finset (Profile (i.val+4) j)) :=
  ∑ p : Atom (i.val+4), cost j s hj k p *
    ∑ v ∈ D p, (v.pool s hj (roles i) k p).idlePrice k (alignedStart j) M.table

theorem manualPrice (M : Menu (i.val+4) j)
    (D : Atom (i.val+4) → Finset (Profile (i.val+4) j))
    (ok : ∀ p, catalog j s hj (roles i) k p ⊆ D p) :
    (manual i j k hj s M D ok).price = totalRows i j k hj s M D := by
  simp only [Book.price,manual,one_mul,totalRows]
  apply sum_congr rfl
  intro p _
  congr 1
  rw [←sum_attach (D p)]
  exact Fintype.sum_equiv (D p).equivFin.symm _ _ (fun _ => rfl)

theorem totalRowsBound (M : Menu (i.val+4) j)
    (D : Atom (i.val+4) → Finset (Profile (i.val+4) j))
    (ok : ∀ p, catalog j s hj (roles i) k p ⊆ D p) :
    projectedPrice i j k hj s ≤ totalRows i j k hj s M D := by
  rw [←manualPrice M D ok]
  exact Book.paid _

#print axioms totalRowsBound


/-- Enumerating only distinct reachable profiles suffices. The image is
a specification for grouping, not a proposed way of computing the sum. -/
theorem catalogBound (i : Fin 25) (j : Fin 44) (k : Fin 3) (hj : j.val ≤ 27)
    (s : Fin 3) (M : Menu (i.val+4) j) :
    projectedPrice i j k hj s ≤
      totalRows i j k hj s M (catalog j s hj (roles i) k) :=
  totalRowsBound M _ (fun _ => Subset.refl _)

#print axioms catalogBound

end Project

end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
