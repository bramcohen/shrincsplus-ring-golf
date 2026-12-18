import Uniform2754ChainRepairExactLane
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
namespace Visits
open _root_.Uniform2754.Transition (centeredMenu arrivalMenu byRuns byVisits many bucket
   uncovered started charge bucketHit StatePrice)
variable {A K U : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {f : StatePrice}

def offsets (f : StatePrice) : ℕ → StatePrice
  | 0 => f
  | t+1 => fun j M => f j M - ∑ D∈M.powerset.erase M,offsets f t j D

theorem settled (f : StatePrice) (t j : ℕ) (M : Set4) (h : M.card ≤ t) :
    offsets f (t+1) j M = offsets f t j M := by
  induction t generalizing M with
  | zero =>
    have e := card_eq_zero.mp (show M.card=0 from by omega)
    simp [offsets,e]
  | succ t ih =>
    rw [offsets,offsets]
    apply congrArg (f j M - ·)
    refine sum_congr rfl fun D e => ?_
    obtain ⟨ne,v⟩ := mem_erase.mp e
    have smaller := card_lt_card (show D⊂M from
      ⟨mem_powerset.mp v,fun l => ne (Subset.antisymm (mem_powerset.mp v) l)⟩)
    exact ih _ (by omega)

def basis (S : Set4) (g : ℕ → ℚ) : StatePrice := fun j M => if S⊆M then g j else 0

theorem decompose (f : StatePrice) :
    f = fun j M => ∑ S : Set4,basis S (fun i => offsets f 4 i S) j M := by
  funext j M
  have c : M.card ≤ 4 := by simpa using card_le_univ M
  have h := settled f 4 j M c
  rw [offsets] at h
  simp only [basis]
  rw [←sum_filter]
  have e : (univ.filter fun S => S⊆M) = M.powerset := by ext i;simp
  rw [e,←add_sum_erase _ _ (mem_powerset_self M)]
  exact (sub_eq_iff_eq_add.mp h)
#print axioms decompose
end Visits
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

