import Uniform2754OrdinaryHistoryArrivalRoll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset Partial.Flex.Wide.History2754
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 13000
variable {H : Type} [Fintype H] [DecidableEq H]

def listStates (b : ℕ) : Finset Status :=
  insert .pending (insert .centered
    (univ.image fun x : Fin b × Fin 4 × Fin 3 × Bool =>
      Status.released x.1.val x.2.1.val (2^x.2.2.1.val) x.2.2.2))

theorem listAll {b : ℕ} {v : Status} (e : regular b v) : v ∈ listStates b := by
  cases v with
  | pending => exact mem_insert_self ..
  | centered => exact mem_insert_of_mem (mem_insert_self ..)
  | released a i r m =>
    obtain ⟨ha,hi,h⟩ := e
    have z : ∃ t : Fin 3,2^t.val=r := by
      rcases h.1 with rfl|rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      exact ⟨2,rfl⟩
    obtain ⟨t,rfl⟩ := z
    exact mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr
      ⟨(⟨a,ha⟩,⟨i,hi⟩,t,m),mem_univ _,rfl⟩))

def exits (b : ℕ) (H : Type) [Fintype H] [DecidableEq H] : Finset (Bool × (H → Status)) :=
  univ ×ˢ Fintype.piFinset (fun _ => listStates b)

theorem hasExit (b : ℕ) : (exits b H).Nonempty := by
  refine ⟨(false,fun _ => .pending),mem_product.mpr ⟨mem_univ _,?_⟩⟩
  exact Fintype.mem_piFinset.mpr fun _ => mem_insert_self ..

def maximum (b : ℕ) (Y : Bits 4 → Cut.Bill H) :=
  max 0 ((exits b H).sup' (hasExit b) (fun x => avg fun f => Y f x.1 x.2))

theorem exitBound (b : ℕ) (Y : Bits 4 → Cut.Bill H) (i : Bool) (g : H → Status)
    (e : domain b g) : (avg fun f => Y f i g) ≤ maximum b Y := by
  have l : (i,g) ∈ exits b H := mem_product.mpr ⟨mem_univ _,
    Fintype.mem_piFinset.mpr fun j => listAll (e j)⟩
  exact le_trans (le_sup' (f:=fun x => avg fun f => Y f x.1 x.2) l) (le_max_right ..)

theorem clippedBound {u : ℕ} (k : ℕ) {z : ℚ} (hz : 1 ≤ z)
    (hu : Width u) (hq : Fintype.card H ≤ 28) (b : Fin 11) (Y : Bits 4 → Cut.Bill H) :
    normalized u false (earlyRows u b Y) ≤ clipped u b Y k z (maximum b.val Y) :=
  rawBound k hz hu hq (le_max_left ..) (exitBound _ _)

#print axioms clippedBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
