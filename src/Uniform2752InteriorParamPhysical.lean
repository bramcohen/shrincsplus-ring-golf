import Uniform2752InteriorParamBlock
import Uniform2752InteriorParamFields
import Uniform2752InteriorParamSweep
import Uniform2752InteriorHistoryCertificate

/-! Extract block counts and spill ceilings on the original event. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
open Finset Contacts Paths Batch Helpers
open _root_.Alias29.Digest (Ticket)
open _root_.Uniform2752.Spill (hits)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {k : Fin 3} {q : ℕ} {a : Bucket q} {r : Ticket}

theorem arrivals_hits (b : Fin 11) :
    arrivals k a r (4*b.val) 4 = hits (B₄ k q r b) a := by
  ext i
  simp only [arrivals,arrive,hits,B₄,mem_biUnion,mem_filter,mem_univ,true_and] <;> rfl

theorem terminal_hits :
    centersAt k a r 44 = hits (B₃ k q r 9) a := by
  ext i
  simp only [centersAt,hits,B₃,mem_filter,mem_univ,true_and] <;> rfl

theorem block_limit (ok : Helpers.A k q a r) (b : Fin 11) :
    (arrivals k a r (4*b.val) 4).card ≤ 14 := by
  rw [arrivals_hits b]
  exact le_of_not_gt fun h => ok (.inr (.inr (.inr ⟨b,h⟩)))

theorem extra_limit (ok : Helpers.A k q a r) (t : Fin 44) (remove : Finset (Fin q)) :
    (arrive k a r t.val \ remove).card ≤ 14 := by
  let b : Fin 11 := ⟨t.val/4,by omega⟩
  apply le_trans _ (block_limit ok b)
  apply card_le_card
  intro i hi
  refine mem_biUnion.mpr ⟨t.val%4,mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
  rw [show 4*b.val+t.val%4 = t.val by dsimp [b]; omega]
  exact (mem_sdiff.mp hi).1

theorem terminal_limit (ok : Helpers.A k q a r) :
    (centersAt k a r 44).card ≤ 12 := by
  rw [terminal_hits]
  exact le_of_not_gt fun h => ok (.inr (.inr (.inl ⟨9,h⟩)))

def size29 (hq : q ≤ 28) (S : Finset (Fin q)) : Fin 29 :=
  ⟨S.card,Nat.lt_succ_of_le ((card_le_univ S).trans (by simpa using hq))⟩

def measured (hq : q ≤ 28) (a : Bucket q) (r : Ticket) (x : Desc k q) : Desc k q :=
  { x with
    initCenters := centersAt k a r 0
    blockCenters := fun b => size29 hq (centersAt k a r (4*b.val))
    blockExits := fun b => size29 hq (exits k a r (4*b.val) 4) }

theorem measured_counts (hq : q ≤ 28) (x : Desc k q) (b : Fin 11) :
    let t := measured hq a r x
    (t.blockCenters b.castSucc).val + (arrivals k a r (4*b.val) 4).card =
      (t.blockExits b).val + (t.blockCenters b.succ).val := by
  change (centersAt k a r (4*b.val)).card + _ =
    (exits k a r (4*b.val) 4).card + (centersAt k a r (4*(b.val+1))).card
  rw [Nat.mul_add,Nat.mul_one]
  exact counts k a r _

theorem final_flag (x : Desc k q) : (flag x 11).val = 0 ∨ (flag x 11).val = 4 := by
  have endBits : ∀ v : Fin 8, (2*((2*v.val)%8))%8 = 0 ∨ (2*((2*v.val)%8))%8 = 4 := by
    decide +kernel
  exact endBits (flag x 9)

theorem measured_bounds {F : Family k q} (hq : q ≤ 28)
    (actual : ∀ a r, F.E a r → Helpers.A k q a r ∧
      ∃ x, (F.data a r).base = measured hq a r x) : DrawBounds F := by
  intro a r event
  obtain ⟨ok,x,eq⟩ := actual a r event
  try dsimp only
  rw [eq]
  exact ⟨rfl,final_flag _,terminal_limit ok⟩

theorem exit_limit {e : ℕ} (hq : q ≤ 28) (x : Desc k q)
    (cap : (descKey (measured hq a r x)).exits ≤ e) :
    Bands.adjusted k (fun b => (exits k a r (4*b.val) 4).card) ≤ e := cap

#print axioms arrivals_hits
#print axioms terminal_hits
#print axioms block_limit
#print axioms extra_limit
#print axioms terminal_limit
#print axioms measured_counts
#print axioms final_flag
#print axioms measured_bounds
#print axioms exit_limit
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
