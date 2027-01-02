import Uniform2752InteriorParamFamily
import Uniform2752InteriorFoldNear
import Uniform2752InteriorFoldDom
import Uniform2752InteriorBandRequired

/-! Excluding a triple at a small date in the sibling frame. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Contacts Paths Batch Helpers Contacts.Sieve.Large
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

theorem siblingImpossible (x y : Nat) (b : Bool) (hx : x < 256) (hy : y < 1024) :
    let s : Int := ((2*x+b.toNat)%2049 : Nat)
    (if b then 2*s-y+(2-1) else (y : Int)-2*s)%2049 ≠ 1025%2049 := by
  have lt : 2*x+b.toNat < 2049 := by cases b <;> simp <;> omega
  rw [Nat.mod_eq_of_lt lt]
  have avoid (z : Int) (lo : -1023 ≤ z) (hi : z ≤ 1023) : z%2049 ≠ 1025%2049 := by
    rcases Int.le_total 0 z with h|h
    · rw [Int.emod_eq_of_lt h (by omega)]
      omega
    by_cases e : z = 0
    · rw [e]; decide
    rw [← Int.add_emod_right z 2049,Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  apply avoid <;> cases b <;> simp only [Bool.toNat_false,Bool.toNat_true,Bool.false_eq_true,if_false,if_true] <;> omega

variable {k : Fin 3} {q j : ℕ} {a : Bucket q} {r : Ticket}

def firstPool (k : Fin 3) (a : Bucket q) (r : Ticket) (j : ℕ) :=
  pool (Near.frame (Event.path k r) j) (Event.tapes k a) (j+1)

theorem firstLimit {A : Finset Arc} (sub : A ⊆ firstPool k a r j)
    (hit : ordered A ∈ triples) : 5-k.val ≤ j := by
  have mem : (1,1) ∈ ordered A := by
    have all : ∀ xs ∈ triples, (1,1) ∈ xs := by decide +kernel
    exact all _ hit
  have seen := sub (mem_ordered.mp mem)
  obtain ⟨l,mark⟩ := (mem_filter.mp seen).2
  by_contra bad
  have bound (x : Ticket) (t n : ℕ) (small : k.val+t ≤ n) :
      site k x t < 16*2^n := by
    have h := site_lt k x t
    rw [mul_assoc,← pow_add] at h
    exact h.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) small))
  have hx : site k r j < 256 := bound r j 4 (by omega)
  have hy : site k (a l) (j+2) < 1024 := bound (a l) (j+2) 6 (by omega)
  exact siblingImpossible _ _ (!((Event.path k r).dir j)) hx hy mark.2.2

def thinned (k : Fin 3) (a : Bucket q) (r : Ticket) (j : ℕ) :=
  (minimal_exists (firstPool k a r j)).choose

theorem firstProfile (deep : deepAt j k q a r) : Profile.Valid (thinned k a r j) := by
  obtain ⟨sub,_,minimal⟩ := (minimal_exists (firstPool k a r j)).choose_spec
  have zero : SingleZero (firstPool k a r j) :=
    single_zero (f := Near.frame (Event.path k r) j) rfl deep.2.2.2.1
  exact ⟨minimal,fun _ hx => (mem_filter.mp (sub hx)).1,
    fun x hx y hy => zero x (sub hx) y (sub hy)⟩

#print axioms siblingImpossible
#print axioms firstLimit
#print axioms firstProfile
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
