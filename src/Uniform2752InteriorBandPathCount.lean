import Uniform2752InteriorBandWalkSets
import Uniform2752InteriorBandSieveKey

/-! Each minimal set contributes a distinct path to its row.
This comparison also applies to any subfamily of remnants. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Profile
open Finset Direct
open scoped Classical
noncomputable section
set_option autoImplicit false

def Valid (S : Finset Arc) := Minimal S ∧ S ⊆ arcs ∧ SingleZero S

theorem decode {S : Finset Arc} (h : Valid S) :
    readKey 0 0 (ordered S) = profile S := by
  have e := h.1.enumerated h.2.1 h.2.2
  have pos (x) (hx : x ∈ ordered S) : 0 < hi x :=
    (Nat.zero_le _).trans_lt (edge x (e.valid x hx)).2.2
  rw [read_eq _ _ _ e.valid e.increasing pos,gap_exact e,length_ordered,ordered_set]
  simp [profile]

def tally (c : Cursor) (k n : ℕ) (f : Key → ℕ) :=
  ∑ xs ∈ paths c n, f (readKey (c.right-1) k xs)

theorem recurrence (c : Cursor) (k n : ℕ) (f : Key → ℕ) :
    tally c k (n+1) f = f (baseKey (c.right-1) k) +
      ∑ x ∈ choices c, tally (c.next x) x.1.val n (f ∘ push (c.right-1) x) := by
  rw [tally,paths_sum]
  simp only [tally,readKey,Function.comp_apply,Cursor.next,Nat.add_sub_cancel]

def count (v : Key) :=
  tally start 0 69 (fun u => if u = v then 1 else 0)

theorem count_eq (v : Key) :
    count v = ((paths start 69).filter fun xs => readKey 0 0 xs = v).card := by
  simp [count,tally,start]

theorem count_le (A : Finset (Finset Arc)) (valid : ∀ S ∈ A, Valid S) (v : Key) :
    (A.filter fun S => profile S = v).card ≤ count v := by
  rw [count_eq]
  apply card_le_card_of_injOn ordered
  · intro S hS
    obtain ⟨mem,eq⟩ := mem_filter.mp hS
    have h := valid _ mem
    exact mem_filter.mpr ⟨ordered_path h.1 h.2.1 h.2.2,(decode h).trans eq⟩
  intro S _ T _ eq
  simpa only [ordered_set] using congrArg List.toFinset eq

#print axioms recurrence
#print axioms count_le
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Profile
