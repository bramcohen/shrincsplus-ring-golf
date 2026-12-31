import Alias29ExternalLayout
namespace Short2755.Primary.RootGame.Alias29.Event
open Contacts PhysicalRanks
open _root_.Alias29.Digest (Ticket)
open _root_.Alias29.Header.Price (endpoint volume reads)
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 8000
open _root_.Alias29.Header.Price (visits sends joins possible)
open Finset
theorem project_join {q : ℕ} (p : Tapes (Fin q)) (n j : ℕ) (x : Site)
    (h : Joined p n (j+1) x) : joins p n j x.val := by
  induction n generalizing j x with
  | zero =>
    obtain ⟨i,rfl⟩ := h
    rw [joins]
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
  | succ n ih =>
    rw [Contacts.Joined] at h
    rw [joins]
    intro y hy
    obtain ⟨b,rfl⟩ : ∃ b : Bool, b.toNat=y := by
      interval_cases y
      · exact ⟨false,rfl⟩
      · exact ⟨true,rfl⟩
    rcases h b with v|⟨i,e⟩
    · exact Or.inl (ih _ _ v)
    · right
      exact mem_image.mpr ⟨i,mem_univ _,congrArg Fin.val e⟩

def start (k : Fin 3) (p : Prefix k) : Fin (width k) :=
  ⟨p.val / 2^17,(Nat.div_lt_iff_lt_mul (by decide)).mpr p.isLt⟩
def direction {k : Fin 3} (p : Prefix k) := p.val.testBit 16

variable {q : ℕ} (k : Fin 3) (xs : Fin q → Ticket) (x : Ticket)
theorem owner_eq : start k (pack k x).1 = owner k x := Fin.ext (pack_owner k x)
theorem direction_eq : direction (k:=k) (pack k x).1 = turn x 0 := by
  have e := first_bit k x 0 (by decide)
  unfold direction
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rw [←show (turn x 0).toNat = (pack k x).1.val/2^16%2 from e]
  cases turn x 0 <;> decide

theorem project (h : header k xs x) :
    possible (start k (pack k x).1) (direction (k:=k) (pack k x).1)
      (fun i => (pack k (xs i)).1) := by
  rw [owner_eq,direction_eq]
  refine ⟨tapes k xs,read_pack _ _,fun i e => h.1 i (Fin.ext e),?_⟩
  have e := project_join (tapes k xs) 45 0 _ h.2.2.1
  have d : (path k x).site 1 = step ((path k x).site 0) (turn x 0) := rfl
  rw [d] at e
  have v : ((path k x).site 0).val = (owner k x).val := rfl
  simp only [step,v] at e
  have l := (owner k x).isLt.trans_le (limits k).2
  have b := _root_.Alias29.Header.Price.bitlt (turn x 0)
  rw [Nat.mod_eq_of_lt (by omega)] at e
  exact e
#print axioms project
end
end Short2755.Primary.RootGame.Alias29.Event

-- rss41004
