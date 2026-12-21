import Uniform2754OrderedEarlyPins
import Uniform2754OrderedPinSum
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews.Pins
open Contacts Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000

open Partial Batch PhysicalRanks
open _root_.Alias29.Digest (Ticket)
variable {n : ℕ}

def bitsOf (u : Core 0) := read (routeOf 0 u) 36 8

def traces (z : Fin n → Site) (b : Bucket n) (j : Fin n) :=
  Return.readFrom cut36 (z j) (b j)

section
variable (b : Bucket n) (p : Fin n → Path)
def full (j : Fin n) := completePath (p j) (draw 0 (b j)).2.2.1

variable (dirs : ∀ j, read (p j) 36 8 = bitsOf (draw 0 (b j)).1)
include dirs

theorem full_dir (j : Fin n) (t : ℕ) (lo : 36 ≤ t) (hi : t < 46) :
    (full b p j).dir t = Event.turn (b j) t := by
  by_cases h : t < 44
  · have e := congrFun (dirs j) (⟨t-36,by omega⟩ : Fin 8)
    simp only [bitsOf,read,Nat.add_sub_of_le lo] at e
    exact (if_pos h : (full b p j).dir t = (p j).dir t).trans (e.trans (sameDir 0 _ _ h))
  rcases (show t=44 ∨ t=45 by omega) with rfl | rfl <;> rfl

variable (z : Fin n → Site) (start : ∀ j, (p j).site 36 = z j)
include start

theorem full_site (j : Fin n) (t : ℕ) (lo : 36 ≤ t) (hi : t ≤ 46) :
    (full b p j).site t = at36 (traces z b) j t := by
  change _ = Deck.walk (z j) (b j) 36 (t%47 - 36)
  rw [Nat.mod_eq_of_lt (by omega)]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le lo
  rw [Nat.add_sub_cancel_left]
  clear lo
  induction m with
  | zero =>
    change (completePath _ _).site 36 = z j
    rw [unchangedSite _ _ (by decide),start]
  | succ m ih =>
    rw [←Nat.add_assoc,Path.follows,ih (by omega),full_dir b p dirs _ _ (by omega) (by omega),
      Deck.walk]

theorem joins (d t : ℕ) (x : Site) (lo : 36 ≤ t) (hi : t+d ≤ 46)
    (h : joined36 (traces z b) d t x) : Joined (paths (full b p)) d t x := by
  induction d generalizing t x with
  | zero =>
    obtain ⟨j,e⟩ := h
    exact ⟨j,(full_site b p dirs z start j t lo (by omega)).trans e⟩
  | succ d ih =>
    intro bit
    rcases h bit with h' | ⟨j,e⟩
    · exact Or.inl (ih _ _ (by omega) (by omega) h')
    right
    refine ⟨j,?_⟩
    change step ((full b p j).site t) (!(full b p j).dir t) = _
    rw [full_site b p dirs z start _ _ lo (by omega),full_dir b p dirs _ _ lo (by omega)]
    change step _ (!(if 36 ≤ t%46 then Event.turn (b j) (t%46) else false)) = _ at e
    rw [Nat.mod_eq_of_lt (by omega),if_pos lo] at e
    exact e
end
#print axioms joins
