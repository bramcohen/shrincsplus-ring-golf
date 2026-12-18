import Uniform2754ChainRepairGapStage
import Uniform2754ChainRepairGapFresh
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


namespace Forest
open Paired
variable {A : Finset (Core k)} {j b c : ℕ} {M : ℚ} {g : Status}

theorem Slice.ceiling (v : Slice k A w j M g) : atTime (j+1) g  ≤  j+1 := by
  cases g with
  | centered => exact le_rfl
  | pending => exact Nat.zero_le _
  | released a i rad m => exact Nat.succ_le_succ (v.freed _ _ _ _ rfl).2.1

theorem Slice.mass (v : Slice k A w j M g) : (A.card:ℚ)  ≤  M := by
  refine le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) ?_) v.size
  cases g with
  | released a i rad m =>
    have h := Nat.cast_pos.mp (prepaidPos (v.freed _ _ _ _ rfl).2.2.1)
    exact_mod_cast (show 1 ≤ credit (.released a i rad m) from h)
  | _ => simp [credit]

def Offset (k : Fin 3) (A : Finset (Core k)) (w : Path) (j : ℕ)
    (g : Status) (d : ℤ) :=
  ∀ a i rad m,g=.released a i rad m →
    d≠0 ∧ -(rad:ℤ) ≤ d ∧ d ≤ rad ∧ ∀ y∈A,
      (releaseFrame w j (4*a+i+1)).atSite 0 ((routeOf k y).site (4*a+i+1)) d

theorem Slice.select (v : Slice k A w j M g) (h : A.Nonempty) : ∃ d,Offset k A w j g d := by
  cases g with
  | released a i rad m =>
    obtain ⟨x,hx⟩ := h
    obtain ⟨_,_,_,r,e⟩ := v.freed a i rad m rfl
    obtain ⟨d,ne,l,u,z⟩ := openedOffset (r x hx) j
    refine ⟨d,?_⟩
    rintro a' i' rad' m' eq
    cases eq
    refine ⟨ne,l,u,fun y hy => ?_⟩
    rw [e y hy x hx]
    exact z
  | _ => exact ⟨0,by intro a i rad m e;contradiction⟩

theorem Slice.rate (v : Slice k A w (4*b+c) M g) (hc : c<4) (ht : badge g ≠ 2)
    {d : ℤ} (h : Offset k A w (4*b+c) g d)
    (rel : g ≠ .centered ∧ g ≠ .pending) :
    GapReceipt.tagFee (4*b+c+1) (atTime (4*b+c+1) g) d  ≤  credit g * tier b c g := by
  cases g with
  | released a i rad m =>
    obtain ⟨hi,t,e,_⟩ := v.freed _ _ _ _ rfl
    obtain ⟨ne,l,u,_⟩ := h _ _ _ _ rfl
    exact tierFee hi hc (by omega) e ne l u ht
  | _ => simp at rel
#print axioms Slice.select
#print axioms Slice.rate
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

