import Uniform2754ChainBinsRolled
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
open Finset Contacts Paired.ChainHistory Uniform2754.ChainActive Uniform2754.ChainMask
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

def slotRole (r : ℕ) := if r=1 then 1 else if r=2 then 2 else if r=5 then 3 else if r=6 then 4 else 0
def usedRole (r : ℕ) := r=0 ∨ r=1 ∨ r=2 ∨ r=5 ∨ r=6

def read9 (a d r m : ℕ) : Nine :=
  ⟨field72 a (m/2),field72 d (m/2),field72 d (8*slotRole r+m/2)⟩

def fast9 (u b r m x y z w : ℕ) :=
  read9 (rolled u b x y z w .center) (rolled u b x y z w .free) r m

theorem readEq (u b r m : ℕ) (t : Quad) (ht : ∀ i, t i ≤ Paths.cap b+1)
    (hr : usedRole r) (hm : m < 16) (he : m%2=0) :
    read9 (bundled u b t .center) (bundled u b t .free) r m = nine u b r m t := by
  have hm' : bundleMask (m/2)=m := by unfold bundleMask; omega
  have h0 : bundleRole .free (m/2) = 0 := by
    unfold bundleRole
    rw [show m/2/8=0 by omega]; rfl
  have h1 : bundleRole .free (8*slotRole r+m/2)=r := by
    unfold bundleRole
    rw [show (8*slotRole r+m/2)/8=slotRole r by omega]
    rcases hr with rfl|rfl|rfl|rfl|rfl <;> rfl
  have hs : slotRole r ≤ 4 := by unfold slotRole; split_ifs <;> decide
  rw [read9,fieldEq u b t .center (Or.inl rfl) ht (m/2) (by change m/2 < 8; omega),
    fieldEq u b t .free (Or.inr rfl) ht (m/2) (by change m/2 < 40; omega),
    fieldEq u b t .free (Or.inr rfl) ht (8*slotRole r+m/2) (by change 8*slotRole r+m/2 < 40; omega),
    h0,h1,hm',show bundleMask (8*slotRole r+m/2)=m by unfold bundleMask; omega]
  rfl

theorem fast9Eq (u b r m x y z w : ℕ)
    (ht : ∀ i, Paths.tuple4 x y z w i ≤ Paths.cap b+1)
    (hr : usedRole r) (hm : m < 16) (he : m%2=0) :
    fast9 u b r m x y z w = nine u b r m (Paths.tuple4 x y z w) := by
  rw [fast9,rolledEq _ _ _ _ _ _ _ (Or.inl rfl),rolledEq _ _ _ _ _ _ _ (Or.inr rfl),readEq _ _ _ _ _ ht hr hm he]

#print axioms fast9Eq
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill
