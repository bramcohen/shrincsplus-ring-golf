import SignLogInstalledGridTransport2752

/-! NonceDirectLaw2752. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open ShrincsGolf
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace DirectColumn

variable {E B : Type} {D : Finset Query}

structure Coordinates (E B : Type) {D : Finset Query} (coins : E → Coins)
    (orig : E → Tables D) where
  split : E ≃ B × Tables D
  coin : B → Coins
  mask : B → Tables D → D → Prop
  physical : B → Tables D → Tables D
  install : Equiv.Perm (B × Tables D)
  tape : ∀ e, coins e = coin (split e).1
  stable : ∀ b h z, mask b (overlay (mask b h) h z) = mask b h
  commute : ∀ b h z, physical b (overlay (mask b h) h z) =
    overlay (mask b h) (physical b h) z
  installed : ∀ b h,
    (coins (split.symm (install (b,h))), orig (split.symm (install (b,h)))) =
      (coin b,physical b h)

namespace Coordinates
variable {coins : E → Coins} {orig : E → Tables D} (C : Coordinates E B coins orig)

def sample (e : E) (z : Tables D) : Tables D :=
  let p := C.split e
  overlay (C.mask p.1 p.2) (C.physical p.1 p.2) z

def exchange (w : B × Tables D × Tables D) : B × Tables D × Tables D :=
  (w.1, swapOverlay (C.mask w.1 w.2.1) w.2)

theorem twice : Function.Involutive C.exchange := by
  rintro ⟨b,h,z⟩
  change (b, swapOverlay (C.mask b (overlay (C.mask b h) h z))
    (swapOverlay (C.mask b h) (h,z))) = (b,h,z)
  rw [C.stable,overlay_swap_involutive (C.mask b h) (h,z)]

def perm : Equiv.Perm (E × Tables D) :=
  let enter := Equiv.prodCongr C.split (Equiv.refl (Tables D))
  let assoc := Equiv.prodAssoc B (Tables D) (Tables D)
  let flip : Equiv.Perm (B × Tables D × Tables D) :=
    ⟨C.exchange,C.exchange,C.twice,C.twice⟩
  let last := Equiv.prodCongr C.install (Equiv.refl (Tables D))
  ((((enter.trans assoc).trans flip).trans assoc.symm).trans last).trans enter.symm

theorem read_perm (w : E × Tables D) :
    (coins (C.perm w).1,orig (C.perm w).1) = (coins w.1,C.sample w.1 w.2) := by
  let p := C.split w.1
  let g := overlay (C.mask p.1 p.2) p.2 w.2
  refine (C.installed p.1 g).trans ?_
  change (C.coin p.1,C.physical p.1 (overlay (C.mask p.1 p.2) p.2 w.2)) = _
  rw [C.commute,C.tape] <;> rfl

#print axioms twice
#print axioms read_perm
end Coordinates
end DirectColumn
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
