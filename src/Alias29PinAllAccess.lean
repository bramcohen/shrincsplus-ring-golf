import Alias29PinAllBank
import Alias29PinAllCoreEq
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8200
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Paths
open _root_.Alias29 _root_.Alias29.Radix
def slot4 (L : FastEnd.Book) (k j d i : ℕ) :=
  let t := L.read k j d
  t.2 / t.1^i % t.1
theorem unroll4 (z v i : ℕ) : unpack z v i = v/z^i%z := by
  induction i generalizing v with
  | zero => simp [unpack]
  | succ i ih =>
    rw [unpack,ih,Nat.div_div_eq_div_mul,pow_succ']
theorem same4 (k j d X : ℕ) (b : Fin 11) (hb : b=9 ∨ b=10) :
    FastEnd.evaluate k j 9 d X = (compressed4 k j b d X:ℤ) := by
  rw [←fastEq4]
  rcases hb with rfl|rfl
  · rfl
  have h : FastEnd.projectAll 9=FastEnd.projectAll 10 := by
    rw [FastEnd.projectAll,FastEnd.projectAll]
    rfl
  have c : _root_.Alias29.FastRows.cnt 9=_root_.Alias29.FastRows.cnt 10 := by
    rw [cntFast]
    have p : Paths.packed 9=Paths.packed 10 := by
      rw [Paths.packed,Paths.packed,show Paths.lookup 9=Paths.lookup 10 by rfl,show radix 9=radix 10 by rfl]
    funext x y z w
    simp only [Paths.cnt,Paths.chunk,p]
  change _ = FastEnd.evaluate k j 10 d X
  simp only [FastEnd.evaluate,FastEnd.fastMass,FastEnd.projChunk,h,
    FastEnd.fieldVal,FastEnd.fields,FastEnd.degree,c,show FastRows.cap 9=FastRows.cap 10 by rfl]
  rfl
theorem slotEq4 (L : FastEnd.Book) (ok : L.valid) (k j d i : ℕ)
    (b : Fin 11) (hb : b=9 ∨ b=10) :
    slot4 L k j d i=read4 k j b d i := by
  rw [slot4,FastEnd.Book.readEq _ _ _ _ ok,read4,unroll4]
  simp only [same4 k j d _ b hb,←Int.natCast_add_one,Int.toNat_natCast]
#print axioms slotEq4
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
