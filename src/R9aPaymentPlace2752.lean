import Uniform2752DigestCensus
import Uniform2754DrawPLaw

/-! Concrete retained-place comparison. See R9aPaymentSearch2752.md. -/
namespace Uniform2752.Digest.Payment
open Alias29 (point index_point)
open Alias29.Alphabet (takeLow)
open Alias29.U2754
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

def installed : DigestP.Point := ⟨197,by decide,75723,by decide⟩

def row (i : MapP.Input 197) : Fin 312698880 :=
  (takeLow 4992 (2160*29)).symm
    (i.1,(takeLow 2160 29).symm (i.2.1,(takeLow 29 197 i.2.2).1))

theorem row_eq (i : MapP.Input 197) : row i = (MapP.flatten 197 i).1 := by
  apply Fin.ext
  change i.1.val + 4992 * (i.2.1.val + 2160 * (i.2.2.val % 29)) =
    (i.2.2.val % 29) * 10782720 + i.2.1.val * 4992 + i.1.val
  omega

def placed (x y : Fin 512) (r : Fin 312698880) : Place :=
  let q := point r
  let ok := index_point r r.isLt
  (x,⟨q.1,ok.1⟩,y,⟨q.2.1,ok.2.1⟩)

theorem layout_eq (a : BitVec 256) (ha : good a) :
    (DigestP.layout installed ⟨a.toFin,ha⟩).1 = (layout ⟨a,ha⟩).1.1 := by
  let q := DigestP.permute installed
    (DigestP.fields installed (DigestP.accepted installed ⟨a.toFin,ha⟩))
  let i := DigestP.joined installed q.2.2.1
  exact congrArg (placed q.1 q.2.1) (row_eq i).symm

theorem picked {mark : Mark} {a : BitVec 256} {p : Place} (hit : pick mark a = some p) :
    ∃ ha : DigestP.good installed (DigestP.limbs a.toFin),
      (DigestP.layout installed ⟨a.toFin,ha⟩).1 = p := by
  unfold pick at hit
  split at hit
  next goodA =>
    dsimp only at hit
    split at hit
    · exact ⟨goodA,(layout_eq a goodA).trans (Option.some.inj hit)⟩
    · contradiction
  next => contradiction

open Short2755.Primary.RootGame.Alias29.Draw2754P (read)

theorem read_pick {P : DigestP.Point} (ph : P.h = 197) (pt : P.T = 75723)
    {mark : Mark} {a : BitVec 256} {p : Place} (hit : pick mark a = some p) :
    (read P a.toFin).1 = p := by
  have eq : P = installed := by
    cases P
    dsimp only at ph pt
    subst_vars
    rfl
  obtain ⟨ha,place⟩ := picked hit
  rw [eq]
  unfold Short2755.Primary.RootGame.Alias29.Draw2754P.read
  rw [dif_pos ha]
  exact place

noncomputable def held (kept : Place → Prop) (p : Place) : Bool := decide (kept p)

theorem kept_of_pick {P : DigestP.Point} (ph : P.h = 197) (pt : P.T = 75723)
    {mark : Mark} {a : BitVec 256} {p : Place} (hit : pick mark a = some p)
    {kept : Place → Prop} (live : kept (read P a.toFin).1) : held kept p = true := by
  rw [read_pick ph pt hit] at live
  exact decide_eq_true live

#print axioms read_pick
#print axioms kept_of_pick
#print axioms row_eq
#print axioms layout_eq
#print axioms picked
end Uniform2752.Digest.Payment
