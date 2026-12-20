import Uniform2754IncompleteWaveCompile
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open _root_.Uniform2754.IncompleteSlots (SPoly classes)

abbrev Capacity := ℕ → ℕ → ℕ → ℕ

def bands (c : Capacity) (pen : ℚ≥0) (inner : Bool) (i t q p : ℕ) : Scheme :=
  let z := _root_.Uniform2754.IncompleteSlots.shape c inner i t q p
  (plan pen (classes inner i z.1 z.2.2) z.2.1 q).compile i inner (if inner then 3 else 2)

theorem bandsPrice (c : Capacity) (pen : ℚ≥0) (inner : Bool) (i t q p : ℕ) (P : SPoly)
    (chosen : _root_.Uniform2754.IncompleteSlots.marks c pen inner i t q p = some P) :
    (bands c pen inner i t q p).price = P := by
  simp only [bands,Plan.compilePrice,planPrice]
  simp only [_root_.Uniform2754.IncompleteSlots.marks] at chosen
  split_ifs at chosen
  exact Option.some.inj chosen

def slotScheme (c : Capacity) (pen : ℚ≥0) (good : Bool) (i t q p : ℕ) : Scheme :=
  match _root_.Uniform2754.IncompleteSlots.marks c pen false i t q p with
  | none => .grant
  | some _ =>
    let tail := bands c pen false i t q p
    let base := Scheme.test (.central i false t)
    if good ∧ i < 4 then
      match _root_.Uniform2754.IncompleteSlots.marks c pen true i t q p with
      | none => .add tail base
      | some _ => .add tail (.join base (fun _ =>
          .add (bands c pen true i t q p) (.test (.central i true t))))
    else .add tail base

theorem slotPrice (c : Capacity) (pen : ℚ≥0) (good : Bool) (i t q p : ℕ) :
    (slotScheme c pen good i t q p).price =
      _root_.Uniform2754.IncompleteSlots.slot c pen good i t q p := by
  unfold slotScheme _root_.Uniform2754.IncompleteSlots.slot
  cases h : _root_.Uniform2754.IncompleteSlots.marks c pen false i t q p with
  | none => rfl
  | some P =>
    have eq := bandsPrice c pen false i t q p P h
    by_cases g : good ∧ i < 4
    · simp only [if_pos g]
      cases w : _root_.Uniform2754.IncompleteSlots.marks c pen true i t q p with
      | none => simp only [Scheme.price,Test.price,eq]
      | some Q =>
        simp only [Scheme.price,Test.price,eq,bandsPrice c pen true i t q p Q w]
        rfl
    simp only [if_neg g,Scheme.price,Test.price,eq]

#print axioms slotPrice
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
