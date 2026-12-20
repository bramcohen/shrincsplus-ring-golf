import Uniform2754HighSourceOrderedEventOrdEarlyDecode
import Uniform2754HighSourceOrderedEventOrdEarlyTests

/-! A choice of one marked occurrence specifies the corresponding
node and prefix bits. The other binary variables may be left free. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Blocks
open Finset RunChain ForestMass
open _root_.Uniform2754.EarlyReplay
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

variable {R : ℕ → Slice} (B : Blocks R) (path : ℕ → Site)
  {xs : List _root_.Uniform2754.EarlyReplay.Label} {t x : ℕ} {d : Option Skeleton.Addr}
  {ds : List Skeleton.Addr}

theorem mask_values (w : B.Witness)
    (hf : decide ((t,Arm.point path t (x : Position)) ∈ w.1) = d.isSome)
    (hn : Skeleton.wild t d = false → ∀ a ∈ ds,
      Arm.readBit w.2.1 a.1 a.2 = Skeleton.chosen d a) (i : ℕ) :
    (Skeleton.maskAt ds t x d xs[i]?).allows (B.code (B.decodeAll path xs) w i) := by
  have hd (b : Bool) : Mask.allows .binary (digit b) := by
    cases b <;> simp [Mask.allows,digit]
  unfold code decodeAll
  cases hi : xs[i]? with
  | none => simp [Skeleton.maskAt,encode,Mask.allows]
  | some a =>
    cases a with
    | state j k => trivial
    | flag j y =>
      simp only [Skeleton.maskAt,Option.bind_some,decode,encode]
      split
      next h =>
        simp at h
        obtain ⟨rfl,rfl⟩ := h
        rw [hf]; rfl
      exact hd _
    | node j p =>
      simp only [Skeleton.maskAt,Option.bind_some,decode,encode]
      split
      next h =>
        simp at h
        rw [hn h.1 (j,p) h.2]; rfl
      exact hd _
    | carry l =>
      simp only [Skeleton.maskAt,Option.bind_some,decode,encode]
      split
      next h =>
        simp at h
        change digit _ = digit _
        apply congrArg digit
        apply Bool.eq_iff_iff.mpr
        rw [List.any_eq_true,List.any_eq_true]
        refine exists_congr fun j => and_congr_right fun hj => ?_
        exact iff_of_eq (congrArg (fun b : Bool => b = true) (hn h.1 j (h.2 j.1 j.2 hj)))
      exact hd _

#print axioms mask_values
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Blocks
