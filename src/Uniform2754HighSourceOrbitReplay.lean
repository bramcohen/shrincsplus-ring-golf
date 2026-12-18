import Uniform2754HighSourceOrbitEncode
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Rolling
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 19000
set_option linter.constructorNameAsVariable false
variable {s : Shape} {f : FrameOf} {k : Fin 3} {t lag : ℕ} {e : Weights}
    (C : Choices s f k t lag e) (L : List Rolling.Step) (H c a d : ℕ)

theorem replay
    (receipt : Posting H c a d e → List Action → Fin C.count → Bucket 3 → Prop)
    (walk : ∀ j x,accepts C j x → ∃ p xs,List.Forall₂ permitted L xs ∧ receipt p xs j x)
    (cap : ∀ p : Posting H c a d e,∀ r : Trail L,
      (∑ j,C.w j*probability (receipt p (itinerary L r) j)) ≤
        trailCost seed35 L (landing H c a d e p) r) :
    futureSum C ≤ shifted (dualGrid L H c) wholeGrant a d e := by
  apply link C L H c a d (fun w => receipt w.1 (itinerary L w.2))
  · intro j x h
    obtain ⟨p,xs,m,b⟩ := walk j x h
    obtain ⟨r,rfl⟩ := encodeList m
    exact ⟨(p,r),b⟩
  exact fun w => cap w.1 w.2
#print axioms replay
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
