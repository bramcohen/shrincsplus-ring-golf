import Uniform2754HighSourceOrbitFirstEnvelope
import Uniform2754HighSourceOrbitFirstAssign
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
def gate (f : FrameOf) (k : Fin 3) (t : ℕ) (g : ℤ) (o : ℚ) (r : Fin n → Spot → ℚ) :
    List (Fin n) → (Bucket n → Prop) → Finset (Fin n) → Finset Spot → ℚ → Prop
  | [],P,T,s,c => charge f k t g P T s ≤ c*o^s.card
  | a::ys,P,T,s,c =>
    gate f k t g o r ys P (T.erase a) s c ∧
      ∀ x∈s,gate f k t g o r ys (newAsk f k t g P a x) (T.erase a) (s.erase x) (c*r a x)

theorem gatePrice (k : Fin 3) {o c : ℚ} {r : Fin n → Spot → ℚ}
    {ys : List (Fin n)} {P : Bucket n → Prop} {T : Finset (Fin n)} {s : Finset Spot}
    (ready : gate f k t g o r ys P T s c) :
    charge f k t g P T s ≤ c*Extra.roll o r ys s := by
  induction ys generalizing c P T s with
  | nil => rw [Extra.roll];rw [gate] at ready;exact ready
  | cons a ys ih =>
    rw [gate] at ready
    rw [Extra.roll,mul_add,mul_sum]
    refine (consume k P T a s).trans (add_le_add (ih ready.1) (sum_le_sum ?_))
    intro x hx
    rw [←mul_assoc]
    exact ih (ready.2 x hx)

theorem priced {q o c : ℚ} (hq : 1 ≤ q) (ho : 0 ≤ o) (hc : 0 ≤ c)
    {r : Fin n → Spot → ℚ} (hr : ∀ y x, 0 ≤ r y x) (ys : List (Fin n))
    (k : Fin 3) (P : Bucket n → Prop)
    (guard : ∀ b, P b → Survives f (Event.tapes k b) t h g)
    (book : ∀ s ⊆ slotsHere g h,gate f k t g o r ys P univ s c) :
    q^(need n t h g)*probability P ≤
      c*(Extra.base o (delta q g h) (slotsHere g h) *
        Extra.bumps o (delta q g h) r (slotsHere g h) ys) := by
  apply envelopeQuote hq ho hc hr ys k P guard
  intro s hs
  refine le_trans ?_ (gatePrice k (book s hs))
  exact probMono fun _ e => ⟨e.1,fromAll e.2⟩
#print axioms priced
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
