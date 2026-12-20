import Uniform2754HighSourceOrderedEventOrdMultiOrder
import Uniform2754HighSourceOrderedEventOrdFrontCompare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

abbrev Outcome := Res × Bool
abbrev Pay := Outcome → ℚ
abbrev Phase := Option (Fin 4)

structure Helper where
  rank : Ticket → Prop
  keep : Ticket → Prop
  pattern : Pat
  companion : Bool

variable (k : Fin 3) (x : Ticket) (a : ℕ) (p : Phase) (i : Helper)

structure FitsHelper : Prop where
  rank : ranksOnly i.rank
  pattern : matchesPat x a i.rank i.pattern
  history : logEvent k x i.rank i.keep a
  start : ∀ y, i.keep y → decide (onS k x y a) = i.companion

def admissible (F : Pay) : Prop :=
  match p with
  | none => Increasing (fun m c => F (m,c))
  | some d => FrontPay d (fun m c => F (m,c))

def correction : ℚ :=
  match p with
  | none => 1
  | some d => (2046/2045 : ℚ)^d.val

def realValue (F : Pay) : ℚ :=
  weight i.keep (fun y => F (board k x a 4 y,decide (onS k x y (a+4))))

def refValue (F : Pay) : ℚ :=
  match p with
  | none => backward k a i.pattern (fun m c => F (m,c)) 4 (fun _ => false) i.companion
  | some d => frontBack k a i.pattern d (fun m c => F (m,c)) 4 (fun _ => false) i.companion

theorem correction_nn : 0 ≤ correction p := by
  cases p <;> simp only [correction] <;> positivity

theorem helper_le (hi : FitsHelper k x a i) (ht : a+4 ≤ 46)
    {F : Pay} (h : admissible p F) :
    realValue k x a i F ≤ correction p * (probability i.keep * refValue k a p i F) := by
  cases p with
  | none =>
    rw [show correction none = 1 from rfl,one_mul]
    exact increasing_block k x a i.pattern (fun m c => F (m,c)) i.rank i.keep h hi.rank hi.pattern hi.history ht
      i.companion hi.start
  | some d =>
    exact compare_front k x a i.pattern d (fun m c => F (m,c)) i.rank i.keep h hi.rank hi.pattern hi.history ht
      i.companion hi.start

theorem ref_mono {F G : Pay} (h : ∀ o, F o ≤ G o) :
    refValue k a p i F ≤ refValue k a p i G := by
  cases p with
  | none =>
    exact back_le k a i.pattern (F := fun m c => F (m,c)) (G := fun m c => G (m,c))
      (fun m c => h (m,c)) 4 _ _
  | some d =>
    exact frontBack_le k a i.pattern d (F := fun m c => F (m,c)) (G := fun m c => G (m,c))
      (fun m c => h (m,c)) 4 _ _

theorem ref_nn {F : Pay} (h : ∀ o, 0 ≤ F o) (d : Fin 4) :
    0 ≤ refValue k a (some d) i F :=
  front_nn k a i.pattern d (fun m c => F (m,c)) (fun m c => h (m,c)) 4 _ _

#print axioms helper_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
