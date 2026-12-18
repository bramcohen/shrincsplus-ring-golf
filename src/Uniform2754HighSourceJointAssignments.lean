import Uniform2754HighSourceJointSeats
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Contacts Batch Deck Finset
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

variable {s : Shape} {f : FrameOf} {k : Fin 3} {t : ℕ} (P : Prefix s f k t)
    (U : Fin 3 → Plan t) (T : (Fin 3 → Option Trace) → Prop)

def continuationFee :=
  probability (fun x : Bucket 3 => T (fun i => fresh (U i) (x i)))

def scaled (a b c : Seat) :=
  let g : Fin 3 → Seat := ![a,b,c]
  (∏ i, aux (U i).stop) * probability (fun x : Bucket 3 =>
    history (fun i => atStop P (g i) (U i).stop) x ∧ T (fun i => shown k (U i) (x i)))

theorem scaledEq (p : keeps P) (a b c : Seat) :
    scaled P U T a b c =
      atSeat (costs P (U 0).stop) a * atSeat (costs P (U 1).stop) b *
      atSeat (costs P (U 2).stop) c * continuationFee U T := by
  let g : Fin 3 → Seat := ![a,b,c]
  let H := fun i => atStop P (g i) (U i).stop
  have q := separate (fun i => (U i).rel) H
    (fun x => T (fun i => shown k (U i) (x i)))
    (fun y => T (fun i => fresh (U i) (y i)))
    (fun i x y e => stopPast P p (U i) (g i) x y e)
    (fun x y h e => iff_of_eq (congrArg T (funext fun i =>
      stopTrace P (U i) (g i) (x i) (y i) (h i) (e i))))
  change (∏ i, aux (U i).stop) * probability (fun x => history H x ∧
    T (fun i => shown k (U i) (x i))) = _
  rw [q,←mul_assoc,←Finset.prod_mul_distrib,Fin.prod_univ_three]
  simp only [H,stopFee]
  rfl

open Seat
def sumSeats :=
  scaled P U T .A .B .C + scaled P U T .A .C .B + scaled P U T .B .A .C +
  scaled P U T .B .C .A + scaled P U T .C .A .B + scaled P U T .C .B .A

theorem assigned (p : keeps P) :
    sumSeats P U T = total (costs P (U 0).stop) (costs P (U 1).stop) (costs P (U 2).stop) *
      continuationFee U T := by
  simp only [sumSeats,scaledEq P U T p,atSeat,total]
  ring
#print axioms assigned
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
