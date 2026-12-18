import Uniform2754ChainOrderedProofCoefficient
import Uniform2754ChainOrderedProofNativeForm
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
namespace Census
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


open Reentry.Uniform2754.HighSource
open Reentry.Paired Reentry.Paired.Forest

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest (LivePacket atTime free live)

open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
structure Beats (a b : Rates) (u : ℚ) : Prop where
  sel : a.selected ≤ u*b.selected
  live : a.joins ≤ u*b.joins
  idle : a.away ≤ u*b.away
  get : a.away*a.fresh ≤ u*(b.away*b.fresh)

theorem nextCompare {a b : Rates} {u t : ℚ} (c : Beats a b u) (p : Nonnegative a)
    {M N : Matrix3} (h : NN N) (tp : 0≤t) (q : ∀ d i j, M d i j ≤ t*N d i j)
    (d i j : ℕ) : addEntry a M d i j ≤ (u*t)*addEntry b N d i j := by
  have z {r s : ℚ} (nr : 0≤r) (le : r≤u*s) (d i j : ℕ) :
      r*M d i j ≤ u*t*(s*N d i j) := by
    refine (mul_le_mul_of_nonneg_left (q d i j) nr).trans ?_
    refine (mul_le_mul_of_nonneg_right le (mul_nonneg tp (h ..))).trans_eq ?_
    ring
  unfold addEntry
  rw [mul_add a.away,←mul_assoc a.away,mul_add b.away,←mul_assoc b.away]
  simp only [mul_add (u*t)]
  refine add_le_add (add_le_add (add_le_add (z p.away c.idle ..)
    (z (mul_nonneg p.away p.fresh) c.get ..)) (z p.live c.live ..)) ?_
  split
  · simp
  exact z p.sel c.sel ..

theorem evalNN (F : ℕ → ℕ → ℚ) (ff : ∀ i j,0 ≤ F i j) {B : Multiset Rates}
    (q : ∀ x∈B, Nonnegative x) : NN (evaluate B F) := by
  induction B using Multiset.induction_on with
  | empty =>
    intro d i j
    by_cases h : d=0 <;> simp [evaluate,h,ff]
  | @cons a b ih =>
    rw [show evaluate (a ::ₘ b) F=addEntry a (evaluate b F) by simp [evaluate]]
    exact addNN (ih (fun y m => q y (Multiset.mem_cons_of_mem m))) (q a (by simp))

theorem compareFold {I : Type} [DecidableEq I] (H : Finset I) (a b : I → Rates) (u : I → ℚ)
    (pn : ∀ i,Nonnegative (a i)) (qn : ∀ i,Nonnegative (b i)) (un : ∀ i,0≤u i)
    (c : ∀ i, Beats (a i) (b i) (u i)) (F : ℕ → ℕ → ℚ) (ff : ∀ i j,0≤F i j)
    (d i j : ℕ) :
    evaluate (H.val.map a) F d i j ≤ (∏ t∈H,u t)*evaluate (H.val.map b) F d i j := by
  induction H using Finset.induction_on generalizing d i j with
  | empty => simp
  | @insert l H m ih =>
    have nn : NN (evaluate (H.val.map b) F) := evalNN F ff (by
      intro z e;obtain ⟨r,_,rfl⟩ := Multiset.mem_map.mp e;exact qn r)
    rw [prod_insert m,Finset.insert_val_of_notMem m,Multiset.map_cons,Multiset.map_cons]
    have step (r : Rates) (s : Multiset Rates) :
        evaluate (r ::ₘ s) F=addEntry r (evaluate s F) := by simp [evaluate]
    rw [step,step]
    exact nextCompare (c l) (pn l) nn (prod_nonneg fun t _ => un t) ih d i j
#print axioms compareFold

def line (p : Fin 44) (d : ℕ) (V : Multiset Rates) :=
  evaluate V (coefficient p d) d 0 0

theorem earlyLine (p : Fin 44) (hi : p.val<36) (m : Fin 9) (B : Multiset Rates) :
    line p (m.val+3) B=basket p m B := by
  unfold line coefficient
  simp only [hi,if_true]
  exact linearEval _ (fun g => ((m.val+3).factorial:ℚ)*generationFactor p g) (carrierEnd p) B _ _ _

theorem middleLine (p : Fin 44) (lo : 36≤p.val) (hi : p.val<40) (m : Fin 9) (B : Multiset Rates) :
    line p (m.val+3) B=Fourth.basket40 p m B := by
  unfold line coefficient
  simp only [show ¬p.val<36 by omega,hi,if_false,if_true]
  exact linearEval _ (fun _ => ((m.val+3).factorial:ℚ)) (Fourth.ending p) B _ _ _

theorem lateLine (p : Fin 44) (lo : 40≤p.val) (d : ℕ) (B : Multiset Rates) :
    line p d B=Close.basket44 p d B := by
  unfold line coefficient
  simp only [show ¬p.val<40 by omega,show ¬p.val<36 by omega,if_false]
  exact linearEval _ (fun g : List Tile => (d.factorial:ℚ)*Reentry.Uniform2754.HighSource.sizeFactor g.length)
    (Close.ending p) B _ _ _
#print axioms lateLine
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
