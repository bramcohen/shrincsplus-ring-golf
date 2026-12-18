import Uniform2754ChainWarmProofTraceLagHornerMenuProgram
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


open Polynomial





namespace MenuDP
namespace BatchMenu
namespace Scalar
namespace Direct
namespace General

abbrev Cost := ℕ → ℕ → ℕ
def base (start : ℕ → ℕ) (n k : ℕ) := if k=0 then start n else 0

def emit (H : Finset ℕ) (C : Cost) : WarmMini.General.Draw :=
  fun b g k => ∑ j ∈ H,WarmMini.draw j k (C j b) g

def schedule (C : Cost) (start : ℕ → ℕ) :
    List (ℕ × ℕ × Finset ℕ) → WarmMini.Row
  | [] => base start
  | (z,h,H)::rest => WarmMini.General.row z h (C h) start (emit H C) (schedule C start rest)

def shape (T : Recipe) : ℕ → List (ℕ × ℕ × Finset ℕ) → Prop
  | h, [] => h = 0
  | h, (z,k,H)::rest => k=h ∧ 0<h ∧ T.down h<h ∧ H=T.bands h ∧
      (∀ i,T.quote h i = mode z h i) ∧ shape T (T.down h) rest

variable {L R : ℕ} {V : ℕ → ℕ → Ticket} {T : Recipe} {w : Stream}

theorem compiled (C : Cost) (start : ℕ → ℕ)
    (hc : ∀ i b,fee L R (V i b) = C i b) (hw : ∀ n,w n R = start n)
    (hs : ∀ k,T.quote 0 k = Move.draw) (hb : T.bands 0 = ∅)
    (h : ℕ) (l : List (ℕ × ℕ × Finset ℕ)) (hl : shape T h l) :
    Realize L R V T w h (schedule C start l) := by
  induction l generalizing h with
  | nil =>
    change h=0 at hl
    subst h
    intro d k n hd
    cases d with
    | zero => omega
    | succ d => simp only [table,step,hs,hb,sum_empty,schedule,base,hw]
  | cons f l ih =>
    rcases f with ⟨z,k,H⟩
    rw [shape] at hl
    obtain ⟨rfl,hh,hd,rfl,hq,hl⟩ := hl
    rw [schedule]
    refine realizeRow hh hd hw (hc _) hq ?_ (ih _ hl)
    intro b k g
    simp only [emit,hc]

#print axioms compiled

def wordCode (q slot h : ℕ) :=
  let j := Nat.log2 (h + if slot ≥ 10 then 4 else 2)
  let i := ((PhysicalSum.ChainRim.planes.getD ((q-3)*12 + slot) 0) >>> (10*j)) % 1024
  PhysicalSum.ChainRim.data.getD i 0

theorem wordEq (q slot h : ℕ) (hp : 0 < h) (k : ℕ) :
    PhysicalSum.ChainRim.rule q slot h k = mode (wordCode q slot h) h k := by
  rw [PhysicalSum.ChainRim.rule,if_neg (by omega),mode]
  rw [show PhysicalSum.ChainRim.opcode q slot h k =
        ((wordCode q slot h >>> (2*(k-1)))%4) by rfl]
  generalize ((wordCode q slot h >>> (2*(k-1)))%4) = i
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _+3 => rfl
