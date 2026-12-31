import Alias29ExternalFunded
import Alias29Wire

namespace Short2755.Primary.RootGame.Alias29.Column
open Finset ShrincsGolfCandidate.CodeW
abbrev cols := Alt131.Bucket.N
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option exponentiation.threshold 10000
local instance : NeZero cols := ⟨by decide +kernel⟩

abbrev Label := Fin 524288 × Fin cols
def number (p : Label) := p.2.val * 524288 + p.1.val
theorem components (p : Label) :
    number p < Alt131.radix ∧ number p % 524288 = p.1.val ∧ number p / 524288 = p.2.val := by
  unfold number
  have h : Alt131.radix = cols * 524288 := Alt131.Bucket.split.2
  have := p.2.isLt
  omega

def twist (j : Fin cols) : Label ≃ Label :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.addRight j)

variable {J : Type} [Fintype J]
abbrev Table (J : Type) := J → Label
def rotate (j : Fin cols) : Table J ≃ Table J :=
  Equiv.piCongrRight (fun _ => twist j)

/-- The top-side search can use equality, duplicates and the 19-bit matching residue
at every step, including fallback. All other randomness is fixed in the policy. -/
structure View (J : Type) where
  low : J → Fin 524288
  equal : J → J → Bool
def view (z : Table J) : View J :=
  ⟨fun i => (z i).1,fun i l => decide (z i = z l)⟩

omit [Fintype J] in
theorem stable (j : Fin cols) (z : Table J) : view (rotate j z) = view z := by
  unfold view
  congr 1
  funext i l
  exact decide_eq_decide.mpr ((twist j).injective.eq_iff)

structure Policy (J : Type) where
  choose : View J → Option (J × Fin Alt131.radix)
  matched : ∀ v i y, choose v = some (i,y) → (v.low i).val = y.val % 524288

variable (p : Policy J) (reward : Table J → ℚ)
def right (z : Table J) :=
  match p.choose (view z) with
  | none => 0
  | some (_,y) => y.val
def paid (z : Table J) :=
  match p.choose (view z) with
  | none => 0
  | some _ => reward z

def cell (z : Table J) (u : ℕ) (s : Fin 5) : ℚ :=
  match p.choose (view z) with
  | none => 0
  | some (i,y) =>
    let k := u*5 + Alt131.Bucket.rem5 s.val y.val
    if h : k < cols then reward (rotate (⟨k,h⟩ - (z i).2) z) else 0

theorem paidAvg (z : Table J) :
    umean (Fin cols) (fun j => paid p reward (rotate j z)) =
    RootGame.uniform (right p z) (cell p reward z) := by
  unfold paid right cell
  simp only [stable]
  cases e : p.choose (view z) with
  | none => simp [RootGame.uniform,umean]
  | some val =>
    obtain ⟨i,y⟩ := val
    let g := fun k : Fin cols => reward (rotate (k-(z i).2) z)
    have eq : umean (Fin cols) (fun j => reward (rotate j z)) = umean (Fin cols) g := by
      refine Eq.trans ?_ (umean_equiv (Equiv.addLeft (z i).2) g)
      exact umean_congr fun j => by simp only [g,Equiv.coe_addLeft,add_sub_cancel_left]
    refine eq.trans ?_
    rw [umean,Fintype.card_fin,RootGame.uniform,←Fin.sum_univ_eq_sum_range]
    refine congrArg (fun t : ℚ => t / (cols:ℚ)) ?_
    apply sum_congr rfl
    intro k _
    have recover := (Alt131.Bucket.cell y.val k.val k.isLt).2.1
    simp only [RootGame.residue,recover,dif_pos k.isLt,g]

theorem orbit :
    umean (Table J) (paid p reward) =
    umean (Table J) (fun z => RootGame.uniform (right p z) (cell p reward z)) := by
  refine Eq.trans (umean_const (Fin cols) _).symm ?_
  refine Eq.trans (umean_congr (fun j => (umean_equiv (rotate j) (paid p reward)).symm)) ?_
  rw [Event.switchMean]
  exact umean_congr (paidAvg p reward)
#print axioms orbit
end
end Short2755.Primary.RootGame.Alias29.Column

-- rss41004
