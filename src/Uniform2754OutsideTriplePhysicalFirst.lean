import Uniform2754OrdinaryHistoryBoxes
import Uniform2754OrdinaryHistoryAdmission
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Physical
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

def bit (j : ℕ) (k : Fin 3) (r : Ticket) (s : Fin 3) (x : Fin 3 → Ticket) :=
  (firstFrame k r j).turnBit ((Event.path k (x 2)).dir (j+1+near s))

def Eligible (j : ℕ) (k : Fin 3) (r x : Ticket) (d : ℕ) :=
  2 ≤ d ∧ j+1+d ≤ 44 ∧ Demand (Event.path k x) (Event.path k r) (j+1+d)

def First (j : ℕ) (k : Fin 3) (r x : Ticket) (d : ℕ) :=
  Eligible j k r x d ∧ ∀ b, Eligible j k r x b → d ≤ b

def firstAge (j : ℕ) (k : Fin 3) (r x : Ticket) : Option ℕ :=
  if h : ∃ d, Eligible j k r x d then some (Nat.find h) else none

variable {j n d e : ℕ} {k : Fin 3} {r x : Ticket} {a : Bucket n} {v : Names n}

theorem First.unique (h : First j k r x d) (g : First j k r x e) : d=e :=
  le_antisymm (h.2 _ g.1) (g.2 _ h.1)

theorem firstAge_some : firstAge j k r x = some d ↔ First j k r x d := by
  unfold firstAge
  split
  · rename_i h
    have f : First j k r x (Nat.find h) :=
      ⟨Nat.find_spec h,fun _ hd => Nat.find_min' h hd⟩
    simp only [Option.some.injEq]
    exact ⟨fun e => e ▸ f,fun g => f.unique g⟩
  · rename_i h
    exact ⟨by simp,fun g => (h ⟨_,g.1⟩).elim⟩

theorem firstAge_none : firstAge j k r x = none ↔ ¬ ∃ d, Eligible j k r x d := by
  unfold firstAge
  split <;> simp_all

theorem First.excludes (h : First j k r x d) (he : 2 ≤ e) (lt : e < d) :
    ¬ Demand (Event.path k x) (Event.path k r) (j+1+e) := by
  intro demand
  have := h.1.2.1
  exact (not_le.mpr lt) (h.2 e ⟨he,by omega,demand⟩)

def destination (h : First j k r x d) (b : Bool) (ok : d ≤ 9 → b=false) :
    Destination k r j where
  path := Event.path k x
  d := d
  age := d
  bit := b
  low := h.1.1
  first := fun he => ⟨ok he,h.1.2.2⟩
  ready := le_rfl
  valid := h.1.2.1

theorem inwardShared (h : pins j k a r v)
    (hb : bit j k r v.1 (fun i => a (v.2 i)) = true)
    {y : Site} (hy : (firstFrame k r j).atSite (near v.1) y (size (near v.1))) :
    (Event.path k (a (v.2 2))).site (j+1+near v.1+1) =
      step y ((firstFrame k r j).turnBit false) := by
  have z : (firstFrame k r j).atSite (near v.1)
      ((Event.path k (a (v.2 2))).site (j+1+near v.1)) (1024+size (near v.1)) :=
    h.2.2.2.2.2
  have eq := congrArg (firstFrame k r j).turnBit hb
  unfold bit at eq
  rw [unturn] at eq
  rw [Path.follows,eq]
  exact sharedNear z hy

theorem namedStart (h : pins j k a r v) (i : Fin 3) :
    (firstFrame k r j).atSite (level (far v.1) (near v.1) i)
      ((Event.path k (a (v.2 i))).site (arrival j v.1 i))
      (startSite (near v.1) (bit j k r v.1 (fun h => a (v.2 h))).toNat i) :=
  namesStart h i

#print axioms firstAge_some
#print axioms inwardShared
#print axioms namedStart
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Physical
