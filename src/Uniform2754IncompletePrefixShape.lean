import Uniform2754IncompletePrefixRescale
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Forest
variable {f : FrameOf} {p : Tapes (Fin q)} {h c : ℕ} {g d : ℤ}

def stage (s : Finset Spot) := s.sup (fun z => z.1+1)

def shapes (g : ℤ) (h : ℕ) (d : ℤ) (c b : ℕ) :=
  (slotsHere g h).powerset.filter fun s => s.card = c ∧ stage s = b ∧
    ∃ ys : List Spot, ys.toFinset = s ∧
      Many.Steps (arcs g b) (d / size (h-b)) (g*size b) (-1) 0 ys

theorem shape {xs : List (Mark (Fin q))} (pos : 0 < g) (small : g*size h ≤ 1024)
    (tr : ((Many.fields f p t h g).clip (g*size h-d)).Trail d (g*size h-d) (-1) 0 xs)
    (len : xs.length = c) (nonempty : 0 < c) :
    ∃ b, 1 ≤ b ∧ b ≤ h ∧ ∃ s ∈ shapes g h d c b, licensed f p t g s := by
  let s := (xs.map project).toFinset
  have sub : s ⊆ slotsHere g h := inside (trace tr)
  have card : s.card = c := by
    unfold s
    rw [List.toFinset_card_of_nodup (distinct (trace tr)),List.length_map,len]
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < s.card)
  have upper : stage s ≤ h := Finset.sup_le fun y hy => ((slotsMem _).mp (sub hy)).1
  have early : ∀ z ∈ s, z.1 < stage s := fun z hz => Finset.le_sup (f:=fun z : Spot => z.1+1) hz
  refine ⟨stage s,le_trans (Nat.succ_le_succ (Nat.zero_le z.1))
    (le_sup (f:=fun z : Spot => z.1+1) hz),upper,s,
    mem_filter.mpr ⟨mem_powerset.mpr sub,card,rfl,xs.map project,rfl,rescale tr upper early⟩,?_⟩
  apply shrinkLicense (assignSlots (f:=f) (p:=p) (t:=t) pos small)
  intro y hy
  refine mem_filter.mpr ⟨sub hy,?_⟩
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
  exact ⟨m.key,(Cover.Band.Trail.after _ tr m hm).1.2⟩

#print axioms shape
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
