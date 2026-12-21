import Uniform2754HighSourceOrderedEventOrdEarlyRefs
import Uniform2754HighSourceOrderedEventOrdEarlyTests

/-! Recover the unique selected address from the unit count at a
flagged site. Duplicate visits cannot create a second usable address. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Ref
open Finset RunChain ForestMass
open _root_.Uniform2754.EarlyReplay
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

def pin (a : Ref) : Pin := (a.t+1,a.child)
def addr (a : Ref) : Skeleton.Addr := (a.arm,a.path)
def onBit (zs : List Shape) (d : Skeleton.Addr) := Arm.readBit zs d.1 d.2

def selected (p : Pin) (zs : List Shape) (rs : List Ref) :=
  rs.filter fun a => decide (a.pin = p) && onBit zs a.addr

theorem count_selected (p : Pin) (zs : List Shape) (rs : List Ref) :
    Arm.useCount p (rs.map (read zs)) = (selected p zs rs).length := by
  induction rs with
  | nil => simp [selected,Arm.useCount]
  | cons a rs ih =>
    unfold Arm.useCount selected at ih ⊢
    have h : (read zs a).pin = a.pin := rfl
    have hy : (read zs a).used = onBit zs a.addr := rfl
    simp only [List.map_cons,List.sum_cons,h,hy,List.filter_cons,ih,Bool.and_eq_true,
      decide_eq_true_eq]
    split <;> simp [Nat.add_comm]

theorem unique_selected {p : Pin} {zs : List Shape} {rs : List Ref}
    (h : Arm.useCount p (rs.map (read zs)) = 1) :
    ∃ a ∈ rs, a.pin = p ∧ onBit zs a.addr = true ∧
      ∀ v ∈ rs, v.pin = p → onBit zs v.addr = Skeleton.chosen (some a.addr) v.addr := by
  rw [count_selected] at h
  obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp h
  have he (v : Ref) : v ∈ rs ∧ v.pin = p ∧ onBit zs v.addr = true ↔ v = a := by
    have hv : v ∈ selected p zs rs ↔ v = a := by rw [ha,List.mem_singleton]
    simpa [selected] using hv
  obtain ⟨hm,hp,hy⟩ := (he a).mpr rfl
  refine ⟨a,hm,hp,hy,fun v hv hx => ?_⟩
  by_cases hd : a.addr = v.addr
  · rw [← hd,hy]; simp [Skeleton.chosen]
  have hn : onBit zs v.addr ≠ true := fun hh =>
    hd (congrArg addr ((he v).mp ⟨hv,hx,hh⟩).symm)
  simp [Skeleton.chosen,hd,hn]

#print axioms unique_selected
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Ref
