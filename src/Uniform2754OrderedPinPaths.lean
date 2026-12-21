import Uniform2754HighSourceRoot
import Alias29ContactsPairStatus
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews.Pins
open Contacts Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

/-- The number of complete laps in the first 36 directions. -/
abbrev laps : ℕ := 33538055
abbrev Copy := Fin 15 × Fin laps
abbrev Sample := (Site × Bits 8) × Copy

def coding : Bits 36 ≃ Fin (2^36) :=
  Equiv.ofBijective (fun b => ⟨encode 36 b,small 36 b⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => faithful 36 (congrArg Fin.val h),by rw [bitCount,Fintype.card_fin]⟩)

variable (a : Fin 16)

def owner (x : Sample) : Fin 16 := a.succAbove x.2.1

def offset (x : Sample) : Site := ⟨(x.1.1.val + 2049 - ((owner a x).val * 2^36)%2049)%2049,Nat.mod_lt _ (by decide)⟩

def index36 (x : Sample) : Fin (2^36) :=
  ⟨(offset a x).val + 2049 * x.2.2.val,by
    have h : x.2.2.val < 33538055 := x.2.2.isLt
    have t : (offset a x).val < 2049 := (offset a x).isLt
    omega⟩

def core (x : Sample) : Core 0 :=
  Window.patch 0 0 (Window.patch 0 36 (owner a x,fun _ => false) x.1.2)
    (coding.symm (index36 a x))

def path (x : Sample) := routeOf 0 (core a x)

theorem code (x : Sample) : encode 36 (read (path a x) 0 36) = (index36 a x).val := by
  unfold path core
  rw [Window.patchBits 0 (by decide : 0+36 ≤ 44)]
  exact congrArg Fin.val (coding.apply_symm_apply (index36 a x))

theorem pinned (x : Sample) : (path a x).site 36 = x.1.1 := by
  apply Fin.ext
  rw [path,initialPosition,initialIndex]
  change ((owner a x).val * 2^36 + encode 36 (read (path a x) 0 36)) % 2049 = _
  rw [code]
  have ht : x.1.1.val < 2049 := x.1.1.isLt
  simp only [index36,offset]
  omega

theorem tail (x : Sample) : read (path a x) 36 8 = x.1.2 := by
  funext i
  simp only [path,core,read,routeOf,dif_pos (show 36+i.val < 44 by omega),Window.patch,
    dif_neg (show ¬(0 ≤ 36+i.val ∧ 36+i.val < 0+36) by omega),
    dif_pos (show 36 ≤ 36+i.val ∧ 36+i.val < 36+8 by omega),Nat.add_sub_cancel_left]

theorem uniqueCore : Function.Injective (core a) := by
  intro x y h
  have e : path a x = path a y := congrArg (routeOf 0) h
  have z : x.1.1 = y.1.1 := by rw [← pinned a x,← pinned a y,e]
  have b : x.1.2 = y.1.2 := by rw [← tail a x,← tail a y,e]
  have r : owner a x = owner a y := congrArg Prod.fst h
  have c : x.2.1 = y.2.1 := Fin.succAbove_right_injective r
  have t : (index36 a x).val = (index36 a y).val := by rw [← code,← code,e]
  refine Prod.ext (Prod.ext z b) (Prod.ext c (Fin.ext ?_))
  simp only [index36,offset,z,r] at t
  omega

#print axioms uniqueCore
#print axioms pinned
#print axioms tail
