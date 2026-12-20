import Uniform2754HighSourceOrderedEventOrdEarlyCoordinates
import Uniform2754HighSourceOrderedEventOrdEarlyCut8
import Uniform2754HighSourceOrderedEventOrdEarlyDays

/-! The fixed window in walk coordinates. The starts at date eight
are exactly the modular image of the signed interval with the path
and root excluded. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
open Finset RunChain ForestMass ForestJoint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

def startPos (bit : ℕ → Bool) (z : Position) : Prop :=
  z ≠ 0 ∧ z ≠ rootPos bit 8 ∧
    ∃ j : ℤ, (-64 : ℤ) * (high bit : ℤ) - 63 ≤ j ∧
      j ≤ 255 - 64 * (high bit : ℤ) ∧ z = -2 * (j : Position)

def near (bit : ℕ → Bool) (t : ℕ) (z : Position) : Prop :=
  z ≠ rootPos bit t ∧ (t = 11 → z ≠ 0) ∧ ∃ j : ℤ, -4 ≤ j ∧ j ≤ 5 ∧ z = (j : Position)

def window (path : ℕ → Site) (bit : ℕ → Bool) : Finset Pin :=
  days.biUnion fun i => (univ.filter fun x => near bit i.val (pos path i.val x)).image
    (fun x => (i.val,x))

variable (path : ℕ → Site) (bit : ℕ → Bool) (hp : ∀ t, path (t+1) = step (path t) (bit t))

include hp in
theorem mem_start_pos (x : Site) :
    x ∈ starts8 path bit ↔ startPos bit (pos path 8 x) := by
  have hz : pos path 8 x = 0 ↔ x = path 8 := by
    rw [← pos_self path 8, (pos_bijective path 8).1.eq_iff]
  have he (j : ℤ) : pos path 8 x = -2 * (j : Position) ↔
      ForestMass.off path 8 x = (j : Position) := by
    refine ⟨fun h => ?_,fun h => by rw [pos,h]⟩
    rw [← off_pos,h,← mul_assoc,show (1024 : Position)* -2 = 1 by decide,one_mul]
  simp only [starts8,mem_filter,mem_univ,true_and,startPos,ne_eq,hz,he,
    pos_root path bit hp (t:=8) (by decide) (by decide)]

theorem mem_window (t : ℕ) (x : Site) :
    (t,x) ∈ window path bit ↔ 11 ≤ t ∧ t ≤ 13 ∧ near bit t (pos path t x) := by
  constructor
  · intro h
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp h
    obtain ⟨y,hy,he⟩ := mem_image.mp hx
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨(mem_filter.mp hi).2.1,(mem_filter.mp hi).2.2,(mem_filter.mp hy).2⟩
  rintro ⟨hl,hu,h⟩
  exact mem_biUnion.mpr ⟨⟨t,by omega⟩,mem_filter.mpr ⟨mem_univ _,hl,hu⟩,
    mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩⟩

theorem window_days : InDays (window path bit) := by
  rintro ⟨t,x⟩ h
  obtain ⟨hl,hu,_⟩ := (mem_window path bit t x).mp h
  exact ⟨hl,hu⟩

#print axioms mem_start_pos
#print axioms window_days
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early

/-! Concrete enumeration of the 319 candidate displacements for
independent starts. All arithmetic on retained positions is modular. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
open Finset ForestMass
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

def startAt (bit : ℕ → Bool) (i : ℕ) : Position :=
  -2 * ((i : Position) - (64 * (high bit : Position) + 63))

def startList (bit : ℕ → Bool) : List Position :=
  ((List.range 319).map (startAt bit)).filter fun z => z != 0 && z != rootPos bit 8

variable (bit : ℕ → Bool)

theorem startAt_eq (i : ℕ) : startAt bit i =
    -2 * (((i : ℤ) - 64 * (high bit : ℤ) - 63 : ℤ) : Position) := by
  simp only [startAt,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
  ring

theorem startAt_inj : Set.InjOn (startAt bit) (↑(range 319) : Set ℕ) := by
  intro i hi j hj he
  have h := congrArg (fun x : Position => 1024*x) he
  simp only [startAt,← mul_assoc,show (1024 : Position) * -2 = 1 by decide,one_mul,
    sub_left_inj] at h
  have hh := congrArg (fun x : Position => x.val) h
  have hi' : i < 319 := mem_range.mp hi
  have hj' : j < 319 := mem_range.mp hj
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (show i < 2049 by omega),
    Nat.mod_eq_of_lt (show j < 2049 by omega)] at hh
  exact hh

theorem start_nodup : (startList bit).Nodup := by
  apply List.Nodup.filter
  refine List.Nodup.map_on ?_ List.nodup_range
  exact fun _ hi _ hj he => startAt_inj bit (mem_range.mpr (List.mem_range.mp hi))
    (mem_range.mpr (List.mem_range.mp hj)) he

theorem start_mem (z : Position) : z ∈ startList bit ↔ startPos bit z := by
  simp only [startList,List.mem_filter,List.mem_map,List.mem_range,Bool.and_eq_true,
    bne_iff_ne,startPos]
  constructor
  · rintro ⟨⟨i,hi,rfl⟩,hz,hr⟩
    exact ⟨hz,hr,(i : ℤ) - 64 * (high bit : ℤ) - 63,by omega,by omega,startAt_eq bit i⟩
  rintro ⟨hz,hr,j,hj,hu,he⟩
  refine ⟨⟨(j + 64 * (high bit : ℤ) + 63).toNat,by omega,?_⟩,hz,hr⟩
  rw [startAt_eq,he]
  congr 2
  omega

#print axioms start_mem
#print axioms start_nodup
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
