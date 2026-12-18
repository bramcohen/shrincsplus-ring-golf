import Alias29ContactsCuts
namespace Short2755.Primary.RootGame.Alias29.FastPairs
open PhysicalRanks Contacts Contacts.Masks
set_option maxHeartbeats 1100000
set_option maxRecDepth 5000

def shape (s t l r : Bool) (i : Fin 4) := if i=0 then s else if i=1 then t else if i=2 then l else r

def lane (u v : Bool) (m : Mask) (d : Site) (h g : Bool) :=
  (cuts ⟨d,h,g,word 0⟩ ⟨0,u,v,word 0⟩ m).index

def four (u v : Bool) (m : Mask) (d : Site) :=
  [lane u v m d false false,lane u v m d false true,lane u v m d true false,lane u v m d true true]
def sides (u v : Bool) (m : Mask) :=
  (four u v m 0, [1536,1024,512,1537,1025,513].flatMap (four u v m))

def sideCount (q : Nat → Nat) (l : List Nat) := (l.map q).sum
def applyRow (q : Nat → Nat) (f : Nat → Nat → Int) (u v : Bool) (m : Mask) :=
  f (sideCount q (sides u v m).1) (sideCount q (sides u v m).2)

theorem c0_0 (q : Nat → Nat) (f : Nat → Nat → Int) (_z : q 16 = 0) :
    applyRow q f false false (shape false false false false) = f (4 * q 0) (24 * q 0) := by
  have h : sides false false (shape false false false false) = ([0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c0_1 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false false (shape true false false false) = f (2 * q 0 + 1 * q 2) (18 * q 0 + 3 * q 2) := by
  have h : sides false false (shape true false false false) = ([2, 16, 0, 0], [0, 0, 0, 0, 0, 0, 2, 16, 0, 0, 16, 2, 16, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c0_2 (q : Nat → Nat) (f : Nat → Nat → Int) (_z : q 16 = 0) :
    applyRow q f false false (shape false true false false) = f (2 * q 0 + 1 * q 4 + 1 * q 8) (18 * q 0 + 3 * q 4 + 3 * q 8) := by
  have h : sides false false (shape false true false false) = ([4, 8, 0, 0], [0, 0, 8, 4, 0, 0, 4, 8, 8, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c0_3 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false false (shape true true false false) = f (2 * q 0 + 1 * q 6) (14 * q 0 + 2 * q 2 + 2 * q 4 + 1 * q 6 + 2 * q 8) := by
  have h : sides false false (shape true true false false) = ([6, 16, 0, 0], [0, 0, 8, 4, 0, 0, 6, 16, 8, 4, 16, 2, 16, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c0_4 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false false (shape false false true false) = f (2 * q 1) (16 * q 0 + 2 * q 1) := by
  have h : sides false false (shape false false true false) = ([1, 1, 16, 16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 16, 16, 16, 0, 0, 16, 16, 1, 1, 0, 0, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c0_5 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false false (shape true false true false) = f (1 * q 3) (14 * q 0 + 2 * q 1 + 1 * q 2) := by
  have h : sides false false (shape true false true false) = ([3, 16, 16, 16], [0, 0, 0, 0, 0, 0, 2, 16, 0, 0, 16, 16, 16, 16, 0, 0, 16, 16, 1, 1, 0, 0, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c0_6 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false false (shape false true true false) = f (1 * q 5 + 1 * q 9) (10 * q 0 + 2 * q 1 + 3 * q 4 + 3 * q 8) := by
  have h : sides false false (shape false true true false) = ([5, 9, 16, 16], [0, 0, 8, 4, 0, 0, 4, 8, 8, 4, 16, 16, 16, 16, 0, 0, 16, 16, 1, 1, 0, 0, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c0_7 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false false (shape true true true false) = f (1 * q 7) (10 * q 0 + 2 * q 1 + 2 * q 4 + 1 * q 6 + 2 * q 8) := by
  have h : sides false false (shape true true true false) = ([7, 16, 16, 16], [0, 0, 8, 4, 0, 0, 6, 16, 8, 4, 16, 16, 16, 16, 0, 0, 16, 16, 1, 1, 0, 0, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c0_8 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false false (shape false false false true) = f (2 * q 1) (16 * q 0 + 2 * q 1) := by
  have h : sides false false (shape false false false true) = ([1, 1, 16, 16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 16, 16, 16, 1, 1, 16, 16, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c0_9 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false false (shape true false false true) = f (1 * q 3) (10 * q 0 + 2 * q 1 + 3 * q 2) := by
  have h : sides false false (shape true false false true) = ([3, 16, 16, 16], [0, 0, 0, 0, 0, 0, 2, 16, 0, 0, 16, 2, 16, 2, 16, 16, 16, 16, 1, 1, 16, 16, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c0_10 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false false (shape false true false true) = f (1 * q 5 + 1 * q 9) (10 * q 0 + 2 * q 1 + 3 * q 4 + 3 * q 8) := by
  have h : sides false false (shape false true false true) = ([5, 9, 16, 16], [0, 0, 8, 4, 0, 0, 4, 8, 8, 4, 0, 0, 0, 0, 16, 16, 16, 16, 1, 1, 16, 16, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c0_11 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false false (shape true true false true) = f (1 * q 7) (6 * q 0 + 2 * q 1 + 2 * q 2 + 2 * q 4 + 1 * q 6 + 2 * q 8) := by
  have h : sides false false (shape true true false true) = ([7, 16, 16, 16], [0, 0, 8, 4, 0, 0, 6, 16, 8, 4, 16, 2, 16, 2, 16, 16, 16, 16, 1, 1, 16, 16, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c0_12 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false false (shape false false true true) = f (2 * q 1) (12 * q 0 + 2 * q 1) := by
  have h : sides false false (shape false false true true) = ([1, 1, 16, 16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 16, 16, 16, 16, 16, 16, 16, 1, 1, 16, 16, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c0_13 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false false (shape true false true true) = f (1 * q 3) (10 * q 0 + 2 * q 1 + 1 * q 2) := by
  have h : sides false false (shape true false true true) = ([3, 16, 16, 16], [0, 0, 0, 0, 0, 0, 2, 16, 0, 0, 16, 16, 16, 16, 16, 16, 16, 16, 1, 1, 16, 16, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c0_14 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false false (shape false true true true) = f (1 * q 5 + 1 * q 9) (6 * q 0 + 2 * q 1 + 3 * q 4 + 3 * q 8) := by
  have h : sides false false (shape false true true true) = ([5, 9, 16, 16], [0, 0, 8, 4, 0, 0, 4, 8, 8, 4, 16, 16, 16, 16, 16, 16, 16, 16, 1, 1, 16, 16, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c0_15 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false false (shape true true true true) = f (1 * q 7) (6 * q 0 + 2 * q 1 + 2 * q 4 + 1 * q 6 + 2 * q 8) := by
  have h : sides false false (shape true true true true) = ([7, 16, 16, 16], [0, 0, 8, 4, 0, 0, 6, 16, 8, 4, 16, 16, 16, 16, 16, 16, 16, 16, 1, 1, 16, 16, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c1_0 (q : Nat → Nat) (f : Nat → Nat → Int) (_z : q 16 = 0) :
    applyRow q f false true (shape false false false false) = f (4 * q 0) (24 * q 0) := by
  have h : sides false true (shape false false false false) = ([0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c1_1 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false true (shape true false false false) = f (2 * q 0 + 1 * q 2) (18 * q 0 + 3 * q 2) := by
  have h : sides false true (shape true false false false) = ([16, 2, 0, 0], [0, 0, 2, 16, 0, 0, 16, 2, 2, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c1_2 (q : Nat → Nat) (f : Nat → Nat → Int) (_z : q 16 = 0) :
    applyRow q f false true (shape false true false false) = f (2 * q 0 + 1 * q 4 + 1 * q 8) (18 * q 0 + 3 * q 4 + 3 * q 8) := by
  have h : sides false true (shape false true false false) = ([8, 4, 0, 0], [0, 0, 0, 0, 0, 0, 8, 4, 0, 0, 4, 8, 4, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c1_3 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false true (shape true true false false) = f (2 * q 0 + 1 * q 6) (14 * q 0 + 2 * q 2 + 2 * q 4 + 1 * q 6 + 2 * q 8) := by
  have h : sides false true (shape true true false false) = ([16, 6, 0, 0], [0, 0, 2, 16, 0, 0, 16, 6, 2, 16, 4, 8, 4, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c1_4 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false true (shape false false true false) = f (2 * q 1) (16 * q 0 + 2 * q 1) := by
  have h : sides false true (shape false false true false) = ([1, 1, 16, 16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 16, 16, 16, 0, 0, 16, 16, 1, 1, 0, 0, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c1_5 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false true (shape true false true false) = f (1 * q 3) (10 * q 0 + 2 * q 1 + 3 * q 2) := by
  have h : sides false true (shape true false true false) = ([16, 3, 16, 16], [0, 0, 2, 16, 0, 0, 16, 2, 2, 16, 16, 16, 16, 16, 0, 0, 16, 16, 1, 1, 0, 0, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c1_6 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false true (shape false true true false) = f (1 * q 5 + 1 * q 9) (14 * q 0 + 2 * q 1 + 1 * q 4 + 1 * q 8) := by
  have h : sides false true (shape false true true false) = ([9, 5, 16, 16], [0, 0, 0, 0, 0, 0, 8, 4, 0, 0, 16, 16, 16, 16, 0, 0, 16, 16, 1, 1, 0, 0, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c1_7 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false true (shape true true true false) = f (1 * q 7) (10 * q 0 + 2 * q 1 + 2 * q 2 + 1 * q 6) := by
  have h : sides false true (shape true true true false) = ([16, 7, 16, 16], [0, 0, 2, 16, 0, 0, 16, 6, 2, 16, 16, 16, 16, 16, 0, 0, 16, 16, 1, 1, 0, 0, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c1_8 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false true (shape false false false true) = f (2 * q 1) (16 * q 0 + 2 * q 1) := by
  have h : sides false true (shape false false false true) = ([1, 1, 16, 16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 16, 16, 16, 1, 1, 16, 16, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c1_9 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false true (shape true false false true) = f (1 * q 3) (10 * q 0 + 2 * q 1 + 3 * q 2) := by
  have h : sides false true (shape true false false true) = ([16, 3, 16, 16], [0, 0, 2, 16, 0, 0, 16, 2, 2, 16, 0, 0, 0, 0, 16, 16, 16, 16, 1, 1, 16, 16, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c1_10 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false true (shape false true false true) = f (1 * q 5 + 1 * q 9) (10 * q 0 + 2 * q 1 + 3 * q 4 + 3 * q 8) := by
  have h : sides false true (shape false true false true) = ([9, 5, 16, 16], [0, 0, 0, 0, 0, 0, 8, 4, 0, 0, 4, 8, 4, 8, 16, 16, 16, 16, 1, 1, 16, 16, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c1_11 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false true (shape true true false true) = f (1 * q 7) (6 * q 0 + 2 * q 1 + 2 * q 2 + 2 * q 4 + 1 * q 6 + 2 * q 8) := by
  have h : sides false true (shape true true false true) = ([16, 7, 16, 16], [0, 0, 2, 16, 0, 0, 16, 6, 2, 16, 4, 8, 4, 8, 16, 16, 16, 16, 1, 1, 16, 16, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c1_12 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false true (shape false false true true) = f (2 * q 1) (12 * q 0 + 2 * q 1) := by
  have h : sides false true (shape false false true true) = ([1, 1, 16, 16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 16, 16, 16, 16, 16, 16, 16, 1, 1, 16, 16, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c1_13 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false true (shape true false true true) = f (1 * q 3) (6 * q 0 + 2 * q 1 + 3 * q 2) := by
  have h : sides false true (shape true false true true) = ([16, 3, 16, 16], [0, 0, 2, 16, 0, 0, 16, 2, 2, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 1, 16, 16, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c1_14 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false true (shape false true true true) = f (1 * q 5 + 1 * q 9) (10 * q 0 + 2 * q 1 + 1 * q 4 + 1 * q 8) := by
  have h : sides false true (shape false true true true) = ([9, 5, 16, 16], [0, 0, 0, 0, 0, 0, 8, 4, 0, 0, 16, 16, 16, 16, 16, 16, 16, 16, 1, 1, 16, 16, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c1_15 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f false true (shape true true true true) = f (1 * q 7) (6 * q 0 + 2 * q 1 + 2 * q 2 + 1 * q 6) := by
  have h : sides false true (shape true true true true) = ([16, 7, 16, 16], [0, 0, 2, 16, 0, 0, 16, 6, 2, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 1, 16, 16, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c2_0 (q : Nat → Nat) (f : Nat → Nat → Int) (_z : q 16 = 0) :
    applyRow q f true false (shape false false false false) = f (4 * q 0) (24 * q 0) := by
  have h : sides true false (shape false false false false) = ([0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c2_1 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true false (shape true false false false) = f (2 * q 0 + 1 * q 2) (18 * q 0 + 3 * q 2) := by
  have h : sides true false (shape true false false false) = ([0, 0, 2, 16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 2, 2, 16, 0, 0, 16, 2, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c2_2 (q : Nat → Nat) (f : Nat → Nat → Int) (_z : q 16 = 0) :
    applyRow q f true false (shape false true false false) = f (2 * q 0 + 1 * q 4 + 1 * q 8) (18 * q 0 + 3 * q 4 + 3 * q 8) := by
  have h : sides true false (shape false true false false) = ([0, 0, 4, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 4, 8, 4, 0, 0, 4, 8, 0, 0, 0, 0, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c2_3 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true false (shape true true false false) = f (2 * q 0 + 1 * q 6) (14 * q 0 + 2 * q 2 + 2 * q 4 + 1 * q 6 + 2 * q 8) := by
  have h : sides true false (shape true true false false) = ([0, 0, 6, 16], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 4, 8, 4, 16, 2, 6, 16, 0, 0, 16, 2, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c2_4 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true false (shape false false true false) = f (2 * q 1) (16 * q 0 + 2 * q 1) := by
  have h : sides true false (shape false false true false) = ([16, 16, 1, 1], [0, 0, 16, 16, 1, 1, 16, 16, 16, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c2_5 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true false (shape true false true false) = f (1 * q 3) (10 * q 0 + 2 * q 1 + 3 * q 2) := by
  have h : sides true false (shape true false true false) = ([16, 16, 3, 16], [0, 0, 16, 16, 1, 1, 16, 16, 16, 16, 0, 0, 0, 0, 16, 2, 2, 16, 0, 0, 16, 2, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c2_6 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true false (shape false true true false) = f (1 * q 5 + 1 * q 9) (10 * q 0 + 2 * q 1 + 3 * q 4 + 3 * q 8) := by
  have h : sides true false (shape false true true false) = ([16, 16, 5, 9], [0, 0, 16, 16, 1, 1, 16, 16, 16, 16, 8, 4, 8, 4, 0, 0, 4, 8, 0, 0, 0, 0, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c2_7 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true false (shape true true true false) = f (1 * q 7) (6 * q 0 + 2 * q 1 + 2 * q 2 + 2 * q 4 + 1 * q 6 + 2 * q 8) := by
  have h : sides true false (shape true true true false) = ([16, 16, 7, 16], [0, 0, 16, 16, 1, 1, 16, 16, 16, 16, 8, 4, 8, 4, 16, 2, 6, 16, 0, 0, 16, 2, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c2_8 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true false (shape false false false true) = f (2 * q 1) (16 * q 0 + 2 * q 1) := by
  have h : sides true false (shape false false false true) = ([16, 16, 1, 1], [0, 0, 0, 0, 1, 1, 16, 16, 0, 0, 16, 16, 16, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c2_9 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true false (shape true false false true) = f (1 * q 3) (10 * q 0 + 2 * q 1 + 3 * q 2) := by
  have h : sides true false (shape true false false true) = ([16, 16, 3, 16], [0, 0, 0, 0, 1, 1, 16, 16, 0, 0, 16, 16, 16, 16, 16, 2, 2, 16, 0, 0, 16, 2, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c2_10 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true false (shape false true false true) = f (1 * q 5 + 1 * q 9) (14 * q 0 + 2 * q 1 + 1 * q 4 + 1 * q 8) := by
  have h : sides true false (shape false true false true) = ([16, 16, 5, 9], [0, 0, 0, 0, 1, 1, 16, 16, 0, 0, 16, 16, 16, 16, 0, 0, 4, 8, 0, 0, 0, 0, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c2_11 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true false (shape true true false true) = f (1 * q 7) (10 * q 0 + 2 * q 1 + 2 * q 2 + 1 * q 6) := by
  have h : sides true false (shape true true false true) = ([16, 16, 7, 16], [0, 0, 0, 0, 1, 1, 16, 16, 0, 0, 16, 16, 16, 16, 16, 2, 6, 16, 0, 0, 16, 2, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c2_12 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true false (shape false false true true) = f (2 * q 1) (12 * q 0 + 2 * q 1) := by
  have h : sides true false (shape false false true true) = ([16, 16, 1, 1], [0, 0, 16, 16, 1, 1, 16, 16, 16, 16, 16, 16, 16, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c2_13 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true false (shape true false true true) = f (1 * q 3) (6 * q 0 + 2 * q 1 + 3 * q 2) := by
  have h : sides true false (shape true false true true) = ([16, 16, 3, 16], [0, 0, 16, 16, 1, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 2, 16, 0, 0, 16, 2, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c2_14 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true false (shape false true true true) = f (1 * q 5 + 1 * q 9) (10 * q 0 + 2 * q 1 + 1 * q 4 + 1 * q 8) := by
  have h : sides true false (shape false true true true) = ([16, 16, 5, 9], [0, 0, 16, 16, 1, 1, 16, 16, 16, 16, 16, 16, 16, 16, 0, 0, 4, 8, 0, 0, 0, 0, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c2_15 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true false (shape true true true true) = f (1 * q 7) (6 * q 0 + 2 * q 1 + 2 * q 2 + 1 * q 6) := by
  have h : sides true false (shape true true true true) = ([16, 16, 7, 16], [0, 0, 16, 16, 1, 1, 16, 16, 16, 16, 16, 16, 16, 16, 16, 2, 6, 16, 0, 0, 16, 2, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c3_0 (q : Nat → Nat) (f : Nat → Nat → Int) (_z : q 16 = 0) :
    applyRow q f true true (shape false false false false) = f (4 * q 0) (24 * q 0) := by
  have h : sides true true (shape false false false false) = ([0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c3_1 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true true (shape true false false false) = f (2 * q 0 + 1 * q 2) (18 * q 0 + 3 * q 2) := by
  have h : sides true true (shape true false false false) = ([0, 0, 16, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 16, 2, 16, 0, 0, 16, 2, 0, 0, 0, 0, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c3_2 (q : Nat → Nat) (f : Nat → Nat → Int) (_z : q 16 = 0) :
    applyRow q f true true (shape false true false false) = f (2 * q 0 + 1 * q 4 + 1 * q 8) (18 * q 0 + 3 * q 4 + 3 * q 8) := by
  have h : sides true true (shape false true false false) = ([0, 0, 8, 4], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 8, 8, 4, 0, 0, 4, 8, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c3_3 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true true (shape true true false false) = f (2 * q 0 + 1 * q 6) (14 * q 0 + 2 * q 2 + 2 * q 4 + 1 * q 6 + 2 * q 8) := by
  have h : sides true true (shape true true false false) = ([0, 0, 16, 6], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 16, 2, 16, 4, 8, 16, 6, 0, 0, 4, 8, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c3_4 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true true (shape false false true false) = f (2 * q 1) (16 * q 0 + 2 * q 1) := by
  have h : sides true true (shape false false true false) = ([16, 16, 1, 1], [0, 0, 16, 16, 1, 1, 16, 16, 16, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c3_5 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true true (shape true false true false) = f (1 * q 3) (10 * q 0 + 2 * q 1 + 3 * q 2) := by
  have h : sides true true (shape true false true false) = ([16, 16, 16, 3], [0, 0, 16, 16, 1, 1, 16, 16, 16, 16, 2, 16, 2, 16, 0, 0, 16, 2, 0, 0, 0, 0, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c3_6 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true true (shape false true true false) = f (1 * q 5 + 1 * q 9) (10 * q 0 + 2 * q 1 + 3 * q 4 + 3 * q 8) := by
  have h : sides true true (shape false true true false) = ([16, 16, 9, 5], [0, 0, 16, 16, 1, 1, 16, 16, 16, 16, 0, 0, 0, 0, 4, 8, 8, 4, 0, 0, 4, 8, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c3_7 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true true (shape true true true false) = f (1 * q 7) (6 * q 0 + 2 * q 1 + 2 * q 2 + 2 * q 4 + 1 * q 6 + 2 * q 8) := by
  have h : sides true true (shape true true true false) = ([16, 16, 16, 7], [0, 0, 16, 16, 1, 1, 16, 16, 16, 16, 2, 16, 2, 16, 4, 8, 16, 6, 0, 0, 4, 8, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c3_8 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true true (shape false false false true) = f (2 * q 1) (16 * q 0 + 2 * q 1) := by
  have h : sides true true (shape false false false true) = ([16, 16, 1, 1], [0, 0, 0, 0, 1, 1, 16, 16, 0, 0, 16, 16, 16, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c3_9 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true true (shape true false false true) = f (1 * q 3) (14 * q 0 + 2 * q 1 + 1 * q 2) := by
  have h : sides true true (shape true false false true) = ([16, 16, 16, 3], [0, 0, 0, 0, 1, 1, 16, 16, 0, 0, 16, 16, 16, 16, 0, 0, 16, 2, 0, 0, 0, 0, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c3_10 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true true (shape false true false true) = f (1 * q 5 + 1 * q 9) (10 * q 0 + 2 * q 1 + 3 * q 4 + 3 * q 8) := by
  have h : sides true true (shape false true false true) = ([16, 16, 9, 5], [0, 0, 0, 0, 1, 1, 16, 16, 0, 0, 16, 16, 16, 16, 4, 8, 8, 4, 0, 0, 4, 8, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c3_11 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true true (shape true true false true) = f (1 * q 7) (10 * q 0 + 2 * q 1 + 2 * q 4 + 1 * q 6 + 2 * q 8) := by
  have h : sides true true (shape true true false true) = ([16, 16, 16, 7], [0, 0, 0, 0, 1, 1, 16, 16, 0, 0, 16, 16, 16, 16, 4, 8, 16, 6, 0, 0, 4, 8, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c3_12 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true true (shape false false true true) = f (2 * q 1) (12 * q 0 + 2 * q 1) := by
  have h : sides true true (shape false false true true) = ([16, 16, 1, 1], [0, 0, 16, 16, 1, 1, 16, 16, 16, 16, 16, 16, 16, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c3_13 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true true (shape true false true true) = f (1 * q 3) (10 * q 0 + 2 * q 1 + 1 * q 2) := by
  have h : sides true true (shape true false true true) = ([16, 16, 16, 3], [0, 0, 16, 16, 1, 1, 16, 16, 16, 16, 16, 16, 16, 16, 0, 0, 16, 2, 0, 0, 0, 0, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c3_14 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true true (shape false true true true) = f (1 * q 5 + 1 * q 9) (6 * q 0 + 2 * q 1 + 3 * q 4 + 3 * q 8) := by
  have h : sides true true (shape false true true true) = ([16, 16, 9, 5], [0, 0, 16, 16, 1, 1, 16, 16, 16, 16, 16, 16, 16, 16, 4, 8, 8, 4, 0, 0, 4, 8, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

theorem c3_15 (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    applyRow q f true true (shape true true true true) = f (1 * q 7) (6 * q 0 + 2 * q 1 + 2 * q 4 + 1 * q 6 + 2 * q 8) := by
  have h : sides true true (shape true true true true) = ([16, 16, 16, 7], [0, 0, 16, 16, 1, 1, 16, 16, 16, 16, 16, 16, 16, 16, 4, 8, 16, 6, 0, 0, 4, 8, 0, 0]) := by decide +kernel
  rewrite [applyRow,h]
  clear h
  simp only [sideCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z]
  simp only [←Nat.add_assoc,Nat.add_zero];apply congrArg₂ f <;> omega

def parity (s : Bool) : Int := if s then -1 else 1
def sign4 (s t l r : Bool) := parity s * parity t * parity l * parity r
def complete (q : Nat → Nat) (f : Nat → Nat → Int) :=
  ∑ u : Bool, ∑ v : Bool, ∑ s : Bool, ∑ t : Bool, ∑ l : Bool, ∑ r : Bool,
    sign4 s t l r * applyRow q f u v (shape s t l r)
set_option maxHeartbeats 2000000 in
theorem assess (q : Nat → Nat) (f : Nat → Nat → Int) (z : q 16 = 0) :
    complete q f = formula f q := by
  simp only [complete,Fintype.sum_bool,sign4,parity,Bool.false_eq_true,↓reduceIte,
    c0_0 q f z, c0_1 q f z, c0_2 q f z, c0_3 q f z, c0_4 q f z, c0_5 q f z, c0_6 q f z, c0_7 q f z, c0_8 q f z, c0_9 q f z, c0_10 q f z, c0_11 q f z, c0_12 q f z, c0_13 q f z, c0_14 q f z, c0_15 q f z, c1_0 q f z, c1_1 q f z, c1_2 q f z, c1_3 q f z, c1_4 q f z, c1_5 q f z, c1_6 q f z, c1_7 q f z, c1_8 q f z, c1_9 q f z, c1_10 q f z, c1_11 q f z, c1_12 q f z, c1_13 q f z, c1_14 q f z, c1_15 q f z, c2_0 q f z, c2_1 q f z, c2_2 q f z, c2_3 q f z, c2_4 q f z, c2_5 q f z, c2_6 q f z, c2_7 q f z, c2_8 q f z, c2_9 q f z, c2_10 q f z, c2_11 q f z, c2_12 q f z, c2_13 q f z, c2_14 q f z, c2_15 q f z, c3_0 q f z, c3_1 q f z, c3_2 q f z, c3_3 q f z, c3_4 q f z, c3_5 q f z, c3_6 q f z, c3_7 q f z, c3_8 q f z, c3_9 q f z, c3_10 q f z, c3_11 q f z, c3_12 q f z, c3_13 q f z, c3_14 q f z, c3_15 q f z]
  unfold formula
  ring
#print axioms assess
end Short2755.Primary.RootGame.Alias29.FastPairs
