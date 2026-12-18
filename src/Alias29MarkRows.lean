import Alias29FastRows
namespace Alias29.FastRows
def markC_1 (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ x then cnt b n n n n * (8 * v^0) else 0) + (
  0)

def markC_2 (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ x then cnt b n n n n * (8 * v^0) else 0) + (
  (if n ≤ y then cnt b x n n n * (4 * v^0) else 0) + (
  0))

def markC_3 (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ x then cnt b n n n n * (8 * v^0) else 0) + (
  (if n ≤ y then cnt b x n n n * (4 * v^0) else 0) + (
  (if n ≤ z then cnt b x y n n * (2 * v^0) else 0) + (
  0)))

def markC_4 (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ x then cnt b n n n n * (8 * v^0) else 0) + (
  (if n ≤ y then cnt b x n n n * (4 * v^0) else 0) + (
  (if n ≤ z then cnt b x y n n * (2 * v^0) else 0) + (
  (if n ≤ w then cnt b x y z n * (1 * v^0) else 0) + (
  cnt b x y z w * (1 * v^1) + (
  0)))))

def markC (d : Nat) := match d with
  | 1 => markC_1
  | 2 => markC_2
  | 3 => markC_3
  | 4 => markC_4
  | _ => fun _ _ _ _ _ _ => 0
def markA_01 (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ x then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b x n n n * (32 * v^0) + (
  (if n ≤ y then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n y n n * (32 * v^0) + (
  (if n ≤ z then cnt b n n n n * (8 * v^0) else 0) + (
  (if n ≤ w then cnt b n n z n * (4 * v^0) else 0) + (
  cnt b n n z w * (4 * v^1) + (
  0)))))))

def markA_02 (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ x then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b x n n n * (32 * v^0) + (
  (if n ≤ y then cnt b n n n n * (8 * v^0) else 0) + (
  (if n ≤ y then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n y n n * (32 * v^0) + (
  0)))))

def markA_03 (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ x then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b x n n n * (32 * v^0) + (
  (if n ≤ y then cnt b n n n n * (8 * v^0) else 0) + (
  (if n ≤ z then cnt b n y n n * (4 * v^0) else 0) + (
  (if n ≤ y then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n y n n * (32 * v^0) + (
  (if n ≤ z then cnt b n n n n * (8 * v^0) else 0) + (
  0)))))))

def markA_04 (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ x then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b x n n n * (32 * v^0) + (
  (if n ≤ y then cnt b n n n n * (8 * v^0) else 0) + (
  (if n ≤ z then cnt b n y n n * (4 * v^0) else 0) + (
  (if n ≤ w then cnt b n y z n * (2 * v^0) else 0) + (
  cnt b n y z w * (2 * v^1) + (
  (if n ≤ y then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n y n n * (32 * v^0) + (
  (if n ≤ z then cnt b n n n n * (8 * v^0) else 0) + (
  (if n ≤ w then cnt b n n z n * (4 * v^0) else 0) + (
  cnt b n n z w * (4 * v^1) + (
  0)))))))))))

def markA_11 (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ y then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n y n n * (32 * v^0) + (
  (if n ≤ z then cnt b n n n n * (8 * v^0) else 0) + (
  (if n ≤ w then cnt b n n z n * (4 * v^0) else 0) + (
  cnt b n n z w * (4 * v^1) + (
  0)))))

def markA_12 (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ y then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n y n n * (32 * v^0) + (
  0))

def markA_13 (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ y then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n y n n * (32 * v^0) + (
  (if n ≤ z then cnt b n n n n * (8 * v^0) else 0) + (
  0)))

def markA_14 (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ y then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n y n n * (32 * v^0) + (
  (if n ≤ z then cnt b n n n n * (8 * v^0) else 0) + (
  (if n ≤ w then cnt b n n z n * (4 * v^0) else 0) + (
  cnt b n n z w * (4 * v^1) + (
  0)))))

def markA_21 (b v x y z w : Nat) :=
  let n := cap b+1
  0

def markA_22 (b v x y z w : Nat) :=
  let n := cap b+1
  0

def markA_23 (b v x y z w : Nat) :=
  let n := cap b+1
  0

def markA_24 (b v x y z w : Nat) :=
  let n := cap b+1
  0

def markA_31 (b v x y z w : Nat) :=
  let n := cap b+1
  0

def markA_32 (b v x y z w : Nat) :=
  let n := cap b+1
  0

def markA_33 (b v x y z w : Nat) :=
  let n := cap b+1
  0

def markA_34 (b v x y z w : Nat) :=
  let n := cap b+1
  0

def markA_41 (b v x y z w : Nat) :=
  let n := cap b+1
  0

def markA_42 (b v x y z w : Nat) :=
  let n := cap b+1
  0

def markA_43 (b v x y z w : Nat) :=
  let n := cap b+1
  0

def markA_44 (b v x y z w : Nat) :=
  let n := cap b+1
  0

def markA (s d : Nat) := match s,d with
  | 0,1 => markA_01
  | 0,2 => markA_02
  | 0,3 => markA_03
  | 0,4 => markA_04
  | 1,1 => markA_11
  | 1,2 => markA_12
  | 1,3 => markA_13
  | 1,4 => markA_14
  | 2,1 => markA_21
  | 2,2 => markA_22
  | 2,3 => markA_23
  | 2,4 => markA_24
  | 3,1 => markA_31
  | 3,2 => markA_32
  | 3,3 => markA_33
  | 3,4 => markA_34
  | 4,1 => markA_41
  | 4,2 => markA_42
  | 4,3 => markA_43
  | 4,4 => markA_44
  | _,_ => fun _ _ _ _ _ _ => 0
def markB_01 (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ z then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n z n * (32 * v^0) + (
  (if n ≤ w then cnt b n n n n * (8 * v^0) else 0) + (
  cnt b n n n w * (8 * v^1) + (
  (if n ≤ w then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n n w * (32 * v^0) + (
  cnt b n n n n * (16 * v^1) + (
  0)))))))

def markB_02 (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ z then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n z n * (32 * v^0) + (
  (if n ≤ w then cnt b n n n n * (8 * v^0) else 0) + (
  cnt b n n n w * (8 * v^1) + (
  (if n ≤ w then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n n w * (32 * v^0) + (
  cnt b n n n n * (16 * v^1) + (
  0)))))))

def markB_03 (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ z then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n z n * (32 * v^0) + (
  (if n ≤ w then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n n w * (32 * v^0) + (
  cnt b n n n n * (16 * v^1) + (
  0)))))

def markB_04 (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ z then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n z n * (32 * v^0) + (
  (if n ≤ w then cnt b n n n n * (8 * v^0) else 0) + (
  cnt b n n n w * (8 * v^1) + (
  (if n ≤ w then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n n w * (32 * v^0) + (
  cnt b n n n n * (16 * v^1) + (
  0)))))))

def markB_11 (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ z then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n z n * (32 * v^0) + (
  (if n ≤ w then cnt b n n n n * (8 * v^0) else 0) + (
  cnt b n n n w * (8 * v^1) + (
  (if n ≤ w then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n n w * (32 * v^0) + (
  cnt b n n n n * (16 * v^1) + (
  0)))))))

def markB_12 (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ z then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n z n * (32 * v^0) + (
  (if n ≤ w then cnt b n n n n * (8 * v^0) else 0) + (
  cnt b n n n w * (8 * v^1) + (
  (if n ≤ w then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n n w * (32 * v^0) + (
  cnt b n n n n * (16 * v^1) + (
  0)))))))

def markB_13 (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ z then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n z n * (32 * v^0) + (
  (if n ≤ w then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n n w * (32 * v^0) + (
  cnt b n n n n * (16 * v^1) + (
  0)))))

def markB_14 (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ z then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n z n * (32 * v^0) + (
  (if n ≤ w then cnt b n n n n * (8 * v^0) else 0) + (
  cnt b n n n w * (8 * v^1) + (
  (if n ≤ w then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n n w * (32 * v^0) + (
  cnt b n n n n * (16 * v^1) + (
  0)))))))

def markB_21 (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ z then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n z n * (32 * v^0) + (
  (if n ≤ w then cnt b n n n n * (8 * v^0) else 0) + (
  cnt b n n n w * (8 * v^1) + (
  (if n ≤ w then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n n w * (32 * v^0) + (
  cnt b n n n n * (16 * v^1) + (
  0)))))))

def markB_22 (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ z then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n z n * (32 * v^0) + (
  (if n ≤ w then cnt b n n n n * (8 * v^0) else 0) + (
  cnt b n n n w * (8 * v^1) + (
  (if n ≤ w then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n n w * (32 * v^0) + (
  cnt b n n n n * (16 * v^1) + (
  0)))))))

def markB_23 (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ z then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n z n * (32 * v^0) + (
  (if n ≤ w then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n n w * (32 * v^0) + (
  cnt b n n n n * (16 * v^1) + (
  0)))))

def markB_24 (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ z then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n z n * (32 * v^0) + (
  (if n ≤ w then cnt b n n n n * (8 * v^0) else 0) + (
  cnt b n n n w * (8 * v^1) + (
  (if n ≤ w then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n n w * (32 * v^0) + (
  cnt b n n n n * (16 * v^1) + (
  0)))))))

def markB_31 (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ w then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n n w * (32 * v^0) + (
  cnt b n n n n * (16 * v^1) + (
  0)))

def markB_32 (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ w then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n n w * (32 * v^0) + (
  cnt b n n n n * (16 * v^1) + (
  0)))

def markB_33 (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ w then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n n w * (32 * v^0) + (
  cnt b n n n n * (16 * v^1) + (
  0)))

def markB_34 (b v x y z w : Nat) :=
  let n := cap b+1
  (if n ≤ w then cnt b n n n n * (16 * v^0) else 0) + (
  cnt b n n n w * (32 * v^0) + (
  cnt b n n n n * (16 * v^1) + (
  0)))

def markB_41 (b v x y z w : Nat) :=
  let n := cap b+1
  0

def markB_42 (b v x y z w : Nat) :=
  let n := cap b+1
  0

def markB_43 (b v x y z w : Nat) :=
  let n := cap b+1
  0

def markB_44 (b v x y z w : Nat) :=
  let n := cap b+1
  0

def markB (s d : Nat) := match s,d with
  | 0,1 => markB_01
  | 0,2 => markB_02
  | 0,3 => markB_03
  | 0,4 => markB_04
  | 1,1 => markB_11
  | 1,2 => markB_12
  | 1,3 => markB_13
  | 1,4 => markB_14
  | 2,1 => markB_21
  | 2,2 => markB_22
  | 2,3 => markB_23
  | 2,4 => markB_24
  | 3,1 => markB_31
  | 3,2 => markB_32
  | 3,3 => markB_33
  | 3,4 => markB_34
  | 4,1 => markB_41
  | 4,2 => markB_42
  | 4,3 => markB_43
  | 4,4 => markB_44
  | _,_ => fun _ _ _ _ _ _ => 0
def markValue (b s d k a c v : Nat) :=
  let n := cap b+2
  total (fun x => total (fun y => total (fun z => total (fun w =>
    mulTerm (quickDiff b id x y z w)
    ((markC d b v x y z w)^k * (markA s d b v x y z w)^a * (markB s d b v x y z w)^c)) n) n) n) n
end Alias29.FastRows
