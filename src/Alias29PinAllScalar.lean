import Alias29PinAllBank
namespace Alias29.FastEnd
open FastRows
def bill : Nat → Nat → Nat
  | 0,0 => 0
  | 0,1 => 0
  | 0,2 => 37114784
  | 0,3 => 4209666811824
  | 0,4 => 74020914810300032
  | 1,0 => 2320
  | 1,1 => 141335108
  | 1,2 => 2333184107268
  | 1,3 => 25941706890394892
  | 2,0 => 78740632
  | 2,1 => 811814456340
  | 2,2 => 7106407847173684
  | 3,0 => 215389451032
  | 3,1 => 1646009310146444
  | 4,0 => 341024534783368
  | _,_ => 0
def layouts (m : Nat) :=
  if m ≤ 4 then match m with
    | 1 | 2 => 1
    | 3 => 3
    | 4 => 8
    | _ => 0
  else if m=5 then 27 else if m=6 then 84 else 4^m*280000/1048576
def ways : Nat → Nat → Nat
  | 0,n => if n=0 then 1 else 0
  | d+1,n => acc (fun i => ways d i * layouts (n-i)) (n+1)
def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fac n
def comb (n i : Nat) := if i≤n then fac n / (fac i * fac (n-i)) else 0
def diff (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | n+1 => diff (fun i => f (i+1)-f i) n
def signed (n d : Nat) := diff (fun i => (ways i n * fac n : Nat)) d
def headVal (d n a b : Nat) : Int :=
  if a+b≤4 then signed n d * (bill a b * 1020^(4-(a+b)):Nat) else 0
def tailVal (d i l : Nat) :=
  total (fun a => total (fun b =>
    ((comb i a * comb l b : Nat):Int)*headVal d (l-b) a b) (l+1)) (i+1)
def take (L : Book) (k j d i : Nat) :=
  let t := L.read k j d
  t.2 / t.1^i % t.1
def second (L : Book) (z i l : Nat) :=
  total (fun j => ((comb l j * 32400^(l-j) : Nat):Int) *
    total (fun d => total (fun a => (take L i j d a:Int)*tailVal (z+d) a (l-j)) (i+j+1)) 5) (l+1)
def full (L : Book) (k h : Nat) :=
  total (fun j => (comb h j:Int) *
    total (fun d => total (fun a =>
      ((take L k j d a * 32400^(k+h-a):Nat):Int)*second L d a (h-j)) (k+j+1)) 5) (h+1)
end Alias29.FastEnd
