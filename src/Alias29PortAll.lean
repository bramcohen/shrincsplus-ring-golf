import Alias29PortShape
open Finset BigOperators
namespace ShrincsGolfCandidate.Match
open Shp
section
variable {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V] (π : V → N) (res : ∀ b, N → Fin (2 ^ b))
def lst : ∀ s : Shp, Orc N V s → List (Inp N s)
 | tip r, _ => List.finRange r
 | join b n l r, o =>
   let xs := (lst l o.1.1).map fun i => π (o.1.2 i)
   let ys := (lst r o.2.1).map fun i => π (o.2.2 i)
   (disc (eqr (res b)) xs ys (xs.length + ys.length)).take n
def vls (s : Shp) (p : Orc N V s × (Inp N s → V)) : List N := (lst π res s p.1).map fun i => π (p.2 i)
def Goodn : ∀ s : Shp, Orc N V s → Prop
 | tip _, _ => True
 | join b n l r, o => (Goodn l o.1.1 ∧ Goodn r o.2.1) ∧ (vls π res l o.1).Nodup ∧ (vls π res r o.2).Nodup ∧
   n ≤ (disc (eqr (res b)) (vls π res l o.1) (vls π res r o.2)
     ((vls π res l o.1).length + (vls π res r o.2).length)).length
lemma lst_le : ∀ (s : Shp) (o : Orc N V s), (lst π res s o).length ≤ s.cap
 | tip _, _ => List.length_finRange.le
 | join _ _ _ _, _ => List.length_take_le _ _
def cndP (b : ℕ) (l r : Shp) (I U : Finset (Inp N l)) (I' U' : Finset (Inp N r)) (h : Inp N l → V)
    (h' : Inp N r → V) : Finset (N × N) :=
 ((I ×ˢ I').filter fun p : Inp N l × Inp N r => Uniq U (fun x => π (h x)) p.1 ∧ Uniq U' (fun x => π (h' x)) p.2 ∧
   res b (π (h p.1)) = res b (π (h' p.2))).image fun p : Inp N l × Inp N r => (π (h p.1), π (h' p.2))
structure Scan where
 I : ∀ s, Orc N V s → Finset (Inp N s)
 U : ∀ s, Orc N V s → Finset (Inp N s)
 sub : ∀ s o, I s o ⊆ U s o
 cardU : ∀ s o, #(U s o) ≤ 2 * s.cap
 tip : ∀ r o, r ≤ #(I (tip r) o)
 mem : ∀ b n l r (o : Orc N V (join b n l r)),
  I (join b n l r) o ⊆ cndP π res b l r (I l o.1.1) (U l o.1.1) (I r o.2.1) (U r o.2.1) o.1.2 o.2.2
 enough : ∀ b n l r (o : Orc N V (join b n l r)),
  n ≤ #(cndP π res b l r (I l o.1.1) (U l o.1.1) (I r o.2.1) (U r o.2.1) o.1.2 o.2.2) → n ≤ #(I (join b n l r) o)
variable {π res} (A : Scan π res)
variable (π res)
omit A
end
end ShrincsGolfCandidate.Match
