import Uniform2754HighSourceOrbitFlip
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
section
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
def stones (s : Shape) : List Cover.Tile := [(s.a,0),(1,1),(s.b,size s.b)]
theorem shapes (g : List Cover.Tile) (h : g ∈ Cover.triples) : ∃ s, g=stones s := by
  simp [Cover.triples] at h
  rcases h with rfl|rfl|rfl
  · exact ⟨.left,rfl⟩
  · exact ⟨.right,rfl⟩
  exact ⟨.full,rfl⟩

variable (s : Shape) (k : Fin 3) (y : Ticket) (i : ℕ) {n : ℕ} (hn : 3 ≤ n)

def raw (b : Bucket n) (x : Bucket 3) :=
  fixedRole k y i (stones s) (Fin.castLEEmb hn) (refill b x)

def markerTriple (x : Bucket 3) :=
  marker (firstFrame k y i) k (i+1) s.a 1024 (x 0) ∧
  marker (firstFrame k y i) k (i+1) 1 1025 (x 1) ∧
  marker (firstFrame k y i) k (i+1) s.b (1024+size s.b) (x 2)

theorem threeHere (b : Bucket n) (x : Bucket 3) (h : raw s k y i hn b x) :
    markerTriple s k y i x := by
  have a (j : Fin 3) : occupied k y i ((stones s).get j) (x j) := by
    rw [←refillAt hn b x j]
    exact h.2 j
  refine ⟨?_,?_,a 2⟩
  · exact a 0
  exact a 1

def clock (s : Shape) (i : ℕ) (hi : i < 44) : Fin 46 :=
  ⟨i+1+s.b,by
    have h : s.b ≤ 1 := by cases s <;> decide
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left h (i+1)) (Nat.add_lt_add_right (Nat.add_lt_add_right hi 1) 1)⟩

theorem mirrored (hi : i<44) (x : Bucket 3) (m : markerTriple s k y i (mirror (clock s i hi) x)) :
    markerTriple s k y i x := by
  have eq := invertSite (clock s i hi) k (x 2)
  simp only [markerTriple,marker,mirror,Function.update_self,Function.update_of_ne (by decide : (0:Fin 3)≠2),
    Function.update_of_ne (by decide : (1:Fin 3)≠2)] at m
  change (Event.path k (invert (clock s i hi) (x 2))).site (i+1+s.b)=(Event.path k (x 2)).site (i+1+s.b) at eq
  rw [eq] at m
  exact m
#print axioms threeHere
#print axioms mirrored
end

variable (s : Shape) (k : Fin 3) (y : Ticket) (i : ℕ) {n : ℕ} (hn : 3 ≤ n)
    (hi : i<44)

def due (b : Bucket n) :=
  foldWeight (clock s i hi) ((firstFrame k y i).turnBit false) (raw s k y i hn b)

def initial (x : Bucket 3) := ∀ j : Fin 3,
  prep (starts s (firstFrame k y i) k (i+1)) (realSeat j) (x j)

theorem startsHere (b : Bucket n) (x : Bucket 3) (h : 0 < due s k y i hn hi b x) :
    initial s k y i x := by
  unfold due foldWeight at h
  split at h
  next dir =>
    have m : markerTriple s k y i x := by
      by_cases a : raw s k y i hn b x
      · exact threeHere s k y i hn b x a
      by_cases z : raw s k y i hn b (mirror (clock s i hi) x)
      · exact mirrored s k y i hi x (threeHere s k y i hn b _ z)
      simp [Masks.ind,a,z] at h
    intro j
    fin_cases j
    · exact m.1
    · exact m.2.1
    exact spent s (firstFrame k y i) k (i+1) (x 2) m.2.2 dir
  exact False.elim ((lt_irrefl 0) h)

theorem costEq :
    roleQuote k y i n hi (stones s) =
    (n.descFactorial 3:ℚ) * avg (fun b => avg (due s k y i hn hi b)) := by
  have fit : (stones s).length ≤ n := hn
  rw [roleQuote,dif_pos fit,←(roleRule k y i (stones s) hi (Fin.castLEEmb fit)).pass.total,
      drawAverage hn]
  unfold due
  simp_rw [foldAverage]
  rfl
#print axioms startsHere
#print axioms costEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
