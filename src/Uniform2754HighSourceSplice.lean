import Uniform2754HighSourceExactSwap
import Uniform2754HighSourceCanonical
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
open Contacts Batch Paths Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
variable (k : Fin 3) (x : Ticket) (i : ℕ) (g : List Cover.Tile)

def rightIndex (tr : g ∈ Cover.triples) : Fin g.length :=
  ⟨2,(by decide : ∀ r ∈ Cover.triples, 2<r.length) g tr⟩

theorem rightTile (tr : g ∈ Cover.triples) :
    (g.get (rightIndex g tr)).1≤1 ∧
    (g.get (rightIndex g tr)).2=size (g.get (rightIndex g tr)).1 := by
  simp [Cover.triples] at tr
  rcases tr with rfl|rfl|rfl <;> simp [rightIndex,size]

def placeTime (hi : i<44) (tr : g ∈ Cover.triples) : Fin 46 :=
  ⟨i+1+(g.get (rightIndex g tr)).1,by have e := (rightTile g tr).1;omega⟩

def rightSite (f : FrameOf) (j : ℕ) : Site :=
  if h : ∃ s, f.atSite j s (1024+size j) then h.choose else f.site

theorem rightSiteEq (f : FrameOf) (j : ℕ) (a : Site) (e : f.atSite j a (1024+size j)) :
    rightSite f j=a := by
  have h : ∃ s, f.atSite j s (1024+size j) := ⟨a,e⟩
  rw [rightSite,dif_pos h]
  exact samePoint h.choose_spec e

def edgeCut (hi : i<44) (tr : g ∈ Cover.triples) :=
  let r := firstFrame k x i
  pivot k x (placeTime i g hi tr) (r.turnBit false)
    (rightSite r (g.get (rightIndex g tr)).1)

def swappedQuote (hi : i<44) (n : ℕ) :=
  if tr : g ∈ Cover.triples then
    if fit : g.length≤n then
      (n.descFactorial g.length : ℚ) * probability
        (resumedSuffix (placeTime i g hi tr) (edgeCut k x i g hi tr)
          ((firstFrame k x i).turnBit false) k x i g (Fin.castLEEmb fit) (rightIndex g tr))
    else 0
  else 0

theorem fixedSwap (hi : i<44) (n : ℕ) (tr : g ∈ Cover.triples) :
    roleQuote k x i n hi g = swappedQuote k x i g hi n := by
  rw [swappedQuote,dif_pos tr,roleQuote]
  split
  next fit =>
    rw [←(roleRule k x i g hi (Fin.castLEEmb fit)).pass.total]
    apply congrArg ((n.descFactorial g.length:ℚ)* ·)
    apply swapEqual _ _ _ _ _ _ _ _ _ tr rfl
    unfold edgeCut pivot
    dsimp
    split <;> omega
  next => rfl

theorem swappedThree {n : ℕ} (hi : i<44) {h : ℕ} (hh : h≤11) (lo : 2≤h) :
    occurrenceCost (selectedThree i h hh) k n ≤ Load.unitCap k *
      avg (fun y => ∑ r ∈ Cover.triples.toFinset, swappedQuote k y i r hi n) := by
  refine (canonicalThree k i hi hh lo).trans_eq ?_
  apply congrArg (fun f => Load.unitCap k * avg f)
  funext y
  exact sum_congr rfl (fun r m => fixedSwap k y i r hi n (List.mem_toFinset.mp m))
#print axioms swappedThree
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
