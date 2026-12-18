import Uniform2754ImagesLeafTickets
namespace Uniform2754.Calls.Wire.Opening
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 5500
set_option exponentiation.threshold 600

def cache {n : ℕ} (t : ℕ) (f : Fin n → Label) :=
  ((List.finRange n).take t).map f
def fetch {n : ℕ} (l : List Label) (k : Fin n) : Label := l[k.val]?.getD 0
theorem fetched {n t : ℕ} (f : Fin n → Label) (k : Fin n) (e : k.val < t) :
    fetch (cache t f) k = f k := by
  have h : k.val < (List.finRange n).length := by simpa using k.isLt
  rw [fetch,cache,List.getElem?_map,List.getElem?_take,if_pos e,List.getElem?_eq_getElem h,
    List.getElem_finRange]
  rfl

variable (h : Table) (w : Width) (p : Position) (i : Fin 128) (x : Base)
def buildQuarter (b : Bool) (k : Fin 5) :=
  rebuild h (quarter p (children i (index b)) k (pick b x).1 (pick b x).2)
def buildHalf (l r : List Label) (k : Fin (HSize w)) :=
  rebuild h (half p i (fetch l (tickets w k).1) (fetch r (tickets w k).2))
def halfCache (t : ℕ) :=
  let a := extensions 5 t
  let l := cache ((a+1)/2) (buildQuarter h p i x false)
  let r := cache (a/2) (buildQuarter h p i x true)
  cache t (buildHalf h w p i l r)

theorem halfHit (t : ℕ) (k : Fin (HSize w)) (e : k.val < t) :
    fetch (halfCache h w p i x t) k = rebuild h (hSite h w p i x k) := by
  obtain ⟨l,r⟩ := quarterBefore w t k e
  dsimp only [halfCache]
  rw [fetched _ _ e,buildHalf,fetched _ _ l,fetched _ _ r]
  rfl
#print axioms halfHit
end
end Uniform2754.Calls.Wire.Opening
