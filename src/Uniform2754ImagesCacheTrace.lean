import Uniform2754ImagesLeafReads
namespace Uniform2754.Calls.Wire.Opening
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 5500
set_option exponentiation.threshold 600
variable (h g : Table)
def addresses {n : ℕ} (t : ℕ) (f : Fin n → Ring) :=
  ((List.finRange n).take t).flatMap fun k => traceRing h (f k)
theorem addressSize {n : ℕ} (t : ℕ) (f : Fin n → Ring) :
    (addresses h t f).length = 8 * (cache t (rebuild h ∘ f)).length := by
  unfold addresses cache
  generalize (List.finRange n).take t = l
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons,List.length_append,ringLength,ih,List.map_cons,List.length_cons]
    omega

theorem addressRead {n : ℕ} (t : ℕ) (f : Fin n → Ring)
    (e : ∀ k ∈ addresses h t f,h k = g k) :
    cache t (rebuild h ∘ f) = cache t (rebuild g ∘ f) := by
  unfold cache
  apply List.map_congr_left
  intro i hi
  exact ringReads h g _ (fun k hk => e k (List.mem_flatMap.mpr ⟨i,hi,hk⟩))

def quarterSites (p : Position) (i : Fin 128) (x : Base) (b : Bool) (k : Fin 5) :=
  quarter p (children i (index b)) k (pick b x).1 (pick b x).2
def halfSites (w : Width) (p : Position) (i : Fin 128) (l r : List Label) (k : Fin (HSize w)) :=
  half p i (fetch l (tickets w k).1) (fetch r (tickets w k).2)

variable (w : Width) (p : Position) (i : Fin 128) (x : Base)
def sideTrace (t : ℕ) :=
  let a := extensions 5 t
  let l := cache ((a+1)/2) (buildQuarter h p i x false)
  let r := cache (a/2) (buildQuarter h p i x true)
  addresses h ((a+1)/2) (quarterSites p i x false) ++
    addresses h (a/2) (quarterSites p i x true) ++ addresses h t (halfSites w p i l r)
theorem sideTraceLen (t : ℕ) : (sideTrace h w p i x t).length = sideLength h w p i x t := by
  dsimp only [sideTrace,sideLength,halfCache]
  rw [List.length_append,List.length_append,addressSize,addressSize,addressSize,Nat.mul_add]
  rfl
#print axioms sideTraceLen
end
end Uniform2754.Calls.Wire.Opening
