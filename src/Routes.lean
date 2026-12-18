import Cap
namespace LocalComparison

def walk (x : ℕ) : List Bool → ℕ
  | [] => x
  | b::bs => walk ((2*x+b.toNat)%2049) bs

theorem stepInj (x y : ℕ) (b : Bool) (hx : x < 2049) (hy : y < 2049)
    (h : (2*x+b.toNat)%2049 = (2*y+b.toNat)%2049) : x=y := by
  have hb : b.toNat < 2 := by cases b <;> decide
  rw [fibers x _ _ hx hb (Nat.mod_lt _ (by decide))] at h
  have t := (fibers y b.toNat _ hy hb (Nat.mod_lt (2*y+b.toNat) (by decide : 0 < 2049))).mp rfl
  omega

theorem equalSuffix (bits : List Bool) (x y : ℕ) (hx : x < 2049) (hy : y < 2049) :
    walk x bits = walk y bits ↔ x = y := by
  induction bits generalizing x y with
  | nil => rfl
  | cons b bs ih =>
    rw [walk,walk,ih _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
    exact ⟨stepInj x y b hx hy, fun e => by rw [e]⟩

theorem evenMerge (b : Bool) : (2*0+b.toNat)%2048 = (2*1024+b.toNat)%2048 := by
  cases b <;> decide

#print axioms equalSuffix
#print axioms evenMerge
end LocalComparison
