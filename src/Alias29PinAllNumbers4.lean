import Alias29PinAllTable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8200
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Paths
open _root_.Alias29.CDF
def raw4 (b : ℕ) (t : Quad) (r : Run) := slots8 r * oneCount b (.plain r) t
def bucket4 (b : ℕ) (t : Quad) (l : List Run) := (l.map (raw4 b t)).sum
def block4 (b : ℕ) (t : Quad) := (bucket4 b t still4,raw4 b t (.initial 4),
  bucket4 b t new4,bucket4 b t thru4)
theorem list4 (b : ℕ) (a : Fin (radix b)) (m : Masks.Mask) (l : List Run) :
    (l.map (rate4 b a m)).sum =
      (bucket4 b (testRank b a m) l:ℚ) / (16*radix b) := by
  unfold bucket4
  induction l with
  | nil => simp
  | cons r l ih =>
    rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,Nat.cast_add,add_div]
    rfl
def selN4 (a b k u : ℕ) := b^u*a^(k-u)*k.choose u
theorem selEq4 (a b k u D : ℕ) (h : u ≤ k) :
    select8 ((a:ℚ)/D) ((b:ℚ)/D) k u = (selN4 a b k u:ℚ)/(D:ℚ)^k := by
  simp only [select8,selN4,Nat.cast_mul,Nat.cast_pow,div_pow,div_mul_div_comm,
    ←pow_add,Nat.add_sub_of_le h]
  rw [div_mul_eq_mul_div]
def sample4 (b : ℕ) (t : Quad) (k j u v : ℕ) :=
  let z := block4 b t
  selN4 z.1 z.2.1 k u * selN4 z.2.2.1 z.2.2.2 j v
def den4 (b k j : ℕ) := (16*radix b)^(k+j)*radix b
theorem sampleEq4 (b : Fin 11) (m : Masks.Mask) (k j u v : ℕ) (hu : u≤k) (hv : v≤j) :
    moment8 k j u v b m =
      (∑ a : Rank8 b,(sample4 b.val (testRank b.val a m) k j u v:ℚ))/den4 b.val k j := by
  rw [den4,Nat.cast_mul,Nat.cast_pow,div_mul_eq_div_div]
  have e : (16:ℚ)*radix b.val=((16*radix b.val:ℕ):ℚ) := by norm_num
  simp only [moment8,avg,partA8,partB8,partX8,partY8,list4,Rank8,Fintype.card_fin,
    rate4,amount4,e,selEq4 _ _ k u _ hu,selEq4 _ _ j v _ hv,div_mul_div_comm,
    ←pow_add,←sum_div]
  simp only [sample4,block4,raw4,Nat.cast_mul]
#print axioms sampleEq4
open _root_.Alias29.Radix
abbrev Draw4 (k j : ℕ) (b : Fin 11) := Rank8 b × Masks.Mask × Fin (k+1) × Fin (j+1)
variable (k j : ℕ) (b : Fin 11)
def coeff4 (d : ℕ) (z : Draw4 k j b) :=
  if degree4 z.2.1=d then sample4 b.val (testRank b.val z.1 z.2.1) k j z.2.2.1.val z.2.2.2.val else 0
def index4 (z : Draw4 k j b) := z.2.2.1.val + z.2.2.2.val
def eval4 (k j : ℕ) (b : ℕ) (t : Quad) (X : ℕ) :=
  let z := block4 b t
  (z.1+z.2.1*X)^k * (z.2.2.1+z.2.2.2*X)^j
theorem splitN4 (a c n X : ℕ) :
    (a+c*X)^n = ∑ i : Fin (n+1),selN4 a c n i.val * X^i.val := by
  rw [add_comm,add_pow,←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [selN4,mul_pow,Nat.cast_id]
  ring
def compressed4 (d X : ℕ) := ∑ a : Rank8 b,∑ m : Masks.Mask,
  if degree4 m=d then eval4 k j b.val (testRank b.val a m) X else 0
theorem packEq4 (d X : ℕ) :
    compressed4 k j b d X = pack X (coeff4 k j b d) (index4 k j b) := by
  simp only [pack,Fintype.sum_prod_type,compressed4]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro m _
  by_cases h : degree4 m=d
  · simp only [coeff4,h,if_true,index4,eval4,sample4,pow_add]
    rw [splitN4,splitN4,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro l _
    ring
  simp [coeff4,h]
#print axioms packEq4
def read4 (d i : ℕ) :=
  let X := compressed4 k j b d 1+1
  unpack X (compressed4 k j b d X) i
theorem valid4 (d i : ℕ) (hi : i<k+j+1) :
    read4 k j b d i = atDegree (coeff4 k j b d) (index4 k j b) i := by
  rw [read4]
  simp only [packEq4]
  apply recover _ _ _ (k+j+1) _ _ i hi
  · intro z
    unfold index4
    omega
  simp [pack]
def total4 (d : ℕ) (F : ℕ → ℚ) :=
  (∑ i ∈ range (k+j+1),(read4 k j b d i:ℚ) * F i)/den4 b.val k j
theorem readEq4 (d : ℕ) (F : ℕ → ℚ) :
    total4 k j b d F =
      (∑ z : Draw4 k j b,(coeff4 k j b d z:ℚ)*F (index4 k j b z))/den4 b.val k j := by
  have h : ∀ z ∈ univ,index4 k j b z ∈ range (k+j+1) := by
    intro z _
    rw [mem_range,index4];omega
  rw [total4,←sum_fiberwise_of_maps_to h]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [valid4 _ _ _ _ _ (mem_range.mp hi),atDegree,Nat.cast_sum,sum_mul]
  apply sum_congr rfl
  intro z hz
  rw [(mem_filter.mp hz).2]
#print axioms readEq4
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
