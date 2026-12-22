import Uniform2754ChainLateProofSatRec
import Uniform2754ChainLateProofSatProfile
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Contacts Paths Finset Batch
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

open _root_.Uniform2754.DirectKernel

def marked (t z : ℕ) := if t = 2 then min 1 z else 0

def key17 (cold a t y u : ℕ) :=
  cold + 32*(a-marked t a) + 1024*marked t a + 2048*(y-marked u y) + 65536*marked u y

def weightKey (n age : ℕ) (w : Window) :=
  let cold := n-w.k-w.x-w.y-w.z
  if age = 1 then key17 cold (w.z-1) 2 (min 1 w.z) 2
  else key17 cold w.z (if age = 2 then 2 else w.tz) w.y w.ty

private theorem readDigit (lo hi base width x : ℕ) (hl : lo < base) (hx : x < width) :
    (lo + base*(x+width*hi)) / base % width = x := by
  rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hl,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]

theorem profileKey (h f cold a t y u : ℕ) (hc : cold < 32) (ha : a < 32) (hy : y < 32) :
    profile h f (key17 cold a t y u) =
      List.replicate (marked u y) (fun _ => 4*h) ++
       (List.replicate (y-marked u y) (fun b => if b then h else 0) ++
       (List.replicate (marked t a) (fun b => if b then h else 4*h) ++
       (List.replicate (a-marked t a) (fun _ => h) ++ List.replicate cold (fun _ => f)))) := by
  have ht : marked t a ≤ 1 := by unfold marked;split <;> omega
  have hu : marked u y ≤ 1 := by unfold marked;split <;> omega
  simp only [profile,key17,List.append_nil,Nat.shiftRight_eq_div_pow]
  norm_num only [Nat.reducePow]
  let q := key17 cold a t y u
  have d : q = cold + 32*(a-marked t a) + 1024*marked t a + 2048*(y-marked u y) + 65536*marked u y := rfl
  rw [←d]
  have y1 : q / 65536 % 2 = marked u y := by
    let lo := cold + 32*(a-marked t a) + 1024*marked t a + 2048*(y-marked u y)
    rw [show q = lo+65536*(marked u y+2*0) by unfold lo;omega]
    exact readDigit _ _ _ _ _ (by unfold lo; omega) (by omega)
  have y0 : q / 2048 % 32 = y-marked u y := by
    let lo := cold + 32*(a-marked t a) + 1024*marked t a
    rw [show q = lo+2048*(y-marked u y + 32*marked u y) by unfold lo;omega]
    exact readDigit _ _ _ _ _ (by unfold lo; omega) (by omega)
  have z1 : q / 1024 % 2 = marked t a := by
    let lo := cold + 32*(a-marked t a)
    rw [show q = lo+1024*(marked t a+2*(y-marked u y+32*marked u y)) by unfold lo;omega]
    exact readDigit _ _ _ _ _ (by unfold lo; omega) (by omega)
  rw [y1,y0,z1,show q / 32 % 32 = a-marked t a by omega,show q % 32 = cold by omega]

theorem middle (D u y : ℕ) (hu : u=0 ∨ u=2) :
    Packed.cohort D 2 u y =
      List.replicate (marked u y) (fun _ => 4*(D/2048)) ++
      List.replicate (y-marked u y) (fun b => if b then D/2048 else 0) := by
  have ordinary : Packed.band D 2 1 = (fun b => if b then D/2048 else 0) := by
    funext b; cases b <;> simp [Packed.band]
  have hot : Packed.band D 2 4 = fun _ => 4*(D/2048) := by
    funext b; cases b <;> simp [Packed.band]
  rcases hu with rfl|rfl <;> cases y <;>
    simp [Packed.cohort,budget,marked,ordinary,hot,List.replicate_succ]

theorem oldest (D t a : ℕ) (ht : t=0 ∨ t=2) :
    Packed.cohort D 3 t a =
      List.replicate (marked t a) (fun b => if b then D/2048 else 4*(D/2048)) ++
      List.replicate (a-marked t a) (fun _ => D/2048) := by
  have ordinary : Packed.band D 3 1 = (fun _ => D/2048) := by
    funext b; cases b <;> simp [Packed.band]
  have hot : Packed.band D 3 4 = fun b => if b then D/2048 else 4*(D/2048) := by
    funext b; cases b <;> simp [Packed.band]
  rcases ht with rfl|rfl <;> cases a <;>
    simp [Packed.cohort,budget,marked,ordinary,hot,List.replicate_succ]


theorem rates_key (u b n age : ℕ) (w : Window) (hn : n ≤ 28)
    (sz : w.k+w.x+w.y+w.z ≤ n) (hy : w.ty=0 ∨ w.ty=2) (hz : w.tz=0 ∨ w.tz=2) :
    rates u b n age w = profile (den u b / 2048) (num u b) (weightKey n age w) := by
  have f : Packed.old u b = (fun _ => num u b) := rfl
  have g : Packed.band (den u b) 0 4 = (fun _ => 4*(den u b/2048)) := by
    funext t;cases t <;> simp [Packed.band]
  by_cases e : age = 1
  · simp only [rates,weightKey,if_pos e,f,g]
    rw [profileKey _ _ _ _ _ _ _ (by omega) (by omega) (by omega),
      oldest _ _ _ (Or.inr rfl)]
    have m : marked 2 (min 1 w.z) = min 1 w.z := by unfold marked; simp
    simp only [m,Nat.sub_self,List.replicate_zero,List.nil_append,List.append_assoc]
  by_cases d : age = 2
  · simp only [rates,weightKey,if_neg e,if_pos d,f]
    rw [profileKey _ _ _ _ _ _ _ (by omega) (by omega) (by omega),
      middle _ _ _ hy,oldest _ _ _ (Or.inr rfl)]
    simp only [List.append_assoc]
  simp only [rates,weightKey,if_neg e,if_neg d,Packed.detail,f]
  rw [profileKey _ _ _ _ _ _ _ (by omega) (by omega) (by omega),
    middle _ _ _ hy,oldest _ _ _ hz]
  simp only [List.append_assoc]

theorem cache_key (bits m u b n age : ℕ) (w : Window) (hb : 0 < bits) (hm : 0 < m)
    (hn : n ≤ 28) (sz : w.k+w.x+w.y+w.z ≤ n) (hy : w.ty=0 ∨ w.ty=2)
    (hz : w.tz=0 ∨ w.tz=2) :
    profileWeight bits m (den u b / 2048) (num u b) (weightKey n age w) =
      Packed.value (rates u b n age w) ((2^bits)^(m+1)) ((2^bits)^m) % (2^bits)^(m*m) := by
  rw [←profile_eq _ _ _ _ _ hb hm,←rates_key u b n age w hn sz hy hz]
  exact weights_eq ..

#print axioms cache_key
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
