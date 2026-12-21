import Uniform2754IncompleteD1RankRunTotal

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def insertMask (m : ℕ) : ℕ → ℕ → ℕ
  | 0, x => Nat.add m (Nat.mul 16 x)
  | fuel+1, x =>
    if Nat.beq x 0 || Nat.ble m (x%16) then Nat.add m (Nat.mul 16 x)
    else Nat.add (x%16) (Nat.mul 16 (insertMask m fuel (x/16)))

theorem encodeCons (m : ℕ) (ms : List ℕ) :
    encodeMasks (m::ms) = m + 16 * encodeMasks ms := rfl

theorem encodeMod {m : ℕ} (h : m < 16) (ms : List ℕ) :
    encodeMasks (m::ms)%16 = m := by
  rw [encodeCons,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]

theorem encodeDiv {m : ℕ} (h : m < 16) (ms : List ℕ) :
    encodeMasks (m::ms)/16 = encodeMasks ms := by
  rw [encodeCons,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt h,zero_add]

theorem decodeEncode {ms : List ℕ} {n : ℕ} (size : ms.length ≤ n)
    (good : ∀ a ∈ ms, a ≠ 0 ∧ a < 16) : decodeMasks n (encodeMasks ms) = ms := by
  induction ms generalizing n with
  | nil => cases n <;> simp [decodeMasks,encodeMasks]
  | cons m ms ih =>
    cases n with
    | zero => simp at size
    | succ n =>
      obtain ⟨nz,lt⟩ := good m (by simp)
      have ne : encodeMasks (m::ms) ≠ 0 := by rw [encodeCons]; omega
      rw [decodeMasks,if_neg ne,encodeMod lt,encodeDiv lt,ih (by simpa using size)
        (fun a h => good a (List.mem_cons_of_mem _ h))]

theorem insertMaskEq (m : ℕ) {ms : List ℕ} {n : ℕ} (size : ms.length ≤ n)
    (good : ∀ a ∈ ms, a < 16) :
    ∃ l : List ℕ, l.Perm (m::ms) ∧ insertMask m n (encodeMasks ms) = encodeMasks l := by
  induction ms generalizing n with
  | nil =>
    refine ⟨[m],List.Perm.refl _,?_⟩
    cases n <;> rfl
  | cons a ms ih =>
    cases n with
    | zero => simp at size
    | succ n =>
      have lt := good a (by simp)
      rw [insertMask]
      split
      · exact ⟨_,List.Perm.refl _,rfl⟩
      obtain ⟨l,p,e⟩ := ih (by simpa using size) (fun x h => good x (List.mem_cons_of_mem _ h))
      refine ⟨a::l,(p.cons a).trans (List.Perm.swap _ _ _),?_⟩
      rw [encodeMod lt,encodeDiv lt,e]
      rfl

#print axioms insertMaskEq
#print axioms decodeEncode
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
