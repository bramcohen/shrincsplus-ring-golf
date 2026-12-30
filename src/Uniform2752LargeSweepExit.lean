import Uniform2752LargeSweepFrame

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

/-- Shifting the source by one handles both neighboring exits.
The extra unit in x covers the upper neighbor. -/
theorem exit_miss {base src dst x z n : ℕ}
    (hs : (src+1) % 2049 = (base+x) % 2049)
    (hd : dst % 2049 = (base * 2^n + z) % 2049)
    (low : 1024 ≤ z) (high : z ≤ 1536)
    (short : n ≤ 9) (smallX : x ≤ 2^(9-n)+1) :
    ¬ (fiber src n dst).Nonempty := by
  rintro ⟨b,hb⟩
  have bsmall := small n b
  have span : x * 2^n ≤ 512 + 2^n := by
    apply (Nat.mul_le_mul_right _ smallX).trans
    rw [add_mul,one_mul,← pow_add,Nat.sub_add_cancel short]
    exact le_rfl
  have power : 2^n ≤ 512 := Nat.pow_le_pow_right (by decide) short
  have edge := (mem_filter.mp hb).2
  unfold endpoint at edge
  have same : (base * 2^n + (x * 2^n + encode n b)) % 2049 =
      (base * 2^n + (z + 2^n)) % 2049 := by
    rw [← add_assoc,← add_assoc,← add_mul,Nat.add_mod,Nat.mul_mod,← hs,
      ← Nat.mul_mod,← Nat.add_mod,add_mul,one_mul,add_right_comm]
    have alt := congrArg (fun t => t % 2049) edge
    simp only [Nat.mod_mod,hd] at alt
    rw [Nat.add_mod,alt,← Nat.add_mod]
  have eq : x * 2^n + encode n b ≡ z+2^n [MOD 2049] :=
    Nat.ModEq.add_left_cancel' (base * 2^n) same
  change (x * 2^n + encode n b) % 2049 = (z+2^n) % 2049 at eq
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at eq
  omega

def Leg.exitFrame (d : Leg) : Prop :=
  ∃ base x z, (d.src+1) % 2049 = (base+x) % 2049 ∧
    d.dst % 2049 = (base * 2^(d.start-d.finish) + z) % 2049 ∧
    1024 ≤ z ∧ z ≤ 1536 ∧ x ≤ 2^(9-(d.start-d.finish))+1

theorem exit_lag (d : Leg) (frame : d.start-d.finish ≤ 9 → d.exitFrame)
    (ne : d.delta ≠ 0) : d.start-d.finish = 10 := by
  obtain ⟨_,hi,hit⟩ := d.support ne
  by_cases short : d.start-d.finish ≤ 9
  · obtain ⟨base,x,z,src,dst,lo,up,bd⟩ := frame short
    exact (exit_miss src dst lo up short bd hit).elim
  · omega

theorem exit_extra (d : Leg) (frame : d.start-d.finish ≤ 9 → d.exitFrame) :
    d.delta ≤ if d.start-d.finish = 10 then 1/2048 else 0 := by
  by_cases ne : d.delta = 0
  · rw [ne]
    split <;> norm_num
  have eq := exit_lag d frame ne
  obtain ⟨live,_,hit⟩ := d.support ne
  rw [Leg.delta,if_pos (show d.live from live),lagExtra,
    if_pos ⟨by omega,hit⟩,eq,if_pos rfl]
  norm_num

#print axioms exit_extra
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
