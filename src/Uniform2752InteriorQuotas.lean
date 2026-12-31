import Uniform2752InteriorMembers

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

def capWord : Nat := 0xe58dc01e483ff02f36bb70013f469021a9f75038aadcf00137ab8022c4a38040e8c5c0016e99b0285a988053360db001eadcb02d67cc606888d55001af13902c8009c07205ed1001f52c5036e169109d57f22001b9314032c804e0a1815890017618a02b9debc09927119001295fc0250206e08b2f960000c9c6101e0af11077c2d30000c0edb017a610f064e42fa0007f54b0137b314050ba094000c2d3b00dcfc1a03965fa9001c9221009e823e029402060036fdef0078d04401b450330027ddba004cc51c011c018a000ebd26002af9e800b3948100041b04002c8c6d006b29030000fb67002e7f2b004d47fb000031b900160b1b003b76e00000087a0003c246003103fe000001020000713d00086a6f00000016000009620000c772000000020000007d00000b97

def cs75 (k : Fin 3) (q : ℕ) : ℕ :=
  if 4 ≤ q ∧ q ≤ 28 then
    (capWord >>> (32 * (3 * (q-4) + k.val))) % (2^32)
  else 0

def denom (k : Fin 3) (q : ℕ) : ℚ := (16 * 2^k.val : ℚ)^q * 2^200

def quota (k : Fin 3) (q : ℕ) :=
  ⌊(cs75 k q : ℚ) * denom k q / W k q⌋₊

theorem quota_iff (k : Fin 3) (q n : ℕ) :
    W k q * ((n : ℚ) / denom k q) ≤ cs75 k q ↔
    W k q = 0 ∨ n ≤ quota k q := by
  by_cases h : W k q = 0
  · simp [h]
  have hw : 0 < W k q := lt_of_le_of_ne (W_nonneg k q) (Ne.symm h)
  have hd : 0 < denom k q := by unfold denom; positivity
  have hn : 0 ≤ (cs75 k q : ℚ) * denom k q / W k q := by positivity
  simp only [h, false_or]
  rw [← mul_div_assoc, div_le_iff₀ hd, mul_comm (W k q),
    quota, Nat.le_floor_iff hn, le_div_iff₀ hw]

theorem total75 : tickSum cs75 = 2220768243 := by decide +kernel

theorem capped_groups (k : Fin 3) (q : ℕ) (cost : ℕ × ℕ → ℕ)
    (cap : W k q = 0 ∨
      (∑ g ∈ (cases selected k q).image (bandKey k q), cost g) ≤ quota k q) :
    W k q * ((∑ g ∈ (cases selected k q).image (bandKey k q), (cost g : ℚ)) /
      ((16 * 2^k.val : ℚ)^q * 2^200)) ≤ cs75 k q := by
  have h := (quota_iff k q _).mpr cap
  rw [Nat.cast_sum] at h
  exact h

theorem quota_tickets
    (data : ∀ (k : Fin 3) (i : Fin 28) (lo : 4 ≤ i.val+1),
      ∃ (rate : ℕ) (cost : ℕ × ℕ → ℕ),
        let q := i.val+1
        let S := fromTickets k q lo i.isLt (menuAt q rate)
        let C := cases selected k q
        let key := bandKey k q
        (∀ g ∈ C.image key,
          (∑ c ∈ C.filter (fun c => key c = g),
            ∑ x ∈ S.family.toPaths.members selected c,
              avg (fun a => avg (S.family.toPaths.mass x a))) ≤
            handoff * ((cost g : ℚ) / denom k q)) ∧
        (W k q = 0 ∨ (∑ g ∈ C.image key, cost g) ≤ quota k q)) :
    Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 4271/2 := by
  refine grouped_tickets (cs := cs75) ?_ total75.le
  intro k i lo
  obtain ⟨rate,cost,bill,cap⟩ := data k i lo
  refine ⟨rate,cost,?_,capped_groups k (i.val+1) cost cap⟩
  intro g hg
  exact paid_of_members k (i.val+1) (fromTickets k _ lo i.isLt (menuAt (i.val+1) rate))
    g (cost g) (bill g hg)

#print axioms quota_iff
#print axioms total75
#print axioms capped_groups
#print axioms quota_tickets
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
