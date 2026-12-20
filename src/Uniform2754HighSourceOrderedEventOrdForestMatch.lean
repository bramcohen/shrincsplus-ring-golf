import Uniform2754HighSourceOrderedEventOrdForestRates
import Uniform2754HighSourceOrderedEventOrdForestCoord
import Uniform2754HighSourceOrderedEventOrdForestTable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
namespace ForestMass
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable (P : Forest.FPar)
variable (path : ℕ → Site) (bit : ℕ → Bool)
  (hp : ∀ s, path (s+1) = step (path s) (bit s))
local notation "R" => fullRoots path bit
local notation "A" => rowA P
local notation "B" => rowB P
local notation "Q" => (P.q : ℚ)
local notation "r" => rowR P.u P.z
local notation "F" => Frow (weight P)
local notation "S" => table Q r F R A B 46
local notation "e" => bearing Q r F R B S
include hp

theorem product_eq {t : ℕ} (ht : t ≤ 45)
    (ih : ∀ y, S (t+1) y = Forest.SS P bit (t+1) (off path (t+1) y)) (x : Site) :
    childProd Q r F S t x = Forest.KK P bit t (off path t x) := by
  rw [childProd,kids_single,prod_insert (by simpa using step_ne_bool x),prod_singleton,
    pp_eq P ht, ih, ih, off_step path bit hp, off_step path bit hp]
  rfl

theorem table_eq {t : ℕ} (ht : t ≤ 46) (x : Site) :
    S t x = Forest.SS P bit t (off path t x) := by
  induction ht using Nat.decreasingInduction generalizing x with
  | self => rw [table_end,Forest.SS,Nat.sub_self,Forest.SSk]
  | of_succ t h ih =>
    have h45 : t ≤ 45 := by omega
    rw [table_step h, product_eq P path bit hp h45 ih]
    unfold Forest.KK Forest.SS
    rw [show 46-t = 46-(t+1)+1 by omega, Forest.SSk,
        show 45-(46-(t+1)) = t by omega]
    by_cases h1 : 1 ≤ t
    · rw [if_pos h1,entry]
      simp only [mem_full path bit hp h1 h45,partner_full path bit hp h1 h45,
        rowA_eq P (show t ≤ 46 by omega),rowB_eq P h45]
    · simp [h1,entry,fullRoots,rootPartner]

theorem bearing_eq {s : ℕ} (hs : s+1 ≤ 45) (z : Site) :
    e s z = Forest.eF P bit (s+1) (off path (s+1) z) := by
  rw [bearing,product_eq P path bit hp hs (table_eq P path bit hp (by omega)),
    table_eq P path bit hp (by omega),pp_eq P (by omega),Forest.eF,Nat.add_sub_cancel]
  have h1 : 1 ≤ s+1 := by omega
  have hb : (bumpS (B (s+1)) (R (s+1)) z : ℝ) =
      if rootPartner (R (s+1)) z then 1 + Forest.bb P (s+1) else 1 := by
    unfold rootPartner bumpS
    split <;> simp [rowB_eq P hs]
  simp only [hb,mem_full path bit hp h1 hs,partner_full path bit hp h1 hs]

#print axioms table_eq
#print axioms bearing_eq
end
end ForestMass
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
