import Alias29PinFlexRestore
import Alias29PinFlexReturn
import Alias29PinFlexExclude
import Alias29WaveLongScore
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}



variable {u b : ℕ} {key : X → Fin u} {U V : Finset X} {v : Status} {M N : ℚ}
structure Ticket where
  d : Fin 4
  j : ℕ
  n : ℕ
  small : j ≤ 8
deriving DecidableEq
def Ticket.keeps (c : Ticket) (s : ℕ) (a w : Path) :=
  inGroup a w (s+c.d.val) 8 c.j c.n
def Ticket.fee (c : Ticket) (s : ℕ) (M : ℚ) (e : Bool) :=
  if e then reused (s+c.d.val) c.j M else (options 8 c.j c.n).card*M
def Ticket.rate (c : Ticket) (u b : ℕ) (v : Status) :=
  startCost u b (4*b+c.d.val) c.j v
theorem Ticket.nonneg (c : Ticket) (u b : ℕ) (v : Status) : 0 ≤ c.rate u b v := by
  cases v <;> simp only [rate,startCost,startPin,siteRate] <;> (try split_ifs) <;> positivity
theorem Ticket.load (c : Ticket) (hw : (w.site 0).val < u) (old : Paired.History p key w U b M v)
    (l : 7 ≤ b) (r : b ≤ 8) (low : 0 ≤ M) (sub : V ⊆ U)
    (hit : ∀ a ∈ V,c.keeps (4*b) (p a) w) :
    Club p w V (4*b+c.d.val) c.j (M*c.rate u b v) := by
  have t := c.small
  exact windowClub hw old (by omega) (by omega) (by omega) sub
    (J:=8) (n:=c.n) hit (mul_nonneg low (c.nonneg ..)) le_rfl
theorem Ticket.scale (c : Ticket) (s : ℕ) (M N : ℚ) :
    c.fee s (M*N) = fun e => M*c.fee s N e := by
  funext e;cases e <;> simp [fee,reused] <;> ring
theorem Ticket.port (c : Ticket) {s : ℕ} (l : 26 ≤ s)
    (h : Club p w V (s+c.d.val) c.j (M*N))
    (hit : ∀ a ∈ V,c.keeps s (p a) w) :
    Port p key w V .pending (fun e => M*c.fee s N e) := by
  rw [←c.scale]
  exact .group (D:=options 8 c.j c.n) h (by omega) hit
#print axioms Ticket.port
#print axioms Ticket.load
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
