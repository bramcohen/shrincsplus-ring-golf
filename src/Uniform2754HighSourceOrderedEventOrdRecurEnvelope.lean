import Uniform2754HighSourceOrderedEventOrdRecurData
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Recur
local notation "C" => ZMod 2049

/-- Site c is in the line coordinates of the child date. x is the first
root and t+1023 the first child-window site. -/
def envelope (i : Fin 31) (hill : Bool) (x t c : C) : ℚ :=
  let a : Input := ⟨i,hill,false,0⟩
  let r := (x+34-c).val+1
  let w := (t+1031-c).val+1
  if r ≤ 69 then a.env true r else if w ≤ 15 then a.env false w else a.bg

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Recur
