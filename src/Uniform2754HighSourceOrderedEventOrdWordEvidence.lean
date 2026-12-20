import Uniform2754HighSourceOrderedEventOrdWordCases
import Uniform2754HighSourceOrderedEventOrdWordCells0
import Uniform2754HighSourceOrderedEventOrdWordCells4
import Uniform2754HighSourceOrderedEventOrdWordCells8
import Uniform2754HighSourceOrderedEventOrdWordCells12
import Uniform2754HighSourceOrderedEventOrdWordCells16
import Uniform2754HighSourceOrderedEventOrdWordCells20
import Uniform2754HighSourceOrderedEventOrdWordCells24
import Uniform2754HighSourceOrderedEventOrdWordCells28
import Uniform2754HighSourceOrderedEventOrdWordCells32

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.WordRecur

theorem ready (i : Fin 31) (b c : Bool) : Ready i (path i (.word b (!b && c))) := by
  by_cases h : i = 0
  · subst i
    cases b <;> cases c
    · exact ⟨Input.standardAt2,Input.prices2,Input.rows2⟩
    · exact ⟨Input.standardAt0,Input.prices0,Input.rows0⟩
    · exact ⟨Input.standardAt1,Input.prices1,Input.rows1⟩
    · exact ⟨Input.standardAt1,Input.prices1,Input.rows1⟩
  have hn : i.val ≠ 0 := fun e => h (Fin.ext e)
  simp only [path,beq_iff_eq,hn,if_false]
  fin_cases i
  · exact (h rfl).elim
  · exact ⟨Input.standardAt3,Input.prices3,Input.rows3⟩
  · exact ⟨Input.standardAt4,Input.prices4,Input.rows4⟩
  · exact ⟨Input.standardAt5,Input.prices5,Input.rows5⟩
  · exact ⟨Input.standardAt6,Input.prices6,Input.rows6⟩
  · exact ⟨Input.standardAt7,Input.prices7,Input.rows7⟩
  · exact ⟨Input.standardAt8,Input.prices8,Input.rows8⟩
  · exact ⟨Input.standardAt9,Input.prices9,Input.rows9⟩
  · exact ⟨Input.standardAt10,Input.prices10,Input.rows10⟩
  · exact ⟨Input.standardAt11,Input.prices11,Input.rows11⟩
  · exact ⟨Input.standardAt12,Input.prices12,Input.rows12⟩
  · exact ⟨Input.standardAt13,Input.prices13,Input.rows13⟩
  · exact ⟨Input.standardAt14,Input.prices14,Input.rows14⟩
  · exact ⟨Input.standardAt15,Input.prices15,Input.rows15⟩
  · exact ⟨Input.standardAt16,Input.prices16,Input.rows16⟩
  · exact ⟨Input.standardAt17,Input.prices17,Input.rows17⟩
  · exact ⟨Input.standardAt18,Input.prices18,Input.rows18⟩
  · exact ⟨Input.standardAt19,Input.prices19,Input.rows19⟩
  · exact ⟨Input.standardAt20,Input.prices20,Input.rows20⟩
  · exact ⟨Input.standardAt21,Input.prices21,Input.rows21⟩
  · exact ⟨Input.standardAt22,Input.prices22,Input.rows22⟩
  · exact ⟨Input.standardAt23,Input.prices23,Input.rows23⟩
  · exact ⟨Input.standardAt24,Input.prices24,Input.rows24⟩
  · exact ⟨Input.standardAt25,Input.prices25,Input.rows25⟩
  · exact ⟨Input.standardAt26,Input.prices26,Input.rows26⟩
  · exact ⟨Input.standardAt27,Input.prices27,Input.rows27⟩
  · exact ⟨Input.standardAt28,Input.prices28,Input.rows28⟩
  · exact ⟨Input.standardAt29,Input.prices29,Input.rows29⟩
  · exact ⟨Input.standardAt30,Input.prices30,Input.rows30⟩
  · exact ⟨Input.standardAt31,Input.prices31,Input.rows31⟩
  · exact ⟨Input.standardAt32,Input.prices32,Input.rows32⟩

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.WordRecur
