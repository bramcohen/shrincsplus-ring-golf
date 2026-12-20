import Uniform2754HighSourceOrderedEventOrdWordBridge

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.WordRecur.Input
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 10000
set_option Elab.async false

theorem standardAt32 : standardAt 30 (.word false false) = true := by decide +kernel
private theorem passes32_0 : passes ⟨30,.word false false,false,0⟩ = true := by decide +kernel
private theorem passes32_1 : passes ⟨30,.word false false,false,6⟩ = true := by decide +kernel
private theorem passes32_2 : passes ⟨30,.word false false,true,0⟩ = true := by decide +kernel
private theorem passes32_3 : passes ⟨30,.word false false,true,6⟩ = true := by decide +kernel
private theorem passes32_4 : passes ⟨30,.word false false,true,7⟩ = true := by decide +kernel
private theorem passes32_5 : passes ⟨30,.word false false,true,8⟩ = true := by decide +kernel
private theorem passes32_6 : passes ⟨30,.word false false,true,9⟩ = true := by decide +kernel
theorem prices32 : prices 30 (.word false false) = true := by
  simp only [prices,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨passes32_0,passes32_1⟩,passes32_2⟩,passes32_3⟩,passes32_4⟩,passes32_5⟩,passes32_6⟩
private theorem checks32_0 : checks ⟨30,.word false false,false,0⟩ = true := by decide +kernel
private theorem checks32_1 : checks ⟨30,.word false false,false,6⟩ = true := by decide +kernel
private theorem checks32_2 : checks ⟨30,.word false false,true,0⟩ = true := by decide +kernel
private theorem checks32_3 : checks ⟨30,.word false false,true,6⟩ = true := by decide +kernel
private theorem checks32_4 : checks ⟨30,.word false false,true,7⟩ = true := by decide +kernel
private theorem checks32_5 : checks ⟨30,.word false false,true,8⟩ = true := by decide +kernel
private theorem checks32_6 : checks ⟨30,.word false false,true,9⟩ = true := by decide +kernel
theorem rows32 : rows 30 (.word false false) = true := by
  simp only [rows,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨checks32_0,checks32_1⟩,checks32_2⟩,checks32_3⟩,checks32_4⟩,checks32_5⟩,checks32_6⟩

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.WordRecur.Input
