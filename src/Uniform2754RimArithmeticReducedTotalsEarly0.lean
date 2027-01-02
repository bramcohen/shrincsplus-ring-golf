import Mathlib.Tactic.Eval
import Uniform2754RimArithmeticReducedJoin
import Uniform2754RimArithmeticReducedStripeBook
import Uniform2754RimArithmeticReducedTotalsSaved
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Reduced
open Pool
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
private abbrev ch (c a b : ℕ) := chunk stripe earlyJobs 179 saved c 3 a b
private theorem k0 : ch 2 0 48 = (eval% ch 2 0 48) ∧ ch 3 0 48 = (eval% ch 3 0 48) ∧ ch 4 0 48 = (eval% ch 4 0 48) ∧ ch 5 0 48 = (eval% ch 5 0 48) := by decide +kernel
private theorem k48 : ch 2 48 48 = (eval% ch 2 48 48) ∧ ch 3 48 48 = (eval% ch 3 48 48) ∧ ch 4 48 48 = (eval% ch 4 48 48) ∧ ch 5 48 48 = (eval% ch 5 48 48) := by decide +kernel
private def s96 := glue4 48 48 k0 k48
private theorem k96 : ch 2 96 48 = (eval% ch 2 96 48) ∧ ch 3 96 48 = (eval% ch 3 96 48) ∧ ch 4 96 48 = (eval% ch 4 96 48) ∧ ch 5 96 48 = (eval% ch 5 96 48) := by decide +kernel
private def s144 := glue4 96 48 s96 k96
private theorem k144 : ch 2 144 48 = (eval% ch 2 144 48) ∧ ch 3 144 48 = (eval% ch 3 144 48) ∧ ch 4 144 48 = (eval% ch 4 144 48) ∧ ch 5 144 48 = (eval% ch 5 144 48) := by decide +kernel
private def s192 := glue4 144 48 s144 k144
private theorem k192 : ch 2 192 48 = (eval% ch 2 192 48) ∧ ch 3 192 48 = (eval% ch 3 192 48) ∧ ch 4 192 48 = (eval% ch 4 192 48) ∧ ch 5 192 48 = (eval% ch 5 192 48) := by decide +kernel
private def s240 := glue4 192 48 s192 k192
private theorem k240 : ch 2 240 48 = (eval% ch 2 240 48) ∧ ch 3 240 48 = (eval% ch 3 240 48) ∧ ch 4 240 48 = (eval% ch 4 240 48) ∧ ch 5 240 48 = (eval% ch 5 240 48) := by decide +kernel
private def s288 := glue4 240 48 s240 k240
private theorem k288 : ch 2 288 48 = (eval% ch 2 288 48) ∧ ch 3 288 48 = (eval% ch 3 288 48) ∧ ch 4 288 48 = (eval% ch 4 288 48) ∧ ch 5 288 48 = (eval% ch 5 288 48) := by decide +kernel
private def s336 := glue4 288 48 s288 k288
private theorem k336 : ch 2 336 48 = (eval% ch 2 336 48) ∧ ch 3 336 48 = (eval% ch 3 336 48) ∧ ch 4 336 48 = (eval% ch 4 336 48) ∧ ch 5 336 48 = (eval% ch 5 336 48) := by decide +kernel
private def s384 := glue4 336 48 s336 k336
private theorem k384 : ch 2 384 48 = (eval% ch 2 384 48) ∧ ch 3 384 48 = (eval% ch 3 384 48) ∧ ch 4 384 48 = (eval% ch 4 384 48) ∧ ch 5 384 48 = (eval% ch 5 384 48) := by decide +kernel
private def s432 := glue4 384 48 s384 k384
private theorem k432 : ch 2 432 24 = (eval% ch 2 432 24) ∧ ch 3 432 24 = (eval% ch 3 432 24) ∧ ch 4 432 24 = (eval% ch 4 432 24) ∧ ch 5 432 24 = (eval% ch 5 432 24) := by decide +kernel
private def s456 := glue4 432 24 s432 k432
theorem StripeEarly0c2 : numerator 2 3 = (get (Rolling.lookup candidate78 2) 3 : ℤ) := by
  have e : (0x56ee08968ad41e2be185dffd1ab6d04a57ba819f900fff26ee3a28fca0e6719d323a87d11ed7b32100da7a3f250360bf8dcd4e5bb8037aec06da76a538d06e6b723e7e9e49bebd5921a704a834e48dc56f5526815150b5442720fc80017c066374f700a8e709effa031a176853ad4756a5ef30a7e854e37c2ac4f894b4de8e22f3b66608566c77bf4e4b4977edad61ec81471ab28dd22003d3db0281ec00c931c6ab6e283c73f5c0facc63df4e9eaa2727b2dc17c889943501fc9ed1a941591771071dd798a1e855e78828d6f5a3cd4419ea3667c9c2c6eb37409ea7cc1e3ed5072a6e96293a94b472cbae84c6fcdf8ec2698e9cc77b11246e5182403f0db6e96bcd0e1bdc241f01f539cd90ea90372ad9f86166787655dc3412fcdb25053347c276eb49021adfd4b7a2296bccce600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℤ) = (get (Rolling.lookup candidate78 2) 3 : ℤ) := by decide +kernel
  exact (earlyDone saved_eq s456.1).trans e
theorem StripeEarly0c3 : numerator 3 3 = (get (Rolling.lookup candidate78 3) 3 : ℤ) := by
  have e : (0x1964550302934814e68aa38af01b98c0af284416c27246b17b627f356b737e5a23137dfdf4adeb7bea77ab2dc5bc4ca36a0e0fb42c1cc377b6b488a0c29d34c1f0308c3b8940609f74f0f2b8e6fb4e412190f1eccacb36771abd03d8d35fed68781809a5186f7b88c7c7b3d3115b4112fb1fcb596730a2f2512818372d7ebe847bc970b4e6c37a5d922dc5bd2a50eb60a4527d52246ad95d8454476eec239a625d265db578fd068846c56febbce22a0e5bdf30edadb09a895b9df7026e0eb84b8bb6d67e05f5fa4a88a3d29e6005a72aa0292153cb75e59dab5487bdbad26715efdeba08413d1ae60866a9f19ebb4faffb9c5bfd13df5f35ea2ed953186e1e07f023438be520b7786c98d298beede63c3c8146704c3d521082f2fb1fb08159433c792fc9698434b9bfa775e2b2cb8556800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℤ) = (get (Rolling.lookup candidate78 3) 3 : ℤ) := by decide +kernel
  exact (earlyDone saved_eq s456.2.1).trans e
theorem StripeEarly0c4 : numerator 4 3 = (get (Rolling.lookup candidate78 4) 3 : ℤ) := by
  have e : (0x3f18febb34a4f01181de69506d442c1c72a9258227dd2daf0e6b9f18715844e83f79cd0ec811808d66e378e8ef380722832de98c8da4cd614aac3d1aff204f2545f4ab29fc098949fbabbc760770691fd9ed12f70fbd71899d8303eba2f27c7f82b1dd01345d5d867cc39c129548971ce7289c6a5cdc0b53052bfec0639598a55456148f74dba48220ee39011cfdd3ef9ba25b3c753d5cda83bd7fd7dde1e4ef58006fdbb236470e0851748d3b0408acdf1a45a8917565ec885dfec4e2d235f008f96d7a2d0f082dfd50b39b065981b72900971ed4920be2707ef64b845187140da6e809318d0a35516b98e73f9c44334b42b074971b742594b6dd865d44f67d79188fa0ebddf826427d1be14091018909ae966903907d4cc82d8319ca663fe1963c7235df3a90585f181404573dfc6d126000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℤ) = (get (Rolling.lookup candidate78 4) 3 : ℤ) := by decide +kernel
  exact (earlyDone saved_eq s456.2.2.1).trans e
theorem StripeEarly0c5 : numerator 5 3 = (get (Rolling.lookup candidate78 5) 3 : ℤ) := by
  have e : (0x77e85b6680aa94b5fdbe29973ae63f88dd106e8baa59e56fccc20390cc5bd3edce52ab9840fa3ad521e65b2c1a69422fff99cfd26ab2a3ad291b5853481664012abc6f91291c178e33a92e6f36157b1c04910eb7718bfd11179a8072bbac68b9581e7eaacb7a13c52bfda00093c4861473f9bbd28b301f234359dad785c218ae9c2cd793db568c4d3d62a63f74b5b5047b810649daa4d19e5c60fe08fb557799b2beb74be24f1f82c696b01c48a74f0dc1d516bd6555c79be6c4ae4d188a49b01f74e5e1a1e4dcd4d6dc761f4f0c7bbc0bf7156aa5c4e430f83414d38c5082128cf242fd7135062adc21b31e2a1fd1d8d3877a44f7eec171435453185664064b2f9f120bba97a16f2f17001da1a7435252cab50091173111e7cb61dd2932eb616fdb74260e33600d3958a4a7ecbe184edb8288000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℤ) = (get (Rolling.lookup candidate78 5) 3 : ℤ) := by decide +kernel
  exact (earlyDone saved_eq s456.2.2.2).trans e
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Reduced
