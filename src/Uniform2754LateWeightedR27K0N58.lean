import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K0N58

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,58,27⟩
def factors := Factors.ofNum 4285 5267 4462

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d34ad634f999b4700d34ad634f999b4700d34ad634f999b4700d54ad634f999b4700d54ad634f999b4700d54ad634f999b4700d74ad634f999b4700d74ad634f999b4700d74ad634f999b4700cf9d8bc2380021800cf4ad634f999b4700d19d8bc2380021800d14ad634f999b4700d39d8bc2380021800d34ad634f999b4700d59d8bc2380021800d54ad634f999b4700d79d8bc2380021800d74ad634f999b4700d99d8bc2380021800d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨58,65538,0xd5cea959aa0ffd800d5cf67bd1e7c1710000000000000000000d72b2cd1509c39c00d72dc0dd5592f2e0000000000000000000d74b9119de5cb5c00d75f60ef5b22f8d00d90d897d828780f00d505ef6915368c000d967c2d525327c300d55dc14d449334600d9dfa22649d7adc00d5cfe972fbb23a300db3ecb9f87c58ee00d72f63b4eb30c7000db9f92e0533f4de00d76b80f0873c88f00dbb8d161a270e2600d1bd1ef85786b120000000000000000000d7253c8d060008500d725b6f5c7a268f0000000000000000000d77af6ebd2a5cb500d77e47ab0747cd80000000000000000000d7a290f4bb6d23e00d7bc0ac510cf55400d57a22f3ea9530400d54c3c1b961c5c700d5f8ab37828cfd700d5bb848feae8d6b00d750445bd57c05e00d7260a5b4d546f900d7be682d5b8f2a300d78062409efbb0c00d92105d9d960e3b00d7cba22c92b474500d91ea13230074ec00d1e7ce4a205b604⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨75,65538,0xd72e45d688fe2ed000000000000000000000000000000000000d70d8b9a829ef65000000000000000000000000000000000000d5020aa5ecb719600db2ceecc284081d00d71498f536f953d00db46e7483e7686600d72a80bee2fcae300db55329c6fd973900d72f388b90ae0fd00db49ec0bac1569b00d711d027b965e7f00db018f0bfce3c2100d52c7849d086be200d70547ebe3121d800cf26d22ea8bad13000000000000000000000000000000000000d77f1de6e178f2d000000000000000000000000000000000000d755383f0a6d06b000000000000000000000000000000000000d54359ad1527ce000d7ab45a9a8db10400d75ed81f98c31f400d7d0c7a6340575800d77a8adcf65bd3d00d7e5de12da3805d00d78055ff0a4b6bf00d7d6f57092f28b000d75ab525604cf8700d76f0b8cd3074be00d579e88943a85fc00d36207cb076ab0700cf68d15b579eead⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨191,69073,0xd7bf559edb11cc400d75c8ed7cff983300d79edf5eb2381fa00d73d68945cd760500d766280efe5bc3e00d703480d42c4d5900d71383512ea5db500d5619508274302c00d5411d6cc4e0f0500d313af5a535e59000cfb0768d36adbe300cb1c3b8e2e94e25⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨332,76309,0xd3e5d4a3049c40100d3ef016c711f46a00d3f5080a231dcbd00d1e4bcd745828f800d30b5e41802048b00d3199ccb75c761e00cb86a989e4f7cda00cdfdcdcec036b2000cf543e01085c32b00db041dcaace80d200d5b756926e5beec00d9afecbbc5fc59000d5651d720167b5200d94749fa940557300d3f9230377ba0dc00d7af2979503226f00d322a6c1f1cb95000d59bd3c8028d7f600cf88789c774c02600cf3d04ff1c9cf8e00c5ac0d3bf31f22f00d3e2fc5f3e9f33800d3ec2928ab223a000d3f22fc65d20bf400d1e10b45437905d00d30985787f1b83d00d317c40274c29d100cb78d4e63b6fc8800cdf6e37ceb72af700cf50c8d81dfa31500d7777d66f9beff700d5b5101f356d0c800d738fb033eccd2700d5633c0a0d5286200d5dbd0b7992cf2d00d3f64abfb1bd01200d53af5edb0f2e4e00d320cdf8f0c6d0300d32e3786d625c1300cf8503738cea01100cbb3a5ed37587b400c597a3c6e187364⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨469,81454,0xd194af777cc311a00d19c0d89e7e04e50000000000000000000cf769c9a8eb32f400cf9ab810f2121220000000000000000000c93750f393d25c500cb4d81a705ae43000d901c3a6200928e00d3a8e950f91dc7d00d7902029a05609400d341db79ff6b05500d718ca2b12ae98300d1a1262cc49708d00d55470ae8ea47ae00cfb28c2e4ed824600d3262837bb7f18700cbddd85c33dbd4c00cb2f68ea4f18bf900c304ca4c4b0c4730000000000000000000d18f4a4b86b95d300d1969ff249b69890000000000000000000cf6fc131343216200cf93b6c0516efe30000000000000000000c91efaef4dfe28200cb4045fff3d50be00d575c6790a6615a00d3a43a90947151900d523616e0163dd100d33e1f5ea67b4e500d39a37333aef6c100d19bb2d883fed6100d1f3d1a30e9c40a00cfab72d054ae8ee00cfb1e8031b12f5000cbcff5d8d42989100c7b0df8e04e9a9600c1b6fdd34ee8ac1⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨474,85027,0xcf30c14bac93b18000000000000000000000000000000000000cd0deaf4f4a0ebc000000000000000000000000000000000000c709dc7575da47c00d5b37cdede72b7500d161214c5c7433200d54320be622905d00cffddd3c25b0fbd00d3ad05ba2c6b57000cf35680210a358500d1e4af6add47b6c00cd2468832840d0a00cf76821fa770f2e00c7efddc2e63a41400c7705114fa50d1d00bf06ed9b3c8db07000000000000000000000000000000000000cf2968aa0e70c6f000000000000000000000000000000000000cd04db3dc3adf57000000000000000000000000000000000000c5d99760f05fe7800d33cad4864b4f2700d15a84c5d47e34500d1d838d699e83cd00cff37aa7444b64d00d13a8edcdff13cf00cf2e02d2fc62b7400cf656a659afb15a00cd1b1e89e15410b00cd15f9a156d369f00c7cf4e2aaa5d0b700c50955655a5fc8500bdad051207ef15c⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨454,88070,0xcfdee03ff69c7e000cdfe178acd5a38d00cf57eccf0ba5f8600cd5fe22f11de51200cdb35cccf6400d100cb8d9f616294abf00cbcbac34cce098c00c94ad871226affe00c939d4408a9d33800c37967d48f28dfb00c1274a517b2912300b9558d2755a10b6⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨311,91172,0xc7bdb1005dafdcb00c7cbc2ff429dab500c7d500af522cb5300c514a8cbdbe044000c5437166494a07600c55e198132ed5fc72bd2259221e6327d00bf5ecb884ecad8300bfd39fa5998eca600cfb0df297f946f900cb553cc9b66e6d400cf28441ac0094e200c9c20e5a8b7b6fd00cd5f2a98634f56b00c7db4c697cb367e00cb4feb86789021900c56f03d64be971500c77f9dd5561ffa400c10d8fd4b651ae100bf343251bc498e300b5ec36953855b7f00c7beca5630eec5300c7ccdc5515dc93e00c7d61a05256b9dc00c515a5ef509535100c5446e89bdfef8600c55f16a4a7a250c72bd27f4adecc857300bf60a064dadfab400bfd5748225a39d700cf192d9ef16a70e00cb55f15f42d139700cd8352a904c609600c9c300463591cc100cbcd8b43354941500c7dc65bf4ff250900c9be404ef73b8fe00c57000f9c09e62600c7055a865f9c6fd00c10e7a42fc5c17900bd9ef29ec7152b200b5f13647267424b⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨376,93589,0xc505b71b1b74f7200c50d8d68a4224ae0000000000000000000c151e5ec8a3f5bc00c1874946ba92b020000000000000000000b9f666f4398184a00bbdd4ea1f919ac400cd0b4d55ad6b6d300c7a0f04443a9e8c00cb648ef693f32c000c70bad9d74d555300c99c2404317a22300c513027390ce03900c7885d81b51a42500c1aae1037274bd800c3ea0b595a5113a00bd51a003ff4cbbe00bbb6d714f1ba79400b34f81eb2529acd0000000000000000000c50bf702ceb9de600c513d0911752f860000000000000000000c15cc0cc072972e00c19238718a76c6c0000000000000000000bb0bad929c22fd700bbf3bc6ccc5f0e500cf3182eba4ad80900c7a991f386b790800cd9786c6232936500c71149510925a1300cbd70dca2aecaf900c51947d35cc5c0b00c9c0739f77957b200c1b5dd0f068b4cb00c7180bf454090d200bd5d031aa37599200bdf591e3982839000b34e67ff8702a22⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨816,94560,0xc139c6d852f96b1000000000000000000000000000000000000bdba78a78a5c023000000000000000000000000000000000000b7a2cc848e365d100c93c49d9e66bc4100c3eb3a042c19d1300c7a25922e49f02100c3390cc84ed566a00c5e19848c0d266800c1410365bf8fec300c3cd902d3bac73200bdf1fdbf9495f9600c127e1769d78d9600b968a1a23e672f700b904d8d173d6aea00af567bdec0e2406000000000000000000000000000000000000c1494bde4afbda6000000000000000000000000000000000000bdd8031d9dc70b6000000000000000000000000000000000000b7e3d63192c292200cb6980086433bba00c3ff7b640cbb88300c9de2610b97d1cf00c346903c8828e3a00c91337d2b3913d000c150a2eb540ba3c00c707c540997610f00bf0812133c69c9c00c3522cd92a0b57d00b98e0f9f2c606e000bb2a222fa47da6700afbcffaf4f85246⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨917,94845,0xc7a6bc8bf834c8100c131f998b1093a000c716b795307ec6400bf868b717c50f1000c53f526e0ae004800bd91d216862b06600c32dfc93e48cad600bb332c236de12f300bf729084767d64400b599e3457aba38800b737b09cf864b1200abca8e484cc38f4⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨522,100448,0xb9fa239c22e1ca300bb05358fd458bae00bb0a8e1d1ee175d00b732a939c1901f800b76232b7933c54f00b77d48ba310450a72af990e2fea4540100b19ff61c4a1771800b3125992295d47400c35787b28eab41400bdd341ba164c2a800c1ab84b4b4f4a4500bd180e00f7e241300bfcde98d98622ed00bb0e327fbf0967700bd9b29acadc18e700b78e78cd329e1d100b9d96cf6389da8f00b33af7e86f86d2500b1d3ab54b51788800a94c9b10c083528⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨308,101341,0xb7355e354dd3a3e00b73e534e19c95e40000000000000000000b38daf8e629cea000b3c5fb52b9d34ad0000000000000000000ad376493c273a6600af1c9c9b4b86b7200bfa3d64f6ce9e6800bb18e8fe7c06c1c00bf03769279d2e1a00b94f09d5020783800bd187e981bb6f4300b74490795b763cb00b9fdec7ae8c2f9a00b3eb72821d15a1500b73de03112a05ea00af8eb366f81c02900af2a91ed3d98c4600a59217b9f3f3e7d⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨359,101392,0xb3863b4e54751a8000000000000000000000000000000000000b10e6f4d4931091000000000000000000000000000000000000ab016f2d843690c00bd010ffc38398b800b755626423757f600bb3e2501dabb16800b598538ebf510c600b959e47ab61737d00b38ea9fb0a4cbf200b73d56fb34b5f4600b12cc2660c742c000b38de3d001c8bd300abb03c915bcd94800ab62da522aab63900a1b81c88bd3919b⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨431,101606,0xb93fe55cb2daa9200b3a4d2188052db700b78ab4958511afb00b1f57d833525d4600b5aa3eb43c3d83a00afe46a71dff9f6f00b37f205306c6d4900ad5c12cc39f4cfe00afc4a56f9dc5cda00a7a21256d291bc800a78c22014dc4e72009daf68d35644f3b⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨286,102763,0xad0c10b6a2a3d1700ad14a2d574888b800ad1a43de8c0f1f900a93a09e897ac34300a96b4229dc57c0400a9874d9dec6d50b72a18076597c7376800a3961d81f784a6f00a50bc42269309cc00b58fa1d9a8feb4900b102f414d7546c900b3e61fbb1f0631b00af2f75d5a6a008900b300a69052dd95700ad1e19a31d90a6300afbcfb8c804781b00a9991970c82669c00abec0d9ab9a705a00a5335e4902adf0400a3d3024724cad25009b3f396dcf8a178⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨259,103685,0xa9465c7925db80800a94fd4726f7acbc0000000000000000000a5966d27c6eb39a00a5d06fb0c8b148100000000000000000009f3f052366a51cf00a11cac2c3117e4a00b1e5a55f40eb27d00ad375f11754ae8a00b125461b4df2fca00ab6ab8914183d4d00af35567bd01892300a9566ca13dd474600ad118139ff3ae6700a5f70d16d0d327d00a949fb155a042d100a18bf5b85753e7100a13ca678b50a04900979dc256348ce6a⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨322,103749,0xa59ac03b0a08842000000000000000000000000000000000000a315c95f13938070000000000000000000000000000000000009d0cef5d7f8294000af27f7ef73a664b00a9790df47a8bce500ad65ec9373041be00a7b88714e0d1afa00ab7beb0600310c700a5a3a76edfb8feb00a95417cf1622ee300a334f2e44324b8200a5a0ecee55db713009db838d7503d23c009d81e8ccc268aec0093d27146b22dc15⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103843,0xab6e903da8550bd00a5cf34f06a6bcca00a9baa542e86d92000a50e1d76c43372900a7d3fbc9179febd00a1ff14b03c6256b00a59c8e76774cc3c009f6939637d5c6b100a1e1c0120bb78840099b91e34720b3800099b61cd0dd0f935008fb46453aa65cca⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104485,0x9f13561ebb72d0c009f1bfe4ff93f4a7009f21c549aa5b81d009b3ddcf64653464009b6f213ee63d1d3009b8afb3af53d5b200930ab322e97d326009583811a3e8d7f80097016b88d6e3c1000a7b5b3ff43947a400a3136904e4e863e00a70563f819c9add00a13cd4a7ac1cead00a50f20887e5a319009f2598b628d0fa000a1cdf25e4425536009b9c7c143785934009df59382c1587fc009729cd16fa688d20095269cf5dafcf960087cf367e86c1351⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105104,0x9b33e0c7db8d78d009b3d63354d6d85e00000000000000000009769953ff9fa1e30097a36587928d51400000000000000000008dcbc7a50ce6aa40091925e29cb76bb300a3e94801bcf59a9009f32bbc8d0f361000a3229ceb83e62fb009d5f2cef6ee7acc00a12c998c5293b23009b43ea79e09b8c3009f02c35e333ae9b0097c94e6d4984713009b261213ce23cb400933643c9226e360008d4449fddae7f420081134d66f5736c5⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105337,0x9759d1f82f84eeb00000000000000000000000000000000000093a301e7d09bb2800000000000000000000000000000000000089cca5f7be3eed500a10ebc45074ad29009b531ca557f86f0009f40baefb2f920e0099831ab4e8ef6a5009d4a425d863f41400976233eeae3dae0009b18de8d5463f700093de812af0770560097305f04d49826d008dd603f806bb82c0083fe4538a0168c700000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106148,0x9d272346fe24b730097707c6e9ebf078009b59b6895ec94d900959e9846e3b4ae300995b9dcf2de139200936dbad95b80c83009717736f22caf12008fb439f8a2e79660091ffce610abae9d00870badb86c4bb640000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108513,0x8f2ee95e9fa7e39008f3fd24247ba940008f49654a41802e60089b875f39aae721008b268b6607cedf9008b4b217a845c1d8007d4ac13dbb0035300819476a78ae6c2c008314d99119fe7160099336c222bd5bf900937c40b5e8332a800975d75dd2873f6200919c18bf39b7f4400954ba04af229b44008f4feb5f7ad7fab0091db5c70b84670d008b623e844864feb008d3116887504faf008340f6b037254810000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111759,0x8b08079beb1875b008b165aa48584b410000000000000000000855c27bd367e4160085e4cbff458ae60000000000000000000077f246f332f0980007da111f3535ece2009526719ae457537008f679bc906d28cb009343c7d2abbd5a2008d773f96229f316009125de59f43172a008b1fd89e520af54008d93da95c4a1bcb00871c75d2d046c8000891711ff48c8edc007f4af7b8d757f1a0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114388,0x85c8c183f2391910000000000000000000000000000000000008145c7633e248500000000000000000000000000000000000007500e766ee4f39800910735dea14c434008b3e369e3411bb6008f1a6efbf0a44de008943419aafbff6a008bf1df69a0fb0550085dd87cafe8022200894e461add139fa0081bb266d2c285d40083e9a7466c7446b0079f299064f24d810000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,116352,0x8bc052d71deb53800870cf91dad8869f0089d82cadd025fe900850b885e8445c5e0087957f7df01dc5800817ca82f8f89283008505d7c0493e60f007d314412c6d9d02007f6f753bda995da0071331f6b5900fcc0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 44444887612842926298784852069381163733554211949228225289707584473

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K0N58
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
