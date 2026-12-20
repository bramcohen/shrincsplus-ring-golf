import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K1N69

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,69,27⟩
def factors := Factors.ofNum 4259 5102 4413

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d34078fafb9968f00d34078fafb9968f00d34078fafb9968f00d54078fafb9968f00d54078fafb9968f00d54078fafb9968f00d74078fafb9968f00d74078fafb9968f00d74078fafb9968f00cf909739ba7fc3200cf4078fafb9968f00d1909739ba7fc3200d14078fafb9968f00d3909739ba7fc3200d34078fafb9968f00d5909739ba7fc3200d54078fafb9968f00d7909739ba7fc3200d74078fafb9968f00d9909739ba7fc3200d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨44,65538,0xd5d5507e0f226b000d5d60ee1838e84a0000000000000000000d72fdc5b675065f00d73270676c471f10000000000000000000d752d578651a50b00d766a54de1e093c00d9114e88221b43a00d5099643058cb4200d96ccfd7b91479600d562a71da2517e700d9e67d5df551c9b00d5d6909760c4a7c00db439dbecaebbf300d734133f01e4f3300dba704f60421f0400d772c54f0dfa23e00dbc6e2d29a77b4a00d315e59cd79b37f0000000000000000000d71f5fd82f96aac00d71fd66b4068bdf0000000000000000000d773d636c867b3400d7770c5f41168520000000000000000000d79d0c90f38e39300d7b5ba11ff59ade00d57369fb16fe6e200d545742949c2bab00d5efb8eba07bb1400d5b27ecd14d1e8200d74a641d579a6e000d7202733f45e25700d7b6f9159e76fb200d779161589937cb00d91d06fed9e548600d7c4d46f752805500d91f3564f9679c400d3296bcfdf7b600⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨56,65538,0xd73a2d20484b2fa000000000000000000000000000000000000d71b56a24209f11000000000000000000000000000000000000d520ce8d3e4dda300db368684f7dfa0f00d71d83505b9428d00db51fbb6b3532fb00d734cfb33ec5e6e00db62120af04c96b00d73b232ff5f6fd000db5911499c8339200d71faa710ae955b00db13b37db68dacc00d54beb8a41d8e2000d7537c22765835c00cfa4371b9989260000000000000000000000000000000000000d780b65558980d8000000000000000000000000000000000000d75a7f0ea281250000000000000000000000000000000000000d55d77be77ca8da00d7ab0bd4b0f84af00d75de371115f9a000d7d16aa622ebcd100d77a5b8075d35d500d7e84c0e10c000200d781e8d4200b6cf00d7dcf532db4f09a00d75fe2f2d4f667700d77c520272e8c9200d5932b7a1f945ae00d3be1820c3028c900cff11b1af487603⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨162,68748,0xd7ca057895de34b00d76517da698fbd100d7ab8b964ba0a8a00d747a6aa91aa5c400d7751cbb1c0df7f00d70f62a45e19f5b00d724beb405d16fc00d57cd8f08b379a800d5652033af0661700d34443bcc4a0f0000d1315a25b35e72900cbc572f2a82905c⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨350,75601,0xd50d3c73284130500d51209aaabf1fd000d51530fb2d17e4000d31a165f55f148500d33503b57fda54700d3445b70289940b00cd163872874355900cf440dcfaededbd00cfa86eaeb0b70a400db14c2ec6fa86f600d5d50caeec909f400d9d0ebf8f641a1100d5824d60dbf68cf00d966883b00ff5f600d51756ffc4eee7b00d7e5c43227ef94f00d34e17d58d582dd00d5e9bf88bcd404900cfe5dd61a1d04ee00cfea8f8f44b2b5f00c747ad14c60706b00d50b476fad9d71500d51014a7314e3de00d5133bf7b27424e00d31778ee019092b00d33266442b799ed00d341bdfed4388af00cd0bcfe123cdd9900cf3ed986fd241dd00cfa33a65fefc4c400d782c04a66220eb00d5d1ffe762bc8ea00d74609e069e468d00d57fc1abfdbe12c00d5f847aef47ac1a00d51561fc4a4b28800d55715930cf332900d34b7a6438f778300d35ae4378ca2bc500cfe0a918f01590f00cd4467ee7bbc87e00c734be206aff8d8⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨514,80492,0xd1d9ed331ecc1ee00d1e1fc0144eeafd0000000000000000000cfcb9a64f9a83f400cff42e3a951d1480000000000000000000c9c639d755ed58000cbbbc3f1d1b72d900d92015f8fc9971400d3dd0f6587a92a600d7c586de99e864f00d36f0fa7c5f93aa00d7449ba43afee2c00d1e78df76d90ef500d594aa74a5dbe5f00d107754db3fe8b500d36db2f053ec09e00cd350db537f71e400cbcd378a9e31a4800c39dbd508cec7f40000000000000000000d1d20ed7f93cf2800d1da121021af3940000000000000000000cfc137c6367da9000cfe995f06adc9b40000000000000000000c99e8002d3da7bd00cba64ca9d7b02ed00d5945155b7a217600d3d67ba067959e400d53f9215a01a44200d369bd44ca833ef00d3cac3465fb708300d1df9c21949d0ff00d31f3f36b19f41300d10218215abd00b00d1048e54374a97900cd29d47e5a9fa3200c93db5add1e24d300c35119081e52d08⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨486,84027,0xcf767b3732558c9000000000000000000000000000000000000cd5997255468954000000000000000000000000000000000000c78e470309ecac600d5ffd9720badc6e00d1a10672cf70a7e00d5811866376fea700d131b48f8a90a0800d504846322c4e7400cf7bd0aa1403f0e00d32dfc5fb2af20d00cd73d8f25f5776500cfe7104b2ebaf6800c956c45dbd5665b00c9232a67da75d4a00bfb89037762eb50000000000000000000000000000000000000cf6b224b513238f000000000000000000000000000000000000cd4b10175e9d875000000000000000000000000000000000000c75c77fbbe17f6900d3683c66683e25200d1973a93cd30df200d31047f93aaca6d00d129e219e2f697e00d17197bf539591000cf706592e4dee6200cfaebf65e072fda00cd64fafff5fbddf00cd5d4fd96cb923900c93b161298160a400c593caee14e17c700bf5afe75efbfeb7⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨414,87115,0xd11d9bb152028af00cf3944474bdce6600cf9faa8118314eb00cdb6418b8d998ba00cf0c05d989b8c0200cbfa4104a47d7b600cd22b9904422da900c9b563be7cf512b00c9a1bfad057a53b00c51bef864f0079e00c1e01518fa02e9600bb326d05aa98c59⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨280,90179,0xc92a74853047eda00c933698e09935ad00c9394b8de9e303900c5888e38e1e575400c5c667b8fffd4e100c5e9a56f699691188bde946c635253ed00c1132a531b7e68200c16b0f4339ddc4b00d1146ee85481e3600cbb5cc3f11a3b5c00cf7f5465aa716eb00cb24fe8175f6c5c00cdcf35c99dc273d00c93d4d94ec899e300cbc8cce9b9e99a600c70001252e9683b00c9173bc80377d9c00c1a0da061e6b2c300c10f5dff9102ff300b7d3f1b031d14f500c92b321a71e4faa00c93427234b3067e00c93a09232b8010900c589eeda5b36bb800c5c7c85a794e94500c5eb0610e2e7d7688bdf1c02200bc72000c114937629c039b00c16c7866481f96300cf60841131680f000cbb6b89fc3b4fc700cdebcbb212dc62100cb259ea2f76af4800cd2aa19afe0c7d500c93e0b2a2e26ab200cb296908f56d0bc00c700b175eb3f26d00c7737cb804f9dc700c1a243292cacfda00bf65b64fcc25c3500b7d86a0279ce575⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨381,92456,0xc5712dce06c2db400c57b7f6bb1986020000000000000000000c1fc1abd400a43600c3226ac5a077a2a0000000000000000000bbae9a1b0ba81b400bd880b3968e3f1100cd653cf24e08b4400c91807f4cbcfd3800cbe38be669a33ac00c76da6b2abd002c00cb1daf0327374bc00c582ad89c5fd4fb00c919370ff47d34b00c33aa0529249c2e00c5755ee4943a6f100bf0f8ac2333a02100bd8c045c44262f100b5487b128de30a50000000000000000000c57af8c530fc12300c5854ec52fc709d0000000000000000000c306cef58f097c900c32b3a7f31bf6650000000000000000000bbcbeaa16372c5f00bd9b430ccbc9a4000cf911b9e4f7de5e00c91e99a48cd8af300cf0f76b2429e1b300c776485aabab9df00cd40c4311a5826300c58c7fdfe69c36700cb3bbfc2fa1354d00c343790464eb5ed00c7a338bbc62e5c000bf1948b5d1d691500bfbca62558c49f800b541425b2bdd7ac⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨796,93277,0xc1d227cca51e0d5000000000000000000000000000000000000bf5c76576257b6e000000000000000000000000000000000000b977395ecee14ad00c9bc0c7e985868300c55ace4803df9ac00c92a749bee9c88c00c3c24136125c19900c75fcbc25f4824300c1dc12272d4d53200c55cbac9cf90c0800bf837eadc73235e00c1d8997f30b5b8100bb339cd06b5678e00b9fa0b048daa5e900b15f32ae77ae0a9000000000000000000000000000000000000c1ec00b045b6d63000000000000000000000000000000000000bf760a316ccc49b000000000000000000000000000000000000b9b44381c2ba05300cbf29447642dc3700c56b037a637ba2700cb4f1b4dd4b9e1e00c3d83555aaeadfa00c98aff580ddb90200c1f61447d8178c700c7878df9f7fe17300bf9d8eb74e2b1fb00c509516c5fa084600bb56163799b015a00bd1c17df7667fd500b1cb4bcfc001a30⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨879,93487,0xc9330ee97243cdd00c1cb0465906d8d500c79bc7b0963a9d300c12ab800a8297df00c5e35654349946d00bf3d683e77914db00c3d915d145bfcd200bd000544808f5e100c13376d584a477700b7801dc2e6e926b00b939167a17f41ec00af020a16355f853⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨534,98522,0xbba3ab12f254a2000bbb04b8681262cc00bbb89681ccc0efc00b910562e8ada5ec00b9377a6f7c5894000b94dc7d6dec5b1300b19cb494f76fcde00b3992ad5cadc29800b50a670cf3bc4d100c5077d700c5851600bf6a4173fd9ed7900c34f4454a46fca600bdbd21bce6b000d00c1758fdf117361e00bbbe3ce1543761a00bf5b28134b0077100b95beed281687bc00bbaec9e53254bf400b5303c783f872c200b3ebc85a3587b7b00ab8458b44f68555⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨327,99436,0xb910795d6ad50dd00b917bc26a7069e80000000000000000000b576a88eff9e3d700b5a69a2930b7ce80000000000000000000af4c59eac6a6e7900b12541480b6c84e00c156eb14fed2c6200bbcfa0ce46e3e4200bfb1241eb9d77c100bb1b4040bef8f5900bde270037593b3200b91cc998d5b71d600bbc88f2f14b7b8c00b5c675c6e1cbe5000b92f3f9d6f9542200b19191d52590ab900b1504cd3edda16000a7e90fcef6be731⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨380,99558,0xb56b66a8f6570be000000000000000000000000000000000000b30b04549ecfeab000000000000000000000000000000000000ad1fc20dc808a5400bdbed74135fefe800b92b8920b5408fd00bd1a49c9741f83d00b76e9719b0c40cb00bb3ba012eedded600b57294015aff84a00b92c6ba1986f7c900b325c1eea7736ef00b58e585319e280200adce76dddab008000adad0c16d062b3700a51bb50348f8dfd⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨451,99893,0xbb2721820e9143800b58788258c54a2600b97339debcd409b00b3dca8cba5cc00800b79b884eb14d61a00b1dbd51a78d17ff00b57f445932c0aa600af68188b2874e6300b1dfcee658ca22400a9e3a0bf28be6a100a9fa9662cf045fb00a12b2616d86c4ee⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨319,101120,0xaf172cb6bcfc42600af1f97f4e2d37f000af251f7558fb4a100ab5b21ee4a48c9e00ab8e0d65ede976200abab10d461774a088a3e3dee014f613c00a5ebab0bbb8d88e00a740b075c5467e900b78631403edb50100b1fd84b6c07821e00b5e381326c6beba00b130cef5a268efc00b505fc6922ba5a400af28e3d48db14d100b1d73d01940993300abbd7a02e2ec60f00af164a59b22864500a76e805648c89c200a732027f1730f32009dc5f0ddfbd416e⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨293,102089,0xab6686dd01ff29700ab7031c5e4194510000000000000000000a7d9bda89545dff00a90bc4dc0da1a170000000000000000000a19a74facc56eaf00a3672b76592b5da00b3f59ec473be2eb00af43b9967159e0200b3346136fce399f00ad80c2e6f7089bc00b14d8c8e75ad6ea00ab76ec01ce21c3e00af314f6178a3c0c00a9204f2598ff3f600ab85aa56527e32600a3e9f817208338100a3ae58dde6fce73009b2e9e9066aaf73⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨351,102225,0xa7da888e2901c58000000000000000000000000000000000000a551eff060951bb0000000000000000000000000000000000009f6a4745164b7c300b14350bd5ac4c5000ab9e21aac314f5a00af8db2957b2648900a9ed2796878f67b00adb04024b26241a00a7e405b9310418e00ab8f72dc345a2f800a5742bd4c5573cb00a901450c92e166000a11f53bc2ed318300a118e08742c344b0097670366ca1bea2⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102426,0xada6ec4f67683a000a90c5b46369938e00ad036b8253b64fa00a73e953c6c2f3cb00ab186d9b683cbc300a5360f4f100711700a7fdd82040d26ec00a1caaf8f05f6fcd00a539215c38cc46a009d33748f1626d60009d503a3d92546a5009365d8ee3d1ba7e⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103121,0xa1702d52d310cc900a17aae56d57d93b00a181b0da624cd08009dcc9738db9e68a009f0593353a08d04009f1742116215ec300973de684101d81400995017f63a51b2e0099a8d874431aed500ab11a7d9896390100a55a58845e21b5e00a94ca950d63c5b200a3968b0d0cd6e6e00a76257a0b7572b800a186553c8172bed00a53a2267839fd67009f225efab41c51500a1721631c27a6150099e122d26d57cac009981e1ee898f2ce00910f990151b0573⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103375,0x9dc689414d6433a009dd2d643c2b8b9200000000000000000009b28058a49225a0009b4ee663b0a6a0000000000000000000009396f0971e0298c0095a6a5ca3e7ac4700a74dd35c72b904b00a1a56035bdc631b00a594bb301e2a3d6009fede08a69acac600a3b0073ccccd7b1009ddb435cf2766f800a18643b28c9124c009b68558b7c4d868009de93973575f86300972554310757ad5009568e0f561d86ec00892d4371fee94b3⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103232,0x9b117156da2dc4100000000000000000000000000000000000097712ed4110d7360000000000000000000000000000000000008fc8f9590df521f00a3884dc4f66bafa009deee5feddb686c00a1dc5bdb4de14a2009d22a45e72d32d1009ffd39cf79590ae009b1747f77bbb3b6009dcad44eb389ddd00979bba249d08fc4009b15472767ad4e10093040779ece6d68008dad6cc8d74c4df0081bef8ddc4a4e5a⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103692,0x9fc9cb7071202ef009b2033c9be27902009f13a2f752f235600994ec7965db74cd009d20dd781435666009737ee511ffe2e20099ef618b9f76c3700939e305c8721607009702f5b181da678008d0d6db6758cd8800859ef2d46d6090c00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105742,0x931d2ab80a97d3d00932b96d3d93dc29009333c14fb8b8dce008df1b230d8581f4008f3f686e73d76f0008f622559b88b04d00834ceacc95c0f6d0087971b92a14fa1b008916a8e88a8348f009d00bc121ba1e6c0097409e160d2f655009b2cf863c6919be00956838ddcd2743600992bb69ecc1b17100933951b9872cfea0095d2b2872fd60cf008f781777e1cbe3500917ebeaa01aadc20089430fdc0d638a60000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108498,0x8f1473478dd9e26008f215e0d6f923d7000000000000000000089d852ed480da25008b305ac8034b7ec00000000000000000007df588e072305490083a3cbf7ae6b14400990aa7574ba70fb009349654f59201ef00972fdffd99bffb100916696fe8774e5100952427fe406a291008f29f0a7a38178e0091bbab4fae7e4d9008b5a641a810a209008d8a5ba1e11dfdc00854d21a2e0439450000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110412,0x8b0cc70d0fba0fb00000000000000000000000000000000000085f680f3ffbe9590000000000000000000000000000000000007b02955c96eae0b009505b1ffaa430f1008f40db43931435d0093250d7f69355ec008d56f333490fdd9009114a91e6ca18a6008b16d3974c329dc008d9ff1a81c2c1f50087391fd4a81fe3600897c9e042d8e035007ff5db7ceb036270000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111694,0x8ff059469c4ddb0008b2ec39332ce634008f125966ea9baee00893eeaf336f5cd4008bfc129ab5b774c0085f7fe237c4d75a00896ff2d9438460e0081f7968cbcc0f3a008530030ea7438cc007735216d18fecd70000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 50139781815471922957939630160954853684255527795252820530960196363

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K1N69
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
