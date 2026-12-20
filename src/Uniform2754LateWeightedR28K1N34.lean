import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K1N34

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,34,28⟩
def factors := Factors.ofNum 5280 9807 5956

private def p28 : Recipe := ⟨0,65537,0xd1810155ea1c68f00d13401118816ba600d3810155ea1c68f00d33401118816ba600d5810155ea1c68f00d53401118816ba600d7810155ea1c68f00d73401118816ba600d9810155ea1c68f00d93401118816ba600db810155ea1c68f00d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨459,65538,0xd7bd01f1341062400d7be5eb63ff680200d7bf43c61d579b100d7f1e457ba1e0b400d7fcc7c79e11c5d00d9017e02fdd1e4000d7296abafaf570400d781407062f066700d7b0ec952f6794b00db250a87311fa5000d71ab52c40a4def00db787de02053db000d769d6d525aac6b00dbd8536ccf3e45f00d7bfdfd50fce61b00dd1bc03ba31ca6700d90375eed31a61a00dd318c402306b4c00d7ce199ecbc330300dba4a197fd9b5a400cfef35f02f0beaf00d7be767d2ad625700d7bfd34236bc43600d7c0b852141d5e400d7f3afa265a189f00d7fe9312499544900d90263a85393a3600d72b73fe576052700d78349b3bf5b48a00d7b2f5d88bd276e00d97f5ff971c3aac00d71b8febc43a21200d9ecf62b98a0d7100d76af806350bb6400db3588eb202fb7100d7c15461069424f00db743b895179a9e00d9045b9428dc21100db8ea44a4d1e3ff00d7d022e2282e12600d9fbf8febb79b6200d106e1ee37e074d⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨615,65538,0xd7b08c79cd0558200d7b340590c30be70000000000000000000d74ba3f3fd4afee00d7576f7324dd6bf0000000000000000000d33b26b7a24011e00d3e94e153e28b5500dbfc713d06f15e900d7cc188b201f81600dd04da82bc52ff100d7d33f8e998e3f100dbfa95a4cebd1a500d7b5192d06c867300dbbd85508724bab00d75f050d92502d600db2c769f485a98900d533dba98942b1a00d5187492d07af8f00cbefc5f9d07892b0000000000000000000d7b3b342d97b56f00d7b6694976b4ec50000000000000000000d74e5bccfe4749100d75a3080bb811eb0000000000000000000d34083cc6432aa900d3ef4bb8d2d972600db5122f71cf514d00d7cf1a9a0fab5c800db5aa8ab812f17800d7d66ed508f388900db515e8c82ace0600d7b8439515e2f5000db29a76b479779500d761cbf2906551600d99143ab923fdd900d5370b9cf626caf00d3649727506f1fc00cb9d2572e2a4182⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨356,71997,0xd5e8b5b07d10a3b000000000000000000000000000000000000d5202dfaef5861b000000000000000000000000000000000000cfca11d4955d03a00dbb195877d9336900d7765489a8d698f00db7e727bba9c7bf00d74402e7b32980400db35aa7ebf5106a00d5eca765c102c1600d9b3b9aff7d1e3100d52cd978fc540fd00d7b3d0626ca56f300d164fc6e75d437a00d12317fcbd6914400c767b62bb88a476000000000000000000000000000000000000d5edbac84bcecbe000000000000000000000000000000000000d522b44765b14df000000000000000000000000000000000000cfc30bd5e432a0600db22320fdc52f3300d77a287e8137e4c00db00e4fe25199cb00d7475d7c49a7e3b00d9a16748c59653e00d5f1b3460e55f6b00d9271d7ba3d794d00d52f74c69c5903c00d727f6dd84a56a700d162556e1184a0b00cf79f642b4dcad900c74b275ef40efe4⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨461,79329,0xd9441844f65e67400d59513bc234fb5e00d902e9bc8d4dfda00d539b65f9a380ed00d7737adc8c19c3700d39b73be7ec406000d5c441f3ab7c2c500d19da5f41446a3e00d370405532177fe00cd474fd73f072ee00cb433ac98f31d5700c3149fa7b303597⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨506,85066,0xd10a4ea064da88100d11196439e7971000d1165e3f7d5ec9200cd7d19df26f280100cdb797ef4d97ba500cdd8ebf39e9490742c572874831eccea00c910ff7c1ab460800c97651d7aa7d17b00d79f1e53c7a7b9500d35090a3a476f0000d731bdc84e0677100d1e05b47e1b12bb00d58c69d2c230d1300d119a023d854e7100d3a699b27878afb00cdee121047b0f6100d11a9f78e79b18800c9b454554d3556a00c791d768ff788dd00bf2f29b2c7b4b8c00d10aefddf3f23c600d11237812d9125600d116ff7d0c767d800cd7e67ac145e25200cdb8e5bc3b035f800cdda39c08c0035a42c57c3b026b2d40900c9128ea28f252b700c977e0fe1eede2900d719103710b40f600d35139412bc6a5200d5a05271157da5400d1e153a0f2e05ef00d50f2ccd013c74800d11a4161676c9b600d323ac796854cec00cdef5fdd351c9b300cf8d3ed6aada7ec00c9b5e37bc1a621800c7156887ee2158b00bf333f5946b89bb⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨598,89181,0xcd52267739c817900cd5b15f4af00b370000000000000000000c9e09e2cec200d100cb13184a9d16bea0000000000000000000c313b3a05688ced00c54fe29753e548f00d527f90669591a000cfd7017b35214c200d39f7c4c2eef19500cf3f94d80e57fc600d1ff58e61f784e000cd614b9e54975d900d105eab915ed87400cb2a3d9a7e31f1600cd654230c93a8b600c5f5aaa6f66f81400c3d0dcbf5b3356100bb556cbef8b14df0000000000000000000cd53bef58e1a95d00cd5cb22d8db15a40000000000000000000c9e371ae0e5bcfd00cb148f6c94e1d0f0000000000000000000c319603950b65cd00c552a7b9684d73300d3921f8058f5d5000cfd8f1ffb97087200d31be608c79c27f00cf40f14e1b069fe00d15edefaea98a6a00cd62ea6185b9d4600cf6a0d9783ee97a00cb2bbd3a18fb87b00cbf35045ba623c800c5f8bb0759e675800c3453284f5b9aab00bb563831d561252⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨638,91465,0xc9a40e875b7afbd000000000000000000000000000000000000c734ed309cca7a0000000000000000000000000000000000000bfb9f09bedc429b00d17fd23c9e003d700cd2e47b310a805300d106bf9f210f6b000cb8fc94cf47400900cf3adbd9c4022d600c9acef0fdd63a2a00cd3a20aa89b441400c75a2058d09975000c99c7a42758ceea00c1d664be00c546c00c1036d660099ce400b741be7a55171a9000000000000000000000000000000000000c9a6ff4e7a446ea000000000000000000000000000000000000c737691e4906251000000000000000000000000000000000000bfc1bcd5c82798600d10534dabaf418d00cd3035370ff689900cf67baa7c5ace8000cb92681a5f4447900cdb0c860a2b417d00c9afe7c1b94e7d600cbb2bfda8c79dfe00c75cb8490db485c00c92068f587c9f5000c1dac066c2f45a100bf6d1c6949f1a4f00b740159a2b2d744⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨691,93016,0xcd417ad976e678b00c9743c2e3b32aef00cbb2956b8fb950500c7e2190f92dcfa200c9fce8906d7c5d000c5f2ffbd38376d300c7e85a6c987808500c37101888e62a6e00c523fdeffa940bc00bd5a9d1baefd9c700bb6146e5eb2532a00b1db4b36d52301d⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨507,94910,0xc1f30477d2d3da000c30256685f5a6c200c30822d33b9876c00bf16e68ec22f9af00bf4b14923583bf100bf68cfc8f3b721942b5ca317c15fa1e200b92cfe8c0515d3b00b9984a8247ce14a00cb16a6ccb0a012800c5b040893381d4000c96d2f2d0093bdf00c50fc5d08a35f0000c7992d26f0702e800c30c1626163a28d00c56ccd1cf2f7dc800bf7bad969dd11c900c1744f2f11d39de00b9d9f52156bdc4800b7beef775a5554900af393c01ba340e400c1fc01cd75a297700c306d51330c1cad00c30ca17e0cffd5600bf1e7af998d68e500bf52a8fd0c2ab2700bf706433ca5e14f42b70ac8e2c136af800b9391dcd34dbe6500b9a469c3779427400cd55eb6bea3a6ac00c5b67bb4821dbfd00cbc01983185549c00c513d04beaeb10b00c9f6148767c7a6f00c31094d0e7a187800c7bfa12f25a263800bf83420174780fe00c3c8d7a9a1bfca100b9e614628683d7300bb1234cb29dbfa400af531a87293d53a⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨834,96538,0xbf0c1fb36ab5f1200bf154304cb80b4f0000000000000000000bb3703dcbd2ab6000bb702eb7bd4e7580000000000000000000b351c7827a7727c00b57b636fdeeed6900c73326fcb0f97ce00c1d9142edb8df3b00c58be60b0e847e700c1246578c63a6c200c3b4fe74900052600bf1ba2a1ddba10500c1879b4fe64662b00bb965f0642c2a7200bdbabdd1c65e60000b716982f684a95300b5060e12a91fd1e00ab7281010e9d3350000000000000000000bf1694753c205ad00bf1fd2628a95fe90000000000000000000bb48fad4d388a3c00bb82c1404250ddc0000000000000000000b3bbfc7a937b58e00b5a1be0a9e89ee900c978e436d0a822700c1e7a7eb3a2bb7000c7e5c9a6513053800c12df2e975c391400c70c1b5d639932700bf26442088a25d000c3e085736a6f1de00bba95445efde1be00c10fa21583c446c00b72ae9fbaba9fec00b7418e04a5c62b700abcb56663d7767a⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨946,97108,0xbb27eba7d95f85d000000000000000000000000000000000000b77a122557bf42c000000000000000000000000000000000000b10b85f3cc18a7f00c34a109e46e643a00bdfb19f0a6f4cdd00c1a7a73c5d959c800bd3877eb417e07300bfd3bb5edfcf76700bb2fc657f25217d00bda7a58039cf65c00b7b2efbe71a8c6400b9ef8ce9fd07d1800b30c6e3f3a2209d00b1271ab0d29824600a766480eb0b0669000000000000000000000000000000000000bb3b0c0a2bb7e81000000000000000000000000000000000000b79c883d4e850bd000000000000000000000000000000000000b1634aed760156900c59501a436bf4bc00bf0a6d4283974c400c503ec0a792a9a500bd49937b7aef24100c31ef724e53038800bb431b7846d1e2900c103eaf9fb77ce500b7d6bf7d488758500bd3008644ecd9c000b334fff4ff9348400b36a1ba03868efb00a7dfca43803866b⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1138,97226,0xc1b12a836ddbf1100bb23ab2e441bdbc00c11596f05c1103300b9693833eeef9be00bf315db4e4e588100b761a06c7f6aba800bd10a8bb455919500b3f1750bc3bcd2a00b92ea83bacd831a00af14f064c2f6df300af5c9703b6ef45800a3b07d28c5eed14⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨657,117401,0xb550bb9f03e3cdf00b55e228775a3e7a00b566efd9f37e27300b13b9d9ed212e0e00b1760f5ca13808900b1975c5ba52b9c942a7e59e6695c8c8800ab338b2aca6e96700aba20d8d6914ca200bf83edb4033ac3700b9c87649711fe0d00bd9b8f43f24720c00b7cf35d1cd04a0c00bb72dfdc997491600b56cef0653e097000b90db89e3b71a4c00b1ac7e03cd95f0900b3dd16f81bd5a5900abe5af80ebbb8a300ab02aea3a9112a900a10580e2276056b⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨293,114611,0xb15d5f9b7a2c30c00b16a45e9a4c1f560000000000000000000ad60734c95770be00ada0bd7d339004e0000000000000000000a54d8f4ef96fc9c00a777a5b48b70ace00bb74d693b966b6f00b5b479eb09e4d9300b995339ba716cec00b3c68820ad3c09b00b778f36480f2a0a00b1734935b889a7000b5208ef5372076700adcbad97c1ad70f00b11e50beb28894e00a917274f0c2301000a719f2ca6a67940009d23bc3ed2ad76b⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨317,112865,0xad7dad563580660000000000000000000000000000000000000a9a9fc1070b833e000000000000000000000000000000000000a1f9e1ad68430e000b778855802201f900b1b89f721774a0d00b5a0357c9d158f700afd3beea65f176300b38c432ececbcca00ad884e43cd3dadf00b137b7f5d1d365c00a9ea125b9d97c4a00ad3eb1abdb8c71e00a504052e77cf4ad00a335c01d3c014c200990fdcf17ffbc2d⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨344,112070,0xb38c57199508b3400adcdb7c5905917600b1b8d4566e7a37900abed0c558f6747300afa504d02b4e6e600a99d1e381f48b5e00ad46aea66d7639e00a5e8092f7aeca4b00a938f9e95b4a92a009f7c429335ee7d7009f267f03fe489030093a02a75ec51e98⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨305,112808,0xa585806ac8a7bd700a5941ec8998ca9500a59db8a9b0796f400a169e030bc147bb00a1aee315b64a32700a1d63570b3a113b4297e0131c22095e4009b4637e5083980b009bbbee375e776b800afa75d136c1c9cd00a9e7d1f95d52ca400add2016c0a3943900a900eac109fcc5800abb392d355a237500a5a44333140bf7600a94348850fd854c00a1ef29303d194df00a513f573e0497ef009d01fc560166386009b0947795be309c009111150c1e23c95⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨257,113775,0xa197454ef8b006400a1a5dad257b1d5d00000000000000000009d8c9eec664fdd0009dd7ab1405a099200000000000000000009566b446ac94d7c009794e6c6b3aa7f100abbb640226415c100a5f957c115c515100a9e47f7b3d32b2d00a5086d04938b25200a7c3d5432e773c700a1b0091d2b68db200a555eff3c842e27009f04e8f1d4cd15000a145c2816cfbb4200992b9aaf378af5600973dcb3fae82519008d3e8dcca3b953e⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨280,113958,0x9dba119133541af00000000000000000000000000000000000099dbff491e5708d0000000000000000000000000000000000009316003ada64afc00a7d05d39c4a5c1800a306d19cf06798a00a5fb94ddfa6243b00a1139ab2a853d0a00a3dc2d2a4b3c7c3009dc6474dbbde83b00a16e0508b0dd919009b1307052c087be009d69b3c1bc4ed5d00951b256f800dde50093634f4e05ae41800892e2e3c224ad7c⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,114029,0xa3ec41e1cb84ada009f14abbf2f0c8ca00a30ccb8f07bf112009d21da76e7c4f0e009ff6f0e702021d40099daedb99100805009d7cffb36524922009710ceb4a18b9d10099646f29e63c4ac008fa586e81407546008f47029ee509b8b0083be62fe1703209⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,114748,0x95c305fccf44ded0095d31cd6f687e310095ddd98df7e6cbe0091a6254c5a89cec0091f08fa7ef69a8100930d509bc38914700892d157bd7f0613008b8968a9c5d20f2008d018b710ab4a6a00a1035e96b84af39009b22cb1dcc6cf49009f18950a232ff4f00992ce09ad326c2e009d01e4126544f390095e4f5d6f28549c009978aa6a1c3b3a500931a88ae60ac9650095407db0b96a44d008d2821e22c9796b008b21a0b4d768092008138964f1937e93⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,115138,0x91ccfc8f0b3f0c90091dd4d89f4f6c3000000000000000000008dbea31c7fb826d008f08c53e50981450000000000000000000853d16e5cb41ea40087b7cd614de23e2009d05c87c84642060097249c52c37fbc2009b1a51876c33de500952e2d7187f02940099042120abfff150091e88987c6a6ed10095852413536be0f008f240303e78a4e000916ea37c9d447c90089463afcf9d2d6c0085b1f6b4faa6d5300772f78ddf87335f⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,114898,0x8ddc745fc9f242800000000000000000000000000000000000089f09fae3d7ffc300000000000000000000000000000000000081499ce85f089fc009903bbd36d4f00b009322379f255cc33009718f4fc5c683f300912d07c53b2e54b009504926b6b12fd3008de9d762f58b7c200918a429c4efb933008b213fa53814080008d776750ca417e300850431f4c835b4b007bf3ca7bcf63d4f006f0503563e0002a⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,114879,0x95026feca609297008f20c71278cf01c0093171a271cc042b008d2aa4ab83e1abc009100bc1b6b451320089de1c2f6111f11008d788d9f1f2fd430087011479784875100893fa97a23c30ba007d8042b9c1fa24700730adc5595ace5800000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,116299,0x858180690b11c1b0085979b773f7cd030085a41fa431f30d700810fdab77495a9b00816771ecaec3df9008192914a4c0a7c00073dacef9c2e71af0079224f4ac2372f100798d6d2126c5aa0008ff8dc18dc97267008b1893dbda48139008f0b99599fb056300891b2a0447e5762008bd87e928cfdd710085aca6e6d0b8f4700893d67b882934930081adcf6dfcaada6008397ca52e0b41600079ccc0be7476cd50000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,118530,0x81532ad3954ace00081659e940a99a6100000000000000000007bc626bc3200ad1007d34a10636da8f600000000000000000006f65a5591b6f2d500752b5bbb6c06185008bd319b09ca6ce800870175cf99315140089e4d670e94f7b20083fb69c0f3e23ef0087a0aaf8e61bc91008171d77b148197100851307ffa1caffc007d66da9e277f7c8007f835ccafd4af0d0075db1d2f41bebf00000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,120209,0x7d2d08ad785943100000000000000000000000000000000000077bbaa68906c9240000000000000000000000000000000000006b70cb13b4d3ed500879e3b6de7732b60081c5d56df85dcb60085a7d4ec98da6bc007fb864cb1d15a750083668dbbf07ac20007d3a65c7d545f7e007fd5c72a5332869007924e7473d68ba7007b5f10aca374c9e007165e04225795c40000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,121441,0x8365043b96f1c0f007d856495f3a821800816924c57fc0beb007b74f4d9dcef6ce007f2c5afecbfbb100079034ad17819711007b7d8f83e2aac0f0073a9d728fe3636900770d6a0e86f05f50067b8e2466c37ca10000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 77735023786605180595247927816065837217225396070288295384374866

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K1N34
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
