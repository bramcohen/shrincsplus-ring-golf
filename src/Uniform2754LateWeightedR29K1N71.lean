import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K1N71

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,71,29⟩
def factors := Factors.ofNum 4255 5077 4405

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d33ee6f9f425006000000000000000000000000000000000000d53ee6f9f425006000000000000000000000000000000000000d73ee6f9f42500600cf8ea0b8712e40800cf3ee6f9f42500600d18ea0b8712e40800d13ee6f9f42500600d38ea0b8712e40800d33ee6f9f42500600d58ea0b8712e40800d53ee6f9f42500600d78ea0b8712e40800d73ee6f9f42500600d98ea0b8712e40800d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨42,65538,0xd572855d9663ff400d54483e38b0fc0e00d5ee892ab70ed6200d5b13f9715b1ea000d7499dfd7baf0e200d71f5835f88a89300d7b6044db2f435700d7781afebf590ba00d91c90d2460c74d00d7c40534c14d7ae00d91f9c3e34f0bd900d33398b3432a9ee⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨36,65538,0xd77c2a0d1d168ce00d77eb4cd7d698d700d78060329901dcb00d743bccd94aeca800d751088e77b00a000d7589bf80354f7700d3334eab45d015800d51a8ee123415d200d560856b72b46b000db7d938f7a0d59600d75ec692e8fc77e00db9ed07fa3abff500d77ae168665501800dbb17003fa259b000d781836103e660b00dba3c89695728b300d75d6aa679aad0e00db4914f93c637a100d58b56d1c620c6d00d74b4847889c9e400cf1439e46320cf500d777110ae5ac22500d7799bcb45ff22e00d77b4730619772200d73ecf23f76348000d74c1ae4da6487700d753ae4e660974e00d323b7b587eccd000d512c366444fb8d00d558b9f093c2c6a00d9051a1d11bed5100d75a56da16e639300d91c39bddd4010400d7760663319dae100d9297225c2f0d8100d77c6a5ecc7bf6200d920c6b5ee5717900d7587cfcdc5f4e500d7c43a6ad991fe700d5838b56e72f22600d3af1934c2daa4a00cf01d5a4704716f⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨42,68950,0xd70d1a47bef165200d70f8afc33e09fa0000000000000000000d55d2228722956100d56e8b92fe0bb340000000000000000000d13a2f019c8de8100d1e2a6dd4014cdb00db9e9c6a9eb631400d76b5cf93718e6900db808fda7a9c39900d74c0af557d831a00db4cbf511c6708b00d711375128e793800db010f44f07416d00d579d676481109500d92fa10ee597ba300d3336d5750b2d3200d3909518a89402600cba3ce5a67ca1c50000000000000000000d7040b37a51384c00d7067460b1e93ab0000000000000000000d54c42077c345ca00d55d78df1368c6f0000000000000000000d1025941abfe09600d1a86a790626b7400d91e7618666135f00d761929870587d700d90a79c822be40e00d7427c20c3d47ee00d7ce6c866ab761d00d7081b91cc35b4d00d766a389509c6a600d568a3aab0eaaed00d5a828b45cd3d3300d315930ff8bb9fb00d110a14e901a34b00cb036d49ca6e491⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨40,76275,0xd51b3b9b45735c5000000000000000000000000000000000000d3443a3052bdd09000000000000000000000000000000000000cf45db5b5a282e900db1d89dbb51964000d5e396c15a9940f00d9de1294dcd460e00d58cc3db93bad2000d96f9a3e4fbce6d00d51dd65d653942000d7f186f1f9fe7e300d3535bc48b6b49600d5f6a33aafbb97c00cfc2826ae5d9f1800d13186f480713a600c916b8c69373f6e000000000000000000000000000000000000d5062808daccc18000000000000000000000000000000000000d3205fdd4843b19000000000000000000000000000000000000cdd5a7d5324c1e200d78d2f31128686600d5cac691b3436d400d74dc17f4975ef400d5756d19dbf6eb900d70167320f7d5ff00d508af06afc8d6500d55dea1084dc21200d32f016622ad4e700d36248829c9754600cf60dcfbf272a5000cda32b1359695cc00c73d23b8b1e0200⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨159,81650,0xd59c5f2f1adb82d00d3bd1fe9c24b4f700d545140e899bb8f00d34f91a21606cc900d3d14d0f546206e00d1ada72703b6e1e00d3226dcbbbb956b00cfae859a5f5ff5700d107dfa5798796a00cb8e8c1f8cabe3100cb12e0dfe6dbe6c00c3634ac63826d69⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨380,85735,0xcf25abf61b3065b00cf2d4609ba1978300cf32442a5c6f50300cbc553cad0c851700cd011a571efe5a000cd12725e6395baa00c54aa62a5a9507100c788a2a14aab9ec00c90201143ba005700d5c6563438e3e1500d16f1a6a7b8512f00d54d14f9d0cad5100d1053b51d2d9c2800d3b17d140416c2f00cf35aaf1f63130400d1d9b9de725c21900cd1d73d9fca4cec00cf5c8a5519c1e5800c927c1c5214139e00c7db3f9429c000800bf8343665a4494500cf2663de9aea22100cf2dfdf239d334800cf32fc12dc290c900cbc6d6193852cbe00cd01db7e52c397400cd133385975af7e00c54eb44ee11f47900c78aa9b38df0bf000c903049d5d4295800d51fe0f2a3f0ab200d16fe15f659251800d3a84efb4f3d2de00d105ca9da65a19400d3153f6ad4f673f00cf3662da75eaec900d131412bc56946100cd1e3501306a0c000cdc6bd05fc4da8c00c928c54e42e3ca100c7247380e7dc52400bf87e949d9ade49⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨438,88503,0xcb98cbd8560358f00cba27cc8557f9a30000000000000000000c942832058e914300c968fd3c75372170000000000000000000c3234f61db08def00c515ed12e2e194b00d3514c00475f32000cf0d20044d47c6f00d1df5b9ed28150600cd72f45e39e6b0700d12e6e837816e8b00cba9379ecc786cc00cf44e765a69e2a600c98285583b1672e00cbeaf16f73296d600c5808881ccc856000c5224ba55aba3b200bbf71d475c1ee030000000000000000000cb9a7f91f15386700cba434c2ac7968f0000000000000000000c943c8225f876fe00c96a51bab08bf3e0000000000000000000c3239114c475d4100c5165ddd57020a200d1ac650572574de00cf0e432cdcfc3de00d13206789f2fa9f00cd747fe35bce9bf00cf8382f424cfe9e00cbaaf27ee28f7b600cda2c56675322d900c983e3aa016811e00cb3eb493d9f248a00c5812a3900a215700c36b88e64ed191e00bbc48a8a54a7838⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨481,89828,0xc91a1a0f1f4bae9000000000000000000000000000000000000c5cf1cb357a3ac9000000000000000000000000000000000000c1032ddcdf4852400cfd86b7abe73ff500cb76b38ba13f10a00cf4afb712cb41c400c9fd36598e0457700cd9bb2f437c86ab00c91f3f37009cd4600cbb3c2810206f9600c5fb24d4d6aaa9700c94023fc71cb09100c1b3dfef47a858500c1735b0bbb4d10a00b91b36b1986b95f000000000000000000000000000000000000c91b6b6b67bdb4f000000000000000000000000000000000000c5d03bb9384fca1000000000000000000000000000000000000bffd46c9c7864e700cf2c51a922a31bc00cb78e15bcb8ba3d00cda707a9c8c64c800c9fffa2040a97c100cd07fa99cfcded000c92094da395de6f00cb190057986883f00c5fc5f8193045c500c79fc9fef16cd6a00c1afb5dabc0d5a200bfd248f37a17a8700b7f6dd817ef8cc7⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨502,90798,0xcf66dd2a234dfa300c903b7723ed2af400cdf0d5b615665f600c75bdf0e0e29b9300cd2f53d6931f2c700c57ec1ac86b2fc000cb368c4ea3c470500c33dcda9879116e00c7a7bacd16411d200bdbd5db8479ca0f00bfd9259a7de949200b51ac5de3d3bf84⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨772,92100,0xc1be565dec8745300c1cbe1b1912900c00c1d4c6ef44d7f4000bf2cebedd31417500bf59dc6874f875400bf737780d3fd9e500b7c235edefd5f6500b9d06eb3730215000bb2d263a4730aed00c9af781a4c5dac900c552c797d1eb75700c92581148e1d19f00c3bcf0985c9a97e00c75ce68b636f59600c1dad66758fa99b00c5570850957275f00bf83b721b01ab7a00c1b592e3204e75d00bb5756436a3c8e000b9fea2bc4809ee900b1d8480dab15f3a00c1be565dec8745300c1cbe1b1912900c00c1d4c6ef44d7f4000bf2cebedd31417500bf59dc6874f875400bf737780d3fd9e500b7c235edefd5f6500b9d06eb3730215000bb2d263a4730aed00c9af781a4c5dac900c552c797d1eb75700c92581148e1d19f00c3bcf0985c9a97e00c75ce68b636f59600c1dad66758fa99b00c5570850957275f00bf83b721b01ab7a00c1b592e3204e75d00bb5756436a3c8e000b9fea2bc4809ee900b1d8480dab15f3a⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨417,92951,0xbf19fea88f4f08d00bf21bd2f9cdffc10000000000000000000bb93ee5007d4b5400bbca08ac0d907b70000000000000000000b574a28b657f8e600b74d7108c6ee10600c70fb856b0d947600c1a90cb2d61f62e00c56ea5cb0ef2e6400c1150e3b3689f1400c3b258e354f2a6400bf2720e72c7ecfc00c1b226b4015df1b00bbee033c8260b0700bf2cf1fa5e5f11c00b7c6fdf3d6887f700b761afcda06631500af24eee1b73c23b0000000000000000000bf19fea88f4f08d00bf21bd2f9cdffc10000000000000000000bb93ee5007d4b5400bbca08ac0d907b70000000000000000000b574a28b657f8e600b74d7108c6ee10600c70fb856b0d947600c1a90cb2d61f62e00c56ea5cb0ef2e6400c1150e3b3689f1400c3b258e354f2a6400bf2720e72c7ecfc00c1b226b4015df1b00bbee033c8260b0700bf2cf1fa5e5f11c00b7c6fdf3d6887f700b761afcda06631500af24eee1b73c23b⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨484,92923,0xbb6e4e109def9ae000000000000000000000000000000000000b91be5928cb9f7a000000000000000000000000000000000000b342bc3832e556900c353f581115573200bf09ed41bea02bd00c1cbae7c9034e2200bd5be1d657c966d00c1120b080c6e95900bb75d2f7054118700bf1535979f19f2d00b93997ce2d8c21b00bb852b363c5046100b505ed5d05023b700b3b9a7a262136d300ab52fce8cc3be43000000000000000000000000000000000000bb6e4e109def9ae000000000000000000000000000000000000b91be5928cb9f7a000000000000000000000000000000000000b342bc3832e556900c353f581115573200bf09ed41bea02bd00c1cbae7c9034e2200bd5be1d657c966d00c1120b080c6e95900bb75d2f7054118700bf1535979f19f2d00b93997ce2d8c21b00bb852b363c5046100b505ed5d05023b700b3b9a7a262136d300ab52fce8cc3be43⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨572,92781,0xbfabebbdeb3154000bb4ef1a6d309b6000bf218e8ee70019000b9b657dc451e37200bd588549cb4e12200b7d482abd4b8d7600bb57dc2b37005bc00b57aa5b5a30e57a00b7cc871988e58fd00b10dccb7ef287f900afff05efd2d3fe400a75d31fe63a695f⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨347,98269,0xb533aa901cb467d00b53cf57c3d404d800b5430fe4bb227ab00b1878bf230f56a700b1c153cc61d71c500b1e23ffe77876ec8cab126b6f52dd9f700ad1a3f7d29b772000ad710229f76984900bd828b8bc49edcf00b909f45ecf07cc400bbec944b250288800b74723852dc37ce00bb123d9d110b09400b547385a09365d200b7fa202e84cad2200b1f7243988e5c7700b531b7b597b25a900ada61b4829f7da900ad4faeb1005f47700a505e7bf468fce8⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨324,99472,0xb189cb2b7964a6000b19474149c23bbd0000000000000000000af09b84da710c2a00af2cafec7f8597c0000000000000000000a7cd58aea5b59a500a9993d04db491e100b9f25f4fecefe6300b55255f150603cd00b93a539afc285e600b39c7a2e337e29200b75c935eda955e000b19bdf1c195f57a00b546c00a5ffb4df00af43ef59f44cb1d00b1a9f3c9f327dac00ab182ace6d5935300a9d56bd430f476e00a15b58e661ee75a⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨382,99740,0xaf0390a02c4eced000000000000000000000000000000000000ab793c78e5c8ad1000000000000000000000000000000000000a59698434d44e8300b7413392593376e00b1b03c0a77ebe4300b594cf22a3a1e7a00b107a1d50b5446300b3c2802e988c96500af08c8c79a8f0e200b1a9cb97495836600ab9fdbe5608974200af17c409a51484700a745c65a67079e200a732873ceec6257009d99ab04c6b7f8e⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨456,100031,0xb3a3aedaef28bce00af1775aaef9c49c00b3078455987ffe600ad5388c77c6d10d00b123621857492ce00ab51ce819c641fc00af0e9e30925039b00a7fda071cbe279800ab5290c5c88dc4900a358cc5d5de8dec00a36e232152ca0dc0099b679565f35d99⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨325,101111,0xa78c10a560d31ea00a79804c7895486700a79fde9669a1f8800a3ee8053163b95c00a51b4867654f1fa00a52fd0403bf8e078c9d5f48eb0b62532009f621ee11fac148009fccdafa0ac8f2300b11384fe56d694800ab69569f5d1cf9700af5576a20673cef00a9b05b493b3d60e00ad721afa69da23f00a7a537db3a0608300ab4d432cddf9c5700a53cd76c47d812f00a78bbfbdb6c4cf100a10716c69e465c0009fbccb3b1538e37009750106fa1e6858⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨299,101920,0xa3fe6e1c8dcd26c00a506131b993281a0000000000000000000a1539a19c6ead8500a17f75d8c42a06c00000000000000000009b2c08c81b1a960009d04ee7d7e6914a00ad6186131bcf3f800a7ca81b2c65f34b00abb38074fdb05e400a71108358ceaa0600a9d837aa5b466ce00a50ad91e6f261f800a7b1e6660bb322700a19c9ca08be340b00a516deafe0bf266009d6285b08ccf3f9009d3b226944011340093c352d38b68b3b⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨355,101937,0xa153a36df62d9b80000000000000000000000000000000000009de7adb12664682000000000000000000000000000000000000990ae6daa06dfb700a9c8b6ec411b94f00a5260384938bd4a00a919c689dfcbe3400a35f4a59e8e91ec00a733761d92b124900a15a625ac3b61fe00a51da20f9dd6aa2009f0c38bb676e38a00a1730ce1926b4e40099a452d360a448c0099a172023316b2400910ebde4459ab05⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102062,0xa72c27ca6a4764200a17ef6bbfd2328800a571abd5d5b6364009fc88ab2774ff6100a3918df548aa353009dbee230292b21300a16f63242293fcb009b4d7ce7c0193f7009dc7fc49db39bba0095c7dfcaca3ccdd0095f92d4acd0d9c1008d11eb306b0b54c⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,102699,0x9b0ba95d15aecc7009b133b2da3d44c0009b184860dceb929009752a498855e4190097802074fc28ced009799d6f8ea2f13c008fdfe07ad3576720091f698449a5582b00933d185912e4d3800a386f450013f0ad009df193ae756567400a1dd664c7ff2d9e009d2572667739763009fff666e7afaf26009b1ba0c6a63b71e009dc8cb999a67f6b0097a9ffc35ff6797009b1073af8e70258009366d3b696361ef00932573cd10e9bd80089a21e2491aaf5c⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,102911,0x974d0261c212969009755ed1271fde79000000000000000000093b6c1235c890ce0093ef933313ff29800000000000000000008d35d22ece032a1008f3e0266f58ba65009fe030a85be6698009b30cfc4eaa3a38009f248471e3839b700996721b230fc96a009d3a2287216dc1700975c086dec3bd35009b1df1c3d4d600a00950a5eab7edc53100976a752eff6f5cf008fb7fc8d438a125008f152bbf2941b650081dfaa9b79efce0⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,102754,0x93931fb2cea73bf0000000000000000000000000000000000009112ea0cf0ab9f0000000000000000000000000000000000000895d79aa5700728009d1bf72d1f2f7a3009768511808cd8e9009b5a87ec5cc50300095a975e7d350095009974a94055a750e00939ba3ed96be43300975237f907d11bf00913226680ecf46900939cca31966adcb008b885768194dfac008753c1736635a34007b6b7be5e6ccb07⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103224,0x994d711e7eafa160093a642deaecb845009793732853252070091ecfc14fd651520095a92f06567c640008fce47c9d5133be00936f038d22a819a008d35971fa28ec48008f833efff4f7e5500859c7508b121c4e007f4fca3d0add49a00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105290,0x8ba8ded433674f2008bbe3e8503d40e8008bca589bcd649730087766d84f8f24f90087dfe8d23f584f5008909eb86cb4d066007bfda638020ed4d0081379cbd429a4ac0081aa96c0e0b1f820095780df242da338008fd84d214f881b70093bad8024f60ed7008f0a977ee9611780091bb59b7ccfe8e5008bd297956745d6b008f5b7643485190100891a52daa8df38b008b20342c9491de30081ee8ff42e637c00000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108053,0x879dbb193ef721f0087b0eec913278cd000000000000000000083655bb633153a20083cb80d8dd1bc740000000000000000000777fe3b33d3e70c007d4153281511ec90091887513b974d41008be7878e08f393d008fc12f4c73cfefd008b0a985fc8dc33b008db21ad0486973d0087bdad70cdd49cd008b4bc318450e19d0085053c74e45e2ed008729f75374d26b6007dfdfa2aa73d0140000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,109965,0x8393eddd1b87e770000000000000000000000000000000000007f7d7b484f8b69b000000000000000000000000000000000000738bdad4edb5a28008d82df7c10990540087dcfeb137c0ab4008bb317e51dca3d40087001665c4cbb6000899cdf74957f6ac0083a2eab3c28becc00873854e8c377fd5007fda59c1ba3a5de0083204a9bfea194f00798022eee78280b0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111247,0x8970747e771f5380083c404578f6e49800879909667155a8b0081de44e820c6f2d00857ca3374c7b191007f7c19473472d2400831546b2ffa0879007b7eeaf7d12db37007dcd37f188aa8f6006fd93c3f33603430000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 5032577908448930997091494852625948471348750915190774773732958111

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K1N71
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
