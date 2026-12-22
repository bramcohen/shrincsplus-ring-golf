import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K2N33

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,33,27⟩
def factors := Factors.ofNum 5314 9934 5998

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d537fe28a024ce100d537fe28a024ce100d537fe28a024ce100d737fe28a024ce100d737fe28a024ce100d737fe28a024ce100d937fe28a024ce100d937fe28a024ce100d937fe28a024ce100d185fdb2c82e01900d137fe28a024ce100d385fdb2c82e01900d337fe28a024ce100d585fdb2c82e01900d537fe28a024ce100d785fdb2c82e01900d737fe28a024ce100d985fdb2c82e01900d937fe28a024ce100db85fdb2c82e01900d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨550,65538,0xd5c08f52e657e7b00d5c14db65ac40140000000000000000000d7216450792aa2900d723f85c7e215bb0000000000000000000d73ce589101afde00d750b55e8ce140e00d9056c6744f208c00d3fc38bb98e8b9400d95cee62b2910f200d5534d368a5454900d9d108efbb5f53b00d5c1cf6c37fa24600db34b0215234e0600d7259b3413bf2fc00db907f15637f58b00d75cd55fb8fad1100db9e139037825a300cfd5924da5f9bf20000000000000000000d90dcc00caf403f00d90e3f70a832ef20000000000000000000d95beecd68f3bab00d95f0f34bc38aac0000000000000000000d97c288d7ce496100d9942ee4ef6342100d759dd02044be2200d731dcc7f456e1500d7cd98ca06fefb200d7984c717c081fe00d933752c96e423900d90e8e1624eb1a400d9979bff6d1e49500d9610b1d09b73ea00db06967892d5b4600d9a2e2f45b4d81c00d9f93b3fe22e13700d1deabaa0c4fdb8⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨699,65538,0xd716a5e606a9296000000000000000000000000000000000000d5e5cb568e7e1ce000000000000000000000000000000000000d392c8a4055227300db19441a25169eb00d70264f19b1359a00db306d6f257edef00d715b10085802f300db3b7eb0a8f7ba900d717917f0aa73da00db2c6a4f5756cb200d5ee14bc335112b00d9bf34281a5593700d3e4dff69af985a00d3f5db5b679870e00cbaf398e4ea7a8b000000000000000000000000000000000000d94f2b3b5fb31cd000000000000000000000000000000000000d923e7fe6c603c3000000000000000000000000000000000000d5e059779f9332900d978a8f6d9c4f2d00d93705a3a31976b00d99847328fcf86600d94e2a3f7d2074800d9a7db9fa2c8a7600d95048edbd7a88900d994bbc64733b4800d928ee3f056805300d92cf282a8e5d2400d721f2cfea76ac200d33fa9772530d2900cdf637fef3c9ca7⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨512,69716,0xd978e02ba06192000d92558adde6cad000d95925ec72c66a100d9072fbd87452d000d923a8f070c22ba00d7a231d6fc9e16900d7af28d38da68a900d70ca8d571babf100d5c8563fba31ed800d35676ba3eb933e00cf2bf5dc7460a0200c9412bea66d2e66⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨376,77733,0xd55e4d41b8c355400d565b36f26b135a00d56a8f79cb78dfc00d33ab296b84d85100d360b00f7a01cf000d376558065a479540cb55310348a1cd200cf151804814b3fc00cf7f1b1cb33b60200db97481879b205800d755c22ce03987400db4a7db6706be7300d70ea36e77ec70000d9e3745c5fd777d00d56ddf086fc36ab00d92c7b71e3e864b00d38411e6bfb959e00d5feed29fa3615e00cfbffc76bcd7f9300cd9acfb316ca40200c5320dd4b55864f00d55f26b0fceda2900d5668cde6adb82f00d56b68e90fa32d100d33bbe98df583fc00d361bc11a10c89900d37761828caf33f40cb60adc42a4b11c00cf16d0e3400d02b00cf80d3fb71fd23100db159434b662ea900d75676054ece9c400d9c4830a98ca24200d70f36a3de34a3a00d94c41ad64ac1f400d56eb877b3edb8100d79fa9e1fcd4e5400d3851de8e6c414700d5648be3f2dd4b000cfc1b5557b99bc200cd124f5999bccda00c5354a4f9a9ee0c⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨606,83409,0xd3061aeb50256f300d30b911ce7100f60000000000000000000cfb7c0eb99674c700cfea53483db1fcc0000000000000000000c7fe6dfb1d0b11d00cb4e030ee967d9900d96f311001c55e000d52bffcabcc256200d91516f7795687800d3b85ebf8b32be000d7759db0402aaaa00d30f598ddcd3b4900d5abcfc9362355d00d105e78080df7af00d350e8aad53360300cbf9db8a5fd726200c9bfe594fd8b1e200c154813b304aeec0000000000000000000d3076b1b03d46ee00d30ce3d0357cdd30000000000000000000cfba7a1bfc384ac00cfed21f522c50840000000000000000000c905ba03cd81fca00cb512f2d44f7fd900d7f6f947c9cbaa000d52d4f111ae7a9600d77d6efab11eb2400d3ba5e3c8212bcf00d702147feb36fc100d310adf7a70115300d52941ef073ef4d00d10755a829e4f6d00d1d785c3410eb4100cbfd5ac45f0fdce00c93a935f437b3fd00c1555437f4810ea⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨645,87044,0xcf6833d54fff2e0000000000000000000000000000000000000cd253ae5f841d2f000000000000000000000000000000000000c59c451426f4ce300d71972a6152575900d1c441da1319c3b00d5963e9c4c0be7400d13c9d15418031000d503a701519e5b200cf6e806406c82d900d3169c3840ce72800cd4291e395381b800cf8bbcb34f6251b00c7cf124d0acbcc800c5f354a1bee213300bd3672647c67e2a000000000000000000000000000000000000cf6af2d965f1bf5000000000000000000000000000000000000cd27cf75165663e000000000000000000000000000000000000c5a579e928d65b600d582ae21ec5657700d1c75b427293dac00d5188d60758c06400d13edbedbd5d21000d367fa375e3f4d000cf7145b3b38bc8300d184bfa9f48904100cd453fe52f79ae900cf167baf487bf3600c7d431b41df1f5000c56257cce61995d00bd3729f34d7fb64⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨706,89915,0xd30b00ea77fa28600cf3673273f147d600d175d20f2e72c0300cda197e0b0d66d200cfc8580e9cc4baa00cbc5ab487ddfba500cdc93f36f2e37bf00c961afa35ee075000cb1ab9c9dce15e900c345810350ba23b00c1513497d8d1e2800b7b9b12d5a98e2f⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨585,92918,0xc7d4288ea4570a800c7e43644c28ca9f00c7eec168d48110400c508a0a4562c16400c53aa41336eab2000c557234bec2aa1a40bb9c6ef8355170900bf19b1c4bde674900bf7e74dac37edfc00cfec313ecce8f0600cb81224dc2d1ebf00cf4991eccff0e4900c9ef8175913988000cd7a5217e6118fd00c7f5f050ec8fa0900cb58854e6bebaa800c569389522148af00c76019f0f030c7300bfbc1fa9708e22b00bd914dd8688fb8800b51d4dd82befef000c7d82be81f655f500c7e8399e3d9afec00c7f2c4c24f8f65400c50c15c6a93bed900c53e193589fa89400c55a986e3f3a78e40bbbd4e2ef99a2a900bf1f2331c4e30c500bf83e647ca7b77800cfdfba8ff09a29000cb83c8040b5130100cf4364c1b9f0aba00c9f305fbdf312ad00cd7561036bcb7d700c7f9f3aa679df5800cb58215da85d93f00c56cadb7752462200c76b3368fcf049600bfc19116778aba600bd97fc514c2c6ff00b524c3415dd0a94⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨558,95448,0xc3fa1ce94af05fd00c505881ac6e84ed0000000000000000000c124e19223cff7800c15b758b1ab69be0000000000000000000b93a6f5b1b85f8c00bb6151af804f72400cd19fe3dcfc8aa000c7b469700f7885300cb6f7b35abe6a7100c710c4eaf4bdbc900c99a090d0063e1e00c50b70af70a3f8000c771d931eda50a400c17fece23e6ecda00c3a06e72101ad7700bd040de2b0d714000b9f3309bdd860c500b1511d69f4508590000000000000000000c506bcacf04b03a00c50f423403a00500000000000000000000c135323eb34d5b600c16c0d2dd729fac0000000000000000040b992cd0dfcaafb600bb80c7673b833ac00cfe2f45cfc8c3a800c7c1fb2ca613af600cf3aaec9ddcbeb600c719980e3f3dfa200cd5f1f701a2d88200c51532e073dbd4c00cb3cb5b539382be00c190b18c956a94700c7649993bcba7c300bd144c14bc38f6200bdab77c7f89a21d00b184d76e0f8fc21⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨1244,96642,0xc116c03328e4692000000000000000000000000000000000000bd621c3ef2b627c000000000000000000000000000000000000b5ee365526781bf00c93438a1dcf8d1b00c3da82772c6987f00c78d4e8dd37cd4d00c3259277bb8b78d00c5b8131196fcf9400c11e1ab7abf217a00c38e9c6e0f694e800bd9831c26893b1800bfcfa6312b8bcd500b7f1fff7d39efc400b70cbebf478c1db00ad44b8353f5e359000000000000000000000000000000000000c12b42ab48fcbee000000000000000000000000000000000000bd86d82af6c7ab6000000000000000000000000000000000000b751d8b5f1dbe6f00cd07efdedb7131f00c3f68242e3a48c900cb54391c82f20d700c33804224ee3a8800c978d894380370a00c132c8f30ea952800c75557045f4275300bdbdf51bfff6e0400c38d08986b021f200b9235b61b512b0b00b9cc43eeb81908200adc947be59d245e⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1411,97111,0xc91b97e2f08bb0000c116475d275382000c76bbb71694398300bf590946c05205c00c58ff76ab96d52700bd522c168e0961900c3642c40ab22cf800b9dc31b93abb59f00bf88d5f71cb0aaf00b50db0708862d2600b5b8b8d465d40e900a9a82c4c1d6d81a⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨824,117839,0xbb47b2ddfbd132000bb54c3a065fd56a00bb5d585e6f255e500b7337821bac1b3e00b76c2367c42613100b78c6d73aff560d40ade6f2eb53b608300b12e605f36c76b500b19aaf906b1815500c57df81b7e13d2300bfbf49776ed9ce700c393cd891a31e1b00bdc44dcdfdfe5ff00c16aa8da561ad7b00bb6330fea5dd50c00bf073184905ae4100b7a0eac9e4d3d8900b9d32268a8c7bf200b1dcf8d6268aea500b100c308448138000a5fba23c4a2ac7d⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨288,115036,0xb754db1f8c3c37800b7616b14e3862820000000000000000000b3583f33711801300b396b3083226e750000000000000000000ab44d03c68bac9700ad6eb0a23c8a74800c170fa48914221c00bbac2e883f8e1b000bf8f9700931841c00b9bc68acfd6e76a00bd72aa336c40a7900b76a321bbfea69d00bb1b539d4a89aef00b3c06801ddc1e7b00b7198d2b568f43800af10f25ff73546f00ad0fa5d1533fdc800a31535946a82539⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨316,113255,0xb375100c81c69f2000000000000000000000000000000000000af9ff04756dc2f7000000000000000000000000000000000000a7e7449f155beda00bd7525dcc855b3300b7b0f42865e3e8e00bb9b205f05c136400b5ca3069ed2294900b9865bbdda0cc1500b37f6c52acbd37700b73272c9ee196c900afde4a0a3b1e2f700b338c6ddddad16500a9f8bcb85141bf700a926bcff832b67d009dfecd406744d8b⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨346,112466,0xb9895e608bec5b500b3c656d499b7c9800b7b3fea3d96941800b1e384e0dc3127100b59f032f703079200af93d287de1d0f100b340e1a73c96d0000abdb1d8af1d1aea00af31ad5f5a4122000a56bda019a59a5d00a5154ea23d92ff800997ce4705d1b876⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨309,113265,0xab7bb2b1983e91600ab89fcda37188b400ab935f6d27c5fde00a75d7ddcc3ece1e00a7a0ad091b403cb00a7c6f4e3cb54063409dbdcd48a8d2d2a00a135293a344617100a1a5cb3bb18b5ea00b5a44d23c0e546100afe0040edc32dc000b3ccb4003cfead900adf7799723535c900b1acab8c94423fe00ab99c448b123eba00af3c5a8e3fb467200a7df3f86a2bf34300ab0b19e04573fb300a1eab9e27c7fbe7009fe9f5de0ce92400095f0702a4d22740⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨261,114323,0xa78b16c8c1dc65a00a7995222c8e57f70000000000000000000a37c0c107a9a79a00a3c4e20c16499fa00000000000000000009b4a74d36b952ad009d7c7d5ec3ee5e800b1b781cfd2e8cdb00abf0489e681f98c00afddd0ab016543800ab025098690830a00adbafee6e8045d600a7a341976bb3ca900ab4cc3844661c8d00a3f59071d070b5d00a7393c6d3ebf4ff009f1aecd8717a31f009d236d496f6285d00931f41de79305bd⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨286,114595,0xa3aa3d258bc0a150000000000000000000000000000000000009fc4f36c421d86f00000000000000000000000000000000000097fd43f6275da7000adcaaae932d3c7a00a90115dd5f6c0e500abf26394b8975af00a70beb2eba6968f00a9d05180b1d1a8f00a3b61def64ef87100a761d8490a2de6d00a10649ec6e2fd1b00a3594505389b0ad009b0853c099419ba00994327712caabd0008f0d3a1b1daab25⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,114739,0xa9e3ba8d6f7db0600a50d2361ef9c00300a90665ab1f66cc600a318012e711a84500a5e728796a23d81009fc6aecce9ae9f800a36d796f0bd8c1c009d01af2959f5219009f50eafbbcf858700958039e49a99895009525f5776193a6a008983d595cb6811d⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,115523,0x9babb4bb3c209c0009bbb1c001b8db6b009bc5638a390ce83009789841fdb5442c0097cfce6a7af4a720097f78af5f56c837008f0d42f6767c26800916401a5367a5910091d2eb638d16c6f00a5fa4fed9252f4000a118e77c440326e00a50fe3f9fccf2e3009f206c4dbf3f9e300a1ef761caa5162c009bcc323a5259471009f65bba7670151c00990841f48f4b046009b2a5cf3ef5016200930ca1febeb6b3f008fff4f09b26411600870e7a295a500a2⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,115972,0x97bcd4bca7559b30097cc5c3cffb964b000000000000000000093b04014b552e750093fe28dd17e2e2700000000000000000008b851ce948525e3008dc22fa7a29c57500a301a3b15ade546009d1d675896355e400a1142f6dc07c035009b24ed2aba2d4a1009df9db17adbcb1b0097d70e1eeb07b3d009b7810b3662646e009518af89b36dde9009761ea728ad1b69008f41c7607e366c0008d3d37d438800be008345dbdee3e2643⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,115467,0x93d7540e2467c880000000000000000000000000000000000008ff5206e913bafa00000000000000000000000000000000000087edbbecab5b41b009f03b0f48e125e800991fc4379840534009d17cd48c7e676500972966c86b06a08009b02f6373415b5e0093e428d09f4f74c009788b519915a7fd009121557b4fa460000937ea13edffa248008b219813c7208bf0087c6cdf30fdd46f00792f8239dce507c⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,115091,0x9b0426d461e3b4d00952052debfc6354009918d7d444c608300932a6cced8bcc490097036709211c3da008fe1ea6c84b6022009382286f6832354008d0c86f49f9aea7008f59ebf032b7a00008527db2392d842b007dee09dec51e838006ff327ceb1604f2⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,116023,0x8b94ae57d29c606008baaf6716990eee008bb7941f778f284008738465f43f55d7008793c408f12422c0087c0cef56b4ad8c007b722913ced40e1007fc02fd1bdf138a00813290f67a85702009702313329e8bb500911d275c2ef0bc2009513023ebf3ff37008f21d40bf1b91680091ebf780539178b008bc02cc2e37f6df008f558f98aedd7580087dd43a40a4e8fa0089f1c672b4214eb00816352dd4c09dc00075025dceb75bfc300000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,117635,0x8777e9f1e55c1c800878aeef1ec858f10000000000000000000831fcd7c56cd08e0083775ae952918de00000000000000000007716d20f9962077007bce27fe0d225500091ebde8cd451f2d008d0e0092ac34b9800910216189c8a22d008b0df3c0132b21a008dc5dca5863487b0087978a1a2d68c1d008b3a1298b2984a70083ad4ff36ba65130085f7d85bd1dcfb1007d6e7e3076c63cb0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,118655,0x83632ee37d32e4c0000000000000000000000000000000000007f2cc1991d363f0000000000000000000000000000000000000731f82d395ad32c008dc784773fa98c80087f2394f15d61e7008bda1fe2d1af38d0085ee0a44162bd0500899deab3a03ac3a0083716d010453a3200871ec4c665a9659007f7b6163252427e0081e002c2cbb84490079143fa2a82b1c50000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,119373,0x899ef46de59ec8a0083c4aa3896e28e70087acce2dc1b00710081bd0edca418f2a008571a6cff338742007f45d81c88c85210081f0fd28c915220007b2ae0664cff81e007d7c7d260b13038006f57b67d460bb560000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 157214977391088878680646031322927993049047908510223538730890406

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K2N33
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
