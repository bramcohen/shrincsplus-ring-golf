import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K1N64

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,64,26⟩
def factors := Factors.ofNum 4270 5170 4433

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d344be6e6c093d900d344be6e6c093d90000000000000000000d544be6e6c093d900d544be6e6c093d90000000000000000000d744be6e6c093d900d744be6e6c093d900cf95ee0a070b8cf00cf44be6e6c093d900d195ee0a070b8cf00d144be6e6c093d900d395ee0a070b8cf00d344be6e6c093d900d595ee0a070b8cf00d544be6e6c093d900d795ee0a070b8cf00d744be6e6c093d900d995ee0a070b8cf00d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨50,65538,0xd5d307d84b6dfa6000000000000000000000000000000000000d7304d27659a8c5000000000000000000000000000000000000d7634f5966f5d9b00d90f97ec274ffa700d507ed5f3b18e2700d96a83fe139058e00d5606d133db3dcc00d9e35ea5aeb584c00d5d3898e28a41d800db416ab8fef577300d731effefb3860700dba399fa819018f00d76f6f5a930f69e00dbc05b0910f7c8d00d1f86f13b25c5ac000000000000000000000000000000000000d7222400460b0c2000000000000000000000000000000000000d779da1ae934fe4000000000000000000000000000000000000d7b80579823345800d576012eea7250b00d5481efeb0adafd00d5f32adece45d7300d5b60ab3c719ec100d74ca581ed02d0000d72275dc9c7686b00d7b9cb9a387f96000d77beac545edd4a00d91e791a3ce2e4200d7c7535efcfd09900d91e8a5cc54591d00d3108cc56d1cf68⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨145,65538,0xd79f6eccd03c10c00d756d1e87f2e48a00d7c42c6f26b43ac00d77237463ea26b000d7d9571ad9e61cc00d7788c1e5566acf00d7cc58219245b7500d7552969dd804f300d76a3e7a419a5c400d57a80d0a60703b00d37aac5503f473300cf9206fed4e9f2d⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨421,68951,0xd5f1a650c2a7c2200d5f84fdad33416600d5fcb00114e0a1300d52f98be066d4a700d547b7c4d015e3f00d5557636f4327e300cf7adb57fa3ed4c00d1954e96539ed5b00d3053cd75a6843500db87f0b52158ef900d7571e2ba9e521700db6ab1a161ca68800d738c174054cafd00db385ceb7505abe00d5ffab278fa98b300d9de41ea23508c400d55e2ee4ed1915500d917001692c6a2700d3291777163e5c700d382eace51dafc300c9941b9f0e6f66700d5ee6a677000c9600d5f513f1808d1da00d5f97417c239a8500d52d23c8aae3c0800d54542cf748c5a100d553014198a8f4500cf6f5c073dd9cb800d18f8eedf56c51100d3025d032b4f00f00d913c4ca8b4e8a300d75516b73be2cc800d7ffe22a3a32dd100d736e0c3e2192a600d7ba0ccc91ea8ad00d5fc6f3e3d0292700d753af59edd8d5f00d55bb9ef918f8b600d58cabf6b310d0e00d32637a2e7251a200cffc59c7c4d16d300c97b3d4abc3d80a⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨623,76104,0xd3f12889d3da92d00d3f82ee6162b9540000000000000000000d307d8467f0f72300d31c0f55559af060000000000000000000cd143f55e7f22c400cf0cbc324ecaee000db01d5a4052e2e500d5b3f5fff55e6e800d9ae0b002dbd62700d564434a799add600d9488cb72867de400d3fd06642cba0f800d7b75b995eca90300d32954647ca1bb900d5acaeab630004100cf75094a9c86c0200cf0edd0ee042d5a00c5e3bc0e22069190000000000000000000d3e9c0a7c996fe800d3f0bd716fc19730000000000000000000d30299b6a41d7d100d316b78f3858d4a0000000000000000000cbfd29647c6fe7300cf01043aa45b34d00d76d44021271de800d5ae7dbd7fa321900d731c46d54cb73000d55f92bc2697b0100d5d48c2825ec53a00d3f58e69f0c4f9500d53aa1afb4d757300d323ec9ebb3077800d333d1459361fd500cf68c69d19a6a6000cb77436a349aa0b00c58520d065973e2⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨491,81288,0xd1a0cc52a01daa9000000000000000000000000000000000000cf9287fbb7e5fac000000000000000000000000000000000000c9d0bf207d3cf6c00d9043e065d1167a00d3ad79dab2aed2300d794f5b74849ad000d346044fa559a2300d71c52c0eca6c8200d1a61c18c2c20bd00d556359e009aa2a00cfae779bf0fa4e700d31dd1bb95a5f2900cb95c6d539bac3c00cb49b4c20264e9900c1e751f967dbc6a000000000000000000000000000000000000d1955919a64b798000000000000000000000000000000000000cf83437c2965f60000000000000000000000000000000000000c99a02de7f1fe1900d572578ebac1bc300d3a446b27f9830200d5216d264a1b67b00d33e6b9fe8632e000d397c56ee985c5800d19a9809c2f0db000d1ed75a11bc22a600cf9edcb59cef60700cf9e447bd436f1800cb775e2fde903c600c7cd5ac49048e9300c184059300cbb0c⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨425,85506,0xd33a3b967aeca7800d1582992f9f887a00d1d1c0f21be697400cfeaddf4cabbb1c00d1324891dd83ced00cf21dae36c8d92c00cf524c386162b9800cbff248bf458e1a00cbeb2007015ad6300c7472169559db6c00c50801bd3ddfb3c00bd49d651b5177a1⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨292,89309,0xcb57eaff36f1a5300cb622cbea07cab900cb68e942b85fa9100c7c360dbeebb77100c905d41c775e23d00c91a6b97da6d0f07ec108ab6b1e9c1b400c33598c2a4af40500c39adcbed638b4800d33751ca123f05800cdeef90479481fd00d1b3c176cfd6a3400cd4e6cbfb7e9d6100d109b68d13cdf5c00cb6d80296d01fe400cf079f2a15ceb9600c9277cafc5f728900cb404699442e4bd00c3d8d670ab2280700c321e01a437668f00b9e646ff68a3a2000cb58c4228bc170500cb6305e1f54c76c00cb69c2660d2f74500c7c4f77cc3e338000c9069f6ce1f204500c91b36e84500ef77ec10d8bdc32f027d00c337347a39bafb500c39c78766b446f900d18faaf78d09f2600cdf0020a6b3d8e500d119672d747a2ea00cd4f22461d27adf00cf58f1ad8094a0d00cb6e594cc1d1c9800cd59af71cde4d7000c9284800308b09100c9ad86001eee5cf00c3da7228402e3b800c180d1c0a8459e400b9eb1959b84267c⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨402,92103,0xc7a64ae946972d500c7b22897a58c85c0000000000000000000c51f688ac1c836e00c5499c12b1156530000000000000000000bdc52586e6720f700bfaf08b25631cba00cf96c3cfdbc5d4300cb3f58d46fd948b00cf142705893ff9f00c9a22bc7bf7047c00cd46dcf771e562a00c7ba6a1e588138800cb4118ec6197a4300c565b6aad977c1400c7a5851318742db00c12dd35df1f284100bf994877683e6e400b7488682d7cbde60000000000000000000c7a8144f692fa0900c7b3f7033c17fa40000000000000000000c5209ca32a309c200c54ae077d897c110000000000000000000bdc142e89590c9400bfaff2b28849a3200cf05ab053b85e4800cb40afb9978634300cd6579fe28d22db00c9a3e874513e38e00cba8fd83505b84f00c7bc3bf5b44a2d600c9a4bd8f666991600c5670567e10d6a400c7179c62d95db4d00c12e6f2c6d1048300bf11ad9fdcc423400b733da54581d5f6⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨465,93280,0xc50732ec8735f05000000000000000000000000000000000000c183bdf52320bbe000000000000000000000000000000000000bb861ce3654baeb00cbf897d174481f000c78a16b6d9f087000cb52e2275518aa300c5fef7a60496e5300c98e544b07355bf00c50ce1e0d193bcf00c788455402a4fa200c1b0a96b1b4976300c505ab09d35443800bd4bc18e31548a400bbff5ce14e4308f00b37a57c8c433809000000000000000000000000000000000000c50df2ad0159459000000000000000000000000000000000000c18f66bcb8e6aee000000000000000000000000000000000000bb99c12ef54a01800cf1d5f9c6d0b69e00c7938400c5df29700cd7f4fed9d30b5e00c70594934dea85400cbc28d381d574a800c513a63b03f58af00c9bbb2ead63dbb200c1bc6d9302572e600c727f9464d18ffa00bd570163af13eac00bf2133bf4c0ad9700b36fea03d10f24d⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨963,93707,0xcb5c05415d1d99000c3f568c8d34100500c9d12fd225068f200c343e168dd7cf9300c90f6f4e1c49e4800c153148d3cca60a00c70702d110e319100bf091a9998819bf00c34ed80c9a6d3be00b96877911129e3800bb4654a111d9a4e00afc16055cfd4028⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨593,99332,0xbdb19635c9443b700bdbf2e342f6b41900bdc81bc3a2efaaf00bb0cc3fa954dccc00bb358167db612e900bb4cb7f3693987f00b37711e88591c4c00b57b8ad0133020300b5efde1829dee5700c71a8cf62c74aae00c183f03a520dc5700c563e165f8710fd00bfd705e0df9f67300c38628eba43c44300bdce30e6b2f7b2f00c16137e16b9e4a600bb5b72e07aed4e700bd9ff696fc6c56200b71b87a19bc99e100b5b4b8f1203472b00ad50b18243741ca⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨319,100447,0xbb0ede7fce4848500bb1679b385eae840000000000000000000b764c24c2d5d85100b7957b8e9a364db0000000000000000000b12787c8a55298600b30ade487a0c9d300c363b2c04b8ff5e00bddf3235de2f98d00c1bbe755366196000bd20be69b0c02e700bfe5b722bea72ec00bb1bc57512ec4c400bdc024477bd414c00b7b5e4dd2983b0c00bb1df3900e92dd700b37043f2b00158800b3260e9cb29999900a99be0dc9aff271⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨375,100601,0xb75d33995986a2e000000000000000000000000000000000000b3f002440f3a2ba000000000000000000000000000000000000adf684af95e85b500bfbe5c9f12368b600bb2a2c39c0662f400bf16a10c51c2a9900b9680be4b69994900bd32694c899454e00b7647d9806aff4000bb1d632893ee9c600b51291d958458bd00b76ed1dbe98be3c00af9d7ed629d060a00af6a09ecae420ce00a5d1d9d8695fe3a⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨449,100836,0xbd1c66f1ec1436f00b778311a51c636200bb61f43cb6dd3fa00b5c49b971dc4dba00b982c6c21c2df2b00b3bbbf9735d1dba00b7617d5fc675a2100b146e7eed11d2d900b3ae0d837a99ca900ab9fb43c749585300ab9fe4af8200f7500a1d8349f594bf65⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨308,101957,0xaff8a8b2289e04e00b1042e44d0e2b3300b1095653cc4416600ad308e4f3ac25be00ad5ec84da36c9a200ad791f26c7b66507ea58faa5ebce93ee00a79c785c219925d00a90e93bfb037b8d00b96bfbf8d23fca400b3da23f886c15cf00b7bec8b3757d0f900b318a5c6b22c2dd00b5ddccfcd43d16c00b10cd9aca347c4500b3a5dc4039a3a5d00ad89d5ebd1e059200afe2595bd9e1ba200a935f47c6a6147100a7eee8f976ab6c9009f60c0168d90409⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨285,102854,0xad3b21ac4f8c25700ad43f6389d6c8fc0000000000000000000a994623db5c5a8000a9cba3002bee55d0000000000000000000a34d56ecfb1b3e200a526a47de23e1ce00b5c5de8c7a6978d00b1245d4f1f4632100b5149dd1d1acbe300af581afb8a73e6100b32787c862e010400ad4a1bfa70e7c0900b109f4d31100fcc00a9f06474fcb23ab00ad4a33b2d317f3100a5961d881e3191200a553dd24e41c1ee009bcd249edee829a⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨345,102937,0xa9965640590ab7c000000000000000000000000000000000000a71a103d39a29a7000000000000000000000000000000000000a11ee898b611ef400b31c210a8c0b1ae00ad6b69fdebd2f0e00b15aafad149f92300abacd61db2f399d00af74852234a054d00a99ecf3deff7ae400ad52f1e32948e7a00a7382f1a5d25fb700a9aa00b6dcca4f200a1ceb74cd6e9f4700a1ab57363587d64009909f53418b4077⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103086,0xaf69662ee74a38b00a9ca242f9ab94bf00adb80b32e19baa700a90da476c53dd3300abd6923465d971f00a702cb3819ca4c400a9a54fb24ed51c800a37632c5a6f374200a5f85f06af92c8f009dddfc55d8dd6f9009df126869c7a6320093fe648bc226027⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103762,0xa32ab7c77ae526a00a3337c2fe376dff00a33955fdf57d31e009f6c1a5c0a03d6b009f9f23a411b834e009fbbfdb6e6097fa0097d56ea26148d3a0099fe1cb8ef6e800009b440b941f6f89300abc74b6fd4d197e00a71fd42e12bfc0d00ab12b320f88c35b00a54f045e0e323c700a92170a978cc87100a33d35e2a89939700a5f91f945ca0bf4009fce1f80a8517be00a3211cd694fc6fa009b6fcd1fe3f12b6009b1442852d5f8d800917dd79e9c27b54⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104010,0x9f6860f4ca69ef9009f7274294da8e5b00000000000000000009bc989d51bd6992009d040ac8e8b581b000000000000000000095252009e20030500973b2a5162f072700a90f19f634433dc00a355dfd27c5337200a7465420412f00400a18d6b2653c040c00a558b5120749524009f795c0edec2d0200a332cf76496eb71009d18832741e3ca2009f775a55587981f0097b9883a1c958710095f699846cffe6700897ffe52de08376⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103835,0x9ba9f495eed558400000000000000000000000000000000000099196fe1ee3b1b3000000000000000000000000000000000000914524480d967a100a53825fdbdb98b2009f8973d7ead42a900a378778674db7bb009dca966a8dfa55900a18e9781b1052a4009bb357ca59b21c6009f627ae497de3ae00993b35faa243fbe009ba3e90277d23e50093810f34ba7cc46008f124b953d9716e00830bc6e365240bf⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104228,0xa165823d94aee11009bc1e2acd714bb6009fabfdecff47625009b0391199605e4e009dbcde2c3c30be30097dea79da9994d1009b79375ab0216280095386cd1953249000978344cabfed583008d7e8632cb6a8140085f02f5d109d9d900000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106201,0x93aefe705d203ef0093c51ff0e9dc0c30093d1a7c44a937eb008f70a11dc7d6e9d008fdb13ac230efcd009107bdd0e8aafc20083d8a9b302e447f008920ff736682fa200898ba15f2d968db009d8a9a30185d6eb0097ecac6b8ce09e3009bcc4b6bad928dd0097132f19a33bcf60099c709bd44ab1a40093da31839d16eda00975e7544a484a770091184b9834f92f4009318802fef033620089caabba46606070000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108906,0x8f9c8cb01839367008fb032da4fb329b00000000000000000008b582cd551455d3008bbe7be31036b9900000000000000000007f64079c1db0fc100852a016c518bfa70099943eb5a67b2410093f3597632a3f590097caa52b5bcafe000930e6680c94e6540095b5f840ecab672008fbd3c6fcb65d16009349109b8c1225e008bfd8ac673d2862008f1e271f0ef90fd0085d8f78e081d0bd0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110806,0x8b8c59598e438d2000000000000000000000000000000000000876a8cbfd6209c50000000000000000000000000000000000007b6f207169fd277009587bc58e184934008fe0502ebd8c48e0093b4d02b5087dd0008dfecca0c95905a009199a09ad56c7a6008b9b7e4c14fa26a008f30d34424885250087c6d74e23a84e2008b1231f5157daf90081644241016aa190000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112079,0x916efd543645636008bbfc00d1661bfb008f940d0ff8085020089d55f97305fbe8008d73ccc115c33a900876fb10904a9446008b0ae0cb44b2a130083699ccbfb5e1ab0085b41a08993bff50077b6e43e762bfb50000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 61374236664042426679535671725378728406657075320005300001673123504

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K1N64
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
