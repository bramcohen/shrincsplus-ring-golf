import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R32K2N52

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,52,32⟩
def factors := Factors.ofNum 4741 7589 5223

private def p32 : Recipe := ⟨0,65537,0xd129ee36732591900cfdcb0571ea282700d329ee36732591900d1dcb0571ea282700d529ee36732591900d3dcb0571ea282700d729ee36732591900d5dcb0571ea282700d929ee36732591900d7dcb0571ea282700db29ee36732591900d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last _ _) ck32

private def p31 : Recipe := ⟨176,65538,0xd7701221481638500d77120052d4c24800d771d146c1f34d400d7aa60e5540806400d7b2cde987859da00d7b79af3642c66f00d7303ec42db0b7100d77436feb8b469900d7991afd204416d00d9d75d788f701ce00d5c770dff29f0ce00db3166ea10ef02800d726443cc63fedb00db84a1e912f0cec00d7724a0a330d18000dbdedbd7c1dce0600d7baa6dac1fff8b00dd0ff2a34cf83cb00d7afaecaa38bc9900dbb3a825f13c6b400d16d7f94c4299b800d76f608d69434f400d7706e714e793b700d7711fb2e32064300d7a9825e9d61a0500d7b1ef62d0df37c00d7b6bc6cad8601000d72f370bafd510200d7732f463ad8c2a00d7981344a2686fd00d7dd063960ade0a00d5c6a0717ef683500d93542070cc43e100d725bae7a4d1f9000d989cb3b48132e000d7719876543a2ef00d9e5573555939fd00d7b9c8540b5992d00db1201d7ccab56e00d7aea71225b022a00d9983a5b99f943300d164c6407d65753⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨262,65538,0xd78b1f7b9b827db00d78d59f747b536c0000000000000000000d73dc1a89a70b4100d747b517742aad60000000000000000000d37f5dac5ea877400d50e7a25a13dfd000dbba61d901db79500d791ff3418692b400dbcd4e48967266d00d79f7271d30e11900dbc9f133fae508500d78edfc3220974a00db9ff8dea8826dc00d74e195d393af3100db29d269c6f7e9100d5465f17a06578200d5bf2d9348e622300cdf08d4fc4a632e0000000000000000000d788fa195cee7f000d78b338e38bc9540000000000000000000d73afbf2f440d6100d744eaec0adc66a0000000000000000000d36fa686e173ab900d50675f5634b81100d9c594c26bedd1700d79067eb8c1a07a00d9d9da84052c0f300d79da184fa5280000d9d754a85b349a700d78cb8a705626ed00d9ad59d2173f85500d74b4c5d4a762c400d9331543449504900d53e420c0793ec000d3b8abda550779400cd52f0ff2bdd401⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨188,71022,0xd5ea8a7b4575d24000000000000000000000000000000000000d5340592c952c6b000000000000000000000000000000000000d14948ddbce3a3a00db9a9182f6a6ffd00d7644dac5c77f9f00db70cbd79b1025700d73aa6f5f62ab1000db328456a3a47a400d5ee189b02c610c00d9c16b395cdfa1d00d53fad329cd1d5d00d7ea3d87d98103d00d1c651fa3ed3e2600d3231f5c8e89b8800c9ab89d42ffdcf4000000000000000000000000000000000000d5e17da15cde830000000000000000000000000000000000000d5299edb3a8c252000000000000000000000000000000000000d11fa25c65013ae00d9a8d8d517f5e7800d760c63eb0f7a5600d97ee058edd06b700d736aea975aa99c00d93f2c42d4e625b00d5e50739009f30000d7d5f5cbce02f4700d53532d3b76281700d70096ef7cb773c00d19b02728de938d00d12258f1638f96600c93ef4a2c7620e4⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨305,78170,0xd900ccb47f6a3a500d5936283768ab1d00d7a3beb675469a200d53e9ca191e2b3e00d737a6fb3e238c900d3afc4621c4e5ec00d5912cc287f086700d1ccdc95e9f81eb00d36f16f455834a400cdc0dc4a6dd2bc000cd2001d58f9f84b00c538189d45bab34⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨421,83568,0xd13246da7aeace500d139ea818f6a3dd00d13eeeec3e21e5a00cde43e6edf2291800cf12b4cf7f9fda800cf2545bcabd676a00c739474d59ab11200c998f5256acd98000cb11f3e91e65b2900d7b9a6436a486d800d3687f0fc8e5fdc00d74c4f2591d9a2c00d30797e6ebf6be200d5bd0bafb273ff700d14259fcc22c52a00d3f426f6d25984c00cf310dc610c944e00d1773e74b7d24f800cb3c78af6a38b6d00c9a0bda54245b2d00c14e48622c77d6e00d131e7336428f6000d1398ada78a865a00d13e8f4527600d600cde36e2b8a69da900cf124cadd5437f100cf24dd9b017a1b300c7360354b0a221200c997d4d3c92be2600cb1163c04d94d7d00d5ce35dc7c870b500d3681e7646e287700d55d8d77e2c331d00d3074ff4ac2f9ce00d3d61544e2243ae00d141fa55ab6a7a700d30a1d3dbb885b300cf30a5a4666ce9700cf9448cf131f2e900cb3be8869967dbf00c7a8ba655e783b200c14c13e633961de⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨456,87310,0xcdaa759a0fc29a900cdb474d067665c10000000000000000000cb4fac5638daefd00cb78d207f48faf70000000000000000000c503ed94fa3619c00c70fc95379ed50200d55504c522d670000d1119e3f2f7378b00d3eafdf740fe09100cf7e289350ae24800d339a8e35fc159300cdbb6523e9f6fc800d153aff57141ab800cb94200b16829d900cdfe1574c391ed700c784b7e7dbd8bf700c5ed18742b79ee900bd958279ee429750000000000000000000cda90baedabe55700cdb308aeef47c460000000000000000000cb4dcf142a99ea200cb76ec6cbde7ae30000000000000000000c3f52eda2c0ca6900c70bf7652acc13300d365fe1b4e0cd2f00d110faf67a4794f00d30314e4017ad7800cf7d2c0160b051400d14c39e9379ef0400cdb9f780a77447c00cf69ff014f9adcb00cb923523b5f129600cd11e959bfb2e8b00c780cacca93b4b300c509b9e4a2822d200bd69388c4ff1041⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨522,89413,0xcb20817fa745aba000000000000000000000000000000000000c7d03e164d519f1000000000000000000000000000000000000c1ba3d4310bb20b00d1e1b10f298600a00cd7ede1ecae6b5300d152b2e98ac628d00cd04f0d750f3f1e00cfa5969f3a3d88500cb25d9d24250cb600cdbb6c783963c8700c7fedc6636896e000cb3d3e4e126b2c500c395a24a270403c00c327d13d5ffda2a00b9a5a1f91af80a0000000000000000000000000000000000000cb1e79cc503ff34000000000000000000000000000000000000c7caca809b8138a000000000000000000000000000000000000c1a2bffd17c921d00cffa818464e744900cd7d2625196e6b300cf661039cfd6fd100cd03911b4fc503f00cdbf45baa848ccb00cb23ced49804ef100cbd94afe0a9b0e100c7f94a8a8c07c4d00c9554aef78def7a00c389f75f3bba19900c138c00e13117f000b96e36db45da7c6⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨508,90998,0xcd536c6ae7b2d7a00c9f8d242178661900cbd6e3fe0f66d3500c9501f721a4bc4e00cb1e1ee0e5a2a3900c76baa3fc75017e00c9216b3c70e327400c521819688ea8b700c57bf4893eaa51500bf4fe09bcf0ac4d00bd5b2a7e1292eea00b54199b312a6c9a⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨398,92934,0xc38c2cbdd2d846e00c3990b1f1cc1b0900c3a17ec6af4314a00bfe7ad7ea5cb01500c11cc6de89401e200c1341a4cbe18fe166b907236ef183f2600bb392c3a845b1db00bba1255f804e5e900cb951dedc9c410800c73cecdc665988a00cb1005e620bac4700c599be20f88bbc300c93bda5e9bc4a0200c3a740dc07402f800c72911f2741ffea00c142e78e316489b00c3534cb83bd036400bbe0c7497838df200bb18f2ff1a2c24800b1c0b10a57746bd00c394cb839725dc800c3a1a9e4e10f46300c3aa1d8c7390aa400bff6fb4a980db2c00c1246dc4826176c00c13bc132b73a56c66b931a4aadc89d4000bb479535c1624fa00bbaf8e5abd5590700cdccd9a3d85e01d00c742a8f68fba68300cd357235e18b76100c5a14a36ec6483600cb674e514fc295100c3afdfa1cb8dc5100c951f0628709c5600c14a8e742a85e2600c581fa6e344ac3300bbef3044b54011100bd3f99ad228de7500b1e8bf4cd2aa6b7⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨740,94483,0xbfce66f4366067800bfdc7911f8021a40000000000000000000bd2ae9a6e155a6d00bd59c524735b33a0000000000000000000b5ab10f6bae62f200b7a8b94df0aea8900c7e2a49b6454c6d00c377014769ed03400c73f06a2cfafeac00c1dd341dd553d9a00c56da3f878e5bad00bfe646570cf020600c35a7d314d7747500bd790121d1e8aa300bfb23f31d10ddaf00b92c88fee15602400b77139127ce030300af15f41d68cfac10000000000000000000bfe4526cd82036600bff29792a6f71490000000000000000000bd3f3703b303a4d00bd6eaf8cffcbdb10000000000000000000b707d5c7bdc253000b7dae6d4baa486400cb128558528528700c3855c52a7dc68e00c96aea5485b266500c1f06d1ad0dd61e00c79ff15f4fc795a00bffc879c2f5046800c58a281a6dd788000bd8e4f3236b320900c1edfcd373887b000b946fb76404ac9d00b9a404a47ffe27d00af62686fce4da39⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨830,94912,0xbd15117c19c1ee5000000000000000000000000000000000000b9879e6ae923cbc000000000000000000000000000000000000b3669c73a38c57b00c51913dec85755d00bfb3f3c2a3fe45e00c37296e0d7a231600bf14ffd7c3db5a100c1a9953273de79800bd1b816f163d16b00bf97c357dc394ce00b9b87778afae18100bd05d84d556d66600b53e92a31a3348e00b3bb89d65adffc800ab28b423b8b444e000000000000000000000000000000000000bd2b078537a64ed000000000000000000000000000000000000b9b24bea1e720fc000000000000000000000000000000000000b3ceb0d7037bcae00c73fbf12967719d00bfcf6668515d16700c5a59292964c89700bf27bcb283a3d9600c3e421b0fcbf3cd00bd31adcf3967da300c1cfdc3f9a8d4ee00b9e49e204dc94fc00bf29de2739060b400b57748a68d91f0300b5f88eb4d0307cf00ab9b62ea1ed235a⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨945,94940,0xc373c96b850999600bd155e733920eda00c1e9e6f939b5a3a00bb62f887c047c8e00c11888780d738c700b96f2d5ba62e3d300bf0953f3e8b15b600b71bb4f69679d7300bb44e3cfc97c2d000b1806fd3873d1e000b30c4e2474bb56900a7a5861ec41c3ad⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨518,106540,0xb727246b7069e0c00b7313766242401000b737d532e69ea2600b34e234231e2b6e00b383e29f57c760700b3a282852ebcb6d66ab92da5ebe94a7600ada47d94a2a952e00af171e254799f8300bfe13f0f497dcfc00bb35a583c99888100bf1a84ea3a7c96000b95ddd4d9c38fcd00bd1f2027451727c00b73c572c5eb383100b9e0ed7fee041a800b3b5f170326a6cd00b70326a8d3616db00af4144ae8ba8d7500adcb45e1df147a200a529a42b0206119⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨279,105618,0xb35aa5ee054b74400b3655104a2c19d30000000000000000000afa3c00721da50400afe26447eda80fe0000000000000000000a92ed1e9e0d8ef800ab187ea6d7b888a00bd0f80df8a5f2c100b75a5480dacef4800bb41cc34659d56200b58b9d5b49cbd1200b94c59cf3398c7e00b36cc0e1a41daa900b71ff7e85cf133a00b1060e496210efd00b3536b2289abb8300ab8dd5c6e877bee00ab1d1f84a4e058e00a15f33e22c4bfaa⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨330,104843,0xafa6ef2f0eb9f1d000000000000000000000000000000000000ad15f9a1ed50bb1000000000000000000000000000000000000a5e4b31bf67a6a500b93af3600a8c8e500b3904bd40e9625800b778984850d739d00b1ce0c1fdaa936b00b58a215a3a529a900afb0a23530c638b00b35ae918740c9ef00ad37238e603198c00af9d72a2756c8dd00a7a08907659199800a74ab063a87ec9b009d732569d2277f6⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨423,104654,0xb577837a0a479ba00afd9db64ba6c35000b3c15068f71bf2700af117ca898881e200b1d4baa2cf8994600abfc5f81fcf513700af950bc7441eb2700a95bc5f7d4465ff00abc62ce2d87769900a37f51053ea4fc000a3583a7d212e8870099568bd57d70b2f⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨305,105678,0xa90ea7e08dc916f00a917a6829044f8300a91d8ed03b9662c00a52b9ed4e08813300a55ccc38e966f6600a578d17c43fe561669d3b58af885392e009f6476898b2f904009fdb1f12082476d00b1c3860d9ca8c7000ad18de7e6c82b8900b10aa4d08a529c100ab3f251ffca175a00af101f50d7d8c8f00a9219522b5a054800abc50562d95863400a58a9961863ffd000a7d7c67c89cb51400a111dee17a279a9009f7b3cf635706460095d1466c5e9daa2⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨271,106615,0xa53da58b5176b7300a547563ff8efd790000000000000000000a17449cc997e52f00a1ad1d2bf80106e000000000000000000099f9eec53d28a17009bde61dd306732d00af08ce40ca242e100a945d4fe4eb321900ad36822d3b1732700a76ff972709fc4000ab3c6cf6c1476c100a54e16e6add8c2e00a90c79e88eb269d00a1d2f9cbc77404600a531913740714bd009d53baa5df9dffe009be8876d6de8d4000931f845600fcfee⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨294,106736,0xa18139609b425040000000000000000000000000000000000009deadb0cc1c87df000000000000000000000000000000000000979c652d5d5258a00ab37540ee77b2cd00a57c67778096d7c00a96d5156329cf1600a3ae95ea1553a9200a77657b6c636a8000a18a13f7e06854300a541480692d9ea8009f134beae7de6da00a1735ae540543aa00996534e33b588ff009926a00c6b4d4c4008f3cb455d2a2191⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨399,106874,0xa772b097d60742a00a1c1818189de22e00a5b21f1927f5e65009ffb98e26246b8400a3baa92aaa84007009dcca459a21c7e100a17548e6bb58fb0009b32f1c79f8e51a009d982452f3a8408009549bb1d1f4015f0095346415f12035b008b284d1a192f60b⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨283,107954,0x99e936345a0acac0099f9831516ddc9b009b021bdac7aa4ee009708fad76ce5688009734623a56a794a00974d1d58210101a668f167d4bacf4970009136412e664e9e900919c533d3ec35c000a3bbb6bf8d760d3009f095b2702a13d500a3007936db0876e009d270b96da12ad100a10007f7e24fdf2009b05c170a17a1a7009da0c7d99ef09a300975cced7fb418ca0099a8c01d39b7c330091dacb0d5ceacba0091576fc40ba50c4008796e66273d250f⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨251,108826,0x971f28111ca07de009727ec1500a9d360000000000000000000934a6cac543641c00937c9f27996f7d700000000000000000008bc29bcf5be5bf3008da438259e844e200a1033941023d13b009b32e90903cff98009f29cec792f06500099538fac9db3808009d29512b9413fa600972e07db5f29a830099ee7bdfd0b748a00939e10d374652350097144ab51b07c6d008f28ef385c6df80008dbd0aa92a68da40083fafca63776f6b⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨269,108835,0x935d06657b898250000000000000000000000000000000000008fb5b7343c7c2cb00000000000000000000000000000000000089713a5b8087ce9009d302d3031d8139009765f265a7f2032009b5e1b37e3a373900958d72c08f4bd10009960039814db88000936507fd456cf45009728b56778045af008fea907e51801d0009351bad51ac9d67008b3bcf173d4a1dd008b0f1fd1dfc84ae00811aede4766064e⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,108857,0x996a149828726160093a74d6645e64560097a06e8afa430100091d582bf9855eaf0095a147852658261008fa2f8e222d8ed300935a4abb1b1f60a008d1361231f88340008f76323325c0ede008728653b6c41bed00871dea429fdeff3007bef555276c0615⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,109528,0x8bc430e93639b32008bd2627a2897f04008bdbdb562adcc630087eff5d68d26b5000891d89e676dc58e008932c572a4664bd0081037e94f091e6100832c84b2bf65a2c00838213e1eb9b6f60095ac8b5e4dd2baa008ff3c171b52b4c80093e8810c026222b008f120388f8760420091e1fa2bc485d44008be221278962667008f84b723023094f0089401d6cd99ab94008b8cfe43953e6500083b857e05f7acb1008325ce23e243bf20079672a66c0d3d81⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,109806,0x890bfc97746620d008913ca75ef1d18e00000000000000000008539d2bc19328c9008566542e77ff99a00000000000000000007da488dfab1553a007f9edae82aa11440091ee90cd401f346008d2010b1c08cfdc009119c898b72259b008b3c4cc18e7a5cb008f17f547dd4db4c00891925f8e24874a008bd0d89be9c19f5008583801ff91f35a008905f35c69be84300811c5b302e4b0bf007f8a8d0fd95a8150075ceeeb120d4fbe⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,109201,0x853e38859422bc6000000000000000000000000000000000000818f9e09ea262060000000000000000000000000000000000007b1f4eae66f5789008f18fbf674313f30089478e516b7bdf7008d4200aa82828cd00876a44940fe14c4008b4304506ffe0fb00854553bb8c63e4300890ff176590a10f0081bf1e7d4b0eb7500853501f34fdaf31007d1993a78790d62007b434457d5426c1006d7492e6b92e66a⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,108982,0x8b396fdcbc0365800856d41c9977ee220089672afc06c4ffc0083937ed35b7c19d008765f868f5e7ec30081653965c5efdca0085259384aad767f007dc8f97e772e7ad00812e3e3052c0d0700776145dafdd852500731dd01e80f8f860065b87998dc693a1⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,110198,0x7d4a6efa8caecb7007d5af3313b8ce25007d644d38779496a007925eac672f170b007973c40d560bda400799a179bd8c22c4006dc4706926b6bcf00730ce371c1328f100736f5de9ef2bd0a00875791cb104640100818e7bfdc87bd03008582fe275d84469007fae87d4a36771e008373c98e79cc8e0007d6aac767e4918200811b492068401f20079b24e13de89415007be4d28578297830073a9962e828cc5a0069b89906a11d40500000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,112138,0x794b206b177642800795a05220a8e689000000000000000000075277dee6da1aae0075745915685a2eb00000000000000000006954cbdb4bad044006f1544f5b02f74f0083654d89ede001d007d9b5c116ae587300818ae5d785bb15c007bb337e0b488a10007f72fb475215859007963e7f845acedb007d17cc926d7bc400075a3bfe8501c03e00790294497c7877e006fb72dbb1c3be480000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113397,0x754e91364d660a800000000000000000000000000000000000071450b7ee809008000000000000000000000000000000000000655f6b23ac8ded7007f660480581085400799a3849fee68fa007d876580ee0578d0077ad2f56caa21a6007b6bc71a898242a00755a5fb6b32b26d007910ef530ce003000718c53bdb1b18980073ff647c0562a16006b4b781b98efbd60000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,114348,0x7b5e88a1c135a9e00759034df8114d2200797b600c0871b5800739dc2a1b4499d700775a7e6cae05ffa007144fb27d3287ce0073f3cdc3554649a006d4b02d5c879091006f9ec2df7543f1a0061a41cde262bcdf0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 3420475421169732676994995491761520296514630604843144276892693

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R32K2N52
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
